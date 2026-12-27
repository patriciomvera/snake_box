import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s30913 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211577) (lf 909828285704781880) (lf 57349)) (node (lf 1319065) (lf 1117015865977405536) (lf 1319065) (lf 1319065)) (node (lf 15906611341) (lf 963880283500363848) (lf 15906611341) (lf 15906611341)) (node (lf 1974385) (lf 1098999263142862940) (lf 1974385) (lf 1974385))) (node (node (lf 110511187370119) (lf 3514795) (lf 8707854105766852788298) (lf 110511187370119)) (node (lf 1378164161762451474) (lf 117657945423896) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 66526963769431) (lf 122604673818632) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130791) (lf 1044912086343385100) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 1008913528579162128) (lf 10805715085) (lf 10805715085)) (node (lf 102816351084699) (lf 1134992876326191132) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555800609) (lf 97862910623764) (lf 53332555800609) (lf 53332555800609)) (node (lf 139105067245805) (lf 1098969576328445972) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107144219) (lf 119857706909740) (lf 6107144219) (lf 6107144219)) (node (lf 127008023060679) (lf 136351925076026) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 1099000916973879352) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 9003074048749571244070) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597575) (lf 3293509) (lf 7305793462074738245692) (lf 1597575)) (node (lf 127005875364007) (lf 12080775184) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174932169) (lf 1135026964945403994) (lf 16174932169) (lf 16174932169)) (node (lf 2105585) (lf 8707493781512778776584) (lf 2105585) (lf 2105585))) (node (node (lf 9597722763) (lf 3408241) (lf 9597722763) (lf 9597722763)) (node (lf 134152768102578) (lf 837768496938434584) (lf 134152768102578) (lf 134152768102578)) (node (lf 67626206978123) (lf 882780300131205128) (lf 67626206978123) (lf 67626206978123)) (node (lf 70926621024345) (lf 7748398199865981878284) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 15944596496403) (lf 963877532842246168) (lf 15944596496403) (lf 15944596496403)) (node (lf 12685107381) (lf 9298059818845317169180) (lf 12685107381) (lf 12685107381)) (node (lf 1925349) (lf 122610311200788) (lf 1925349) (lf 1925349)) (node (lf 9335178535360133824700) (lf 1044936275599491092) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537050976269) (lf 138550546030716) (lf 33537050976269) (lf 33537050976269)) (node (lf 57730333745221) (lf 131955757547606) (lf 57730333745221) (lf 57730333745221)) (node (lf 1117020816129425608) (lf 1004418178778546244) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408145) (lf 8560136020396645777450) (lf 3408145) (lf 3408145)))) (node (node (node (lf 565253) (lf 3440975) (lf 8707809062073997606972) (lf 565253)) (node (lf 1053944579064422562) (lf 819754097892048912) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16309215443) (lf 9150512912042392404040) (lf 16309215443) (lf 16309215443)) (node (lf 16846315731) (lf 7231970428395444469768) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887652997285959254020) (lf 3187075) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 135801968320663) (lf 8043681219631762702360) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555816989) (lf 122604941901836) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445854497302812360888) (lf 8117396131735627300876) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12282175639) (lf 981874339434151964) (lf 12282175639) (lf 12282175639)) (node (lf 2105529) (lf 13422362668) (lf 2105529) (lf 2105529)) (node (lf 7852597349) (lf 122606687289382) (lf 7852597349) (lf 7852597349)) (node (lf 2105591) (lf 1044942872669356052) (lf 2105591) (lf 2105591))) (node (node (lf 990895282853224588) (lf 927851487487967304) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1044945627757707400) (lf 117659824472108) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15772246187) (lf 1004423676470984774) (lf 15772246187) (lf 15772246187)) (node (lf 3359007) (lf 7305739413381651562546) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3342681) (lf 990899676335767620) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 9298167898639304491024) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587207) (lf 9150593980134220103758) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028021) (lf 8560199052099731406856) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11745222791) (lf 734172510832263184) (lf 11745222791) (lf 11745222791)) (node (lf 136901614297241) (lf 9298167903037351002136) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103322218653) (lf 1004413776973873164) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250203) (lf 8560172032700990390284) (lf 16846250203) (lf 16846250203))) (node (node (lf 48932092846101) (lf 13825761358) (lf 48932092846101) (lf 48932092846101)) (node (lf 1646789) (lf 13423247432) (lf 1646789) (lf 1646789)) (node (lf 1892455) (lf 1004418177570586674) (lf 1892455) (lf 1892455)) (node (lf 17249050873) (lf 7231952430489609371686) (lf 17249050873) (lf 17249050873))) (node (node (lf 1237135) (lf 981902379597906006) (lf 1237135) (lf 1237135)) (node (lf 1941707) (lf 1117015860944044076) (lf 1941707) (lf 1941707)) (node (lf 1135039063399416036) (lf 1098989367538212938) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3326247) (lf 9003056040948131495986) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 90119) (lf 3391803) (lf 945857082723811384) (lf 90119)) (node (lf 1368227) (lf 1135039058432458864) (lf 1368227) (lf 1368227)) (node (lf 43435743043599) (lf 1135017069340753992) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657386792662171752) (lf 1099005867393450088) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7379382255801213173892) (lf 3260771) (lf 1099005860212703320) (lf 7379382255801213173892)) (node (lf 133603213598867) (lf 136349643374616) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526426882073) (lf 122610311200831) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577880247) (lf 6567788564747913576460) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 1135014318145765392) (lf 1204243) (lf 1204243)) (node (lf 846779546229620890) (lf 981883685282988060) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12987084341976450695200) (lf 122608163454996) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067180221) (lf 93464394285076) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537361547) (lf 900827139535339566) (lf 10537361547) (lf 10537361547)) (node (lf 8486466157489772093634) (lf 119860189937736) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 108807751488355205487820872) (lf 1004411581171810364) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3350935) (lf 9002812842170206535722) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3227975) (lf 8560172059089269456956) (lf 1597587)) (node (lf 1035923583015338118) (lf 113259361976336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1974497) (lf 8265105215404137693238) (lf 1974497) (lf 1974497)) (node (lf 7852679219) (lf 1062924286098046984) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476787339) (lf 3506545) (lf 11476787339) (lf 11476787339)) (node (lf 31339772796967) (lf 981883685014552600) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 909801897895477256) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445950812216) (lf 9002776796880513089548) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1243008891927830546) (lf 1080971123154092056) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 12685058205) (lf 8265105201110486532124) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 129757338238996) (lf 1925351) (lf 1925351)) (node (lf 1056879) (lf 891816085010481172) (lf 1056879) (lf 1056879))) (node (node (lf 85837127537679366701088780) (lf 1008913531129298998) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12101532535098123534344) (lf 131956025983066) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7315742795) (lf 1004423676336767044) (lf 7315742795) (lf 7315742795)) (node (lf 3178773) (lf 882798991359115306) (lf 3178773) (lf 3178773)))) (node (node (node (lf 107761535877253) (lf 3162451) (lf 1098981670956761148) (lf 107761535877253)) (node (lf 4094009387) (lf 963869285968166928) (lf 4094009387) (lf 4094009387)) (node (lf 8929206034056095482002) (lf 9298122893429356281928) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250681444) (lf 8117414143935113560072) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537246853) (lf 3416479) (lf 10537246853) (lf 10537246853)) (node (lf 1107986675685179542) (lf 9298059816646293913624) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1567305453124927516) (lf 801717705861644300) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1153058410180968632) (lf 7231970430594467725324) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12282159239) (lf 1080971123422527516) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 15033172012) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 1062972118746890278) (lf 7315693637) (lf 7315693637)) (node (lf 2056431) (lf 1098989367538040852) (lf 2056431) (lf 2056431))) (node (node (lf 221199) (lf 1008916278633300040) (lf 221199) (lf 221199)) (node (lf 12175328519692063694914) (lf 1008908577555300396) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727060930661) (lf 1062972120894373958) (lf 68727060930661) (lf 68727060930661)) (node (lf 3490079) (lf 9002857882564526833714) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3490139) (lf 8560280149878373056580) (lf 13355901063)) (node (lf 11745419407) (lf 7379400274593406222360) (lf 11745419407) (lf 11745419407)) (node (lf 48934106488855) (lf 9298140915524447191126) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 8560280116893024223240) (lf 16980549861) (lf 16980549861))) (node (node (lf 1187857) (lf 89619861700624) (lf 1187857) (lf 1187857)) (node (lf 16711622809) (lf 109961632350236) (lf 16711622809) (lf 16711622809)) (node (lf 16980353181) (lf 122604942458892) (lf 16980353181) (lf 16980353181)) (node (lf 2072701) (lf 8707754992490189996044) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107210760) (lf 15033720928) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1613957) (lf 15033860192) (lf 1613957) (lf 1613957)) (node (lf 7986798663) (lf 1062972119552196658) (lf 7986798663) (lf 7986798663)) (node (lf 17249018097) (lf 828753596807315494) (lf 17249018097) (lf 17249018097))) (node (node (lf 1318945) (lf 1117010366271782998) (lf 1318945) (lf 1318945)) (node (lf 13624713357) (lf 927840490962403374) (lf 13624713357) (lf 13624713357)) (node (lf 7584210991) (lf 1044957723190165586) (lf 7584210991) (lf 7584210991)) (node (lf 3326251) (lf 8560136028093227171896) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1106053) (lf 3277117) (lf 1044936275599753272) (lf 1106053)) (node (lf 160535408902148) (lf 5756068777307456864272) (lf 160535408902148) (lf 160535408902148)) (node (lf 16040714443) (lf 1080977172347093070) (lf 16040714443) (lf 16040714443)) (node (lf 132507192107241) (lf 6272523563778688778248) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 900803498022609028) (lf 3211625) (lf 9003074085033454960744) (lf 900803498022609028)) (node (lf 8929061900174174208146) (lf 927825091356885016) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 66526426767385) (lf 74773166194696) (lf 66526426767385) (lf 66526426767385)) (node (lf 9150697582724241866934) (lf 747674509863337996) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570207763) (lf 10939990040) (lf 5570207763) (lf 5570207763)) (node (lf 1126002723126591642) (lf 8043600157037493141532) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 843877) (lf 122608834625556) (lf 843877) (lf 843877)) (node (lf 141304224653501) (lf 882803388063301652) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698111123) (lf 1116999921649516590) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489704943750) (lf 138551887888456) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044872) (lf 1044957721713770556) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3293449) (lf 828755795830571050) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3424585) (lf 8117459208518689669180) (lf 1409359877)) (node (lf 32438747504683) (lf 131951059927056) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 8265069188806141919290) (lf 1728595) (lf 1728595)) (node (lf 8255332403) (lf 765686709349597192) (lf 8255332403) (lf 8255332403))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407757334) (lf 1135006072345427992) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855771) (lf 122604674023432) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775554793) (lf 8560090967907697573900) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237015) (lf 1135014318682636312) (lf 1237015) (lf 1237015)) (node (lf 1135011022429913244) (lf 8265123215508996046876) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1990891) (lf 1004403883113906214) (lf 1990891) (lf 1990891)) (node (lf 1007727) (lf 990895278289027092) (lf 1007727) (lf 1007727))) (node (node (lf 121506572230797) (lf 927843788759089210) (lf 121506572230797) (lf 121506572230797)) (node (lf 110514274869385) (lf 136354475212896) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 1062972120760156228) (lf 16040960235) (lf 16040960235)) (node (lf 3326229) (lf 8707809052178392956970) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617368583) (lf 3342675) (lf 9003056046445689634876) (lf 2617368583)) (node (lf 59927477723179) (lf 1135006071808557072) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443482309) (lf 8855446071655795523656) (lf 16443482309) (lf 16443482309)) (node (lf 1675407239156768868) (lf 7305793433487435923464) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 1140973575) (lf 3359103) (lf 1140973575) (lf 1140973575)) (node (lf 171527639580696) (lf 8043744270026546003992) (lf 171527639580696) (lf 171527639580696)) (node (lf 16980353243) (lf 1004403881369075724) (lf 16980353243) (lf 16980353243)) (node (lf 8255332443) (lf 8117414146134136815628) (lf 8255332443) (lf 8255332443))) (node (node (lf 1253401) (lf 548908) (lf 1253401) (lf 1253401)) (node (lf 1663171) (lf 12081020974) (lf 1663171) (lf 1663171)) (node (lf 827461) (lf 1004411579963850794) (lf 827461) (lf 827461)) (node (lf 1958111) (lf 134148203937812) (lf 1958111) (lf 1958111))) (node (node (lf 86441664369572614215221262) (lf 1135017070347386952) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385788735498) (lf 1117002666804314156) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429734148749317144620) (lf 111057050468426) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3227941) (lf 9002893911361545863218) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13745036271623) (lf 3277149) (lf 9003056050843736145988) (lf 13745036271623)) (node (lf 131403384971407) (lf 9150287705672744402968) (lf 131403384971407) (lf 131403384971407)) (node (lf 118211661586583) (lf 9298276023513268551766) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 747674506507747340) (lf 2023543) (lf 2023543))) (node (node (lf 1224996691971784716) (lf 837759150552727568) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 94905178124558541550665754) (lf 123155772080156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 1044957718492545036) (lf 778327) (lf 778327)) (node (lf 68727329366077) (lf 1044912086343942156) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 828750302635278472) (lf 16644333688) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 56630687948871) (lf 102266795671606) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257863) (lf 891813887665029176) (lf 15638257863) (lf 15638257863)) (node (lf 2105569) (lf 882796792335859750) (lf 2105569) (lf 2105569))) (node (node (lf 2214797329) (lf 1008926176385433690) (lf 2214797329) (lf 2214797329)) (node (lf 1941701) (lf 963870387895713846) (lf 1941701) (lf 1941701)) (node (lf 16175194319) (lf 127550328922200) (lf 16175194319) (lf 16175194319)) (node (lf 3506479) (lf 7453367412465659838520) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 8707854095871248138296) (lf 1597573)) (node (lf 1324087980348203014) (lf 9150269686876188377104) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1695945) (lf 1080981570393604182) (lf 1695945) (lf 1695945)) (node (lf 16175177961) (lf 7305541231908302716936) (lf 16175177961) (lf 16175177961))) (node (node (lf 2885804043) (lf 3260781) (lf 2885804043) (lf 2885804043)) (node (lf 134702859460787) (lf 1116976278525018136) (lf 134702859460787) (lf 134702859460787)) (node (lf 12691900403601495359512) (lf 828737104602660872) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 66528440295513) (lf 6789167508031340363788) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12013756563) (lf 878301993096364056) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860061) (lf 7896107269240841109532) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 122609640030228) (lf 942183) (lf 942183)) (node (lf 9445872513900345131228) (lf 882806686598234132) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8043618171440365453450) (lf 117660831875158) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 40136939708425) (lf 131955220676686) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803273) (lf 891820484734795844) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260685) (lf 9002839863767970807850) (lf 3260685) (lf 3260685)))) (node (node (node (lf 106501) (lf 3244363) (lf 8560199080687033729084) (lf 106501)) (node (lf 129205167055019) (lf 900799095143497744) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470404365078690807826) (lf 9298167921729048674362) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443662547) (lf 8707664918298619166728) (lf 16443662547) (lf 16443662547))) (node (node (lf 24740957921293) (lf 3277175) (lf 24740957921293) (lf 24740957921293)) (node (lf 101717107859607) (lf 7379535382582227583000) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 1062924286098661384) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283577) (lf 7305739392490930634764) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5838675991) (lf 107214464581660) (lf 5838675991) (lf 5838675991)) (node (lf 1548473) (lf 11677319212) (lf 1548473) (lf 1548473)) (node (lf 1990819) (lf 909818390569893926) (lf 1990819) (lf 1990819)) (node (lf 909407) (lf 891820483057057812) (lf 909407) (lf 909407))) (node (node (lf 990879889489084556) (lf 1008913531397734458) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15638012101) (lf 138555109113976) (lf 15638012101) (lf 15638012101)) (node (lf 16040943819) (lf 1004413780866187334) (lf 16040943819) (lf 16040943819)) (node (lf 3391773) (lf 8707854088174666743850) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3178841) (lf 8117459212916736180292) (lf 4765048839)) (node (lf 7315234829) (lf 8265123208911926280208) (lf 7315234829) (lf 7315234829)) (node (lf 16376283332) (lf 9298276015816687157320) (lf 16376283332) (lf 16376283332)) (node (lf 16980549875) (lf 8707745983091911983112) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301723143) (lf 3506559) (lf 5301723143) (lf 5301723143)) (node (lf 101717107974297) (lf 8265123213309972791320) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980386013) (lf 1004410478438940684) (lf 16980386013) (lf 16980386013)) (node (lf 16980599003) (lf 7305793435686459179020) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143619751945) (lf 12215148598) (lf 18143619751945) (lf 18143619751945)) (node (lf 1459205866317692932) (lf 131953073193006) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16443613413) (lf 1004403883919212594) (lf 16443613413) (lf 16443613413)) (node (lf 8658067553) (lf 1099008059235991572) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826977) (lf 1008919579315667022) (lf 1826977) (lf 1826977)) (node (lf 14698504331) (lf 1117010363385823276) (lf 14698504331) (lf 14698504331)) (node (lf 16980484331) (lf 1044946171204460618) (lf 16980484331) (lf 16980484331)) (node (lf 3162407) (lf 8560235103986494619698) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205138888510980100) (lf 3408225) (lf 1062958370959065158) (lf 9740205138888510980100)) (node (lf 1974447) (lf 12080840728) (lf 1974447) (lf 1974447)) (node (lf 1108007568553951382) (lf 9298276025712291807322) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986896951) (lf 846753699786293260) (lf 7986896951) (lf 7986896951))) (node (node (lf 1187983) (lf 963859940119330832) (lf 1187983) (lf 1187983)) (node (lf 138001394393267) (lf 98966515843100) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827031) (lf 1099000914021089292) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658419772) (lf 8707908114877520871436) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 828750302635278472) (lf 13087703084) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 98531217785703672605851654) (lf 138550679928886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 122607895248952) (lf 16577781959) (lf 16577781959)) (node (lf 3219847) (lf 8707809049979369701414) (lf 3219847) (lf 3219847))) (node (node (lf 10805813393) (lf 1135026963804553306) (lf 10805813393) (lf 10805813393)) (node (lf 1941645) (lf 1008908583192756282) (lf 1941645) (lf 1941645)) (node (lf 16040911055) (lf 134155384815704) (lf 16040911055) (lf 16040911055)) (node (lf 3309875) (lf 8560172056890246201400) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 90117) (lf 3277113) (lf 8117477220718175928376) (lf 90117)) (node (lf 15100813465) (lf 1135030262339436640) (lf 15100813465) (lf 15100813465)) (node (lf 1062970471896088716) (lf 981894682009878600) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 62129856946281) (lf 1099000919389798492) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 110511187370117) (lf 3539297) (lf 1044956066809086040) (lf 110511187370117)) (node (lf 1378164162030886930) (lf 119856968712216) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 53332287348761) (lf 14965792788) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130775) (lf 1062926485121302540) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187981) (lf 1080953530431176720) (lf 1187981) (lf 1187981)) (node (lf 138001260109995) (lf 7895990175650529263644) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695256) (lf 122607492284436) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 139105067245789) (lf 828755793682972692) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959644179) (lf 123156241842220) (lf 3959644179) (lf 3959644179)) (node (lf 118210990497927) (lf 138550948364346) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642343) (lf 882808887433527356) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293443) (lf 6789203553321033809962) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204363) (lf 3342661) (lf 7748515319844572790844) (lf 1204363)) (node (lf 127005338427527) (lf 100065222246416) (lf 127005338427527) (lf 127005338427527)) (node (lf 1843401) (lf 1080987067951743072) (lf 1843401) (lf 1843401)) (node (lf 7986913395) (lf 828737101985120264) (lf 7986913395) (lf 7986913395))) (node (node (lf 10403029131) (lf 3441009) (lf 10403029131) (lf 10403029131)) (node (lf 134153036538034) (lf 900818891721736216) (lf 134153036538034) (lf 134153036538034)) (node (lf 51133398212635) (lf 1004410478170505224) (lf 51133398212635) (lf 51133398212635)) (node (lf 66527500640313) (lf 765688908372852748) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15944596496389) (lf 981891931351760920) (lf 15944596496389) (lf 15944596496389)) (node (lf 12685107357) (lf 8043708243428550230044) (lf 12685107357) (lf 12685107357)) (node (lf 1990885) (lf 127550328922132) (lf 1990885) (lf 1990885)) (node (lf 9445872510601273245884) (lf 1062950674377408532) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 51129237020685) (lf 138550545711171) (lf 51129237020685) (lf 51129237020685)) (node (lf 48933166948361) (lf 136353804124246) (lf 48933166948361) (lf 48933166948361)) (node (lf 1117024664621465800) (lf 107758515585092) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3457297) (lf 8707709972986590625834) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3457359) (lf 990895278289256508) (lf 9463472261)) (node (lf 1053937981793255562) (lf 837768496401563664) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14430134419) (lf 8043744296414825070664) (lf 14430134419) (lf 14430134419)) (node (lf 16846315699) (lf 7305757404690416893960) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887652997286160605188) (lf 3219847) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 828762948696850582) (lf 8265042148516679974936) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725718605853) (lf 1004393985764278284) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315284664) (lf 8560117989505461846028) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429659287) (lf 1008895937198424092) (lf 14429659287) (lf 14429659287)) (node (lf 140750106329248) (lf 13825065004) (lf 140750106329248) (lf 140750106329248)) (node (lf 7047258181) (lf 1004423674323501094) (lf 7047258181) (lf 7047258181)) (node (lf 2105583) (lf 1062957271447273492) (lf 2105583) (lf 2105583))) (node (node (lf 270363) (lf 963880284506996808) (lf 270363) (lf 270363)) (node (lf 1663051) (lf 123157382692908) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 1044943972181205062) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408159) (lf 828760193877082162) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 1044942872669519940) (lf 11208351879)) (node (lf 11745452199) (lf 85772107743256) (lf 11745452199) (lf 11745452199)) (node (lf 65426915254355) (lf 9298167932724164952142) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712114405) (lf 1044909887320686600) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892706439) (lf 878287698908119056) (lf 13892706439) (lf 13892706439)) (node (lf 12416622745) (lf 10469343260) (lf 12416622745) (lf 12416622745)) (node (lf 2072797) (lf 945832893937762316) (lf 2072797) (lf 2072797)) (node (lf 16846250171) (lf 8707745985290935238668) (lf 16846250171) (lf 16846250171))) (node (node (lf 48932092846089) (lf 13826023502) (lf 48932092846089) (lf 48932092846089)) (node (lf 13490495621) (lf 13825900622) (lf 13490495621) (lf 13490495621)) (node (lf 7986815079) (lf 122607492595762) (lf 7986815079) (lf 7986815079)) (node (lf 17249050865) (lf 7305739406784581795878) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826967) (lf 1008923975214694486) (lf 1826967) (lf 1826967)) (node (lf 1663117) (lf 1135030259721961516) (lf 1663117) (lf 1663117)) (node (lf 1957999) (lf 1099000918181838922) (lf 1957999) (lf 1957999)) (node (lf 3162411) (lf 9003074055346641010738) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155655) (lf 3473723) (lf 8117513249515194957880) (lf 155655)) (node (lf 1400995) (lf 1135039060579942512) (lf 1400995) (lf 1400995)) (node (lf 12322920488879339945998) (lf 963883582035247182) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200723052) (lf 1099008059235991647) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 900799099506311300) (lf 3309923) (lf 1099008059235991640) (lf 900799099506311300)) (node (lf 6863008549520194945170) (lf 138548666662936) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769417) (lf 127558314950719) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781975) (lf 6789149493632830849036) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 734172511369134104) (lf 1543675923) (lf 1543675923)) (node (lf 1126003273486450858) (lf 1008905283047260188) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 12987084341976450662432) (lf 107758515421204) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 141304224719085) (lf 1044928579017981972) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550643867) (lf 927848737299611694) (lf 12550643867) (lf 12550643867)) (node (lf 7896134315035445444742) (lf 123158724870216) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196226605860044900) (lf 1004418178241675324) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178761) (lf 6936804527508742930474) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 8707746011679214305340) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 117657408552976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1843345) (lf 9150548930943806783542) (lf 1843345) (lf 1843345)) (node (lf 7986896979) (lf 1098953083653881864) (lf 7986896979) (lf 7986896979))) (node (node (lf 11476885643) (lf 3539313) (lf 11476885643) (lf 11476885643)) (node (lf 65424633258023) (lf 1008905282778824728) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139091) (lf 1004413776705437704) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643491687329514818043960) (lf 6789203536828359393292) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1243006692703223812) (lf 1116982327987077144) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16980091061) (lf 8855401011470265925660) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 134155384815636) (lf 1990887) (lf 1990887)) (node (lf 1056863) (lf 909830483788398612) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280084) (lf 1080971125167358006) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12101532535098123517960) (lf 136354072559706) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7315742763) (lf 1044942872669577284) (lf 7315742763) (lf 7315742763)) (node (lf 3227925) (lf 8560172049193664806954) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1105927) (lf 3195219) (lf 8560280145480326545468) (lf 1105927)) (node (lf 3020251149) (lf 981883684477681680) (lf 3020251149) (lf 3020251149)) (node (lf 14832787653) (lf 8265123239698251857992) (lf 14832787653) (lf 14832787653)) (node (lf 1675407239156768882) (lf 8560136001704948105224) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 702640716170477700) (lf 3473789) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1107986125593821334) (lf 7896134288639582126104) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810651) (lf 1004400582834143244) (lf 1810651) (lf 1810651)) (node (lf 2056315) (lf 7305757406889440149516) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 1116982328255512604) (lf 14429642887) (lf 14429642887)) (node (lf 680003) (lf 16107044908) (lf 680003) (lf 680003)) (node (lf 893029) (lf 1099000915765919782) (lf 893029) (lf 893029)) (node (lf 2056415) (lf 120952453791764) (lf 2056415) (lf 2056415))) (node (node (lf 778267) (lf 1008916280780783688) (lf 778267) (lf 778267)) (node (lf 12175256455500754599946) (lf 963880277192015916) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129722662957) (lf 1099000917913403462) (lf 62129722662957) (lf 62129722662957)) (node (lf 3522847) (lf 7305793456577180106802) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3539291) (lf 8707854102468317904964) (lf 13356032135)) (node (lf 16040452263) (lf 7895909108658213191704) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 8855446079352376918102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549813) (lf 8707908112678497615880) (lf 16980549813) (lf 16980549813))) (node (node (lf 9346855575561) (lf 98966986424336) (lf 9346855575561) (lf 9346855575561)) (node (lf 1116994424628740248) (lf 113260167282716) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1826911) (lf 990868890211549196) (lf 1826911) (lf 1826911)) (node (lf 68727732084845) (lf 8560235083095773691916) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84628054252200188107194376) (lf 15033983072) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1630279) (lf 16107602032) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1099000916571226162) (lf 6912794663) (lf 6912794663)) (node (lf 17249018081) (lf 8117396146029278461990) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830105) (lf 1117010368419266646) (lf 2214830105) (lf 2214830105)) (node (lf 15906611403) (lf 9150485876150976970798) (lf 15906611403) (lf 15906611403)) (node (lf 7449731119) (lf 1062964968028889170) (lf 7449731119) (lf 7449731119)) (node (lf 3359023) (lf 8707709980683172020280) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3309885) (lf 1062950674377670712) (lf 1138821)) (node (lf 19596607492) (lf 83572547584016) (lf 19596607492) (lf 19596607492)) (node (lf 16040714439) (lf 1135020367875637326) (lf 16040714439) (lf 16040714439)) (node (lf 16175194345) (lf 6789032397843495747592) (lf 16175194345) (lf 16175194345))) (node (node (lf 1138699) (lf 3260777) (lf 1138699) (lf 1138699)) (node (lf 8929061901273685835922) (lf 963853888912719896) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12691900407449987498056) (lf 122604673466376) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2039929) (lf 8560036924712169029644) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 13087473688) (lf 5570453523) (lf 5570453523)) (node (lf 1548349) (lf 7379535384781250838556) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 111057050353684) (lf 876645) (lf 876645)) (node (lf 139104664527069) (lf 891810587452260372) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550627467) (lf 102266662314042) (lf 12550627467) (lf 12550627467)) (node (lf 1646665) (lf 117661569302606) (lf 1646665) (lf 1646665)) (node (lf 13282196226605860028488) (lf 1062952873400983612) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3326217) (lf 8117396148228301717546) (lf 3326217) (lf 3326217)))) (node (node (node (lf 73733) (lf 3457353) (lf 8560181066288524214332) (lf 73733)) (node (lf 10994736874783114616842) (lf 136349106503696) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 63228026216531) (lf 8265105217603160948794) (lf 63228026216531) (lf 63228026216531)) (node (lf 7718199347) (lf 8560054936911655288840) (lf 7718199347) (lf 7718199347))) (node (node (lf 1155085) (lf 3309941) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 7896026202248525037592) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 1004423672310235144) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554745) (lf 9002812825677532119052) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1677910035) (lf 10940022812) (lf 1677910035) (lf 1677910035)) (node (lf 516155) (lf 9150566931048665137180) (lf 516155) (lf 516155)) (node (lf 1925315) (lf 882796792805621798) (lf 1925315) (lf 1925315)) (node (lf 1007711) (lf 1044938474622779412) (lf 1007711) (lf 1007711))) (node (node (lf 121508719730843) (lf 963877535123947578) (lf 121508719730843) (lf 121508719730843)) (node (lf 15638012103) (lf 138553498501216) (lf 15638012103) (lf 15638012103)) (node (lf 16846266603) (lf 1098986069003329604) (lf 16846266603) (lf 16846266603)) (node (lf 3375385) (lf 1044928579018358826) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 9003074060844199149628) (lf 4764852231)) (node (lf 59926403964941) (lf 8265069165716397735952) (lf 59926403964941) (lf 59926403964941)) (node (lf 134155184259268) (lf 9150593976835685220424) (lf 134155184259268) (lf 134155184259268)) (node (lf 139104933028083) (lf 882780299661443080) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3154255887) (lf 3383707) (lf 3154255887) (lf 3154255887)) (node (lf 1405189058262908952) (lf 8265105198911463276568) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 14832853149) (lf 846753702135431180) (lf 14832853149) (lf 14832853149)) (node (lf 8255135803) (lf 8560136003903971360780) (lf 8255135803) (lf 8255135803))) (node (node (lf 13745439023113) (lf 1597484) (lf 13745439023113) (lf 13745439023113)) (node (lf 1728707) (lf 109962840309806) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 1004423674591936554) (lf 15906709733) (lf 15906709733)) (node (lf 1153058960071049438) (lf 1098999263142838292) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1319067) (lf 963883583041880142) (lf 1319067) (lf 1319067)) (node (lf 14698537163) (lf 1135017065582231596) (lf 14698537163) (lf 14698537163)) (node (lf 13429788191944845590572) (lf 122609103208522) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3260709) (lf 7748524321546269409330) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40133315338247) (lf 3342685) (lf 9003074065242245660740) (lf 40133315338247)) (node (lf 131403384938639) (lf 9297861658262689251352) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116066455) (lf 8855446081551400173658) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147507) (lf 765688905285664780) (lf 8121147507) (lf 8121147507))) (node (node (lf 1224996691971784712) (lf 900827137522073616) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 94905178124558541550600218) (lf 131951865233436) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 1062926485121916940) (lf 778319) (lf 778319)) (node (lf 68727329235005) (lf 1062926485121859596) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 87971199107208) (lf 16912769148) (lf 87971199107208) (lf 87971199107208)) (node (lf 47834057990151) (lf 109963377180726) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 1004411580903374904) (lf 15638257831) (lf 15638257831)) (node (lf 3162371) (lf 8117450189224807006246) (lf 3162371) (lf 3162371))) (node (node (lf 6509830169) (lf 1080983768276009050) (lf 6509830169) (lf 6509830169)) (node (lf 1613965) (lf 900822192135667770) (lf 1613965) (lf 1613965)) (node (lf 16175194287) (lf 127558314950744) (lf 16175194287) (lf 16175194287)) (node (lf 3522863) (lf 7748515317645549535288) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 9003002001051137835064) (lf 1138823)) (node (lf 1324114368627269638) (lf 85771570872336) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1843407) (lf 1135024765922148438) (lf 1843407) (lf 1843407)) (node (lf 1974509) (lf 630578720528236552) (lf 1974509) (lf 1974509))) (node (node (lf 5033287691) (lf 3342701) (lf 5033287691) (lf 5033287691)) (node (lf 134702859493557) (lf 1134990677302935576) (lf 134702859493557) (lf 134702859493557)) (node (lf 12691900407449987383320) (lf 1004403881100640264) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 66528306077785) (lf 6936741460621285212172) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161240211) (lf 900827138058944536) (lf 14161240211) (lf 14161240211)) (node (lf 68723570745373) (lf 8043681221830785957916) (lf 68723570745373) (lf 68723570745373)) (node (lf 942187) (lf 6376062996) (lf 942187) (lf 942187)) (node (lf 9445872513900345131196) (lf 909828284765110292) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1286173) (lf 119859855130714) (lf 1286173) (lf 1286173)) (node (lf 57730333745223) (lf 136353267253326) (lf 57730333745223) (lf 57730333745223)) (node (lf 9150666052579048063176) (lf 1004411581708681284) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293453) (lf 7231970447087142141994) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3260747) (lf 945859281747066940) (lf 4630618117)) (node (lf 129204361715851) (lf 1008885487811002384) (lf 129204361715851) (lf 129204361715851)) (node (lf 12470512451469747699730) (lf 7896134315027861192776) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662515) (lf 9002812823478508863496) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887580933094851559428) (lf 3424633) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 135802102669479) (lf 7896044216647034552344) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 1062972116733624328) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238713) (lf 7453313345080875483148) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5838921751) (lf 900827138327379996) (lf 5838921751) (lf 5838921751)) (node (lf 1548449) (lf 1474604) (lf 1548449) (lf 1548449)) (node (lf 8929278100447367282850) (lf 1004413778718703654) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 909375) (lf 945863679390810132) (lf 909375) (lf 909375))) (node (node (lf 990895282853224602) (lf 1080966176089964602) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 13490495625) (lf 900815587817930796) (lf 13490495625) (lf 13490495625)) (node (lf 16040943787) (lf 1004418178912763974) (lf 16040943787) (lf 16040943787)) (node (lf 3473693) (lf 8707908131370195288106) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597689991) (lf 3211609) (lf 8560181070686570725444) (lf 9597689991)) (node (lf 59927477723149) (lf 9298140877041540218896) (lf 59927477723149) (lf 59927477723149)) (node (lf 134155184259268) (lf 8265105228598277226574) (lf 134155184259268) (lf 134155184259268)) (node (lf 16443662517) (lf 891787498916200456) (lf 16443662517) (lf 16443662517))) (node (node (lf 5301985295) (lf 3539327) (lf 5301985295) (lf 5301985295)) (node (lf 136901614297269) (lf 9150566928849641881624) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101304989) (lf 891789698409218060) (lf 15101304989) (lf 15101304989)) (node (lf 16980598971) (lf 7748515293456293724172) (lf 16980598971) (lf 16980598971))) (node (node (lf 48930482233365) (lf 12483584058) (lf 48930482233365) (lf 48930482233365)) (node (lf 11953940559313576148996) (lf 136351119769646) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676933) (lf 1004410480989077554) (lf 15906676933) (lf 15906676933)) (node (lf 8658034801) (lf 6936741474914936373286) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269911) (lf 1080977171206242382) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 1135024762163740716) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177957) (lf 1044957722653294666) (lf 16175177957) (lf 16175177957)) (node (lf 3211559) (lf 1062947375842787378) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205143286557491204) (lf 3440993) (lf 8560280150977884684358) (lf 9740205143286557491204)) (node (lf 1974417) (lf 102264782405656) (lf 1974417) (lf 1974417)) (node (lf 1108007568553853078) (lf 9298240000213807661152) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986667575) (lf 882782497342128140) (lf 7986667575) (lf 7986667575))) (node (node (lf 88520417976457) (lf 981874338628845584) (lf 88520417976457) (lf 88520417976457)) (node (lf 103916399583387) (lf 900805692213264412) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 91265840758804) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658288700) (lf 9003074034455920082956) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 101165808427144) (lf 100066497314860) (lf 101165808427144) (lf 101165808427144)) (node (lf 98531217821732469624815622) (lf 109963645616186) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 990893079265796152) (lf 16577781927) (lf 16577781927)) (node (lf 3227907) (lf 990883183661350950) (lf 3227907) (lf 3227907))) (node (node (lf 1319069) (lf 1080987066810892384) (lf 1319069) (lf 1319069)) (node (lf 15906611397) (lf 1080966177230815290) (lf 15906611397) (lf 15906611397)) (node (lf 16040911023) (lf 1044957723861254236) (lf 16040911023) (lf 16040911023)) (node (lf 3424567) (lf 8707746009480191049784) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3326265) (lf 8707773031077955321912) (lf 155653)) (node (lf 1319057) (lf 1135030264486920288) (lf 1319057) (lf 1319057)) (node (lf 1695823) (lf 1008916279774150728) (lf 1695823) (lf 1695823)) (node (lf 70926084186217) (lf 1062977062656868447) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 110511187435657) (lf 3162467) (lf 1062970465587003480) (lf 110511187435657)) (node (lf 102816619602099) (lf 123155503644696) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526426882121) (lf 122606687084582) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130743) (lf 1098955282677137420) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187977) (lf 1080971122617221136) (lf 1187977) (lf 1187977)) (node (lf 138001260109979) (lf 900818891990171676) (lf 138001260109979) (lf 138001260109979)) (node (lf 12986944728738600517664) (lf 101161445556244) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 139105067245757) (lf 846770192460890132) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107389979) (lf 123158389325868) (lf 6107389979) (lf 6107389979)) (node (lf 127008023109831) (lf 113263120072776) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 1004410481660166204) (lf 66528037642341) (lf 66528037642341)) (node (lf 3318163) (lf 801734198066298922) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 3162439) (lf 882808886963765308) (lf 1335435)) (node (lf 819750800901554310) (lf 102264245534736) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1974473) (lf 1135030263480287328) (lf 1974473) (lf 1974473)) (node (lf 8255348851) (lf 846751500763037704) (lf 8255348851) (lf 8255348851))) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 134153036562613) (lf 927840489486008344) (lf 134153036562613) (lf 134153036562613)) (node (lf 50033349713947) (lf 891787499385962504) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643749955258445950943320) (lf 8560054939110678544396) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10182728842672787832836) (lf 1008895936929988632) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16980091067) (lf 8265069172313467502620) (lf 16980091067) (lf 16980091067)) (node (lf 1876163) (lf 127558314950676) (lf 1876163) (lf 1876163)) (node (lf 1056891) (lf 1098979471933243412) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569877) (lf 837769597188259894) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729259970569) (lf 138552827412566) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621449416) (lf 122608700555332) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3490065) (lf 7305793452179133595690) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221568645) (lf 3490127) (lf 1044938474623008828) (lf 13221568645)) (node (lf 1053944578863022218) (lf 900818891184865296) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16309248211) (lf 8265105225299742343240) (lf 16309248211) (lf 16309248211)) (node (lf 16309182643) (lf 7453331357280361742344) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537246859) (lf 3375485) (lf 10537246859) (lf 10537246859)) (node (lf 1107986675685277862) (lf 8855337958876459368472) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725987057693) (lf 765688908842614796) (lf 68725987057693) (lf 68725987057693)) (node (lf 1121531563521933496) (lf 8707691942095406694412) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12282159251) (lf 1008913529384468508) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 14362001452) (lf 565315) (lf 565315)) (node (lf 860261) (lf 1044926379995160614) (lf 860261) (lf 860261)) (node (lf 2105567) (lf 1098986069003108372) (lf 2105567) (lf 2105567))) (node (node (lf 270351) (lf 981894680869027912) (lf 270351) (lf 270351)) (node (lf 58829979639883) (lf 138550545711148) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 1044957722384859206) (lf 1941613) (lf 1941613)) (node (lf 3440927) (lf 8117414167024857743410) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3391835) (lf 1062957271447437380) (lf 13355835527)) (node (lf 11745452175) (lf 702645107706527768) (lf 11745452175) (lf 11745452175)) (node (lf 48934106587159) (lf 8265123247394833252438) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905641205941) (lf 1062924286098604040) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13892968591) (lf 10939924496) (lf 13892968591) (lf 13892968591)) (node (lf 16711622837) (lf 12080873500) (lf 16711622837) (lf 16711622837)) (node (lf 1810589) (lf 1004418175020449804) (lf 1810589) (lf 1810589)) (node (lf 16846119099) (lf 891789697939456012) (lf 16846119099) (lf 16846119099))) (node (node (lf 84628054144109948558278664) (lf 14362894422) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 15369576645) (lf 14362771542) (lf 15369576645) (lf 15369576645)) (node (lf 7047274567) (lf 1004423675128807474) (lf 7047274567) (lf 7047274567)) (node (lf 17249050849) (lf 7453313359374526644262) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826959) (lf 1008923977362178134) (lf 1826959) (lf 1826959)) (node (lf 14832722117) (lf 1135043453861691436) (lf 14832722117) (lf 14832722117)) (node (lf 7584211051) (lf 122609640079442) (lf 7584211051) (lf 7584211051)) (node (lf 3195179) (lf 7231970454783723536440) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 8707809059874974351416) (lf 155659)) (node (lf 1466531) (lf 1135043456478969976) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339913230) (lf 981897980544761934) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200723048) (lf 1099008066416705644) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 900803497552822404) (lf 3342691) (lf 8707908158857985982556) (lf 900803497552822404)) (node (lf 8929061901273753084066) (lf 98966247407640) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53332287234073) (lf 630578720997998600) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577781943) (lf 6936723446222775697420) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 702645109250031640) (lf 1812111379) (lf 1812111379)) (node (lf 1126003273486450842) (lf 1080962877085319196) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101304993) (lf 122608700391444) (lf 15101304993) (lf 15101304993)) (node (lf 141304224719069) (lf 1062942977795899412) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698127515) (lf 963877534318641198) (lf 14698127515) (lf 14698127515)) (node (lf 8486430125394151096454) (lf 131954818023496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282160193960349040712) (lf 122608163684412) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3211529) (lf 7231952432688632627242) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3293511) (lf 7453376421863937851452) (lf 1089541)) (node (lf 8486322024707295297670) (lf 119856431841296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1974417) (lf 9150485882748046737466) (lf 1974417) (lf 1974417)) (node (lf 7986896947) (lf 8707610875103090622472) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624369291) (lf 3178869) (lf 13624369291) (lf 13624369291)) (node (lf 65424633258007) (lf 1080962876816883736) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510733439131) (lf 1004418174752014344) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445145505848) (lf 7231925394598193938444) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1243008891726479364) (lf 1116999920173121560) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16980091037) (lf 9150548916650155622428) (lf 16980091037) (lf 16980091037)) (node (lf 1892547) (lf 1004396186532397094) (lf 1892547) (lf 1892547)) (node (lf 1056831) (lf 945859281344233492) (lf 1056831) (lf 1056831))) (node (node (lf 85837127663781805736280076) (lf 1116999922186387510) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13490512069) (lf 138553095848026) (lf 13490512069) (lf 13490512069)) (node (lf 7449960523) (lf 1044957722250641476) (lf 7449960523) (lf 7449960523)) (node (lf 3277077) (lf 8707746001783609655338) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3227987) (lf 8707854098070271393852) (lf 2617319431)) (node (lf 7315234859) (lf 1008905282241953808) (lf 7315234859) (lf 7315234859)) (node (lf 16443482323) (lf 9150566955237920948296) (lf 16443482323) (lf 16443482323)) (node (lf 1675405039932162148) (lf 8707709954294892953608) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1171471) (lf 3506557) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 8265069170114444247064) (lf 1515577) (lf 1515577)) (node (lf 16980353243) (lf 828739301478432780) (lf 16980353243) (lf 16980353243)) (node (lf 8389615707) (lf 7748479264659274694668) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 1116999920441557020) (lf 14429905047) (lf 14429905047)) (node (lf 1614019) (lf 16643981356) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 882798991828877354) (lf 7852564549) (lf 7852564549)) (node (lf 2023663) (lf 127550328864788) (lf 2023663) (lf 2023663))) (node (node (lf 188431) (lf 1080973874818842696) (lf 188431) (lf 188431)) (node (lf 12175328513094792527882) (lf 1008916274136809516) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930605) (lf 945866978798223434) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178789) (lf 7748515314347014651954) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3178845) (lf 9003002007648207601732) (lf 7305658333200028598407)) (node (lf 16040452239) (lf 8043483061248158040088) (lf 16040452239) (lf 16040452239)) (node (lf 103367511432038939215052822) (lf 9150593984532266614870) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443547829) (lf 9003056017858387312648) (lf 16443547829) (lf 16443547829))) (node (node (lf 10035172900632860393480) (lf 107214464483344) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1531963) (lf 117658213859356) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 1004423672578670604) (lf 794719) (lf 794719)) (node (lf 70926889558125) (lf 8707809035685718540300) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 101715094462601) (lf 16107462768) (lf 101715094462601) (lf 101715094462601)) (node (lf 47834058006599) (lf 16644472952) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040927463) (lf 882806686598291512) (lf 16040927463) (lf 16040927463)) (node (lf 2105593) (lf 8117414160427787976742) (lf 2105593) (lf 2105593))) (node (node (lf 2214830097) (lf 1135024766928781398) (lf 2214830097) (lf 2214830097)) (node (lf 15906463885) (lf 9150512897748741242926) (lf 15906463885) (lf 15906463885)) (node (lf 16175194347) (lf 1062972121699680338) (lf 16175194347) (lf 16175194347)) (node (lf 3408175) (lf 9002857885863061717048) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1098979471933505592) (lf 1204357)) (node (lf 160535408902148) (lf 684626311150501904) (lf 160535408902148) (lf 160535408902148)) (node (lf 13893165199) (lf 981902378591273046) (lf 13893165199) (lf 13893165199)) (node (lf 1974511) (lf 6936606350433440595976) (lf 1974511) (lf 1974511))) (node (node (lf 2885787659) (lf 3178861) (lf 2885787659) (lf 2885787659)) (node (lf 103916265447603) (lf 1008889885857513496) (lf 103916265447603) (lf 103916265447603)) (node (lf 12691792317210438467608) (lf 1004393985495842824) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 66528440393817) (lf 8707610877302113878028) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12013723795) (lf 878297595049787416) (lf 12013723795) (lf 12013723795)) (node (lf 33539064438813) (lf 9297996768450533867548) (lf 33539064438813) (lf 33539064438813)) (node (lf 942181) (lf 122609103093780) (lf 942181) (lf 942181)) (node (lf 139104664527037) (lf 1098976173398310932) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698111115) (lf 109964250480712) (lf 14698111115) (lf 14698111115)) (node (lf 48933166964805) (lf 119860592590926) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835915977) (lf 1062972120223285308) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178765) (lf 8560118005998136262698) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 7748542341442337062972) (lf 4630585349)) (node (lf 10994736881380184383498) (lf 138548129792016) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 50033618214931) (lf 9150548933142830039098) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577896691) (lf 8707628889501600137224) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944059559947) (lf 3342709) (lf 15944059559947) (lf 15944059559947)) (node (lf 101717107957911) (lf 8264961083723387158552) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 1044909887320743944) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775456441) (lf 6936804511016068513804) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1677910023) (lf 13087506460) (lf 1677910023) (lf 1677910023)) (node (lf 516151) (lf 9150593952646429409308) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 1004410480183771174) (lf 1925283) (lf 1925283)) (node (lf 1007679) (lf 1062952873400696852) (lf 1007679) (lf 1007679))) (node (node (lf 103914654638221) (lf 981886984287633466) (lf 103914654638221) (lf 103914654638221)) (node (lf 13490512009) (lf 136355548954736) (lf 13490512009) (lf 13490512009)) (node (lf 15906726091) (lf 1099000917779185732) (lf 15906726091) (lf 15906726091)) (node (lf 3424537) (lf 1062942977796276266) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617434119) (lf 3424599) (lf 7453376426261984362564) (lf 2617434119)) (node (lf 4094009357) (lf 8265105194513416765456) (lf 4094009357) (lf 4094009357)) (node (lf 14765670596) (lf 9298167929425630068808) (lf 14765670596) (lf 14765670596)) (node (lf 16712114419) (lf 8117450172732132589576) (lf 16712114419) (lf 16712114419))) (node (node (lf 5301739535) (lf 3408255) (lf 5301739535) (lf 5301739535)) (node (lf 171531867463704) (lf 9150548914451132366872) (lf 171531867463704) (lf 171531867463704)) (node (lf 139103053766813) (lf 1004406080392364044) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599027) (lf 8707709956493916209164) (lf 16980599027) (lf 16980599027))) (node (node (lf 48929945346069) (lf 11678277678) (lf 48929945346069) (lf 48929945346069)) (node (lf 1613893) (lf 113261375242286) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1044957720505810986) (lf 16443580645) (lf 16443580645)) (node (lf 8658067577) (lf 1062977062656868372) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319063) (lf 981897981551394894) (lf 1319063) (lf 1319063)) (node (lf 15772278987) (lf 1008919572671741996) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091627) (lf 990902975072010314) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309861) (lf 8560181060790966075442) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13745036271621) (lf 3318163) (lf 990900775847395398) (lf 13745036271621)) (node (lf 1071952929991475342) (lf 10200907800) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1108007568553951430) (lf 9150593986731289870426) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147479) (lf 801717702841499660) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224996691971768328) (lf 927831143100301328) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 103916399648939) (lf 136349911810076) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 1062972117002059788) (lf 1843423) (lf 1843423)) (node (lf 68726792364093) (lf 1098955282677694476) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 101165808427158) (lf 16913031292) (lf 101165808427158) (lf 101165808427158)) (node (lf 98531217821735768226848834) (lf 123157516910646) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911047) (lf 1004418177973239864) (lf 16040911047) (lf 16040911047)) (node (lf 3187075) (lf 8560172046994641551398) (lf 3187075) (lf 3187075))) (node (node (lf 6509830161) (lf 1080983770423492698) (lf 6509830161) (lf 6509830161)) (node (lf 1941725) (lf 927843789899939898) (lf 1941725) (lf 1941725)) (node (lf 16040943823) (lf 129749620613208) (lf 16040943823) (lf 16040943823)) (node (lf 3162419) (lf 882806687940509752) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 8707908139066776682552) (lf 1204359)) (node (lf 1324114369164140550) (lf 810733704497561616) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1974479) (lf 1008926175378800730) (lf 1974479) (lf 1974479)) (node (lf 17248952553) (lf 8117197971152999383048) (lf 17248952553) (lf 17248952553))) (node (node (lf 5033385995) (lf 3285391) (lf 5033385995) (lf 5033385995)) (node (lf 103366442524850) (lf 7379481339386699038744) (lf 103366442524850) (lf 103366442524850)) (node (lf 1794139) (lf 846751503112175624) (lf 1794139) (lf 1794139)) (node (lf 66528306077753) (lf 7231889365801174908940) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161436819) (lf 927848735823216664) (lf 14161436819) (lf 14161436819)) (node (lf 1423171021246398492) (lf 8265042150715703230492) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 13060808272824844976194) (lf 14965997588) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 9445872513900345000124) (lf 101160975794196) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15944730714125) (lf 123157383241824) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166964745) (lf 138552290541646) (lf 48933166964745) (lf 48933166964745)) (node (lf 1117024664621465828) (lf 909834883244310596) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326221) (lf 846770194340085802) (lf 3326221) (lf 3326221)))) (node (node (node (lf 172037) (lf 3342667) (lf 8117513251714218213436) (lf 172037)) (node (lf 129205167022219) (lf 810743600102359056) (lf 129205167022219) (lf 129205167022219)) (node (lf 12470512453668770955282) (lf 8043708267617806041160) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880275) (lf 828737104132898824) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887652990688889487364) (lf 3449251) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 100617327796375) (lf 7600959361861928157208) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 1099000913752653832) (lf 1810525) (lf 1810525)) (node (lf 141303956185273) (lf 7748461250260765179916) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10268893331) (lf 927848736091652124) (lf 10268893331) (lf 10268893331)) (node (lf 2105533) (lf 12214255660) (lf 2105533) (lf 2105533)) (node (lf 1876069) (lf 1004418176765280294) (lf 1876069) (lf 1876069)) (node (lf 115457138689183988937637950) (lf 107758045659156) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615939724) (lf 1080971125435793466) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 128106595131529) (lf 100067638165548) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250187) (lf 108858027212870) (lf 16846250187) (lf 16846250187)) (node (lf 3490077) (lf 9003074050948594499626) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3277145) (lf 8707755023276515573828) (lf 10134560903)) (node (lf 1433647) (lf 8855446040869469945872) (lf 1433647) (lf 1433647)) (node (lf 16376365252) (lf 9150548944137946316878) (lf 16376365252) (lf 16376365252)) (node (lf 139104933028069) (lf 8117459179931387346952) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222795) (lf 1335363) (lf 11745222795) (lf 11745222795)) (node (lf 12416639129) (lf 9298140881439586730008) (lf 12416639129) (lf 12416639129)) (node (lf 16980386013) (lf 1004411577950584844) (lf 16980386013) (lf 16980386013)) (node (lf 16846315739) (lf 882782498684698636) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759285257) (lf 13423108168) (lf 31337759285257) (lf 31337759285257)) (node (lf 11953940559313576148996) (lf 12215287862) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 1004411580500721714) (lf 16443547845) (lf 16443547845)) (node (lf 8658034785) (lf 8707628905994274553894) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269903) (lf 1080977173353726030) (lf 1269903) (lf 1269903)) (node (lf 1663173) (lf 1008926169741606956) (lf 1663173) (lf 1663173)) (node (lf 16980517101) (lf 1062960569982378058) (lf 16980517101) (lf 16980517101)) (node (lf 3260711) (lf 9003001997752602951730) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740205143287027277830) (lf 3473761) (lf 9003074066341757288518) (lf 9740205143287027277830)) (node (lf 16107552912) (lf 109961363914776) (lf 16107552912) (lf 16107552912)) (node (lf 9076798001593970114710) (lf 9298276029010826690656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113038991888536552793096246) (lf 891789696731086860) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 9731940489) (lf 981891930814890000) (lf 9731940489) (lf 9731940489)) (node (lf 138001394393259) (lf 981870486713892892) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843297) (lf 122606686879764) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672121417788) (lf 828753594659684372) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269787) (lf 102265520603180) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768159698950) (lf 123157785346106) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 1044957721445335096) (lf 15503777959) (lf 15503777959)) (node (lf 3252619) (lf 1062940778773020710) (lf 3252619) (lf 3252619))) (node (node (lf 15100813469) (lf 1080987068958376032) (lf 15100813469) (lf 15100813469)) (node (lf 14832672909) (lf 1135009372759359546) (lf 14832672909) (lf 14832672909)) (node (lf 16040714415) (lf 1062970465587028060) (lf 16040714415) (lf 16040714415)) (node (lf 3506487) (lf 891813887195267128) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 9002920936257845018680) (lf 548869)) (node (lf 1843361) (lf 1117024662070427760) (lf 1843361) (lf 1843361)) (node (lf 61028197556295) (lf 1080973873812209736) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323242088) (lf 1062977070374420584) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 684626317392527492) (lf 3195235) (lf 1062977062656868440) (lf 684626317392527492)) (node (lf 133603213615283) (lf 131951596797976) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106505241) (lf 122609640030271) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577880279) (lf 6272640659568023879692) (lf 16577880279) (lf 16577880279))) (node (node (lf 1319057) (lf 1116999919636250640) (lf 1319057) (lf 1319057)) (node (lf 138001260044443) (lf 963869286773473308) (lf 138001260044443) (lf 138001260044443)) (node (lf 106390194929471084095537184) (lf 122607894986772) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139105067180253) (lf 882798990016725012) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361555) (lf 131952334995500) (lf 10537361555) (lf 10537361555)) (node (lf 127008023044231) (lf 117661166649416) (lf 127008023044231) (lf 127008023044231)) (node (lf 66528037642313) (lf 891816086688284732) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326211) (lf 8560090984400371990570) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597579) (lf 3211591) (lf 8117450201319434911804) (lf 1597579)) (node (lf 1035927981531652258) (lf 109960827043856) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1646737) (lf 1135039059573309552) (lf 1646737) (lf 1646737)) (node (lf 7852679251) (lf 990866690986377224) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 963869286505037848) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 1004411577682149384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950943288) (lf 8707628891700623392780) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182728842672787832836) (lf 1008913529116033048) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 139100906021021) (lf 8043744272225569259548) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876131) (lf 129749620613140) (lf 1876131) (lf 1876131)) (node (lf 1056887) (lf 882808885621522452) (lf 1056887) (lf 1056887))) (node (node (lf 51131384569869) (lf 900827140072210486) (lf 51131384569869) (lf 51131384569869)) (node (lf 57730333745161) (lf 123159932829786) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925227) (lf 990899676537126980) (lf 1925227) (lf 1925227)) (node (lf 3522833) (lf 7748515309948968140842) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3539279) (lf 1062952873400926268) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 927840488949137424) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698569875) (lf 9150548940839411433544) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 846751502642413576) (lf 2007157) (lf 2007157))) (node (node (lf 10537279629) (lf 3391869) (lf 10537279629) (lf 10537279629)) (node (lf 1107986675685277846) (lf 9150485864056349065240) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1567320846489067610) (lf 1004396184787566604) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1153058410315186360) (lf 9002839847275296391180) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429642899) (lf 1080953531236483100) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 14630469676) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 1044957720237375526) (lf 7852630117) (lf 7852630117)) (node (lf 2056439) (lf 1098987168514752532) (lf 2056439) (lf 2056439))) (node (node (lf 221207) (lf 981894683016511560) (lf 221207) (lf 221207)) (node (lf 50033081278475) (lf 900822184887795756) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129722712109) (lf 1062958370959122502) (lf 62129722712109) (lf 62129722712109)) (node (lf 3473695) (lf 8707709977384637136946) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3440987) (lf 1098986069003272260) (lf 11208417415)) (node (lf 16040452267) (lf 810733705034432536) (lf 16040452267) (lf 16040452267)) (node (lf 65426915254343) (lf 9150566962934502342742) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712114357) (lf 1098953083654438920) (lf 16712114357) (lf 16712114357))) (node (node (lf 7600842263877932630150) (lf 13087408144) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 136901614280857) (lf 100066027552796) (lf 136901614280857) (lf 136901614280857)) (node (lf 16980353181) (lf 76972190007308) (lf 16980353181) (lf 16980353181)) (node (lf 9298289549712696230074) (lf 8560181039900245147660) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054252200188107210772) (lf 14631067738) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1876165) (lf 14631207002) (lf 1876165) (lf 1876165)) (node (lf 7047274535) (lf 1044957721042681906) (lf 7047274535) (lf 7047274535)) (node (lf 2105597) (lf 7748461264554416341030) (lf 2105597) (lf 2105597))) (node (node (lf 999887088542466190) (lf 1080981569252753494) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15906463941) (lf 900818893198131246) (lf 15906463941) (lf 15906463941)) (node (lf 7584211023) (lf 1004423677276291154) (lf 7584211023) (lf 7584211023)) (node (lf 3309867) (lf 846777890921480248) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 9518817189505810874372) (lf 3522875) (lf 990893079266000952) (lf 9518817189505810874372)) (node (lf 19596607532) (lf 1135043458626453624) (lf 19596607532) (lf 19596607532)) (node (lf 13893198023) (lf 1008919578309034062) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200706664) (lf 630578715964833800) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 900803498022609030) (lf 3178857) (lf 9003074078436385194076) (lf 900803498022609030)) (node (lf 8929043885775664726162) (lf 900803493190008856) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526963769369) (lf 1004379691844468744) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577650871) (lf 7748380185467472363532) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422724115) (lf 878287699444989976) (lf 3422724115) (lf 3422724115)) (node (lf 1126003273486385306) (lf 1135006072613863452) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1153045214564941984) (lf 108858027065364) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224719037) (lf 1098971775351734292) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12550627475) (lf 1008913530592428078) (lf 12550627475) (lf 12550627475)) (node (lf 8486466154191170060422) (lf 136352864600136) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196222757368004680) (lf 1004423675799896124) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3260681) (lf 7453313361573549899818) (lf 3260681) (lf 3260681)))) (node (node (node (lf 872488965) (lf 3342663) (lf 891816086218522684) (lf 872488965)) (node (lf 1400875) (lf 123154966773776) (lf 1400875) (lf 1400875)) (node (lf 1080987069697294480) (lf 9298059835337991585850) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 8255332435) (lf 6936741458422261956616) (lf 8255332435) (lf 8255332435))) (node (node (lf 13624500363) (lf 3195253) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407855638) (lf 1116991673835913240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139035) (lf 74773166751752) (lf 138003542139035) (lf 138003542139035)) (node (lf 113643749955257345633878072) (lf 801717705391882252) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1243008891927830532) (lf 1134996726496591896) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 139100905971869) (lf 9298122869240100470812) (lf 139100905971869) (lf 139100905971869)) (node (lf 1892515) (lf 1004400584578973734) (lf 1892515) (lf 1892515)) (node (lf 1007735) (lf 103359999082516) (lf 1007735) (lf 1007735))) (node (node (lf 103914386186381) (lf 1135007172595253302) (lf 103914386186381) (lf 103914386186381)) (node (lf 128106595147973) (lf 131956428636256) (lf 128106595147973) (lf 128106595147973)) (node (lf 7181262891) (lf 1062957271447494724) (lf 7181262891) (lf 7181262891)) (node (lf 3293461) (lf 8707755008982864412714) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764803079) (lf 3277139) (lf 8707908141265799938108) (lf 4764803079)) (node (lf 33538124898317) (lf 1080962876280012816) (lf 33538124898317) (lf 33538124898317)) (node (lf 16443400389) (lf 9298140907827865796680) (lf 16443400389) (lf 16443400389)) (node (lf 1675407238955417700) (lf 9002857859474782650376) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1140973579) (lf 3539325) (lf 1140973579) (lf 1140973579)) (node (lf 66524279136281) (lf 9150512885654113337368) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832853149) (lf 828739303625916428) (lf 14832853149) (lf 14832853149)) (node (lf 8389615675) (lf 846753701665669132) (lf 8389615675) (lf 8389615675))) (node (node (lf 7896026202252887867526) (lf 1335340) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1630403) (lf 16912449580) (lf 1630403) (lf 1630403)) (node (lf 958565) (lf 1004410480452206634) (lf 958565) (lf 958565)) (node (lf 2023647) (lf 129749620555796) (lf 2023647) (lf 2023647))) (node (node (lf 516119) (lf 1117002671837872200) (lf 516119) (lf 516119)) (node (lf 12175328519691862294538) (lf 1080973869248479276) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314408036) (lf 1004418179181199434) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195173) (lf 882803389405626418) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3244381) (lf 8707908145663846449220) (lf 1122313)) (node (lf 96218744414351) (lf 8264843990133075312664) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116164807) (lf 9298167937122211463254) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298276040563618513076) (lf 9003074032256896827400) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1224988445433233416) (lf 878301992559493136) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 33539064487979) (lf 119857237147676) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 1044912086343999500) (lf 778331) (lf 778331)) (node (lf 68727329366109) (lf 990868890010189836) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 101715631349897) (lf 16107724912) (lf 101715631349897) (lf 101715631349897)) (node (lf 47833655336967) (lf 16912908412) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577798375) (lf 1004410481391730744) (lf 16577798375) (lf 16577798375)) (node (lf 2105585) (lf 8707709970787567370278) (lf 2105585) (lf 2105585))) (node (node (lf 6509830173) (lf 1008926174237950042) (lf 6509830173) (lf 6509830173)) (node (lf 1810629) (lf 8265105211006091182126) (lf 1810629) (lf 1810629)) (node (lf 16175194343) (lf 122610311200856) (lf 16175194343) (lf 16175194343)) (node (lf 3457327) (lf 7305793459875714990136) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 8560280143281303289912) (lf 1335429)) (node (lf 1368103) (lf 810731505474273296) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 1008923976355545174) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177961) (lf 7231754255613330292744) (lf 16175177961) (lf 16175177961))) (node (node (lf 5033271307) (lf 3244397) (lf 5033271307) (lf 5033271307)) (node (lf 134702591025331) (lf 1080947480969183256) (lf 134702591025331) (lf 134702591025331)) (node (lf 12691900407449987498008) (lf 1004400582565707784) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 66528440393785) (lf 9002758782482003574796) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14161207443) (lf 107214464548888) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860077) (lf 7600959364060951412764) (lf 68723570860077) (lf 68723570860077)) (node (lf 876647) (lf 115455096930324) (lf 876647) (lf 876647)) (node (lf 139104664395965) (lf 846777889042399252) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698373275) (lf 113261778591822) (lf 14698373275) (lf 14698373275)) (node (lf 57729259987013) (lf 123159127523406) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899593) (lf 1099000917242314812) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244301) (lf 8707691958588081111082) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 909830484728037436) (lf 1409392645)) (node (lf 102816082649227) (lf 98965710536720) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668972421186) (lf 9298140900131284402234) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846332147) (lf 6936777487219280986120) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944059559941) (lf 3252619) (lf 15944059559941) (lf 15944059559941)) (node (lf 135802102669491) (lf 9150404799263056248856) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 1044957718224109576) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283625) (lf 7231952416195958210572) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3691192343) (lf 98966986522652) (lf 3691192343) (lf 3691192343)) (node (lf 516143) (lf 9298275991627431346204) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 1004411579695415334) (lf 1990851) (lf 1990851)) (node (lf 974959) (lf 1098981670956531732) (lf 974959) (lf 974959))) (node (node (lf 846764701413228684) (lf 1008908582051905594) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 128106595147913) (lf 138554572243056) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 909835982755938374) (lf 15906726059) (lf 15906726059)) (node (lf 3490073) (lf 8560280135584721895466) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764917767) (lf 3473751) (lf 891820484265033796) (lf 4764917767)) (node (lf 7315365933) (lf 9150548910053085855760) (lf 7315365933) (lf 7315365933)) (node (lf 16376365266) (lf 9150666034429723279432) (lf 16376365266) (lf 16376365266)) (node (lf 136905641320629) (lf 8560172030501967134728) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5301723147) (lf 3473791) (lf 5301723147) (lf 5301723147)) (node (lf 12416639157) (lf 9298122867041077215256) (lf 12416639157) (lf 12416639157)) (node (lf 1843421) (lf 882782499154460684) (lf 1843421) (lf 1843421)) (node (lf 16980599019) (lf 9002857861673805905932) (lf 16980599019) (lf 16980599019))) (node (node (lf 31337759301641) (lf 1474723) (lf 31337759301641) (lf 31337759301641)) (node (lf 1459221259681833026) (lf 123156980039726) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 15638241477) (lf 1062972119015325738) (lf 15638241477) (lf 15638241477)) (node (lf 8658067569) (lf 1099005860212703252) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319055) (lf 1008919577168183374) (lf 1319055) (lf 1319055)) (node (lf 15772377291) (lf 1008923970718318636) (lf 15772377291) (lf 15772377291)) (node (lf 16175177963) (lf 1004423676739420234) (lf 16175177963) (lf 16175177963)) (node (lf 3326245) (lf 9002920932959310135346) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40133852274697) (lf 3375457) (lf 1044943972181147718) (lf 40133852274697)) (node (lf 1433745) (lf 95667712540696) (lf 1433745) (lf 1433745)) (node (lf 999917328870719638) (lf 9298167939321234718810) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147447) (lf 828739301008375820) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956877) (lf 927848735286345744) (lf 9731956877) (lf 9731956877)) (node (lf 103916399648923) (lf 138548935098396) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 1098955282677751820) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419804) (lf 8560280119092047478796) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 101165338640520) (lf 12080930860) (lf 101165338640520) (lf 101165338640520)) (node (lf 98530627489893313900199942) (lf 131953610063926) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 101160975851576) (lf 16040911015) (lf 16040911015)) (node (lf 3195139) (lf 891803991590617126) (lf 3195139) (lf 3195139))) (node (node (lf 10805813401) (lf 1117012567442522202) (lf 10805813401) (lf 10805813401)) (node (lf 1810573) (lf 981886985428484154) (lf 1810573) (lf 1810573)) (node (lf 16040943791) (lf 129757338239064) (lf 16040943791) (lf 16040943791)) (node (lf 3277107) (lf 8117450199120411656248) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 9003074058645175894072) (lf 1335431)) (node (lf 100617059360903) (lf 9664036880) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695889) (lf 1080983769416859738) (lf 1695889) (lf 1695889)) (node (lf 1974505) (lf 8559919828922833928200) (lf 1974505) (lf 1974505))) (node (node (lf 5033517067) (lf 3375473) (lf 5033517067) (lf 5033517067)) (node (lf 1098981675520925874) (lf 819754098428919832) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 51133398278219) (lf 1004406080123928584) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528305946681) (lf 7305676342096147333132) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 945853788618670227) (lf 963859940656201752) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1423205656064000028) (lf 9150485866255372320796) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 1892581) (lf 120952655151124) (lf 1892581) (lf 1892581)) (node (lf 9445872513899808129212) (lf 990893079265738772) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 18143888187405) (lf 123158390014048) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259986953) (lf 123159664394326) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461640) (lf 1004413780731969604) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375377) (lf 8117414162626811232298) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 8560235109484052758588) (lf 4630683653)) (node (lf 837765199679471754) (lf 7895990169053459496976) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698602707) (lf 8265069196502723313736) (lf 14698602707) (lf 14698602707)) (node (lf 16577880243) (lf 8707691939896383438856) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887652997286160605194) (lf 3506553) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 135801968418983) (lf 7896107267041817853976) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 76972189450252) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315284712) (lf 828739303156154380) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10268893319) (lf 963877533110681628) (lf 10268893319) (lf 10268893319)) (node (lf 1515681) (lf 12482723884) (lf 1515681) (lf 1515681)) (node (lf 7315726437) (lf 91265841168422) (lf 7315726437) (lf 7315726437)) (node (lf 2105595) (lf 990899676335603732) (lf 2105595) (lf 2105595))) (node (node (lf 990895282651873420) (lf 1135009371618508858) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15638012041) (lf 109963242962988) (lf 15638012041) (lf 15638012041)) (node (lf 16846250155) (lf 122608834773062) (lf 16846250155) (lf 16846250155)) (node (lf 3522845) (lf 7231952437086679138354) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3293529) (lf 909834882774548548) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 9150593946049359642640) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 8265123242996786741326) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 8560181037701221892104) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892706443) (lf 878285499884830736) (lf 13892706443) (lf 13892706443)) (node (lf 16711622839) (lf 9150593950447406153752) (lf 16711622839) (lf 16711622839)) (node (lf 15101304989) (lf 909804096918732812) (lf 15101304989) (lf 15101304989)) (node (lf 16846315707) (lf 8117450174931155845132) (lf 16846315707) (lf 16846315707))) (node (node (lf 48929945329673) (lf 13423370312) (lf 48929945329673) (lf 48929945329673)) (node (lf 1459221259480481796) (lf 12483723322) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1099008067021611204) (lf 1004413779524010034) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8657969249) (lf 8707664934791293583398) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826971) (lf 1117005970372755534) (lf 1826971) (lf 1826971)) (node (lf 1810635) (lf 1135026961187029036) (lf 1810635) (lf 1810635)) (node (lf 16980484325) (lf 1062972121162809418) (lf 16980484325) (lf 16980484325)) (node (lf 3309863) (lf 8707908135768241799218) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205143287027277828) (lf 3490145) (lf 1044946171204403274) (lf 9740205143287027277828)) (node (lf 1466419) (lf 113259898847256) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 9298276037806919712880) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130803) (lf 76971719688204) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731940489) (lf 1008895936393117712) (lf 9731940489) (lf 9731940489)) (node (lf 138001394393243) (lf 1008892084880769052) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010313305) (lf 122606955347988) (lf 70925010313305) (lf 70925010313305)) (node (lf 114852675792886373586534460) (lf 1062940778772611092) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3959660571) (lf 117660831105068) (lf 3959660571) (lf 3959660571)) (node (lf 118211393167559) (lf 131953878499386) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266164902) (lf 1062972119954849848) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260675) (lf 8707908129171172032550) (lf 3260675) (lf 3260675))) (node (node (lf 10805780625) (lf 1117015863829921888) (lf 10805780625) (lf 10805780625)) (node (lf 15906414733) (lf 927851486481334344) (lf 15906414733) (lf 15906414733)) (node (lf 8855513644349823500462) (lf 1062972122370768988) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3522871) (lf 8707755016679445807160) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p30913 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c7e151578ece0d0a3c8c8750f2142de100832b06851fae85b87eaa2ab1b6c1875153831606f28a8c5c1015e09128a7c5430b1d45362fd85f70a7512662308498a297025411a5077a0ee418c1cf9056a29342541e05077874a0e6483b5147892231128a2c4890906121c6295143a286058c0af8e76a2873afc0ae8e7ea2831d1c39f86c6a27f1d5c37d513d828611e289dc03b06bd44e60e981db02e544de04f8234a26b18e422a435f8a920d7a410c875104144ce0e981db02f144c6862812a8f5f21d43d7512f8ab21c54337512d868a068c8678f1d2257208c3d8c8150f6144a6294852b0dcd449e29085230dcd425e2be9096a24b154c2b990e2a2471dc41038342a2431d9c38f511f8bd20cdc069825ea23b231c46488a0a23717a42e6860aa23313b43af8508a22f151c37885d2a22b152c2d58095220208cc889d0b10f9944463fa87a8a21f438c3b08752a21b0d3c27d84f90721442e35a86bd0ea5442604f82328feb23043fa417b8a9e152c839417782ee07540bd5107823a1122157c335055d1e063c0881a86b700d41ad5105869e0194072839084530824035826b045143ee46987eaa1db21e43dcc8c90f71439e85b883ea1c71b5c36a853aa1bb082411450978412425a86dc5550d76167286cc6d909aa1c7a43fc88110fd435e0a0820105ba05e2856c6d3030a0bc2804c6e31f8717b43a944db89ea136c28741c18c8a047414741bf837e074c0e04f1d821e04b23f1c54504251f662b5805906f51e3603c87858f9e1e06461878c8d9303fc1df808a814f029c364477584ae0852053c7d50f0a208405390110aae436a364c0a72022155c87644718eea1f6410d40a786ce029c71e80330a7a084c0538e3d1fea0e94019847120020d2429e87d50f0a20841ae46c58d921d04362447188e20f747fa477d912e1f42238d0e706aa16041f0855e84a31bbc2e940a7a1ce405429385250a46147c128801b0046024c3c085190a36189c31490091f8642b47fa855b2026435c3be9001015e029c7c88ebf0072438c3e687750fb21f8c11a8f1d05da3da414982a7043a01647fe83b1071e11c423782c88efb0944856877d1fe9430e4128818a15b0d548738581215a157a3c0c781202642b629e82510ab63fd486e835710421e143ea90ad04250d5e1a283568f03171412890e70b02157c3be825121ae40040538ebf00721e047b48f1d0fc61dd43e690e29e3b094480080af1f2216ac86b80930036149c28f823304ba08a23c0c251014e3afc01c80af1f2216ac2c085c521ce157c86b801b0a7a149428f856704221f343ba88850a3a0d1c7fe83b121b10946873901504a2149c29290fb1fea011401587810c4e18a4804811d1f851e0678e803d21ce405429e82130fa61e0445890fb1fea156c80990c322071bbc3275101807243fe12c8214a1fb16a42e850fb808214f487ad0ef21e720843c287d5042543be1a2835ea1d707dc0ba4251a1d600e475f90ad2026094487a8fe6a15b156c0208ff484a343bc7c890eb00c23ff42b2805f1ed2012c00e82510b56000c87390150a7a149c291820f0f9a1dd43ec87e30fea087411a90ad054e0bb41498fc2a1df43ac29e80411fea156c80990ef04ae083a875d0f321d543e640e8897916e225a87bc60104f943d602e805b002235e487a40fb836a03ec06550f581fa032c0da81af03cd43ce00e804b00c23ff48798ff50ab6404c3e68775110a1f8c3ec805f1ed215941a390e7202a14f42938523043a0a9c8778f910b56093428e86291f860a4c1768235012a027c75f83e9200143ce3ea878510420d1c29e839706b943be290852700c23ff42b2805f1ed21f343ba87d90096086c12e8242a1cf439c87750f1840205d2877c55d21db3fd402090eb8a7a084a86ec39321b943a641087850faa0842873c7d50f0a20842ae90db9fea010486d50e58f0222c432750e38a7a0842870c68f029a0b1a86ed0dd0a7a436c41087850faa438480885532026435c10a50e18036004c1d28e3d21bf041404550dd807e3c7286dc3450a7a0d7a41ac8351182206286cc40f0719435e12682591f22029475f477d8efa0fcc75f477d8ab6404c2d4809304b21df286ac1a30181434e41a88c10f99434601d824b0aa20842867c54d007e0d7a866c54f0429432e347814d08f143261a58627022210f2863c12d218b1f4c3d6c89d0f591df62a58039069208543e687d10eea1df441a8797112e0f3c06085d30986430e1f7900ea1831ac435b87528f6f1edc44088bea17f1b6425b4091814a032a047c0910022023a85ec5a90ba542ee0528263048542ce3fa88c1115942ae85987d88e4713ec2fe84168e431c8439f87228fc301a40154007800e000c85547898f121f8285cc7df105b21d441650b791a6227a85ac8c1106920963ba8824a15b001485650b39182223a858c8c10fc522460a181e6900b1e24402484f8f02213a3bcc779112142be2c785190c9142b6177862905051fde3c087f6904f1de441350ab8b520f323edc8c30fb542a630f859ea14f1d6c35450a585520b42851c8c10fb142862b3858ea13f03d484ec87d0f47229c3d14149828e052c015414582920514015509b827e04f4015509981a603ca84bc06b045509be104826f047d42561c784190721424e0eb81dd0379396e1cb83a50742396a1acc34506b1) (ReplayFast.packedGroup 6 0x21f290fc23105e5487642a846ca43701dc0795219831a478a8e3d1c70c15485e0fa8077091a4856285919902d1484e06481b8a41702e490552118fae208a907c077091a03d4906d09d0a15482e069823101e2447c904d0fb0f3d481e0a282c8a40b036c20652038b9a22aa900c4c523a147fe37284baa3a307bc05c919d23a221f40e487a301e147f623f836d23f719ec09d846ca39f179c8e751f9802a0a3a144c6df031e0a2418848cf832e12e23dfc7bf119d47de0c286d305e547d675182591f6947ce0eb81e102e547c60a082c8a3df017c86e51ed87a612d28d3d1a70a1147ae0c684b8a3d310fc25951e78afa0e3a8f2c8151199478e1e984b8a3c31df42e951d183de47428efc1f7037147762f391d5a3aa102a8ebc75723ae46728e2c6cf11a217a4118889f21f6201c8e2825ea3b70f4c8ecc1970dca12e2307c74d08f5182630787290c11475e43c887d113a229437e87310c1547561e18402a3a7177c3348718a3a34674876d0ed0359473e06a840aa39b1e8c07951cb8ebe179c8e3860ca3931dcc40c51c7a37e142a8e2c1c905e5470e8cb808aa38314248dfc87f115146f63d380f2a37720fc3cf51b989ae143a8dbc105011d46d62f58260a36715cc8af51b18f4e18323ddc7a30f7546be427881ea35b1b3425351ab81aa1e1a88ed11d0df946a628391a78dfa469644e8878a34746748d0d09d01e5467e3c38876a32f016c02e81e6a2c71e0c3e4512d8aa6167284fd09f233944960e8888a915703c430587a78f4e22aa88dc0430196445600d8086a21315348c551038aa645ba866c1f702e542ee062802aa15f03540795095829a1a3c8658441059604741484fc38eb23c76262850691b7203c44148d9823a191414848d78a8242ba46ac209232d234e104916291a31d5c88d48c98a8e440a128c54704a1231e36b8fc291870824892435f868a0d7a460c25922290d6e1a2835a917b00fc89648b78b5e4422453c03d219903ee02180fa910300fc78e46c980861b2243ac20b2175097e19b825e87a30d241e8450989da14221bac34706e90dee1a3837a85630cd41584261866e09821e6c349079921a61a79094902f00fc1ac443b869610ea1bbc34706ed0de61a3837886fb0d1c1be4437869610da21cc34b087112a627784a8881713cc20547c5902e1f12407c817101d1ffe40b87fe8fe7205c3f947a7902e1e9a0e8c88103a11ef644087bc908b22044224815910221a23d2c8810f49003e40a800e8faf20543eb479d902a1e723c9c8150f251e0e43a878290bf21d442f479b90ea1e6a452c8a71149210e45388429067229c41947ef914e1fba42ac8bd10a920c645e8830913b2324463486591922192404c8c91011222646988888f0f234c3c3486391a6218a429c8d310a520fe469883e900f234c403467d913a19f2458c89d116121c644e887090bb227442e4811913a2042401c89d100521be45b886e907322dc41c4797916e1e5a42dc8c310b520064618800910b2304442477391821dca424c8c110911cf646b873c9173236c39e488d91aa1cf2445c8d90e792226468873c8cfb22e433e451d91121472443c8870a392216442851c8f97223428e47c9911614720e8c7c903a11f1e3e381d08f8b1f2c0e847c18f8a07423c3c7c103a1003e3c3800e8f071e0c007477f8efe003a3bdc77b001d1dde3bb800e8ee71dcc00747758a8e1dd2178c33305e10bce19982f2894f13bc253446b89e211aa236c4f108d91036279840c87970d241e543cf86920f3a1e4c349079110f61a5843c8a0f13b4283450389da140a282c4ed0a09461e1059186a17f13dc85f515f8412457a89ec4f9227942de17190b6a33b07d488c51378b5e44da883c645220d433e1a290cea203152c88044db83fa136a856c33321591f661a387d8882f13ec20b423f841608fa121c20b048509061058240896713dc25943db86a20f6a115c2090455089e1048226845b0824116424584160912137c0a904dd0a2e106828a851f0834147444986a61122112c20904490e3e1a7838e88fb13e423e447b89f211ea23cc4f908f10a4e1068292851b08341464291841a0a42123c20b048d0e361a7838c87130d3c1c4438b869e0e2a23ac4f908e911de27c84768a1f13d428744bb89ee12ea25bc4f7096d12d627b84b4897313dc25c4391869e0e428c0c2e1230145461059150a19713e486541c1841a07028cdc167233321ec3dac8bd0f69465e84b822b0ae60f02114c57d04511f0e3e181d0a32b00fc1ae5193822245aa8c8c5550b3a463e295866e8ff722f43fd518d807e462e326835d104222ca8c4c10f22d5461e13280a9048546163d788b2a307017c03583c084e71d4c13981e6872301ac2be83908dab083436d86d50525038607080dd00550d761a2835ca3031a148bfc141058d45f60a19166a2f705fc0d551798aa616828bbc1ef110606ac3dfc8170f7d45d636d830aa2e708e4185450b89da142a8b8c5730b4117be2f785ed0a7545b60a082c29c4f21ec45dc8bd117538768b68e1d034a069c7074e1d9c4e068470e516f8ae616728b6ce251c2a068c724516b868a00fc095912b06b945a61a9834d08b1459e27c868b070211ea3f4c8150fd1459600c8021010d458e8ae915ea2c30074043515f80be08aa8aec57b0aee1d4a8adc1f702e1456636d830c9f87)) (q (ReplayFast.packedGroup 6 0x4d8604b9360914f096445353ad849638d29d5c51b08794ea62b8838ca73309549cc53a78a6209129d2c2f522a14e8e8639100a74310ec9cfc00b06f54e7636c84b2a737098c95053998342431c10a53978d3616229cac243272714a486e5391812e02f29c6c09727194e3e2b2839f009e0de29c6c5a90799452e2d5825322954e2e1cf9078a7130acc11553878db61c6a9c2c56725194e0e3d8812aa26344c488052c38d1e4b0a9c0c04104294dfe01c80331c2d4df63ed87cea6f701843645379a6c608529bbc54f0c52084c14087f50f994dd6089863308794dce99f888aa6e3057c03d4c37801a0a0a58acc371872130458a536fa6de04b204cc09900a2003a888d11105014dbe3d6881f21dd1e263c48822a6db0ecc2cd536b9042433a9b4c64d230a04b287cd0ef21f217429b3c4f108754d960cd80caa6c74cb43ea42518b5609429b0c49f079d1df63be85d0a6bf03049aec4c321794d6e351858ea6b315942c647958f2a4d5e85a83cca6ab044409547b78b521eda03cc03506ba1e0403c535382a245aa8a7c0351046206c3c9877900f60b3c8a747b78c021742116c241045a08fa0b3c7b702cd4d46087812aa69f013c03d534d807a0574977534b8a6219ba91dd23b0b154d26020925da4ba084a9a3c0950179221e443858ea68b48ec2c653438b5e0f3291cd2390ff94d062478c64a67b150499e523d909e20aa52fc545247a1f8a52bc48318e9286652b8a190906297a99fc4f301b607423bbc8270eed4c6e087931aa67b18a4995533b807a057498d422d8a52006c116533982c601ea99bc0970faa1e6c06053358aca0dd2999c061071d4cc604f85af079d4cbe04b80c0a65b2084877532b8d361932994c11d0c8a0a4a993c7f311714c9604a80c0a6471e5c3e8532187460d7298fc69b16d94c76052823ea63704ac86287e2a6330e7c2b2804f06f54c5e01e931582564c4e8628212a62301041ac530f8c66044c21d530d82c204aa985caab155212fc5585309a60a084a983c215260b1934981c8b10fa54c06314864ca5ff0b9c0ba52fd80be089297dc5e90c1511ae244846aa5f30ccc3678888a1d301048748356a487190c92146fd8d9e1bf297bc6590cd24532922c0db24894bd60a18172a34b072407946f7a34a1bda205c1f501aa102c2854857818e07e40de472981aa215c429884310ee103439492dca5e70e848a752f18066153c977c07b0f0a084a3f0c1e725661f82976c1f302ce1ed443d850a896f065c37284b6a5d71d8432f86c2a5d31dac36152e783e601dc0b552e582fe0bc636782f0a5c71a3416552e18eb212fc28441fd83fa143a96fc76b2371497e0fa925ea5bb07d4285446b827219d423547cb8fae1f2a96dc27f0c8e0a8a96cc607114a1cf296bc5e70c1543b60f78181098243b428342b1859e04dc33b82b0a5ab113425d52d3a5a6407434f9090a5a71a6c351901ea5a3451c56f8ac3090a2b4a8a3d145228e31b2967cbe1179a124454a52bba56e4aea966c1a5034e39fa580d2cb17be130458052cb897e131457e52c98b0e2ee2963d2c72592120462684bf18b14b2658c84c518914b1e245847f18ce12fc63852b7891a4ada962c5e711114b0e0a6847ca42b07cc90a52c1897e29ca95fc6cd234d4af60f98168a5774ae4623848f157d4ae62408483158d4ade245847f15a94ad633a86a8a567046c08b81e6a5630eec022808ca55f10fc23a52ad877e168a955c75d03e6123c90a52a985c605c2953c18b03cd4a960c683d70971495603b9254a54707dc85d8172a54316dc121529f900e0bca926c18b22b11696444924c8b47168c28f85a4a53b03540f69229a4524a6e84e80f0a4b71d7c0fa925aa53304ec33d81d10ffa0aba94bd24f01e14a560fa84ed01e61e7c3d1878710fa055428552938086032a948c43f08f1467e27684830272467c285528f8ab219ba946c04d04394a2e2df8244a51307bc91452878d9a1bf23dec7bd035546f606991bd11a1102e2059285908621f2941c14d08f54a060a1847aa4ff0da402451a78eb2469a8d2d1a50a110f661ec843f0e8e12da93ec35306a212d2939c231223e49cc17950bb89ca076c09f813d23be484c85d43d9887e12d423c83d9029149ee43b8508a4f30f6493bc195097148763ab81ed0b9a22ae05c88aa908348744205275a37603ca3dec7bd101949ce40487eca3af17348eb48878ef2221a3f3c7af0fcd49c63c187e6a4df20e43bd526d8ef2206a935d197010d49a68d28506a4cf10c422a52658af20e3a8f1c6d923c5498e0a08174919f090c11f85c1119d49864328878a4bf0354078525da4220d7292dc5e701aa22aa92cc8530eff21dc2854135826a04cc14087f70efd48960bf92248fd71fac3055257830e062401552258632489292ac13702d1494e0c681bca4a3079c15e8274a49f1e8c3e3524d913e182a925d0fb248149260c381ba82d7142c8cc816aa47f17a4069887710fa43ec3d188a5223e48fc07852478d0e1d4a922c5eb0815490e31f8752a48317ac12f515383f6454a91fc2530c1548f62c7923b8ef21f3a91cc87f0a1548de01d80c0a46b16fc1235233887e12dc3a38478a463034c2f488aaa45f46ec078522d81a603c2915c747224148a626287590a11489e0bf92258d9e0bca911c5b70481224627c8890a44319f428e48339066) (ReplayFast.packedGroup 6 0xd34003815109f213dc24f8de9220e359c692810f006e068c09687a90f561dcc3cb804b017603a40434b23893e2c8c593836d1635220665b80071be6057c692480f8ef620e49c643fd808238242a690ef103e22c440786270c9a382440783fd1a4921ae71386ac90cf094c99243fd800e189c2a690ef1032212408883fd0875203e52b8e090a9a43bc40f88b110321fd44118007191613e427584f71bd20d4c8838d671a4a026631487b10a9a0d14440810f0c9e19340f5818125820a0c14084c3094e0c6409b886710d61fec40787c5056202649134a57800e1d1427a84f90e9e13dc6f986bf1656295c6334b2b89ea13e427b848926810ff62448df286df20d41af400787fa078c0ec8d25000e37a46f98b2b02e5001e0038dad007e0dbc41187b109f213dc1a9910726a2359a595cb2b09f213ec2308dc524970ed437f4ad980c244321b7c36f000e36b42a483570f3237ca464c7b1024d001e0038de907fa2cac0f181d91be605cc23088bd1b890f962d4849f0791001e1b78ad91c12151c1a683e51bb616a41a483fd1656078c27c81d909ee441c6b38d250c52043c2258dfb02e6232445e88ad1166371485a88850f5e0dc4003812a917b13e427d88bc86df0dbc9e58cf08f334f841ca8dc487d74614229436f87d62b646d6803b07ca376c3cc8dfb012e0d2459584f909ee492c6f48353220e359c6928df3021e068c09387a90f5a1dcc40f835927c20dbc6e2524b8f32499c56cc3fd1656078c27c81d909f6113c6f48df302e611846e288bd80c20ec41c547998f3211446d647999a4a00dc595844d1bd237cc0888461025637143d693e1103e0d621f5ce0707d60fd46fd43eb9c0e0fac01d83f11b590fae7048d250346153c989812e87cb0f94692425184a609421f2d3e519e213e427b835115b237a48838d6709f60f9470385b507ce0fac1ed8dad1bf6008c45e84490c7238221f2d3e519e200dc9f18d55012a13e427b835115b237a48838d67021e094c9258dad07ca37ec0d180c10f321eb4093524b868a4f94678803709f213dc1a88ad91bd2441c6b3810f249644ea9f2c4f909ee0d4456c8de9220e359c08783ed1c0e0fa46d68549007e492c8774ad995b20f8c6784ad995b234929f1c4f709f64f7e05785c107b52b7631d829095b32b641f08e0695b32b6456e83dd1b592b7601b811106964f5489d4ad983460f7c6fd43fd87fa37ca34bc01b01950ff634b8b2b09f213ec56e834d08a2112c1fe83fb07ca0d846928e0915b237a46788e071bb64f8c1a5843508c200dc04b85a90a8e37141c4838b0ac2012c8b14add96561d143a78dad15ba382456c86bf0a9a4f7c240847f125a0d5c40f88b10c9a4f8e27c84f7086618a46f491071acd4f7e6d68add1c1215343a787450d7e2cac27a84f909ee249c56f84851a4a11648b5910727bd2b766d68697165611346928de908c237149f0881715ba20629f0c4f909f60e4c1d1838b00c232da56ec69715ba0f7c6ed4add89f613e41c88d47022236b401f834515ba33c404b8773009601341c583b5196d2b761fb869681af035c06c877295b313d427b8ad916561d143a78df30d7e2b729e5c3f91c0d1a5e34b93caa7bb227437c530b8b6e4b6630d85e0a56f13d427b930aa30b13e427b93c0955f13e427b84fb07120e2c294801b07b51a5e34b8339155d35f6020937895bb120456d4aaf955e1d2c3a292b70e392abe34b874b0e8a2abc56e866b0e392b7637482950e2a359c7048d25021e18a42a7803d025646143274aaf8e961d1438f829b0e3129c60ec81df09ee2b6c2608a71065e06ea34bc74b0e8a2b749e5871d06562b743a5874527961c7438c874f0d8238246be8dfb191613d4557869715561d742e284eb09ee13ec5548aa50982299c19385dd15422ab436985e725b14f2e6fd84f509ee4c2c6fd8ae189ea13dc9e58a6e95bb37ec27a84f7256e4f743358a6f94de2b8456c84c515b92b8626084c315c14f7695b93cb83b2077c9c1c32903754ade6fd8b2b09ea13dc5558aa9097e2ac432f8aaf090237ca595c74509ea13e40ec84f727964f745688ad3165637ec26084bf14d62b5c196834296572cac6d684f909ea4f7456993cb1afa1d143a78df30d8e4adc56a869f1c1211346928de9007e044440b924ba706208a595d3dd279635f43a284f90e9e114470486c11be61a7c56a4b03965e03042e68b2a947f16a41a2913b103242d404b83cf271a207444b88230f3a152401d84f90c0210b487c85cf04a64f8451f80bb03ea035413c92e11606492c43b4a3f83de02e4970887704f243ec51f924181b649029f0c4f509f22ca405c8a54a7bf043c6b353dd83c607649e58174a7b7177421753d983de4f3428453d789f213dc25f84c5164d4f568958126a7a712549e8c85b10354f3e3af919d279b46fc30653cb89f22d149e58e070672095c6c853cb87f233c419c82551b214f261c980e9085d4f1e242848b173d451e34984f509f2123c8a353c5820a021a9e1c489182d4f061a99106a77f0a9c14053bd99ba0e4466146ff80c20e2a270c7590dfd07f63b284e103f94eee3728197061d43e62d4854921f14b0631886cf0505479e03591e694df29b49608a6ea7731da436353b7a4da16329adc3a10a864d6a995c54126554ed61768244a767016410d53b18ae64e229d7c26321b9))) (q (q (ReplayFast.packedGroup 6 0x1ec005935ea6c74bbc2b285670a3215842c088bd1a6e457c02f9389054e357408982810ff21ebc9afc673268300f40954d89a6264bbc2b285670a220a6c8b0803d0222362498a531fa77e457a6c4c03d02a2057c96588bd008a34dc6c4805f2732021c07e924ea62736b4288930b80820e8492e52ef8b024bbc33947c980821f22977c5670aca49b46b386a30e9e16043a286c703c613e40ec84f709f605840ba892d25de044408792d9220e4bce6ae83911a5d4bbe0f181d902ea15942b38d6724da05843a785810e8a1b1c35184f515be13e456a847f158e14448b583611b594b6627c84fb1a7a0e446dd52cb89f213ec653839119294b0632385650ace1d143a785810d7e4c7c6b3526d89f213ec6b983911a61493e27c84fb2779489e0528242a31720949cf50ff89f213ec37f509f809a4bba704c4f509f2346668c93c315553466240848f154d19ce06c8cc1000e34646ef86731a1a382468e4ddf8a8a4d226edc041042534661f98d0c9a0734649e08d0299c30e6c1cb8da4998f331c9f18ce09aaf07d484f4d159c1a380c37a8d969137377c24f8dec8ba30e8468a92f281b303640038ddb0ba215149f1914f113600e410887d510420d741ee8db091370e4c5578dc9073637da339c673072e34422e8cd5701b24f8c6ed914f0072001c2a285d10336226a2e8cd5701b24f8c6ed914f0072001c2a285d111374c943cd87d521fd174606c8ddb1aae001c1ef85ab27c6453c01c854509ea13ec44d85d10ba618048c583dd1b5208443ea879b10424d1c9e4835c913700e42a2889b0fae43fa8c5c4f509ee130c9658bdc9aaf03646ed93e3000e0f746ab80390a8a353c9b180390a8a43fa8a7c2590496355a6edc3e101b13456936835c99fb0e941ad4c838ace013410d4c4d8a8a08425efc3a5229d2b6e19a8677111128fe2db82448f930e848c543fd87420d7206cc3fd1a2a03643e48d0d0076001c2a1839706ba20641a4916107ea34a42d484e309ca2f7c68191851a3200ec0038543072e0d7440c90b5012e34a42d483cf094a4584411879d271a0d246418adb1bb600ec0038543072e0d7440c90b5271a1024411879d104a025c27c84eb06f628fc0278057160607b492780f297bf221431986291a3211346954adb84b202f23e4c0070e8a1d3c3e484511a56347435f869b08962f7c2308d188f930e6c68e40d987fa03641f78d0c81b3345401d80070a8643bc40d8779103242d44108d110ce60ff456d84fb09f20e4467e80970692458464184eb189a1f241e686d10b1e16343ad85e701b119ce27c84fb07260e941c580611925036640d87791032428c2c786731116211420680d901b6086a906c0b917a92b6e688800703c61d1427a84f903b21d3c27b8d1d241a343445e817308a234ac35f869b18ea319c2418adaa41b001c68e80970a8600ec1d0835d103242d41e78c4d8b520fd469443fd816607640ef83fd1a4206e4626845ca2c313e427d85670aca33f41c88d10989b34ac003874509ea1d3c68e86bf0d36313470483611c0d38261d3839b192622f46884e07963e13046294c4d89ea13e427b8c7518ce11fc1b08c4c9bf732b445e8dba9be737cc34e869b1af137ce6fc86a31b0137a665588bd1b71145e28d85172741376e21a83730ee5371606a81f5241a03ca6d6c4f909f6159c2b28c419a6a0e446cd4501867235ba27fc4f509f213ac27b84fb1882314c6268c470812101c28084ff0946128423484672249364607480789acf13e427d8d41072236fa6aac05f0119349627c84fb1a960e446e54cf1820a10ba5efc4f906c2311a57ec4f909f6159c2b288959a860e446e048818b6e17823f4d1bf0c150ff6059800703b2077c6908d150372025c1fe8d29112a220457e844f1a1a150c01d90ef1032208c3ce80c1034e1fa46844afd9a4202cc0ec81df0372346424f84f509ee2bf45ee81a72596342438a8bde9103025c67888490a8a00e465b87d50f36208406090ef034e3434684844f053234644408d0299e31f3465bc545191700e410a48959a42345405981d903be06e41fe8d29112a095468448958ab21c54125930b19fd220624f93748fd31c5442490b506621fa468c849f26c24dd42d78d0305ea33fa3f4c7150ab21d2c27c81df09ee0d4c883844f0c720c446868d1d225e082c2db8543007643bc1d086930a76178440d85610c021de42c443fd812e001c29f85a90fd234642278d0d007643bc40c8823103a42d43ce889707f91fa62d48349000e127c9b0883d107642d43f4884f103222549ba913b1a0634342ae888119fe096429f90bd0dd21bd468482f505320cc2440c63b000e14fc3a2874f04a6452c85e82ed0dd21bd46848299051a19bc16f86c68f330bbc89b43fd879e096404b935e800f1e640038cf107fa095412582591b22355470385b70ab21c5496c4799910236b42a88df30f3243a262ec55127012c9e00a9160800f37cc00383f71bf5001e27b84bd1102115427c83fd0c72112400e80071a4a057c65b804302a2295e07f808691030fcc1b083fd089e37a46f980071a4a057c65b88bd1b8a11842288dfb09ea13e40ec81df19e206e40d18b29091a2c621bcc0590ad60de23d5c48f18b90ff63d583fd07e636b23d5c3fd1b5a33c44408a570f560f746ed47ab8f560fbc6fd47ab812e22f46e28347008a) (ReplayFast.packedGroup 6 0x77c70381b91acd381e23084f509f213dc1b08c430982311265bc4bd05020e6c6d68501089e12640ec81df0b02339406c81a30372431c02f8cb702a24ac265bcdad03b212f40ef85810a02113c67280d90372068c01b81e3025e1eb43e98e0702ea32dc12a83391b15431e0f181d902e632b40af8e0786c229a26d6c3f30a03160428086729a9711849874d49852e0a3a69ec111021e358239ac4a70e6a1e1a69dc2e902e934c616e81749a5b13e427b8ac38c721122280c501050233842a1803f24b914061408ce106d6078c27a84f903b213dc2c08da522c2140465183c102e6057c55f8ac11586118495c8da10cbe113456484bf1b5114068b084f909ee14046d086390892042400a8545007a4c5424c805f02a24f12280d1611b4a04442a2803d1a5a4e646c28d3102c21402698c5451a5f044498b4d2d99b20fdc9334cc38c7619ba64ac03d218e084a642c559188f16dc87a4b198ab244bc38a85310bc12c5e021805f14ad2c0e05286a184c608fa24cc4991a81145e24f93ab26c113fe1b08b1689330a040f1874509ea13e40ec874f0b020e6c28b84991a6a1a8427f8c9502e6057c5618abf08c24ae469e844f0d7d1a8606c83f3198512662c086730082150c1aa851705020e6c64283470f2213d427c84eb09f60d7440c8823103e209442487b1116221745818d431632311c69e8461087610e461d8c4506f618cc06b80571a5e126422c81611a620a5c60044998736049c24c86a1030207bc3c3927a988f13e427b8353220e11346964b1989f213dc088810f1a7a4f046974b0380820a041cd854306ba208c3d88819104a145c3c884f509f207640ef84f7097a2c0c6218c4506f61304005804b009e2c640938c9503720324063815101112c0e25e82810736150c1aa851709ea13e427b84611a7a0d4c8838d2f08ba043c8b58483228a199c602451785020e6c1b584f909ee16046238d3b06c234d41e085430a2e0d4c8838d2f00820d74411881f0f621e744588673267a352c22686391a86112400a810f003a35246618097034602ec09380e91605352627b851709f20d4c8838d2f05020e6c1b08d350a861604020835d103e22c4339933d1a9618e4224801d021e0dac1e08023002a208c3d880ff16064d940934b0382a2021a425c023002a032a368c4c31651145e1b08d350a860a041cd87911a7a118428b884b109e209c40f837b0b1300041ae4517850234f423083611a6a150c2c08c471a760e6c642879109f213ac28b8cc301b200dc04b83fd02222064411881b08aa10ec21c88250f3a1de431586d1094a0dec1ba805700a6101c27184e5084a0fd46a48b03033e074444586a10c0a162228bc28106c2118469a8543188e34ec1cd879106ae206441290b506f6145c00483cf093e0fdc6a14d2d9a5e4cf46a54c4787be16041f18cc301b2350c9f18d2d05020e6c1ee8d350a8600fc1ae83e31046330c3ce81a304964c9227fc28107361d1427a84f903b2077c3a784f70b02311c6a184ff1a760fa466181b903462c6458e8b1b090212fc7038b210cbe1afa623c28107361d1427c874f0b02114435f8dad188e112c2308d3c89ff0a041cd8c8509f207640ef8d4309fe352c87c844f198606e469e81a308c22c6227fc39b0e8a1d3c2c086470d361afc27f50f987d234ec27c84f708a2350c1dd844f1a7a118424f8c429b5b352c34d8d409acf0d8458c4c4186723632140c581050219ca3e4c4f909f63102140cd6705024b2c019854502be4c6c3e4918525b2044498a4d378a8a4cec005934c850336b414083bb1b3615149858d66850304146d68d3700be0a0429484f509ee13ec21786010c36022c6e48013005a010c02283db249e366c6dc825921f1443601e9398a1eb1c542f04dad876a43fa6c4c03d04250a062c082810ce52b8602090f485030a043e4918525b22b84936803d0a8a084c3ea87af1ace2b66088930c85032b6469b805f03c61d3c13f8281058e08aa57ec7f5110a0a0c2d393b485032b6469b915f23de45842a28afd04ba34dc02f82631aa20a049278d25808603f40454281807a0a0257ed161007a151412e8d3715fa493c1318d510503092c04a82150f9a42c43fa82330a360a0257ec3930a8a043c69b805f00860eec07f8d9b26a6021a570cad923192b7e224845894e30d841e047c989f213ec97947918aca159c3c88d6685030a9c1598d5d021e0a023c8c5650ace1e446928a710f9236b2538c5810ce636242b285670f22349434d92c10e9e16043a286bf25de15848869313089613d456f8afd14e22b82989c1e303b205cc16c88bd22be34da886cd890aca159c3c88d250d36144428c864d11661ebc96c8111268136263c892ef0aca159c2b0910d22c2057c6c48459259622f48c6cd3700be4e228b0c5810ce51f2634d85110a321f22886c4f909ee16041a991070ce636262b285670f22349434d85110a32193445687f50ac2057c9658d891b5a22f469b8d5d22be043c9df4d898d36144428c83a123191e462b285670a2214642b084f909ee1e4496c8353220e113c31c91611b5a112401f83a1021200741ae916b221a20640af8d37194e35743fa931e8f234bbc2b285670ac216049898d890f2219cc0a88e0916da057c96588bd1a6e0b7c8af4791a6264d8c2b3856525960e9c28885810066084c3ea87af0f22)) (q (ReplayFast.packedGroup 6 0x4e7e357944c96471d74240939f164552660c691dea4ab124492a549791b24b0aa4ac05904393c763aa848f1e3946e610191b8a9270fdc3b840ed81da1422435c75d0cea12044355471850a51c4186437d80b20df2a48c0430111523e0fa93b4a81b1d7403b9217039a503256fc4cb15bd523646c8454a4d33b941cf8ef09067131493443a990660ea2a45c041007a3cf2a44c63b051d3dde027804d1eed110e2218478a90f302460284bf180552169e08456a907520c1d083a71c81520e81483a31c9552068229025074a391aa3fd283257551f62ba8388a5a31d243a186590e354aee95d92d08e4f512c393507ba8fa41eca3f8481138551f6a3e8a00a8ff122c83d547d93d611fc4e7507b93ca12144e540798a9201e2834d07b073241a2a3dc0a30142079aa3cc0470195039e008801301cd51de2dd8242a8eb2ec423f8ba2a8e702ac0f3547183b60b1aa37c3a51c3551b626584b2a8d716ec12041678cea04e40b386aca8d3120455953e58aea4f92a32c36d28ca142aa33c56d0b3d51969429204a8c714ac29885fea8c305fc989535b86164d6c18654038326090a3e0d4030f81517e2ee8718a8bb19d497c50bf83b642faa2dc44f078151661b0845ca8af16c42f0545589ca06faa29c209041a0b12a28c56d0b391ef6952831902fe1ef292cc5f924b1513e143830ca33346640b2544da89614ea0a5c47908ea052c1c6544b86a60d3c23a4be1841a0d4c322853a930b260c4c2853a97b3512c5f0847f17b1512e245848517ad51262c38b4a8e4f052423d46af888244f2355c6af0e4e1aaaa23c321167d511607381e6a887134425c519b8152090a420c1f3026e466a3dfc0db027621020d5c6cd03021bec3df81aaa88320243e15269a4d21bf2420c36d0cf62102a1fc111192950f6274871ea3d713548f5543b85ea0902a1cc75d0a15466e8cd8504a86f0534165543583d61d54262848f09c349a42705177a2ee1422a19c2df0d8150c60f981f1145d50be3ae8bb4a85b120c5d1542ba7ce4eca420c84108194e660f99398a84f124409c9426a853076c16552cb826e4b2a83bc75d20ed509e1b694258cea11b283bc1f320ed508e3af850aa8431d7c281523989b2143a83bc2b1091e48e272dd0771cb5507e02090eea83b19dc16786aca7331d7c9cc850a86cb0d94336855ea83719b41b3855ea42b1d7c90a46eb8dd622221bec56b06f950669be8212a82f0534164541591761a92238c4710f99504e00e8088a823123496e540f864e1c7aa06c1f50916142c076d09d01d94ece2b593b2a7db4fb49f551d590fe2114281850b097a07148ea53f782324fda9a3c4e523bd4c8e01c9323268d02fe01c80bf26474c8c108505da81a41741ce9064a81b0e641d19078a817434c1e7540985ea0a82a03c03d0421501626b8770a8071fec965540180ce08aa9ffc2e9011d4fa605193e8a7fb236416553b58eba4ed29fdc4d10e314fe603590dc9cb7398c72d8e52a7ef0bdc14853f5899610fc22953f38cee04dc89253f18eba07cc247850a8d2f004434b53ef952a120454953ed891e12245eb53eb95322f842418bd8a7d306bc0655215891a48529f3c7df105a1f629f2c41300d60e32419c8330a154f8617d8244a7970b3c59e53c989162a3a9e1c36d08d94efe59e8b4d059e29d29dec69d21154ede9598448a76b122c435c86b0a15030e5a48a7509062d1205fc0c3000602fa9d7c3b700c24ea29d5c3bf011d4e8e2468a74a7431e041ad539f9c4e142a8fcd1f906194e6643e8607914a181a9c0c2ef1fbd4dfe030838ca6eb18a40878282a6cb4edc1ae478999fa1e246415363825a0034060535f8036090a9adc0ab048517462a185d0a6a700e49d1529989e24a620b5c1f302d5467e0f9919ea41f07c4907533f807e43ba985c54326150ff601d83fca57f12fc95f531b807a4c6a973c48d25cd49560f89254a177075485d51c5862e471299dc54906ad4ac62b692b09c0f1304703532581fa4a4a235c48108d543d62ac90f48a03150c280531f8ace4d6a98ac03b21dd4c4e19b933ea5530804954521389ca484a8e9c4e323a5480618d9200a5e7094c979530d80663132972c04126fd4a9618c92e4a433134c95251e389a2478a8b9c4d3243144ee3719172a16f0d1489d4d478ece42da24cc4991a8d33f62a18cfc9afb15446be52f3812a16ac11952838d1e4a0a977c56d0ade1d4a96cc573275d4b2e33b82aea5831424942840ca57301a41c552b18b62154c29d52678aea0e3292ec06503cd086e2b3821a9243490c148491f923e248429d4b2389022c8a4ffc86f109927a64f4848313fd49662fa853aa49f17343ab860aa31b03542f3840c8ee3081c3b8850ea2630294122512f8ec21afa883c1fb068543e633386c4a18f179c9e74e07830232da6d6c1f525c132de0f781ac96471d7495a4abf89ea13dc6258b1b098a313a235c75d03e649642354501872e4652046c28103b2077c280844f1b5a02346748de508a206e42c080d91bde068c27c84f709f60d841ee8b231ba50236280844f196e02342288de6811b1604140850108c219cc08884510b0219cc14085011b5a0e6c65b849919da2afc02f80451c0e05441b0808c9c0f00dc8988d6787e237fa55fc1e309f207640b98cb302be0d8455f4cb785020e6c6d68501196e118425e84f903b2) (ReplayFast.packedGroup 6 0x163412e8601020a09f2ab8c3bf09ea13ecab58ced01fe55b630f842eaad70fac2aa8259049609546ff8d531b1e1c5430b8880a1e71fe46d4839315fa32cc87f8dc1072a37ba57ec39309f213ec1d28399000e51b46e047f987e633b412c8d6687d70fac350cd53049a092cab543eb9c06153c690803d07d633b412c8dff07e236a4879931487d7380c69095672ada4f8c6eb83492ad2153c05283eb2ae23594ab987f515fa0a0c2b087f905da1a846a15573807a153c9b55571814a00f49f18dd7069255a42a782f5048a08fc2d3852904c6350c3fc888526d71f3410947f989f213ec3c8856b000e37041d7838887d702946d487f907d635923fccd211c0600f4ab395690a9e1fe46ff90f306bd1fe651f82ed05064dac3fc556f884e167aab6cd8f04aa095cab5cced07f237faab3c111021e559aab4c6290c4e559e6b291851bcd13863ac84e088e311c41085565896212bc22a55638d0611d2ab0c6630caa14eaaafc5fb0ea5557614d8174aab70a64870546d8ae20e220cac19528d948369068a52aab3065c372830caaaf0ba41008342aaab15c49995553859a0d0aa36c19100550f5e1eb946caaa317c4a3351ff832e47fa36ec6dd0dc214ea8d7c54d235d553e3eb9100aa9b15bc343853a800713cc2778002aa97068c41d954990e21322430c7d710c10f4627984ef013e16bc1e8554789e613bc27884ed18ca0dfc62f554589e213b46198bd7062e31ba436d53b10da54faa8bc7692a2d000e4148825107220641e5800306b954de27984ef2a6d550e12e827ca35f0d748d795418c4e13bc2788436aa7f13bc27686ef098d54f642e882aaa7713cc27785a907914cd627984f1266954e642e8494aa6f025c1e549ff834654cc4ff84c8aa6b068c264553389de13c40888438aa630f2c436d0b510d954be0278376a51b16a41e74bdf8ace013440c8bdf21464a323e0c10d0216043c3e0552d8d0a1d4aa95c491283938ce0358e32aa531a0c36051139dba3b941cb8ef09cc3288403b8a789c6715f41c64e1f9cc2387c719854f007222de45b91130429549e345847aa5170bf494555258a5214842d053078a9e4c1aa91c6410c7a1d4a23ec6870ea6190423e55218ae608aa31ac6370c6a1d4aa8fc1ed063602e40d648ab83da22aa8dac0db236935e66bc81e6aa3b1a0433f853aaa371db41729512aa330b9c2d155178d061afaa8ac5992771509609c84892849544e1949106aa1f1654a8755118ebe4b72a87c59721c554363b08718aa170ed4a7b46a58eb64b7443d887d1176229435287370c195426329912e80ff1a0c23d407d80fe000403e5507871251f4a82c5790ea5540e3b5850eaa03161c5b554ff841209d2a7ed15104e92b0e22e8ac308a95296032838aa64f1d6ca5250c589e60cdc2f5932704c104968628124a9f707740dd54f98a3e14a42f054f780c2022aa7ac5b30bc153ce19482e3220d53c62738720a94f1d6ca5353fd829a4a0c865927d27f953be3358720a9db490492288450fe153ae0468006825f15cc02f83bd008a457c6aa808b028207fc0ba4129825e001409454e98ae20edc2cf54c98aa614a42d9910b0b394f663af93d8a96304440878fcca9372ecc2618af0a64300c499043fd8a860ff2965c2cf259548e61019238a40b17ac902541780661f8a8f5c6d923d51abe34386aea7f31a3ca0b527d8afa4fe290cc6e124314936193924c8fc30d3c3f043d9a4fa0f6209ac13702694526a4d9148a8eb3b0c75c83971d6d4fbe33582a4a7db52c4a1153eba78e51d2933c41324cd466630894c893d34fac9f693ee93c74844880492b83e64662492c92513d224aa492d4e9124a12244f154e9891e120448f4ed59d363b5274ec259049a3a7274dc2571d3552fea5f8ef89d3709641268e9aa9cf02ac1808119033153969a490248bff2ec45cf8489150915b62b685fea9c70dfc94154cd80be5332437d0ef098e2076437881ca69315449a454c58492095474e40bb834604b400680baa907530ca6251f5a3ea520aa70cb4914ea123c5a647e98ebe1fa4a1045778aee089a8e0c75f2382182aa16d42d15121204540542d891e50b2a6fc5a90b563e3aa6ec2551d4d536e2a2839f009e1e32a6ccec504963e5aa60c2592981520e7da824b1de55206a419480a9af07bc0f98a629c3338641cb8e1ea687027c9a154d584aa092474354d39d9e092c7ce4e1184923842a68c2050656455aa67c5450a96154483754cd8aee4372a65c6290c9d20d641a83cca99315b4a63c5530b3d4e8e9d18b48a8eb2e3c5c58481170d4f1e9e39474a98b2e3c5c5848f14f9530ea61848b091a2a22a61ca8509222ec2a60c24d1c2152fe1258fbaa75b4eb471051f5849a47d2a5ec7430e9a52723c6c0330f1a084aa5dcfad049240aaa5cc249208d478612c91e0a96f152c10954b5806a33f490887e2a96709347c654b18ebe4f32a57c259203952b63af81f3238d202e40587ef248152ae12c8ed29dab3b541258fa2a95308c492054a7a846161c9e654a58b0e18320a5c74d0aea052ca3e53238a8a4c8a4e2c4c11389528e2a890e8a94350848dfd1bf0c113b9e1cc8ee6a93f1d7c8e3549d8cc21b0a54cca99091a2f42991c24b2645500e8ba940322b14f26967848f2791526e1a7834d0781489636681810986129a46dd28911b64892a26c5591985)))) (q (q (q (ReplayFast.packedGroup 6 0x3c442308fcd26163f62788c6bb069a0d3c7e5930b1fa93ab61a683531fa63c4c230912b1d5a3c447df803929622b643d487ad10921f4c21d85151b1144ae7e995911e253f0689583589e270d341a78fcb1e263f040208551267e44ac56c4fd3869a0d3c1a98fcd1fa656461ca9348ab1f077c3a9558d84b23afa6edc5511bb5562e34282c4ab131f3415490a31379561e85a8819262956160c58308ab0753fca88502fa05e0e5c82247cb8a9616a43e58214ab03057479e557f8a9e419a2b5c56b08e14a6e94d8525069a14b41a7957f2152396aabfd29b12bd55f62f485e713be47f44c853a1a74201eaa4ec7470e7e1b0aa4ac76129394a6e1a7834d0782187c2138e0789b209f24dec56b292925d626c824292df034c4b5c1f501e1118e23184a6926b07d494d850889b309dcab884d909ca24d24b1c2bb0455239e0fa91c089b355c426c88e692a70d3c1a984f109e62474aab89d291cf254c13c88e7017207b425e91fd06a20d4c4b189dd1416035407887a10f72547c0d68181137a47fc4fa496391ce47f44b1956712e91366ab8827909b2239c25e91fd12d6254c05c896f233a21f43d1925f12c51eee3dd8e06aaf7173437e557983a60d0aabbd57714021d7c50355778eb61d744fe557583f60cb48ab5571869a0d4c22a556d81724a72708ce111c2955ae241890eaad3179ca4f556781aa179c90e5557828611daa81c683289553fe43e87a324bd529e24594a6a92f080ca81523986321bf23b2c765247147f62fe94968e530db48fe847f0e51525e1a7835101ca105aa39c1db03aa06ea7dcc1d704e93e7e7dc904d049a3e7a7dcc24904ae3ee2a27c231287951161cf9058a87b497c90492408e470394391538383f64e0a170c2e124c55026a0482a4a87307dc95341b3802a004c0d98198a86f2da453c848d16c150b6546848d177d4f369e6849109162aaa9e6cc05091e2a8a8dfc17f237d469e2bc868f26650ea63af858709160ea21edc4c503de469a056c0ad07b54ef62bc868326651b9e25586e687b3132c1ec53938b6216cc3a952bd891e04dc16792bca71351eca2253878cca157a9a5c5212695047608e90ca88871a0c22153798e9a1d0c36353778ca6197429d535fa77a421a618c76d18614ce65788af5091e298a2ffd42d0bfd4b663b393868d5f0d3c1c086af0a7530de2478a8685df150c2b39364821705540859340846b0bbc61b8234a4eb44ac0945261a6923b72923c1430d0611e2905c1811b8147260f784c10a1146fe3698dc0a26b07d4a1c50f382825002874cb41143e01dc53a50d98d1e50da7d6c6e30621143e26c87650a1d3a9e0b1934e8b83013499c40af815e17041214e9daa7220aa701c61f0b4537fe00d801321bd06b60bf8319035937be3b695569bcf525c8704dd78ece0cb4a1e4dc183de130488c9261094d36a689a866e9b1f14ac29185a0896b13e49234447a4860a4a0c8c191088e12d26b3c2f7052507162a8931481eb098c9c9887481df03bc0e280f49acb0cd409b87c49aa7035493a918c8953142493084a89a871b7ca274d218db64482676d4f9225932ce11382250a524d7a26ad1bf23390fb60c691eb09aa43641f681bc991308fc054947298630b7c57ec6850d8d2256246850a8ff317a43dfc75f279a54423cbc1ed24151e0e1248ea68efb15442a28ff88ef714a4290859c8d4314bc293859c8b1b082ca7f43eba50649f49fc42b18d0a0b1a0a9ce9d1f5a092c771412f881e4eba05ec54b0efa440204dc5eb0f7d01e627c84fb075e51b2029c05300f20fcc6d4407980f2026c65940798aa2010403c80bd000e08443ea882106ba0e4c1cb90ff1b8102f6029809d89ea13ec07f83bf2ad9014e0a98da900a60f746eb405382a636a4029854b1acd014e6768097013a32cc0a98da9117a370401c807904221f543e8879b112e02f409780531c0502f604b84f509f603641de80bd01d20fc421787b71bfd014eab48079007208443e988b10faa1ebc3e688492162025c1a38c8909ea13ac27d95670f06443498b812d0c9e4c1c02c805700a6363c0f5819d0f0e1f0c0e8887710121ff478e82b126ee35949529185226e379c6a9843b05ea0dcc618412f8f9a21243ea88bd1b820d1c2278de71bde118469095670f0610ec02580590c6653ac6a18d650ae64e24097415399da00e403c855126f10276676803900f2054c701854f013a375c10887d510420f746d48afd06b902760a98e030a9e33b404b834907d600e403c84f509f6084404d87cd0faa36a43b9879b2ace036405e80e90139054e0a983eb89f213ec026804f1129054e67683eb1bae4f8c6a98095013636a42278de70696054a1f5cced0692025c04d8da902a7054cab38d2082a700e403c84f509f61e0c3bd87d50f2e4c3405e80e9000e027630f83b9085d026e03c855115fa43a203cc3eb0ff236a41a280410aa243cc2c68cb32ae2375c350807919da55ac06c80972ace0d6c96c91c880f31a84ab88dd70b1a32cc87987f91b521544020834507d6322427580b307f237fc1ad881910461e4c96c807b00f207c4690956702a61dcc04e809b252d55ce2b9861f21b54b66025804d29d64b646a15571a7c6354c126824b1bfe0fb4676458d89f616346e084f9249516361f5957129d6001c3c890f30ff236a42a893111032206c85187792766) (ReplayFast.packedGroup 6 0x48744c2434d866e1ff2066c4d7092200a413f84bd069a0d3c23f80cd0782109c03787e703ea467443e87a301e6035406984d908c903363af847f090613c422f907b1236460427184e50996269c4e8893b138e0cd433d928903de1b3443b850d019a22221a9c4d7092213c4014827f13fa1204241847f140e24a44e684e309ca132c8c08a0b129227d44d58181066a04ec0f7842708324a2448289dd06a346ac43b402789ae160425d84d910ca228444e83f51056135c4c7802904fe14dc29280270a6614b44c2824306a23b541a98a0508c6500c18a89b886a70c6c8e289452b0a26e21a8c4bd06a20d4c18984e3140a173494386fd13e247fc4dc48658e761834415c757102b138c502473b8bce17a44ec91fd131d12ee2c08491005209fc25e84bb0fce07d48ce8877279e17a4863847f0e7611948fe84e512791cee23f84bd27b217a4066846523fa132c4ea4465931610644c440cd8bd2178c39d873109e20d3c1a881811b8211943c380cd082e13644c547e788fe120c24084f111be23cc483918109c6139426588ef1212238c47e83350cf61b34286841911ed14363af85e7105512ee292852d2add12464b295030a1a124426b84bb121e123c3e3c4e5128912ee272894c89230d3ca25874d06a20d4c23b81e1082e076c3a384bb12320cd4338850d2a06138c26b84910f8e1f9c2129577102a28044fb8a0f140e55f427686cd1057247c445481583d60d3c1a88417066a123c4f889d913fa281427781810bce1b349f980db0ffb13644c747e79396123c4e747c7924e24b4491891d12a624c448d875d0d9a10948e48929258a21da248d5030f8e12342488a008f8f1434a818927091624b202bc2e3053900a63fe805700521f9a253c2e302e900a602b802909ae129c272956b1289129e2728945090237bc4a6446389d2251202bc4d700ae24540148481105606042448485097a138c502875512721f1c231803b06b2208c3d886cd22d2219432386fb119a04ac40a8111094d24e624085370a4a14cc296831b1309245602b87fd097a135c4f284e3099627b44f089150eba0d341a9845913da1b3432386fb119a247e43f91c8922b0c6c4bf405789ae015a432c34f06a63ca42308f2c80af1ff425e835106a6015c43289e513c247fc26689b313da1b3c95287590632201c46291690c8e1bea432c057005220ac23f88650f8e009c299834d06a624542308edb2946092426c82431d4124560138533069a0d3c76c94a3049225d474f486590ca068423f834d069e247c23089151e71247e23f81a1069a0d4c79d891584aa528a432c47f069e0d4c49c809708c600ec1ac8819216a21241e7928d0a3621941fa904090cb118421e81111e51118e1a6834f06a6118a415c4cb13e1118e81184612041015e3fe802900ae118c50089e513b237bc49384870832272a231c0570ffa00a423147c7869e0d4c76584611d991cd643b91c888c7118c241847f0e6a41ec20c89de8e6b37bc48e84191235118e29b85250a6614b44f589d31bde247c24684191385015e0c084ef0ffa00a425e85370a4a14cc29684e30f8e07bc26c846313d627b44c68def0d9a1d6497083370bd6036c48f887711064b0424688630f0e22246b284a700ae15a4315867d10560dea231c48308fe118c39a842520f51cd66f784251235118e23f848303de060449f886501aa118c6f78931122a1d642f587352581118e0f781811322281cabb8a0f066e17ac366846308ca370249fc93f084e41ea49fcdef084e246a432c9071bde237a39ac73524f51f1e50089e50f8e2812421c8190389118e27781d10f86222c43284628f8f1b340c084ef09b2263c6f7833701b6249c09c81eb0f861f1c4328843094e11849024939869e0d441a9902d08c240d23fec029069e0d441a9944b08ee540c28686710e821d1c3a6813103b607540f084bb082e554c48c82af0ffa24e449689f713be24fc4a681eb03024c4c26c8990927f540c1a7835308ee0d44a2581db0e8e12ec4fb850d125a19c40988919055e1ff443f893f09be280249fc1f309ce4b84507493980520d3c1a9850d28961d0423b81d52aa624e4247893f121f1394487493f8a1a123c1a7835308ee07841a8944b0e9a105c48e81db0e8e12ec49186710262246415787fd03de060498984d9122924e601484d7289619c41a783530a1a1d0423b81d52aa604c448c82af0ffa07841a8874d082e076c3a384bb124e27c44ec84e5128a07ac0c084d92626263a48cc34f06a61434a8192c3123226b424784d71351245e7cc824b1d8d23b610082e08fcf139449f473590c613c423084690e6914361a783532aad00a68b485370052149438b8f130cde3ab4147829105ea0b7c1a9835123fe266c17695031332143423084350fce540c4cc8461004200641a7855111da3ae473e8161122e45ac0bb82e1072607fc04548edaa06266447689170906135c4cf48ed85c207fc0fb88ed127202e46be47e7869a0d3c1a88fef1db23e9482a8f3902c200e4125812b0fce44da286c353069a14347d38edb049625e2286c6850a1a2654a8a85250a660d4ca518f111d4217841268eec8a1b540c4cc847f090e267c48b850d05c13c46292853306a62654a519515049609642f08fb09d5b3c447564f1385360a647564f118a6e14941a68353053619bca8186bb1332)) (q (ReplayFast.packedGroup 6 0xb3c487887a84f724cc13d842b1216083410582ab22ea009400b88e911e2032c29a490b804a005c07486fd019614d44a7427b84f6253a462d54300ad09ee13d805704621bf213dc27b129d1fae314930684f709ec37ec20d04160aac8ba895a84f724cc37e827b12d207bc105831500ae25b44ab85e9127a25c4a53892312b91bf610582ab00ae009400b80cb1d3614d44a188e10dfa251c3f585dd041653723f5c2ab0416177476a46fd8bd21d7c3f5911e8a6b0aac02b825d04160c5476a85dd04f914b629a84c50a5914d64a084bf128514b626189ee8557253c49c85270a6a14b413d85e1055625cc2e6890b12390aae49489390a4e14d4296827b0bc225cc106820b06161b2c37e88cd00ae17a43ab85cd1216015c19b820d0412364c7b78fc70556259c4998889098623149434929925224dc4ac49299272149c29a852d04f6178449d89af12f624a42e6891c9277253c4b985270a6a14b413d85e1127208342e6891d12a60b5c14e491d80ae082c48e8fa2927314b413d896c926f0834104820b06160c243a39428858b0b141618741125f07541a1492d83f6494a296c05704ba14b413e4929935e0c5c4d24923a692248a48ec23112b514b64a788e500ae24744b4820d004a082c00b852d0166032c37e895b046250f420e89608a5b25cc105890b0a59247602b825d085209f2485c20d0416253c18d831712b61bf4499490980ae097487b40579272015c4b4458d8402455a02bc95504ee16344a78955125224e413c842f00ae2584472896d128a179c0fa95110ebe471c43e85c50f4624fc4a6458d92aa09e449480250416005c189892d12121634065894f1d362584472896d127624ca484c973129e0c5c4ad458d86262554274890912be24da02bc955041a1634189892d1212259448e893d00ae0c4c485894b125e138ca77494b86320c6c4be493d841a0b9449e491d92ca16344848955125209e429385350b8a17846a3894b0cc224724a5c90b12962584472925b12d9252e47280b9129d242e485848f129525962c6831312ca0fe41fa81be92cb25542c68909062624b449b951b0626083414e82e312b624bc18b894e925f24bc2478a0c926f082410584e91bae1d2413a81dd270524264aa8313125a08241058953126e07ec274895f12121d24a7d827492bf0fe40df493792ee264c18a893692a725dc4c9831713412496106820921b214e429385350a5e45b4ac5892491bb050c03f458d92aa09e42c6896c91571d7c2f391b124bd1636472875f12aa24a449c8279085e07d4297896101aa179c4a789450ece23742e283f907ea0fc496b88ab115224cc3d28845065a55d4857918d212601bc1b5858d07821d2486d871c91bb253c2f380d511ba1d7c0fa84ed041a00941058017129a02cc06583e301e2496c37e8dd723d61e7c3d187a50b96171c4ad86cb12ce201c41f88a906661cf40c290ad231a18342b484670f0e18b434c82ad2441253606a81f5041614ccaba89330172474407884bd0f3e20fc1b091dc928b253c2f380d50a4e14d44b985e10b9a493c8eb925b115212f41b0894492930d842014945816621148ee493f8166497a49ec667053d24ee05c925a927310ac49c84df89be1dc249cc8e512aa10a4494894f126625b44b085e701aa48744b984dd89ba1dc2498ce1f1cd924b6106820b06120c2c0ee87490b1924a607285fd0b19249e272945892470d847cd491f8eae173437c491d841a0b94195829e92371d5cabd48cd832e233248cc5f704e924560a182011a75244e16b951290a71d1c3a083212af20c32206c36d107e214c20687372785243e33b87fb11764b2c96d86a892130cb48904907946628ac2408a2e920b006432f87472a1e44ba480c30d061216fc91348fd98aa2c742618c4a91ef479c479d1a723e123be01f93d506b9238e022808a91bf27144e448cd841a082c37283108e771cec720839f20511cee1cc83971c9514962a6835c88c7404c1268f90804f07d49184021882e10ba00cc0270726008400c90df0a49009e23180270042006439d808b25351cee2128e0688c7118c4af873b1225118e292810502a2118a446c76d2a2521aea6093ac900320043e748658e921c72415c6850591205619191068ffb00d49d047e78e8e1c723e3ce551cba0e5c73447c386e210d48b1473b804e021494d46fd8646561229bc3391e6d14ce19c8ed48a5b186c76a4525804e4a6a26cc23111b512ee2f494a6892317aca32446583de21aa231c02722ca4a6a1e3c31922f50d4e1e3877286a31cfc1a1434f8bd64dca1a6c2cd2ae9009eab883f7004d04ee0fb81b7019b076c0ba402989364f441ac4027804e109424880cd08fe120c01384d709e2117c014827f20f6246c8c084e309ca132c4d389d11276271c19a813b0eb206040f7841d085a47244e0835111e5033601384d70922117c014827f019a272c83d8487124e460427184e5099626a4502894513e204ec0c0834d09e212f429b85250a6614b420e842d13b224040f680d50f861ee4a8f8984819b1094013c4d7092200a41a98027019a0d3c1a6873b09e2117c13f84bd139641ec24389272302138c26589a9140a27c433d87570d9a223444e8463227e191c17486c488c70c4c6f7434f89ae0d4c01380cd084e106448089d9102a135c3e380d50e7614dc29285330a5a) (ReplayFast.packedGroup 6 0x126625e845b230a2b841098db51b62356c3e986ef0c52439205dc007093202ec2a287c11376001c2a2849901761f041fc83391b2a1e741f98d848f3b1bbc3ce8d8c8f830fe418984bd13660fcc3e08db51c1a507c12b88230fae31723e0cae11b62095c10787d30fa222c444b864f0a36445a05dc0070a8a23d41b080bb0f8126ee19c8d968f831d1427a84f90e9e1afc9f58df88177001c16680bb0ce619be01e82130fa622c406c918519964cf467440d9897a115a05dc0070f2212f427a84f903b2077c27580d9034600e40dc8c950426002c087810d0f9a1f543e990a30f5e1e6c458821b043a04a405d833701a607c433787c116524f5c32848f5800e151425e89bb19b203640d1845b192a461447a49bb800e26e62a28ae0936f327c0af8d8c936b161c57a49b38de634524d8c543267d26be241848d1891267630c8cec932f040c13e49939af232c40ae8d1c930f376c2a89211283d260e27a84fb077e33c24c0c15f02c2326a4bed3c11ae925de06a85e7240525ce01e8a5e92c30ffc6fb495b9bf2358c2a7803d021e18a49b449479ac211846ae494390fa1e8c4b5489b9286226c9f1914e9137096444d494399ea3394126849f198d24ce6e9849f1bc924be32c853a9213078c0ec86bb02e9240e00d808a91ff04e497648fb834a362a47cc04d009e0a0247ac10f1ab523c639e8c2491d7189c3148da111d346146ad45f58e9a1d0c2fc85f50cae1b0a470d4d51eb6092c74648d78eb2485a466c29b2ab5214e16b885328e20b1c39f892e85631db449782b08bb73bec1258fbc8baf175c2ed853a918b17642ef897890170b94a684665808649aa32bc6650cae14ea404c7ab159e120456547ab89061eaa3f7cc3b09062af23f6c36118a91eee4c9814708ed1e7634d83a106ae207c40d88b10ef2235a372c1970dca4eec18680af038247fa39ecb0b0986307212fc25f0e62487a365c0b9245103c63d280f08bd71a0c3614017918a107400b459383ee03348ef452d8ebe183213dc0d31329005e4848016830704dc09c8592802f17ac13d8183280a074402b8017130626dc4a180b9119a0c940f6922d13de280c3d081810a5a0aae3dc951e802f00940c18017019617ac13d82ab126607d43b780570d961cf405c922d0f3e1e843d1883f0f7221f4944879d136226fc4da92450db20f0c3dd84bd0966177449c844f08051eee36c81d1062632dc0be94428f3b0744466832513f11cf64be88cd13011b2e0e886cb12fa0c844bb46cb83ea0744189805701721eec91645eb84f60744478832111d509ee13d8183280a0744189805711c223d447f88e903de05fc11894ed24820f0c3f887ed10fe21149898809240a487c39286cb0da6142428588fb097a11a4259843f11f109ee0c1940500ae09ec4eb8983128608c40f680b924824824916427b830625844a78057046250f405c893283070744196897303a20ca4a0288eb133a074419483230336256c4cb805703061fc413d92408307015c2f586cf0eb207d427680d3066e21fc3d288451b5a4b7492f90af248a4814017804f073a060c3ce846711721fcc39e479d8fb20dec2b490c483070d2404b81d10626015c41788290f3a003c41c80c103064cc4405921e8e7b49149029241236a0e74998883d106e1e4c413934f09061f62155d405120626bc4a3805713b617ac27989fb03a20cdc1558a090eb20c8c4c389bb0d9e08c492087f10fde21fc422873d25ba36b4902867108ce27cc1b592af13cd26be481940513f6276c4d78a0903a2015c1928987137602e4a2749afa53a02e44c349ad929a05ca4d5c5530bc126a6034925c934f165c2ca853a83f307e406384e512fe06e24d2c21722ba15cca7549a181c600aa16cc2d924c5267e2718720899b10fc94884cd217d266e03088e2933306040f784a8932b07d48d1499388ea4a0c343828e8a5f0004005812a887b044421e406d8a5e15cc2b8806d005526466f38e3327f1263e3a687430d81164e9f389bc8b23164c2888590931b00c49b845758aea54124c5d0b92765006600c937693130064ab046dd80321b724c2c0192a99065600c819492ff006492b497b8032543a4bcc0192a3925d600c920692db006492c496980324ac24b3c01925ed259600c92a292bb00648a64959803242ea2f7c0190bdd230e00c88c292ab006488749538032438a0a2c0190289253600c909a829300640a4402b803200aa29dc0190a75252e68c8b6c895719042558448928b006486085bf2ac11fae01e87ea8a4f149c29790a8928313149e7493f849a0964743493d9eba092c74a493b8d264f22419c1ef1065246e18b891a912b07cc44a49398db24fea04dc47f013524de08c8d6692531b64a2149238a8a362248ec67f2a112446052928a81c3006412e805701c102662778098921f0cd49f940bb806e02ea485cadf08b923960f7917681db07d407648338eb220ca0d5c4c30355124623f84908f6712349cc46fd8bce4e62337c335253114e60f58f1c8843074429c852705361aec33742ab865a074213dc231129d074613d81d1018e09ec15583ed89d206fa0e8c8e5055609ecaba82cd118a1d8c0fd83ed0dfa015c19b80d3129e259c11884ef030a255ca798913127a24444ac897103e204dc0e887870fe21ecc920925512c210844ae40278ebe009a29ac48f27e2))) (q (q (ReplayFast.packedGroup 6 0xd3ca4392b7090e123460b434f897a1d2c3a2945e842312f422b91851a3a256c0d28c40811b078c0ec820d02e6007c10b84bd0e8a13d427c874f0b02023435f845d08ae4aec1f391851bf232c46b189c92606505a106c1f916c2076425e801f04220834003421184220b6e22e82358aaa1aec8b84211a3660da41b38d5505c245c2106c01f042e12f42c0808d19c20e6c22b918507e612620fcc01f041208343748211046a0b6c1a7836906ce45c400383e700be238c0fc89c3073637e41f886ef1bed0f9e37484bd03c613d427c81d903be05cc1f392bb138637e40dc86ef12c10d3e00f89c505b7085c3a58745134a53ac33685a0846b007c10b84bd06c21174a75866d0175084625e866728b2199c25e845d0cce08d41f4820d0cce007c3a2874f0d7e0b6c8d983f1069e12f40ec86e903be0e74108434f997a1bbc65d420d803e12f43a587450e9e0d3c14d845d28b20d9c10687190bba128489785730b3d12861a784bd05361174a2c87450e96083438c83ff06ce0a5400f84f509f245c49f58499800e15143398d6319d2043c0d18c94841b0d3c25e829b08ba0d9c1b49459052a007c3f6820d22e226fc0038df91ac6272408788b3116a1ebc3eb9341282e05446aa8cb0841b0d3c25e829b08ba51640f181d903be4bfc1f4820d09ea13e427b89c314de27042468c6e87d31a4c25e829b08ba0fcc24c43e787360e7c658434f803e085c11a94eb0cda199c05d9170846b12f427c84f7290a0a8a0acc791272d02ee212916e810f13e427d946c803f007c0038087017602fe35d8e02803f021c05d9161046a113c00f834f07360e9c0ac8dfb017e0f746f440bf87e20fcc24f83e721fe372405f8cdc87cf12f40ef81d90372078c27b8173191e068c536415989ea13e427b848d090e31940ac8dbb093e0f746dc434f9bca0fc41f983dd1bee33a46e980bf8b5244048699360803f02ec11a9161010e0b3427b801f052e02fc6018151089e12f427a84f903b2077c4d792bb0cbe08464e1820d87e606e20acc8bd155e24cc0af89b2817f021c11a81e303b2056405f88bd02e629f20acc4f7171102fe05d82cd010e458411a801f0c760d9c10687510b021d3c2bf853b0b4e09fc227803d0a8a02343c884bd09ea07640ef84eb09f626bc0ac8211190e36ec02c846708d20f7447a84a109460fc41f9879d19ca226c0dc81a3017e02f42388b1d09fe07d4302834e8423127c1a580bb059a021c8b08235003e18ec1b3820d0ea216043a7857f0a76169c227803d0a8a1e440ac8461086636e444283e707d21f3444d821082b313e45c3401f889e00f404684f509f213dc69e801f2636358c6b08159128e35746218c450fb21304464882e82b3078c0ec84f7117a2abc0b98d5f093e2b0200fc44f06ce0da43c88647003e22f455789cd0f2213d427c84f7196224cc4b9815918962c8c621401f9a7a00f42a2808d0f2216043a8874f0afe275c6f28d6311be1f8c64a834b0c66007c3e6819b110a270c2d3892e93af1e444e6d14712e5237e69e81e303be047c01e854509ea13dc6f28dbf0fc632541a580590f9a237c3b98093005508d68b08087097a275c11a8455230a4d246d291471399275e043854515c2275667084f909f636946cd83a70dfe328a11ac79112e5021e11a8339010e12f40ec81df037619cc1c9934906c236140d28ae493a70e4c9a449d1897e2bba4e6d31b1ab526de01f8fc1025908d6043833906c202ec35d84bd0aaa36a43a781e308aa461416584f909ee2b0c01187510e9607943a281d903be1c7c18685dd147e09d41758173010a09f2043c4f906c212f427b8ac3003a008c084801508aa46141c980bb0e96077c335829b061a021c6868d851ab600f40d2812d0f521eb485887f50fa6273410a85130a2a152c11a89b6939b095c12489b79b6228fc6a74087a62201046be88230f62021c0968d0904ae09246948a3f19fd021e2a88d7d097a07640ef81bb136e34248b58151010d26de27a84f7062a0c6c58a40879a1226dc0d1808701fa33524e5c4610fb1270e27a84f711fa2afc26084bf164102ee4e283f1017526ce656849f1955126625e8457230a347467481a312b502ee05d84f909f6270c24c89b31b9512664e184990176272c4e689cf80f23442128d3e307d235441288cdc939b13e427d89b31b35272e4e180bb09f213ec4e586ef136637224e5c54f283e207c4588355138602ec25e89c908a613e427d9185136635724e4c54f2995271e6cf93e31a9d270e24c89c3138b12f422e49c39a521d143a584bd0e3234ac37787ed8fda34724d7c3dd12651fb61b084f509f2077c27b87ed18d231bc26089af165e270c56b47ed86c213d40ef84f713821fb4627848309822b2459089c387e64d1a4e0c4f509f611fc1b68c62937f26fc27a84f918b231c423f8c7c937f13e44df848b090231224dfc4f509f231bc2428c54936715c41d98388893312642a5854f1c19126624c8e0d01b226cc12b89ba936746146b5810f007a35f410a8db50faa1ebc09681a30a370fcc67c4499897a12642188456893300f428d83610931146e28d80ba91eb13e427b8d5f2782373a3e0c6931c05146e01e82130fa61f4445888970a361bbc3ce810f0c5237dc98b91470c99146e32786510a3618a4349879d0b9e18042d1479d89f213dc6b493c11bd9) (ReplayFast.packedGroup 6 0x21c01982cd1bf20a042a782130faa1ebc0fc8d1d0a5e4bc20efc1df003e014c1408451269236940efc01f00a61134043803302e211449a48da103be34343c787ad15b1077e2e08ea70f91021e0438281196200cc00f805303be15441fb83f506ba33a44f18df683bf007c0ef8052850332c400f80530176001c1d281df87de3692043c08703bd02ee24c80ba83bf128404cc64703be01e4651804106b2207c45888190fea208c6408c9308b210c428b86290b9e146c04c8b2a80f3153c00f80530896324c656803d0c4e04443a5843b08c2329c03c82808e970444313885110921ec4456812b0c9a0d848a341df83be126465141df86aa077a250c01f00a632f42288ca32692077e1ca84a081b32db42408b68810f021c06c81de8503001c3c8869b14bd036627a80d909f2078c14043e78a46167210bc4f909ee340a06cc69302e2085c35d8033077203642a7934911d64c2206ccdb5294603644dd421782e21d143a786bf0ce6057c1f341df82e2078c3a281d90e9e085c0ef86bf0cce05cc337c1e51545085e043858102e2007c02981df042e187c272866f05ca301c58285e727b119be27a82e51809085e27a84f909f62ffc61f82e70fdd079627a84f91802120c60241df83c613d427c81d902e64aea0b8c01f00a60e741f784a0810f07940f1874509ea13e40ec81df0e9e326c0b88217072635e495d839d0d8e021c6b9421783b2078c6838c9b03ca077c10b89811af1085e019866f1ade085c3c787ad0e964d546ba474b803e112c02942178066085c9a7926c8e7b0ee4003466f803e014c2a891931aea11348c28d810b9e3562324c033213d0f9e00394eb07ce505a2e7c54d231107e60b181f88b43007c1fb805281770e4c04380bb094236fa28dcca3221232f21b6c4f509f213ec607836d182d145e27c84f7192e4f0465644ff9ab64ec469a44a1872610040038087194e0e8c6cd4499803e0fbc029440187260e844ea43e984b2528a1f3c785042d0b6e00f845100a50a060ec81730bfd094600f805308a2369206cc01f00a6095c12a80d8842f00cc026807a824f0e6c12840d99c1a100467c408da30608aa00fc12701b24614046874f003e1d143608007054237cc5b641278502023400394eb0ce6049c0b0801f09f213ec0fc82171b4a0f9c4d882a91032428c4de924b1b7d085e046801f0e9e078ca7582170592113c00f808d0e8a1d3c3638673024e0a040b084bd03b2077c27b83f307ba06e4674893303462ccc1678b1085030234003801f050226e46b7428186c2049c0a8808d003e07940f1874509ea13e40ec81df0e9e1b1c95d8d78824f0234339801f0e9e078c046812729d6085c16480070a8a362498b87d502121ebc6968d3d050218ec16d4127811a001c2a284bd024e0fa498d845b15c223a21f4c08d0ce5049e046801f0ce60fa46c083f319a2049c3d687d307e2229c6bf43e9811a19cc003854512464c6c98b87d50fa604443d788b10252068c28d866f0d3a0ffc32886ef0f39049e00f84f909ee068c01b812726a204444be8d5887cf12f422a91851ac50da685a88490a2d0d3e39e84c5097e2c2216dd341021234f414c828e85034d04094811111f5084630b85a2811b0a040468361003e12f40f184f903b21d3c27b82db230a0b1c0ba8ac3003a0d3c1b48d0d1ab6058410882a92a4234d2108c4f509f22a7c55a821128d22ada1b4c9d301190d3e27c808d06c212f427b8ac3003a042400a801f03b2078c0ba83931b4a347401f89b706b2068c4118ce90f6204ac52b81f885b7023425e836108a90a060468393003e0d846b78d07102e208c3d884bd09f213dc5618109007e0efc00f81df03ca078c0ec8d79130204aa046c01f03ca078c0ec81df010e02346bc8d7302ea0a041ce8c9b051b04149d542818e9e007c3a284f909ea077c0f281e303b202346bc817525761b0c33392eb09ee521a128c461139648f4987408d811a007c0f181d902ea09440b08163236e324a128c08d03b213d43a7801f09f2078c0ba92bb25d61d143618667256d02360468087003e078c0ec8dbf1a8205d412882811bee18642c0801f0e8a13d43a784fb0b461b0c33392b716d22d8c37e8b6a8503347401e8059068e007c27c84f70a9652dc3e687d521461ebc4de82a91ac64f046f28111192a04ac3b9819b034607e4049932519d109463a7801f1a3a07640f1808d1a82021c6df82c90e8a00f412886590cd60d0c1928715051a37dc6b19589296d094625e874b0e8a1c6411ac3f108b9084600f87450e9e199c361408d8ae6023485441f983ca078c0ec81df132502ee16d8cb107323692046c5550469007e00f8217011a0a040038573017607e411a859f0c32023427c84fb003e0e4405d81f91b96153c10b8281000e084434984f71b921bbc1288899116219244e486271aba4f046dd4251869e023427c84fb003e0e4405d81f91b96372437782170502001c2b982350b3e18042a785cf04a216a46dc434f803e02ec0fc89c481770d8425e845d003e085c04682810176001a046c01f042e02341a794eb0177155435d80ba869f12f4a2c808c85b70e741ca8ca2846b12f41064211803e07e425e9171041b155c22e41f9842e08d4a75408d83f2007c25e81e303b208340b9808d000e0b6c00f857309ea13e427b836722e2167c34986bb0422)) (q (ReplayFast.packedGroup 6 0x3b60038752813b001c0f34099800e548c9db408592f21b0a03cc00713520e32029c00704121c0438585d922ba14ea025c10d033a04b200fc54306b9001e00f80ed0726012c1aa84fb09f201e437f8dbf19c2001c30f8982803f01e40ac828d02b21d3c3a2801f00a6012c04c8395010a11840b8844d013a0a04025801f00a6113403c83bf09ea13e427b9145255a363c30b8449021245ac2a4854d1c190276025801f00a605c4226809d00f20efc27a84f9198234ac10b803b0c52442434984810d3e4aec6028d070c3e54620b8c079077e05c40ec861f2559076633389090cdd05c6025835508b1027604e8078813302640acc00700960e84076d349009502660258079003e014c27d93af0b4233741fa8dc9010f278c85b4085809601e427a84f9072a03b404c8085188a0efc00f805307be001c0258395010e53ac3ec8825103214043394087800e1d1427a84f90e9e1afc6f1869b18d9021627a84f9010a17fc03c8087077e012c1ca81d903c605d427c82e31801021e0a880070ce6012c2a18791072a14048b5918b10310216025839501da01e427c874f02b2077c60080851492021c60c82e92a29056627c82db16c903b63a284f90e9e13ec60580ed0cce0792076c4f909f6302c0f181d9094e056204cc04b072a007c02984f909d613dc204840702e203b404c84e309ca0d4c1b8875908020d6494488771106201c21d8ad515a21b341b681e309f21d3c163827f050a4a9455d443b83de078c27c84eb0e9e13dc2478c670302359461582c704fe0a149528c3488032cb42478a6a86e331c42478ad686b313e427584f70eb24a2443b888306b22b5456886cd05ae0db656d8ab286b307bc27c84eb09ee123c633818105ae3594615435383c613d427c84eb0e9e13dc6368ad318ca31bc59486cd0eaa06040f5890f18520d4c16b82c686a707ac27c84f709ea31940c0801f09d609fc1428c3306661ef49528155288102660258395013203b603c806f003e014c27a84f916da300460b875d1a32021452484e501da2c1c05c8bc082e3012c1ca840900f213d427c817106a6077c6008c17010a2924043842518310d4e025839500f2007c029874509ea13e4275874f05b6300460b8aa709ca138c0f98b071836060494488831aca2fc416f83bf0d8d0b6e03c87450e9e199c14686be82e3012c1ca80790e8a13e43a784f718863054333817083bf078c0ec92fe80971264025415989ea13e427d815918b5012e0258da481770c84120404b809601e43a284f90e9e13ec05d83930dfe366c0ef836d08fe122c2468b6d154e0a0617486c283bf02ec03c83930096077c14082e7236d0a0605d8401000e0e4c70141df83c61d1427a84f903b21d3c3618175257502ee025874509ea13e43a780bb03be4aec36182e50cdd094629585230b3d07e660284811801077e0ef80bb09f21a4c27a93ea83bf078c0ec817505c60ba45b640bb83be054405d804b1b6a23ac0fc849b10b622bc2a7864c83f3012c6da80790d360efc00341df8176012c3a284f509f21d3c27d81df181e316c566848918c2079617286c283bf02ec0258db511d601e400f80530e8a13d43a784f7077e0ed400386bf1b36150434d81df18ea0f141ef8d9e83bf0d1c32688ad1166221442f8371092502ee02580790e8a1d3c05d8171877e1afa05dc079077e02ea0acc4f909f6202205dc04b1b6a23ac27c84fb000e150434d864d115e1de40ac80bb02e21eac5674171809636d4003869b00f213d427c8087020a2862043c07900de007c04340bb809636d434d8b6d0133078c0ec84a6810f03544ca404b809602640f181d902e9012e04c8151003e014c22682db1b423434088803d26821eb43e980bb05b601e46d280991a1a054400f8053089a368408893410f52212401e808719b20f8c6cf834b09f213ec9d78d9b08c2352c21c8d5b052e302c025835281330b6c03c84f509f2369404c92bb077e13e427a82db02e2369404c92bb0726007c0298d0d007a11346d08111000e1e442a2897304264c5c68c87cd09120a5c424930f1ab5026616d81711a1a1aec04c417184a213d427c85ff0cce0b6c00f8053089a368403c874509ea13e43a784fb1c122db436393af1b3611845538c17091a0efc0f24087803e014c22682db1b4201e427c84fb04a2343404381710132199c9d786bb1b3635bc2308161154d05c6128807902e213e427a8087077e4aea0b8c4f909ea094404392bb07260b6c68680070f2205c46b781798d4625ca0b8c0070f22021c00f8053089a0b6c6d08d0d0222094427a84f90a8a25cc8868d1905363612043c01f00a6113416d8da11a1a044401b80870696078c0ec815102ea04ac3d487ad10921f4c3b9804b01771f8c003404b8096094400f8053089a0b6c6d0807909f64ebc6cd8d4b00b213fa04cc2db1b4a001c20087910d2625ca043c097012a271a03cc01f00a605c404380791945021e0b88cb1010e026465e4087808205c40438cb10176007c029844d195a0d6441187b115b2324a03cc45102e232c405d8079197902ee1c98171010e0b340f1874509ea13e40ec874f02f232c495d80bb0d8d05c63a78087059a1d140ef86c303c607640bc84f509f207e40b1817125764d241408db51a5634dc39e4281a692153c9788649001623e40279317000e273c3e441f983be) (q (ReplayFast.packedGroup 6 0x2f825ecc01322292f2e9dd93c093fb10b400b89fc9207004c4814bc18a52006c86e4975a8a625d2143c287061527f62f789fc971311541408ac2895712ac22e46f78eb21bda25ac4b501d920ce18c8832970f1d8c38f42ff92f20bfc38080ec965b193486e4a99a85a2f0a549ca9915262cb454a4b2f8db203b2596ca93090e2f5a595c7490e3d2a4e54c847f091a2a4a54cca8f179a120c5e547538ea64fdc8b6493b92762a64967410d8a5214c4348810c91fb13e400347cb86921f2a177cf7b21060bbc830419391fa064c59084c1189d2ca65c88b8b098a2ba20a2c24b1c5d02c60ed80b10289116e258845a963b3ad41258f8a9637534c12a82491d452c563ac91a8962348ec3f14ae1974a2a2c2418bb288fb11f4a93853a91f3010447c46878d1615fa2ebc1490e4e549c34385d695bf3e341258eb695b7092c7d44ad784ae09347d04ad5849a095c7ad4ac1958238d2569cf8b049a3faa568c28108b10bbe02082ee959f093412c8ea4959b093412b8e2e95970a6466147839daa09543c147ad8f5a3b3a560c2491c992afea5c8fb4957b3e5c1248fea95773d741248f6e956f25340ba4ab58b7e0902559c5bf01d91eae3d59046955f09547624aa784ae096475a4a9f84b23fea04dcb6516ba2d445b4809b16c529b65c58a7d09062e1a203c7690d7e545c3a384069417282c04e4a6ba1b238cc9414a579cca421ca6d90789433536412c824d1d31283eac69012941b050c3484a0b860e563a255c4ab08b128269ac90ab1379281e2048353054526c60f081d702e926a64d889a8940b02ac9f04a03946601dc5c74a01804608fa4fec5c30a7527ee05582449193232467649f98dc61b7c4d349f78aa627aa464c8c9225927d65be86cf17651ab63ad86ac93e71d743aa8c7a93e316dc4408c4712f21c4436147a98f5203b23a5c5cd0e9527be2e692be93cf1d343a186c280fb0e8c03e411d823a43824dfc0ed021a26fa4b9c74713cd12be4b984a085ff25e435f41b385fe12bc0d949ed8e2a15644f5c4eb0bc10bf62df82fc93cf170c17d49e580864fa427d49e18ace15947b149df8ab24d2c2f049dd8eda146a4edc5df0bb20bea4ecc409251d25f600d897c85fb0bf412049d79de21a7477a45a18eda1682003c007071d27563268224939f0bec07649c5938a38641d28ee6939b109420049cb9cca41941d2908693930fd43b849c783c608aa4e2ced91dc20e7c70b49c3857603b21c8d097119a0e423ddc1c10f7527062d989bf8dbe14ea25ac4b50d1614ea4ddd2691c3526e627c91049243248471481611cc926ce969935e9363450c70781611c3526be27184029353450c70949a59d7e1a6c761468989f20e3217dc68d0d1214ea11bc25d00ae08dc17d894d013926560ca84b8932714c414945bd8b7a03b2495c92b1129263632b82a093071acc35c80ec930316dc29d497d8046053a4b9c2fb0139258e384871101d911ce034847292ab25544b190510d3e41124b1c69d0d4641224b0c96120520e6c8104961872a0e84819490f92f21b0239dc73b121e40824adcef128de3b724aacfed1fd21a6c7f34947814a240411f49458146032a499c57b12c524be48485e09243058c0ae8f4e91df1d8438d479383ba075c0dd47818e8e1cfc360400b82be4c84477882300161e4c4c6407d82be205c3c0807c921f40cc1d28e42921325e40b844a7929a129a47dc70b081123e62a1936491eb05bc0b68488820305b404e40f7820203dc04e48eb8a8a152c77c48e9929a43aa46fc8c30fa9234e9e68b6c91931c241ac48c78dba12ca461c0370f5e1e6c9b148bda016068c75e48b58a9e3622459cb49167a2d045a18b4501362ce2457c54b0a9e3d62456d0b510924a3400684389137052423b48998c4e4c1242dd53d0925214e42e849290a307e45b6408593120212404c5a928151fbe23f848314f91fb61a9828e8fc31f84774824b1f5d1f8612682591d3d1ca65b28b6316ba2d845b4872914411ef61de83ef051a041430f87bd085d1f2636e84b8848f0c1c12347bd8852525c2d147a98dba02621b4c111034600dc1b487a902591e7646c91d9278107e63ce81f88f5b095c3d5c2551de51e762458485182d1e46174878f8eda1b0a3c2cbd917a22f2c2408bcc8327131425f8b1a831f064c0c7802a81c7155c1de9551008a0f7420f841701c6022a239c47324c91d4e0a0809c8ea34af41cf952a8e9f0a14190885287af10fc1eb44b7887e132c25b474b83021d5c18d84c3250e47948d6474581da001c933473d840619ce0a181748cdf1544a0f40e181c209d2332c263015d19360338063013919262a090a08c6b15448c445cf8db60c9438e45c1815602722d0c685286515d60fd818b064606da297c553118653d228dc6830d8d145e1da847a800f001c4d444ff800e49aa27dc0070cc913e6003857489ef001c4a244f5800e4e22275c0072725129e00394388943001c6444447800e111a24dc0072abd11f6003847c8933001c4904489800e51ea21dc0072a4510260038634880f001ca834401800e470a1b8c00729910db6003952c86b3001c9774353800e490a16dc0070fc10b1e00392a68503001c9594273800e494210bc007232d079e003827283cb001c46341e3800e45720efc00711a50766003910a82e3001c4aa4159800e4302086c0072011) (ReplayFast.packedGroup 6 0x5c40a38b6916d629e4362876d0d8e1a04464876d0b9a1384189831b19862b92270c1f312ae191c27084c5097e2b945b392190cc602120b8c14716d229e424189dd16c9051e10685810b2e16642ca8b3b028e194c5b4895714f22dac0f986fd0d6225a40b885e327d925a62c085970b321bf453c859916d62dbc2e686b70b2e1ac44f589208dfb52744ab876d0d8625e437e85d909c6543237ecb6b14f22dbc2e686fd102710645b1479d8f3a114a329c147167608342ca85990b2e38f40198b6914f2255c2c0876d19ba1ac4634881313d6194c4b44cdd8eda255c34990150d86153c4bc82130f9a1f4c85a88b119ba1ba43284cdd96d62dbc2e690130dfa22042da8f9126864002634ccdd2026056412c824d1d7e3e44283c0a50443099ca3b414798d22cec10685950b32165c3b68b6912ae29e45b5848302c62d943418085028e1b0c975853109d608845b7850716ba0a3c2e68e39055238b2634cb3b041a16642cb8c690d621adc53c8b6b0cbe2dbc2e689eb19d133fe2e68ce99c7e057c7914c6994f21db4361868318d22da2492c3611fe9204e35b817102b227ac66e471783c22462110c597124a4fe41f590e1023a432c1108add0bee27e40ac4507a12e500403f44bb89862962106cb3b041a12f438b948316da2da45b08a790eba07cc283887d0f4612ec2168812897729e45b481f316c22db4a4185a316d631c473194a700ee17a425d8a209027288413c807721322d4238bc20d0e2e1b142c0943716d2204c30f8b6a902712f4a5085cd09c62dba38bcb61041a12f4a1b8b6914f207cc38b842d144201dc282827910fa2d443d190988e2f29e425e8b6b284221f4452871719d2288238bc81316de1c5c65e4cf987ee1eaa665c0b30f550836665820d16c2520c67c842d16da2da453c8a210eba01dc6e2841d16c533e63238b6d16d229e46388b6b0eba07cc44a94a710f61cdca0a4cf5a196425c23a84770af6500266eccdd202533c671e9011074a186c7fa901307e6563266ec259049a095c75f8f9112223f9a665cb61199650dc1068b3b16d229e45108ce90c36197c66e4ce980ee2dac3af920f04aa09641258e471cca32147184ce58b9a1822665c42d286e083459d8b6914f22dac0f9942310fa229440988c98cbe2dba409c42d16d6234425dc27716a1083610684bb2906204c809861b1995204ea418e3d1026096475f810316da2da45b08a79281a2882409d0e9169a2d0421694490b46404225dc20d102612eca418b6119ca2db45108a7900ee399c34e833d0c3623247314ce596c21714216827716d229e46388b6b16a217a43d94cd98bd2527a25dc20d167612eca418b6d14422da45b08a790eba336225dcb61041a10b45b68b6914f22dac13b81f309762d42670c59f0eda0d6266ac5710b3d083636289e710263354a1b820d293a2ceca868cdd96d228845b78b6114f21d6466cc077241e09647324cd58c32300662185530bc2167c2b78962841b1b14216949d0eda0d64106859e902733646008cdd1026234c66a8cca99b3300459d8b6d19b2187c4aa82570c3626ca66ccb6d11a6168c638904504ae09544d983f91de1300659d949d13ce3374627876d0686075c0e986c30cfe1b146618c010c3e0db4621827d13561eac34b8c6704ea44c48fc809098031db4361868319b2300266eccbd085a168c102948322ae2db463889552112420c3798b6e99b32da42468a7899ab3f9c12b861b202533463b791069997168c4698c712021331e08c829099871db48834cc19d6a09647f54cbd840a1db41a14cbb9c36391c1278e30987f070422b4a998c3e1b12409d0e9153238f218ecc3f10260c7265bc9f9061532c612a8ef8995b3bc412c9086985352ac82749758a6230a23d6cedd12ea3cf236ac6d50e391eae3d582590f5932ae18b8b1495a32b444854ca7877a1162651c6bf0876269a64fc54f21211e0e74d8782993714a48af8918925f154c2ca892e992f325c76f81a51cf5325e0d381a11e7d26660ed899899271dec2a988c90e221782647c66708b932260da81af013925ce3a689728a3f147c8c74afd96da2d741678a788ed71dac57e4c878c1e2622611c55909d61c042f04c19949a285c2418a48980b308c5568483183130066028aa309063002640c3f508b931eea4481198232045404e4c7196da54045b04b2fa15e1e9c96b45bd8ece2cba2dcc5b90b7931b686d87670e020d62634c48316c9319e1b689c685ff24744ae82fe8c1f16fc2dd89828bd71db42f5447d8c1e11f2620c041188131864bc9494989f1d8438e4c499dde06847a54c4797422e645d7849116b1310e29485210b3d310601c803d1cf530fe0d088c287cf14ac1f34445888a231a255c4ab03b130d6a51902485ff1d8417f429f8daa0a7a615c5e9295930a629185e0983b420c830839720e9305ea519060936b26d4579483395e62edc5d7883316fd305657a8bb11772236c5c049758342237a17dc2fb12e926660ea81b680170e8c00540538bbe014a47fc48311fd1b7e2608998809700dc02542878dbe0a1a4f9c75b13e51b860f78fc287af1b841eb40e381c61ef2607c63b1a91173e3b385ce85630b7c158499b8762266a221c3b72aa9051e0a3844297ff10b400b450d89de1432305c75f0c1502f612c80bc97e31a3c9fe43718b620dc2110d0e10442)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3054434829904b23bc44d48eaf263639fa434c25913ad14e662a811d82060472231cb8d14fa2e2c5c78b910a722ba208ec07d0176051c2318bc1157e0fcc194833b06420cac19e831304fa09ac1348bc110d22ca472d909723ce438467a811d029a1a3c659827290d328ac4ee4463817609f412e814700fa118c5c983f3017601f413e8017028e265c189833d06520cac190833b0d2e24945948e5b085e499c1f183f7082a09d40528911012244c407684f9002a14842398869013a11bc463819896532e345138b8b1652475c5c84925828e0cac194807d072610644928c36932f265c12b94809727421c7328f7d282e4df4641499784ae5392231ce3d2022118ca0b8b930f9a3da48518c8304ba265a62ac0bb0b460ee405d814718aa324c676912d0ade1d9c1ac8c230549315605d85a3072601f462a8cc1a692419412c8edc98ab051c03e80bb0b460e4c62a85a307261dec8988321269231866309064924317f44904cb3891203b425881988177051c05d861f21f11fbe13c87ee962b32cc53e44d9885a1a5c20e838c817701f40a380bb1782136430d91f489b3187c212814701762f0403e876f04f22c543a7927d0c36136265ed3491fe913663b79513157e0cac1f98e5b17162d4c5bd8b9109b22ba255fcabf04ae09347ce4c55a6920bbe832824d1f5102ee03e8147084a0bbc3b782792a2602ec62a861b0c2a47d43d582fd06760c8407684a108e626ec12c90872716399262ac42d0c02289c57480b91de23a4462a8e1a817709e430c952523ea02ec3d5492181ca09d2177c3f3085a1dbc0a395130d2e1094300807d0c3e0fdc20e892106420cac1778e5b0d120e341c5912918d310fc22a4921828e0fdc30d94ef0ede10b40a39513083a0fdc30d807d084a187c634860105de30dca408257124132ce5b982cf171d0bbe59482ee98d33fd49a4861f19e1318612b9024924b4d244924c558a8a505c2b393449783098c564874f04822f0411f4b15885a544c13c8697044901f658a807d084a520a61bca851426298c545956d14fd2e4e1318ac90e9e4c7258ac1470cce2a6403e4ac984c632ca562c3f313b92abe1b089ae81ef0a844f3949d2a3625a403180670d2e03dc17b888d911a1db41a94aa78eda32f41a18fb904f92a0e20f810700f12a062a18549203919862aa86b10d6e19844f54a6d8b46310c63089aa94570f0420c839093e315542ce49dd87ee11724b4c76d18cd255e2dd85bf02b1249e10589f091932a9c5578cc085832b142e68ac884df077413a422d867a0cec17e822d28d609bc07682c1095d22363b6833b06da214e08c82928fdf0c8411f474b8b9a315239ad4f922911a8640f869b10a5194e271845c8ca30cac4cf464ba80211ea0d5d13104e905c632885150c9501f60a387ef290617fc44681710ebe01f40d586a10cd6138c4ee86528d431fbc0d5807d111a05c43af85ff29062a2c2e6865386c225a41e0883f06fe227c96b8a7e835701f444687ef02e2051c24781ab0bfe520c335875f06c2255c49393f5107e2bd439a8baa83572234247807d0fde05c43af85ff29062ee42e6836112ae0f0441f837f113e4b5c5cd407d8fde22342ff94c32906051c3298a8911921a7c03e866b06c2138c49393f514c62a0c260934920d901f6544869f02e217fca418ced151601f454586a10ef615542ce89850ae2459c23a92af03b610c42268a8327061d2c531407d86c217343af8e6f124e4fd48398a63150607bc900831b00fa06aa464c6530fde22342ff94c32906051c515866b06c2138c49393f514c623245414a2b8fde194c44681712986520c6768a8b0b9a0d849a48ffa8ca71fbc44681710bfe530ca418147091e194c0b18161145619ac1b084e3124e4fd457a8bab09824d2472a4a2b99da2ee42e68e288ca7223424787ef02e217fca619483028e194c335836109c6249c9fa8af51756232626093491fed194e6768652911b22345d78a850fde520c0a38a2b0cd6109c4939431119128ae4468baf0fde2ec43ad85ff29062ecc2e68361084e0f04517836b06fe2e5c484d2d721ce4632446ca850fde2ec40a3888d0cd6242434f816302c238aa484c7ef150a17fca619483028e223433584e3121227762e2832b0e412426446866b124e2bc40f58baf17621d6c22f8ce9225a109c2b98571145e02e41fc92311d1650ac75c488d975e33b45d985cd124233a23f7c14721f2051c44689090fde27743c78a8093bb12343c78a6c921322340a38b8b150a121c3c78b9e911b16040a38427083227744848a2b150e29fc45580b9111a298a515c147090628ac3c78ba09457120c0a389dd0f1e2e4c3338927115602e45764909884e005c20c85950b2e2ebc5cb85e701aa1db4a898af1243a2ecca5e832b0cc225ec48485d90e3527765178a13090628ac3c7c6830cce1e3a4d2c9a51d8d138620c8bd4841b324c896916703aa455a0a3c20d028e138453c839326920d84492d5811ca5181e9a490668a7317340f9875d098a14e418d9435162a21f434e87310c0d13860a3820d07264d244924147828e13824b4c361084e0f04509841906d6463453f495786c2109c1e08a3308320dac8c68b9a91932bc41b08427078228bc20c836b01722e5c37ed18d01aa48ba329ccff177113865b68b69091e29e20b8cc371769051e59d820d084a) (ReplayFast.packedGroup 6 0x12d247fc3e1118f248484b87228d9753949668c168b830c5418d8c2e887b07d43654415887a2d0203cc41500f102a605485c0911b0324062894c906704dc46b483183760fdc0db40f78d0203da400cafb06322f1a3c7cacd15811e365118a351466284c51787550a6a28823c4c98b06f11dfe559913081630784058474595ea0b3c57345f5967617d45b7473595e20c6c5d946618afe26fa325c4c318e917d618d8ae48b0752cc7fd4539898a2742293cabd04ae2b4a27bc6590cd214ea258c96b24be034c5aa44a5a506192a239d4a31fc911ae1f7877088c711443b842d585aa2004109443d944e02e457443eb971a17345c84071a80a01c21d5c1e316590deea578ec2853f38cc514424f82320a3a10cc3a71ca1083e100876f068506ae2398416828f082c27b40f78e8e19fc4fe40d98b5602f2038c17700e1030e19e82fd01d902ee06c8b64800f15c4003407d847609d2038c147018643e405d80f7018601f40a38b4914ea2d2c5a684ed0ebe01c45a08587112a40447318877279643a43a794d104ee2cfc5a78b3907d617a4a2e8b4480e301f45a48a7503e603dc5a5875f09da02ec0a3807127961d3c59f81ab29a209dc5a78b3907d617a45a2867525f21dfa0d5c07d14ea03dc05d80c316922d2c50f951110f6215443b883f035629c2106c5fd0e460394a7e4071884e01c20d5c36b284a46345a2837f168501c603e8b4901ee2d2c05d8a1f2a2221dc41f887b117629d471e8071018640442c285831aee0e4c0f9875f09da083c3e68825109206ac1d68ffd06f64e3c09c92b508d623fc06a91cf0f0e189c252843c835702ec1c98cbc81ef051c06190f9085a01f413c842521d22d2453a8a1f28622d3459c93f101a64682061c0c3028e08340d5855300fa253c2138a6c818708640a3820d018606ac33089e72a3609f42a9807d129e29b449785b50b020ecc39185d9049e03da10cc20d0356051c10c820d084e168a10cd12d0ade324c2a994510ef6440c676827d0ece455c1ac81d503ae308c36d82c904ea0914011829e841b18640d540c380fa06ac30c81470aa6253c536820d0cc2030a07bca951536299426280f6841b33b410689e8835702ec2c0807d0356187c10c835516822d2453a8b4b03e61d7c285824f10f620c41d5841f21d108660d580bb08c6107c05d81ab08c6040c30f807d0b02093c10c446380fa43a46be8e52849f2d245a58b4303e6472a10cca95152e2a443af85e70c1a475445441ab80fa02ec2c08b4914ea07cc30f8b4b284621f4452852d0bce047620c8b42818717ac06140f7952a2a5c54890c7142902ee05d807d028e1e3c06140bba9c201f6127814721f201f42ab824f0176051c333949d19c20ee403e40a786b214ea03ec24f028e43e40538147017603dc127807d17820fe458d866113ce5274150896900c60c8444640f7828e01f405d824f014e0fe433089e7293a154c2c085c501ee3004493832907261db419583210d861a0c213883324c214e413e827513723ddc08e8609017222a4578887f2a2104769a4957f0f1903de33089e70aa607445538a6d0b6e24ba053c147014e2f0403e91f500fa051c0538bc1049e2afc33380f6814f01f4053811d1982256c12c89ca823b0474053c14700fa02ec12780a70f5647d41058cc10726310c50282191cca06ac82e4219a5ca152ca5b82590faa4cb476e41ab8ae2195ca4e876d06761d143418006814f01f405389871ca5029e0a380bb049e01f423180a709620e4c621803303560934a5b89871f521f347b892272262428c026825d05ea08641548fce83570e4c621905d0a4e040c217827d0bea105419081aa896312c429cd3491ca512c69a490651ee2152c026934d1e79118e4c38c60814f38f47fa9349014e0e4c1cc859f0ae23ff2127c24f07e214e2127cc5500fa1e24127842708c6396c20f8e3288c7051c03e80bb124a1e245e0824f1636244465e424f828e1e245e089250a72315403e84630726396c84b91e707ea093c466845c849f256ca408cbb118e093c1d28fa888c71e2405d827d04d609a40a38bc10a72315403e89bb06560cec19e8329064232f4231918311aa1cd467a868f21c203b44f582730962449a463cef1208a093c7d94789924a14e462a80bb00fa051c46387890726396c50783f529a20ca419094f91506107c1c4838d00360074634819894534fe41c492b90af20b22507d4d104ee53e420f838d003627769508b1a8f132774463814700fa02ec62a878912235344194891093bb231c0a3807d0176315429c89250f122c6c2db82770482109c3a78b14918f051c03e80bb18aa14e449287890b8a09f44dd832b06520c8441988c70726396c2178413082a09d41178c150b0e261c83148c788c6231c20c899710d202e4a188af113af55a457549bb80fa315449289ba918f386c7788edd118e3a424ddc9bb12b60954a4049bba9ca095493049979462284c5178a29286255a23c4ce3d20223da47fa804d0a860e943c4825d1b2209f2492c3f90a7124462138462918f150c5ef835a90d32a245428a1314c629fc89a80b929fd14e643480e900fa14e450787ab23ea315405d814704ee5344102833d06520c8417e84a128d603b4213846308e626ec12c8a5690d301f429c87ab028e47d45e0822f141e315405d827d04ba0ca419583211726)) (q (ReplayFast.packedGroup 6 0x47320b5d2ab02d6071e0e681c7039e4a52206c0d5215e10343cf4c61840e4b7a62dc75d0eb22f920dec4e50379315662a875f285d31565d7875b1761091e2508307048e16ec9ad49dd93ba1eaa54fca9f1d6d26ae1b889aa986f1d0461b4c49a9463fda61bc8c5131530be19c9574984739cc1268e82983735f47fa4b2b8e862caa576c5371e491eee5768af117662e7c21f87ba95db2bb426284c1174a10fc5d64aed95da2bdc21f8538982b5494212877a980342740774bf9811e01c25f1c4e30b9d2f7e1dc808c978f0efca8c808e8117005400e808a96e70b8c04746d58daa0a8a47fcbc70cd62dcc4e48bc70ab2186c13e842f11020b5c47f4385870a11ea5e4c3a317912f2e0f689768b6711742d9845897930e5472f42278576089a5e3c3f119012dce1f8808c96cb2e2c53e8b8f15ce2dca0a2ce1104aa0512596d09713aa076c03f4b21a2a2100a29acb3d169a29d429a8b48962741bc84383a31cd52c06424843895ff16fc1214af995f24b346244af99e5e3b3c0d1904293ef1cdc9da49c1a9f222044e0499993ee4232494c2b3049d0c064cc84a113320b1a15ac2b5060202723e4c92929f21f22348ccc7059518f69ef830888df11bc2bc863d0d211c6e3a187490e351cbe39786a6959f152c8f09100871f13e41c74a15942a2bd2356ce270d59091e055958f0b7e091a537c0972519281691389470a62093a0bdc55102f527de1268fb6938307444e049d784ee27162e79222938721ac0a983a511c124760e88953189d241613589c2860302ac18093a7198d1d4e08c890483ff041408181ff0ea644cc9a34753923a07fa31fc2dd22da47c43a0863f0ea60d0a4dac65f133d200655988808b8320042e08b21062e2c4a400c80117a5241612794630fd907fe0828071020a07fa477c90511dd12ae8f38275124251f2232c6bb095507fe17181ff0856109c97a82cd085a0ba46388b6d16d22b942328b648e7f1d1c39f8c228e77271412a873a932f405c79081a31d85265637f937f0d1644f24c9c8e110d60e7c3f0494f85ea264ca1d491d8672515204dc09b16c104f6502813c91e32d34a248b4091c32b3ca5f4213842652dc64f41938326253c3dd89b48da3064c24588f08c972c0459644858326192c963848518de1b4463246eb8c061baa434cb4f098a2d223ddc4c3098a2e9a3c6c24d1d5108de13282368d971d6428546bd968e2d2425f8b4e8d7309347cd468d95fe2f8c18c8bc889ef4a0c3dd42ff8a860d5a08fc0170056047c065408d811a005c17f86b50d7a1a344bd86bd0d7613da346c59913ed0bfe566868d011a247438086b30d72156400b84eb13060bfc2f7827c8d1b023456686b30d72156421289ea89ef0fd419c871c89371b3c655408d8c360ce419f8341011a2b345e387130ee2126c17187010e26156427b86590f1913de30d827d0726005c8be84f907f20f841e08081010626545c48265017606fc58d86cb15f1126e0468acd0e02186c13e8341002e21a4175849b0bb213da24dc68d093521a6046866b15991e3600b85d90a75023630d827d04ba0d0419c85c5072653e41fc8ced12ea10641fa8423159a1564947888113d60b5c17181bf0d22023422a845f087e11bc4cb878d13ae21a44708a6f12864ce4a15848f01721cd47654bc798da33b2241cc1b0906309259acb3516d92e4e27684f109e6316a4d6c08113592d5600c897909352cde35185d0966b29342408a488dbb03b42bf86dc824f410c7e2903d2062412c0938f6c96674eec18481dd01312a0e821903b1d9e40dc1b48f2e823f25fc08f49778eae25da4d0c911273d1a1e3458a828c830c8c8a945f98bf21a1a2d9c5b30c81037627e89a080fb037403e4afb864a4b62138c5bb04e1260610589808f870d2c3e1492b891a24aa3a8c75d0ea126ce16689b2959b0fd4a2c4a15975613045d849d7a6922b324cbcafb169921a64cb8869142a07c405c89d6965b2f8c5ee84c315fd2ca68ec86d924f228fa325c64b166a2cdc25f8b32962b2db45e1848f15192bee59e8b4914ea2b9e3ae853493af2bc44eb8af28e8b1d145314ad390ca515a566d05928563dca325c64b098a130463c444983f606ec0c3818d08912b0612a8b1c957b2ec45ba82cf15092ace2db940324452a9e5728b3b062a2d7a182c5fd01ca0c1254bc5b72446466c127940284e309c48cd4a95810200aa4e0c9c1061d2a4680d900f0d36405a541c38108e929c602f88e294db2bc457a848115d915de84b87230aed25864b0902f2049299600a941294af261c8134a2b823600aa514d05727663dc2511c7b1025126164c29280942b3a44a158ee4941f0ba42d14a058516190c18749fd93f20c324f9c7312381192e3258c7c92872ee45d884c515e9140e4a185028d531d7435449e989ae11720dbc1dd03ae06da15bc2b5056e0c16182958f013915de93e82250aee018c20b49d1838211524d0c9f30eb21d7c63f40df81be2682432c74310c9272e5e588d89377046422347e78e821f9a343c3850d0d1c1e2f485e716a91b9e2a98cd48c831c1c32086e69373159c238498b86b244b2182c09d060a331a4b4c1a11ded256ea519026929f4b245db49118e822442143c3e1004109be0e8828706122574137413d851e04f40b94927a17226f218ec1a1063924966128b0b06322fe2488c7470e9a) (ReplayFast.packedGroup 6 0x8bc118818316f61e1c192817d22a9077e21686e103be2f343a58c5083bf10b437082c103be09dc24783eb11ad1b8620f810304ee07fc21686e118ae2fac6298ac718b22f4454b91c503e630b48e084bd098a190458f46e183fe520c5c8827712ae040c0ff842d171627145c6895d115221fc37093f114d227f61949454938b07fc4e2895d115221fc9f88aa2938b10b45c6495d91a22d4a46bc1ff085a2f345478bcf177623c40f988d692af07fc2168bcd151e2f3c6158bba8aeb040c2ba472f868201c2392c7250e5d15f6022857c925f15941cd858e924f14ec4a984eb0e3d23ee14c8adc804b00944ae44c38a96130a257c1dd095d233e0728c9e915f0b8c63c463f820a2f1a295c2010c7d1116295844490132bfc46747c3820a255a1f3c04507cd06ae3a681aa8d170c9469043858d160e1203ec5f700f9041e216810686e70dcc3e148018b3224ba2ebcbff0bad1e9e2688b288f2307444fe44458a461112348c1d1196d174653a81ff143d0de6493837881bf075c90980de853f0a7c94145798152090a083c277020e156c4404107820e138c4e2410784ee16dc8c38579190a156444088010c760a5c08386908af332142ac88810e16337229bc32918dd11de23c84770af20e32055d18727362b2405582b918f914b607987a70a590fa61268f0a845315642f0406b854250249944063845201ac7ac88091e8a018c1f442299ea220247a283a3074208a2031cf5100d63d644048f4500c61e4471583a32946095c29b807080c73d5c7a888af1e4a1a8c4048f45074223ec0358f590ba2528c2b380631e0122be4048f451ea20e8419c806b1eb23cdc12b88ae91f720240208f4480d701ac0828e2b141e23ec7ab4a0f80d6041454a8e2a80d701ac71583f91d0a23ec7ab8acf1e4a2f7c5074acf80d6208247dc809296a3d12035c8091e8a01043c88f5707f22b3c7a3806b1e02159c1fa88fb06723c9459b8f5091f73d4c7428f37037e095447d4acf90123d143c88f57072e377a457c80929463d12404c3dd1e920fbc7a983f11eb20fcc74288af0987025c88088090b52096464084c3159d0fa61f48e8480c7093412b8f0f00c63cda2bec05f21bd08a671587911ead01ae1148f5700d615f457691ef21be098c11580431e1e3a14125861b186223c2114c7910c3214bc881822903b201c2576caed07763d12678c27905ba4bf2576c35515d9038e08280e28f2304143c880e31e89242eaa7883c8f23187c95683bf04a204149d5808b06aa1e4446e890a8f23187c956810527560efc9de879099db0f7c3914aed930e3d1254ac3f100de01c430b86531355283e1668617141e2bb412a90e88eef013c3bb93188957479c49094a5095512ee26284ba93132a2c5bc82cf1771195601f936e8583316462b85cd17a1077e0ff842d05822a3a09dc1f7027605d2080c2e90201061e0fb81ff002e06ec0df91390146061c0218a94820304040fb82e103fe005c0ba817726f21b148a08083129a09f43b686c703be1a0403e8988820307fc00b81f702021aec0ba8177010625342ca82e12802165c13e865512b904066768cf10b2a165c0fb82e1236604040ff801703ee020c55b87910cfe257413e410183fe005c041808112fe07dc0804cf185d226c2676c2e902ed04ee0ff8017111a04ea674c1ff002e22324abc3bb11c515b647087e1072e054a0a3c61f12ae051c20982670ad912be0ed84ae99c30ce40384cdd840a0d0a15bc353056d335666a825904ae3a3266acf6f04aa3a52663c22b0a56214a61bd51b16d52dce0f5946092bb14ec4ae807c844f1d1c3a081e3044d1b5619684e70ece07ec335891324921b524ebc20f04f9019e8a0937918cd018e13180f500c6019c19d84ae92e7244423a40b1816225cc164498187464d22410c2cd00e10f9e03083b101110ede37a8b4e838b04141db94f682db0f9c3ea882102da19bc7e8416d998e05b47f18cd50a960f9c3e888970f9a42d41ee83ef1fae3f7404b90bd1902130c946416d87e205b47e883e70faa20840e243e799ba3f8430f8ce11d6644047f1855307ce26047c4888107ea275a4c0cce11d6644047f190d116e50f9e6708eb322023f8c1f38c5d16e50f9e00b8cdd1fc2338475991011fc6154c30f824b04aa3e247e488810e221c241ac898119d20f9c61b86c299d3154c30f8bdf0b3d33861f98fd10aa2362478a4cdd92463c5266ac3f31d6609641f88fe2998f0fcc7594a2b80be34920b6c3f91d65047e02f820900862c5c07e816d02de23d408f8a2b0139275619f89d4998342c43e6910096e70fc47e848f591ea2f624cdc10516e5038e4cd80e280f306d403c8c88997b010c9f4890301f6100265dc4b5071d2f16326952090672ef45df8bc5178628dc4198a8c99674fe493e8de6814f1c343818409014d01b60ee818700d932ae36d940e993f12ac3914c93988243ba40ec81d21dd320601c9337191531fe71c8e370de238ea0d5c1e1035531f619f809c98f30b74100824e98eb2c6c3084c6f864206625f6c24b1f292ace9a49062952f179c2f48bec91f7069c5714691952e0ad4559455b8ab2156c64042b7856e093a308c1bf15f22b8a2eac7630aaa1c042ea861111f6029a163c2c70d2113ee07e84fa98d30ed48f34c6580de01c246bc5e927d9071e3ac88d7038e4b9a0e7c87d039a))) (q (q (ReplayFast.packedGroup 6 0x433c65f403b91be229a017c541108600bc01d854713c643ba2a0c02f108615043ba83dd07de3754689953f152a229a3bac5411b3a00bc42183df1b4e54fcaa788728a83210c01784f3271a20ec438953f0eea369c1e180b305fe13bc27689af09ca132c26b8c771662317c20e841f0a822f723bac3ef09e64e3441d88712a7e13cc9c6883d0fae229c68f437d89e613c41be45418b9a02e452e4389812e13cc2779531165100be17f802f1b5e0f746ee809705fe00bc6d7884309e613bc1e5883b109e21c4aa08deb1a4e2ca42258dfc805f00bc17f88430a9a00ec6fa86a1154638146ee85251b8e04bc1c48cb91bd60e8c8d7452585fe210c27884ed072a149440c881f104a21741cc8495197205448db438989e613bc0978571081e32e41c483a3075b10fc61e402f959e0e4c17f8843005e37d46d783ad0772371c70293350a821a6c412888f125d00be5678393108613cc27887f514f600bc1dc83bb1b8632d40278377105220e49c683dd1bb100be53d839309e613c46cc8dab077e32840278377105e1f5c038802f0eea0ce46c14a7b875a0ecc6d547f58fea0eb453d47f590862b3c576869b072613cc27884ed0fea36642498859216a4e341ee8db68feb2bb434d839309e213b43fa4aed8726368c1d683bb1b7a32bc99a882f0fae09649864acf86aa29ee27984ef09da108c20c8a7b18bd216e21f8b928feb216c99a43d187a2367217fcacf0fea0fc41fc88430ab60fd4685854d1546339c67582ff19de185c590866e85ff13c4276869b0742124c9e882fe8b1316241bb4acf8fea0f8468947f587e20f841fc884309de13b43fa8acf15d91a8627884ed0d412b3e42183f907c20fc456785410fea2a8c58f4b2989de13b4a9a47f589e613bc2768cd719be0fd48678ceb1032207c3fa90b510e20f441e583c90992331404985a7034a091466982ed05ea4dd46644acf959e335c66f8cef0aa6185c1fa90cf19d62c8640c881f216a21c41e884c7198a1ba44404acf89de13b45678aed9b3a0fd48678dd515da207a567cacf163f13bc27683f52a6e552c6d34aed83465522567c54d1547561ca9b4a97a1864cd2350c3a10d42149254ac7d710e5131e27784ed098d28361cb93349087283470583f11b662a546f083f919ee54dc85a8842952b28341f08e0a94f74fd45c94a0d94f636cc506808719ed283654a87cd216a54ec506439989e613c4027839906ed2a562a58d8900c529ee53d83f319ed242e279890b271929ee1f783dd1c02130c6f04a0d87c637820f5c24103d6128429485310282283253bd04f27023eea507c18b064606ea4fbc69d162126b6008801b1359049601e8125042906c602181b10801086672d821907422f2210cc219073a0e6c72b42198432416a0b4c07703e221ec43e87b50f4605a40e68846939f17348e049cba45615fc49349c5939e1fb24dcc2591845084e3f1821293033d3c12c8e7e92d33d9c7458efd1eca0da47b5495d87a61c8a4abc0611a4923be5228c07160a2fcc3cb8be691af44c4590484783e2486a407d4a70b0e27da3f9c54513710826341929083c71564104863b289a14ec380870b03c50c0602283008ea7080c0ba445787de115a3a8c5571e4e1d4479a83f307ba0fbc73c8f2b09863cc22abd34907261d4c79987f31e52155c71280f929ee010c73c93af080a1d4479a812f1e564e3485a8819216d1fce1ca8f2e8aaf260479743af8aae15c41d7859e8ea31d441c987f326923c9a3f9c3610ea11ece9068b248ea30fc43d983f91cf21d4479980e9020e4c8c78247b387f239e43a887b328aa10523f8c3f1073d1ece7938f330ea70e8479747518c321d4c1f8875100e11d4e1468def25591d4630c89ab18da194a17ec26305fa0cec19e84af07551d2e07c827c8e771cec12a825920a51cee77d82571dad1c363eb88b48e0f2bcc05c8b4a8e070d2404b880e8dcb1ef41ee84168dc31c0c38681e28d730d6436344f789ee272a2e8c25704923c321c0c381297515d62ba81a503463b4a2bac96920950fae06e8508873f109c046430180c20ec486f41b7836e0c021c0c2570d710b0632f88ee840b138c345418387020f0207cc427020a060c07c82e500e107aea3580c283bf493c2e68757223903e6082807116c209dc10281830eda10b420f80f905be1d4c19c8103020a07fc59d8a7916d62d8c5ae870703be07ac3c18e9b07e21cec2c087b308562da20f5cb5d026e2d44117830124822b943f881eb16e64c4c5af81810dca2d9a0efcb5116c6036c27981ff14f20daca2a920515ca211c0f587f31aca49040be817f045e0c245af4183885609dc21681df16b2077c2168bb503be10b45d782c127e221dc41f887b11761ed40f9875d03be060c20f8277085a2e64623920506d61d449418b768583077c0ff842d150d077e0c181df0b0e1d6c20f827703fe1c1c99388a31152215445d884505822e5c5428b57284e54ac9028b9f16ea0dac94142c184ee107c3839327113e43ec0ff80e9294e07cca6b85d114ee29fc2ba94a914f5077e0c1841f0206041413b81ff085a2a5ca418a8918aa2ec45cd8b4d16b607cc44a8cd927da21dc2e290fb107e4904902822f073e21aa0c1c277030607fc49d88d68307077c20f827703fe2e2c5c784ed170a2d4c53e833701b607cc9f8887721f620fc8da9241240a) (ReplayFast.packedGroup 6 0x13c427683a127a6007a07fc03507c604fc01a812f0006021401f80ff022605441ae83a11bb20dbc1fc8e04827f04bc9bd8034825f02140008109194a04bc1d08dc3051a00040a3812f072604246528035010a0e846e184f109da1b24701813f11ba05d41018b9e828f04bc1c98001010a0e846e180bf005d04be0008003010a00d41ae931102c2208c6b887d706720fe46c385b91b8d042600180850746057c1ae4085800200d404283f31b3102162a68035010a3284002c0ff000902162a68003006a00bc01881091b5615c41ba810307f2051c00b8daf1a9a52dc3e6812f216a02141e84375805e187c1af42ff84024bd2084c54d074e0422097c00302be13c427687d510be1252084c6330006057c27884ed2a7220ea001c0350a0200d40818109084604240008d0f2a8e000c20c885a8213042464883a305fe13bc27884ed188a04bc62542ff821232441d184f309e214940848c910746000c27984ef08360eb2097c43f000504260008d0f006a0016021950a8007000401a84ef09e213b468b8d0f0cde000c08981510212348c1d082ff092a001458088588213000468783b50ae204bc2218d13248e01041b791791a4d000e68b80011a1e13c42768775192204241d18d2300060ecc3e08492821332443ba8d1707420bfc08481631a09044e1da80612921042601784ef09e233f440c90a3109210e408981091a02303c15382b309c10d7e2aa857126d90d7627884ed06bd0bfe27884ed092a000e27784f110b22174424881f086e14541ae400185fe000c3ba80010a9a0dac10c84c7104a20641ae85431be2348c2a08cb485ff000417f8d2300060dd41ca8a0d104a206498843759a360bfe001800106ea0bfc6f8437580060bfc1ca8001006a1544988858910320544412837d162e3512001c54d1b4600046d5839b266a20a441c86328003153401a80011b4618cc41b882706fa34cc685854107123282000c03507c6135c00088291072000c1ca8df52a763742001c82510320dd4414883909e613bc001851307910dd699d8ddc800300d41f1858109e613bc278839906fa13241ca837706ea0024000851106ba206485a83cb19520e2469c466f820600d2319c03507f20f8c6d7953b1b3916e612b8c5c8a9b0fcc01a450187e6342a270d38519f5135e1fc8034899300d46578d3f1be20e261df8a2a83970efc2a64035806a0f7c3b881ca806b00d42649537216a206433783888993135c1c4803509de13b46ea8d1303461324438881f0cdd135e26b81cb89de13b40e58501166213cc62f8035083e296405c8bdc8397132c0e5842d0a0200d427984ed083a1eca0e5c38906aa00bc27085b923b610641e9841f0806005c2ac873f0f9249e425981dd147e18e44b684170c2e10fc39981cb09e213b4619954514aa31ac467927317dd185e2ac870b0bb213e429d45b989c2140401a84f309da2c9405c80f914a5138627084f309da107c5ea44e187120d5401784f109da138421783d308062f5c39f91e889c313cc27684e08a0300bc280841d0b720fd40df8617243243d230bc02f0b720fd40df871506261714280841d0c8e1ce439984ef0e5613b46398c770df2232c452924f17b916e6272850107120d5427784ed08060f4c5d3454781f210ba1c4c0350a8e00bc22883dd07e2113c2dc890b071116e627784ed1baa344c4ff8dcc8713349c6ee83891bf9166e62190f4810b187c01785550726166c35d86b70d6216e4042454d8ae6152630b94c68a8f151c01a85491b5e369c1f08d9d0712342a2a4c5471b4e00d427784ed0a9221c426481a31a15152601a87d32201151e2a383f51b5d151e01a83df12163672280c4f309de13b462f818d09a61402292c41b187514060fd81b8898f4cd42928cb4806b00d465f435f892a217440f9310822718cc0899366806b339c1af8cf30a92335c01f803519d600bc27784f109da115431c8501102e207c42e8871092a124c26384c902c21a4c37481a5199e4a3c14d8cd28a03152466b803f006a1404675435f8a92335c01f803519d613c4276835f103e21746738547092a14061d0850119dd151e2a48cd7007e339c01a8ceb0a8e1bd466981610672333a280c54919ae00fc1d18395191a140466d401f8742007a2a4c02f089e338ca99884d10720f7466f953b07e233ca2a3c4ef09da00fc2a4886e8a0300bc2aa812f19be0dbc3378cf30c2e2c8217fc397152e140201ac3f507be33cc1b78cde805f00bc2a382ff19e600d4421854d19c6112c675886d07ba337a2a6c02f0a8e32fc42184ef2192213441c802f05fe151c679803507ba54ec66f454787e600d22a0c4f109da057c1ce8e9d0a4b13cc278952e806b15042a38525006a210c2a690cf0e1a208a2a6c2ff1086347c2a68d268a8f210c0178cd705fe36bc2a085468a4b150401782ff1086149466b8daf0a8f369c43683e31b3914963fa854105fe14946fe804106de0f8c6ea45258fea0bfc421881d007e153465c80430d4238141df8df50a4a151a350c843007e153417f86a11be9207617f8d27108601042a647f58a82010440e454d8a9a1fd240ec8430a9a00bc17f8cf319d61fd640e953e8eeb00d401f8c908b1313cc27884ed072a125442c885d104a207c2c44547838a371a1b7c36f2a75150601782ff10860fdc1ef8cf319ae337ca9d90b51032)) (q (ReplayFast.packedGroup 6 0x9f40838274889703e49ed444981f21d9c13e826b09ba1124566842e8893102402944078e02135a1f2c2630e95063e0408083031d0f262759187015228fc1338a0a807f197c01f436980be1f0a1aec3c906d20d721e4c9871fe90da61f8810707f23e4475f824b18350d761f783dd07e60f221acc95d085d0d2e1468070855f050c919421da2520d62109c7611271067e4dc8c2304963c320cec0ed05f2126209fc0dd0a1504a639f870b0812185a034c35909f20f0202ac84b01220382028c1f50a59012e49f893c80770fbc1f9804b010e00f401d83bb01c60fc476288eb1d823af475f83dd1d764dac24f83e48097021c01d80e307e2113c203804b00a21f4c45883f31d821bbc4d2817080a300f4109404b87e20fcc762403b810e0eec01d844f080e153c22580b3020a29c407183f100aa096445387cd0faa1f4c3e790a30f5e22c43bc804b1186068c0cf89971af63dac548900f0ace4cac3f581710b16042c31286230dda180c1ae813f00a21ffc157821c80ab00dc80e901920261f8c03481a30faa0e6c3d78fff025205441f3403b810e00dc05983bb020a29c40718369007611441ee8449117a068c0ce819f132e152c12c834b022235ec7b590030ace501c2d480970f9a02f43b988850c0a180c02880550c5e18ac1ae4449877611440828449011d11862a5825919011126059859304b22b8a01dc3690776041453880e3080e0fbc1ee80870076021c01b80b30222189c12c935312d2068c4cb85670f96400a01dc0b3117a096401d4369810e0fc480683ef07ba40641b4900487cb42d445683e508be118420286ff1d71101e1f78087203611241f8901f0a96101a224c3dd200d040e0818944880f0fcc763840703463202203cec7122e0964083901e810f112404383ef1e31021e224808707ea3c8a043c449010e101a224c4491cee12c42768d7d1e3113b62248e771e3e0fc479184c307ba3c6a258c25909623c8a224c4ef089213b2277c3f907e63c6479181031afa095c78b8c65197a388a276cc651c45138613594cc89af1c2c07644b18496041c78144498776274c78c440d83f6283a203c3f71ced08f65668afa829314c40ed81e10292214c11e830e871f48ac1be87e684bf05fc118825e871b04e40f8807708190e1e2409510819b074c06642f383fe005c4d08571130909165798aeb14362bc4105c1f52ad1052e5168b47172a2ea45d6956715dd041e30d85b707e2156c2f083f5020e1c5422e4107820e186c2db855b0bc21d9c038827d04ce082c8ab858d03a62c9c5fc8bd9159a091439f915927de2712089c201028234c2034c69b007a22d452f87d30a3222c4995406590ee21f440387a3234a0bca017cced085d007e600913480072b1400f86670006187c56283f70c2a260c19c8663005d007e0388425085a4ffc00ec08f197a083a005c2d717e1000e203866707e61074212876902960fdc08984b1003e0194034842d00061a5c644844908a9000e21684250962255c1f9841d1c66135c08987690296186c00b8663299e17bc32f86b30852007c034801d059a0e1c4df8c8715ba436434b819b12ca000c0058832803f1da41c793a9071a14a43b486bf0c36199c13c8339244e007a258c425083a01c49d784e0880f109420e84068227044c212841d085210b41b580b304f2289c5c58b8516a612c48dd92048227109420e83f707e6044c22e84d705d213869dc93bd00e1135e35d93af00e1044e212841d0226101e30f840682270fcc216811300e21aec30d842906721324a4082572745132626483a3074239aa264d06f074e39621c7c7470d060e3a0a5c4090c7217c40a544c79c42095c70a44bb80b6105a22bc45708b112d625d8a5b09822982252c09719024cbc2898794875b0ddc24c8023075a046224bc0a5252512565b68b0b09022c1a249c20d04f910e661794f0886f10b43a542b5852e0ad463d43d195aa2aea1e5c7ab0c210f2680790131d7e130c8004399865a0e621d6c265047d0eae15f857b04560074223439989ce18ec0fd876706861a2c14b924905210e2684e951086fb1c54389895e86ef099ca35400b957e1e3c1c0800b0ba2155a1bac7010e1617544c5436f99561dfa1afc5c30969000600086ea86bb000489243578002169210cc0011ac9080e000929683cf00043c3414780021f1209fc001117104be000888a8213000444440ff8e1e1c14076408583ce0eaa03cc64d045500fe3c08c4e806b0f5c488402f8cbe1d24359842d002e1094017803503ba075c0f087930d2e107413c84f4806b186c1f984550ed210b4214803500f200fcab28c3104f2275203cc4f70e921da418481d3186209e45968b32807f1d2400b9129094a0cfc3d440358e921da4349842d002e180436e93ff04322efca67838106ae206c3bc8591290e2662017c6b30c1e321c43a857e803f2afc59d40058aaa102429d4003835e01e2000c00100060ecc2b8802f0aaa167c30f8003803e001400194b51be100160018caf000a000600180011b7900160028034803f000c01a83f31b45000e00f80ff025e000c042802f09e213b42a88109196a00fc64c81610c3e0d7c3498d8910c2125a01fc109003e03fc097802f196a0ecc05f401f81fe000c042803f006a007c09f882302be05843eb8c9907f20ce465c85b9193904fe0018085007e) (q (ReplayFast.packedGroup 6 0x7d45dc81b90d9e2d340be818d243e2eac04c880c804f009c5dc832d03e2031c1f641f1804e2ee419684e90ece18040fd81bb07da09f4274838f12e203244bf82f304d6088c07689530bbe19a4a78402783f62d342e6802716b609dc51981f503e20f6c9a38b4d03160ec21edc1f5169a17344b880b301920314446897717360394253809d07632e040c68317257e2eaa0f8c02716b609dc51981f50ebe2d3454481f1016625dc9078b9b08322e3a0f8c02716b609dc51981f5169a173430084fd03e2273c26a91d70bce0c4c5cd841907b62e3a0f8c1fb097a12fc5d5818d125a484c1d84027969a17348e288d1170222a40c5832310fe009c51981ff10ae2a2425e81f32231009e2f4802711ce02cc25e864082d310942078168838f09e45ad4169859a2a240e381f1171e12340b441c7859a2a245c7842d1466280c2148bb1038e2ee43358b6c83e310a45d84169882610b45018b8f146607c43b78429176205a40e38505177228542ee8938882710b45018b8f146610a45d881c7177210462ee8438881f1dbca798b6c87cf10745cd43db98aa2ec41e5920f079f02cca2a43cb950e2a242c38a7c879339845b04217842e4f1218dc31b03de13142e689cf0e620f6a1b9c43306e50ec627f8ce0868b0294a3c432f898e096412a8e4c85e70bcc3b3832d06fa1f9c43294730f260f2413a42f38ece0cb49158b2b037e1e4c1b78274857719ac19782a285670314474425f8b7616fc0ec425b8cba2d520adc76d020a023c8dc861f020a023c217825b27fe279c36189b1277a056c20b425b8c3e04142178c43011e022c07186630d76519ca7482f31362105c1ef83d315850016309800482b70f741ef845c82b343ec403825e8217448c22440fb8036004407d80fd27d2085a06bc041020e2322020c041158228641f880871432035c0208adf0aa24c54411810b0e1a245a085c08704963e4c0d1861b0e7e156487a87150b62042c7c1810f0caa26dc2a183930b362fb206bc3f51431010650c83f514323a641f8845d0ab20f8475d85af013e186c1fa83f11d821cfc75b8ccd049215440208eb50e2a515c1ae90ef103242d41e783cd093a128c04380d71d56042e14c8acb13a2056461840d78082154487788230f6220641a2810f0256195408580d702a226a40ad91b7020a080c21184b483271dbc13c88151965052613b874a824f049c21b8a1e824f09dc50f40f7891a05a4a0840498192012204cc87f25c1022693e833906820cfc15c82bb056602243a5842508520b7416f947f157d02261318247128d016e0ff89d6805b022402283bb21be0fc4016805b07e603e4047816f042e113c1809557120629c4045855d08a206fc3de83dd08c6074421786150c42026435984eb27d6411c76784c3206d026633086dd0331016e07c8089060200b41f8804503a20eec8db87c3120625340b7805b08d610bc30086150c420d9c4cf845707e60fbc21d9455079603dc04c807f08fa22bc2d382a316da1b441d88ed081ef0fc401683bb08d60fbc1f983cb08ae0d9c21786210c2a0f7453883010f7a074421f86dd024e03dc12d4127811200b41dd846b085e07441f783dd23b246dc0b780451206253413c84a08113041401687bd02921b141ee83f308a2113c541802d0f7a0524362803b0ea205841dd804508a2064ca4b808900be113c1f390f90ed62994a44812707e606fc20781a314cd064e01687bd02921b1422784510aba0eec1f981bf0ea243e41f881d1085e18049dc89790b4e064c20783b103462b921d8c0bd2099052601687bd008a05241d88061097604142278995011105261f9804507e200b43de84bb0aba113c22883610292437c02e819327d610ac3a9808e83271d44823903b15f2152ca1f414983a2226c00d81d1258611dc23a897303aa1d1c915934b02920a72016c3bb008a064c1ee802c83270fc40e8836712da4b4420883ef088a106c20f83f30be2104c1f7874d28aa064a242d04f1da640e4261904a8327038c04792811bde13ac0c98485208913ae9f5904289af26541f344bb854a25543628b6c8963226445a440f89623b4c75a8545081e113c3a88ecd02c234ba207ced31d6a1a8c76b86c5081e2db2258c3bf094b0414010808e881f191c152425b8f061e12010d1231bde26c410080cd112220c4010402f9852095c658402d805a437a010d3eb004100b603084ba804337bc10780710b4612c410083430e86448c2c681ff04fa240c949842f01ca00840178359082e0a1c1ee896122263074325819304b6421a010c1ff041e09f48918def00e208041a18673085e039448192930b461d0c2c6830129ee4ccc207802d29f205d43d5802111e24112010c0210b464ae420284d71e9a3bc483f81a10949135e62689870f5912c626b84b103fe01c4481841525263b3a26bc201224637bc33993ea896305dc1008def041e448c2c684b103fe2f4c5718bd114722f345e788f109ae131426a86f10d4912c60ff89031bde083c2588201224616342e092931362033444882a50cda27049f587aa89af19cc3c244b18b1a3024582831b177d127e0b0931689330e9c324444ba246106422443758ece005c2a9844b04fa176427183750b2a25ec5aa891c86eb005c1ba8acc8897455c0eb912323321b9c14344498896112407c801704fa2b344b3915703ae) (ReplayFast.packedGroup 6 0x3de5b58af301ee009ca028baf06520604543814905ae2b9c5bb4149829250145d78181150e03dc144418182922bcc0fd8b6b01ee009ca028baf05c619cc5d0848106b905265b58af3065205240fd80f7004e50145d780f914620b3414a8a870ce62e84240818102ed0a5607c8b6b15e60ca40a48b4b01ee009c01f8bb7280a2ebc518848f059e2ddc3a78b7f062e1d440ae801e82930f3c57940f781f228c401f8b4b280a2ebc5db808d186e2bca046c4c5029100fe046803f16d502360468a871a8e2daa046c0f909c603dc1b08b6b06560234a774289804e123c1ae40f7a80a2ebc62a8b8d01f228c407b920f069a1c1a0ebc5e70ebe102a080c2ab252503863d59131157d031e041808183fe005c55b401980e2020c14a8071010623b400b91b30032279c07040198b2a01c44768017003226c464d86568033166408085970b2a01c447691b3002e0204011807d004a522400c8637040237bc063833081031664080859500e223b48d980810106005c01581d7134e006414483311bdd075e0eb8918852b01c4476876d0102019c00b937901c3038413a802303af075c55b4067a366019a0e2c0e302df09643c6416d8eda54a2071d08b038a038c848816d07360c0483e416d838a038c1a381c5008a0e648db81ff02de1004031815106e63bec071909107de423c0d1931b15d2115c0b69455052a19149fb437387e6071683983c500860dcc84583a1072a42440e2907c878b3bec839908b078a42441d083fd2946206c39d824b0ef23ef417e8f81263e0ce480f43c587320ea630f815a832b0654157439987760e4c1b9d34920e50d1e1cc82778d8a009a0e6c4e30bb248aa01fc80b06560b9427189b506ea00fa0c0c06f003d0596272840c81ff25e4363408d811a112a02bc25d00ae259c07f4139a36e01c2074c33901b707ec0c681ba801f132c271800e816f034c0e6400f968e2b8c5a48b4f0eb21b3436f8ae3169e003c0938b49016e4a7408e40b7897a2d240f787590a1221dc431922510fa229441f800f024e036c5a280b7016a109420c8b4b1686463496b83c50b920dca007c12701b62d143668b490eb206040f784bd168211fc28484a910f621dc1e1885510c6489421a813914ea059428180b7016a2d045a4850910fa1e8c23f83c310f621540b280f300e6140c074800f080a124421781cd84f22ce2007c951001e20f45a18703079a10742d688e7169505960e680d301aa2ce45a1872306d611b48fd8675167a23b4013413983de1d64284887710c6489421a887d0f4621e444e887b0f6a060436684a908fe483c09c8347108e01dc05b80d102ca1c0c0d0928681b72d243ac81ef097a0f7c284887d0f46036c1d4841f0832287c13b80f2875307bc3ac850910ee218c912843110fa22943d1883f03021b34254895116860f1409380e901e609dc1c990cb084a2cf45a58335231a143496b90c70ad219e433b85c9110d09de03782ff21d1036e1d48b4301aa036c50f827716710ea60f787590a1221dc43192250862107c20e8419143e2d2c5a080d316721c8c1b583e7004e23c424583a909aa1a9407586f121d90f9e5a08a1f248e2fe453a82cd01ed0f6e21783f307810ec63518026875707fc00b89ac82b7056c2d14399a5a626cc1ae4231836a0acc1188070871b1d7490591c91c4e1c92056c0ad0c79096e3b0825a86fb109426c415b877e056a1a3c48707190c563a083aa86231a0435c40ab8b6e02aa036c1db00d908b6131822c8583074416042f381fa446a109c65f04250b0e1be8398820b0414a8542bf83a612ba155c0fd11e90a1607c93fe848f074c123423d868e1dda0c4c355192500063028000814f1554053406d831201b2118c0fd13c9088e07e8cbc83e30a14161419d8fda0afc0ce41c7a68a248a0d4d4c5192e2b8a0c7c853054505a62998a18818f07fc00b818f010608dc188409992ee29fa013c0271762026426f8af48133009c5d8809908522ed204cc027176213745dc8b4d0856106c51995671735009e5a6802709fa02644a18bb915ea031c5da842d1466052621e928903920aac43c40c781322ee40138af506362d3204ccb4d018e13f404c8bb5004e2bd40f78149097a28548ec84b723b60f0c5cd8159146607fc2ff95690b8a1a2a0acc0b9239e05568dd925e8293031c04c8bb5004e2bd407c8a330172355c5b68d471512280c335823c818f1d9c271802715ea2e045a68099176a13f44b880c7142a1b648e980f914661e5c5ad81491736478c1e985fd01ca105cac784b3006a11bc20c8b4d004e2bd451980b909fa026462a8b8f241e055416e8a8882ab2fe447b90d6829302645da802715ea2d343cb8b5b01721d9c27e84e3018e285436c91d302fe0ccc0f7897101aa496c92f82030b8a1e7c3d191210e3220fc43e8967231a544407f8469006a2e8a063c02715ea2d3418a8099176a47440a48a32813310b4519802715ea2d3405c81ef09fa10745cd80d524be1e843d187b910fa02645d58a1523920604282872d040606a40aa8b6d1a8e2a2204cc42d1466009c57a8b4d017210745cd925f0f3e03542ee87630db2134438f83130d162e040ac81c6804f2d340138bb5085a05a43b78a3304f220545ad8b8104620264059943d07cd02660138bb502d255d466883130ede20545c081fb04f22d6c272842d1466))))) (q (q (q (ReplayFast.packedGroup 6 0x100210bc045042d093e4f986f6848f1a74013421d969217345d941e185425024500894e83b31274a4d853909822bda0e8c587004d073e3b58685014e4ba2078c07701e107062ee80ab089506de2418ab082e302940b841b185564c920b8c50715fe0d04076414b8672004209bc09524e24bca08dccc31bde0bca08bd1cf250a4672065c3b5236d01fe15282a106424ca2008c14b01f204dc35a82e505be029c05f876d03a211640e081710022097c12082671945004608d80bf014e04dc2cc845d08b20b7c17280ab1bde074419f827d178a06c403f8011013a09b423284e5109603da008c1d108b201fc22e811712fa053c00884e5019603da03fc44100fe1c5c4d341b1876604da08dc0bf014e0b7c17280ab08ba11640e08171023612b40d884e50332028c07b41b184be27ea0b8c1370d6a1db40e886910f2227e40ed824704ce076209bc0ab017e029c0bd80f91bde46dc17282df0d260f2422c81c1026e1e3c197825f22620bb40d881b7039e05c412b8750839f095c72741b784ae38da0d8ce291cde38e40b8d375216605c209bc2df05ca029c05f8def01f20f241668bbf177a2a3409b861f169648544f48bc282e34c0463f817082cf0f5420b414b9bde0d2a05fc3ef0ee20ee407c83dd0c3e10bc3a583af0e4502b64d8824e803717a43c440138036004c9e240a7815a0a3405383a9015b001403840a7800a0efc0bb4005800a0b8c30f86bb0aaa514435d861f232202b435d861f000a07fc00b877b014d02b635d861f0b46187c35d80bf23220d8400285550b3a45f42b79451077e47cc10080ac817f0b8c00240ad8b7a2e22002c005084602fa036cabf244e1eaa002c61f0009012655f931d0f55001635d85550b3a02b41a0806d017e0ce40558361000a132c10e8cf905da0e4c61a83f729463cf418e8edc800b1aec2aa859d015a02fc1b08341009215c42b7877b28a20a5c03683930672001405582cd0b02052caac92af11ae2afc61a8c1715c61a3406e816682970d8422a833f072602ac10e814b08be063c3dd904304ae42120c7c64b182d052e1b084551712461c59940ad8cd60122036c04905ae02fc35d861f13e20ce4024877b0846109cab9806d052e001405582cd0aaa160419f818f2ab21064056866b06c2191c0d883f7230e11545c4843108be1eec99c8027007e315452b814b0a6a0e3439a41b18806113434385fe831f09bc13e406d8d76305402480bf08461aec2ff833903a2155432d853b0ae215bc33592af06820872024c3390d7601248c886bb2696147c0d84049817e0d8419c81d10d7602ac2aa84e30cb21d9c595922b0d16249c2de948d0ae215cc17582cb250607540f08b88800b01b402486bb09ce108428f934b000a4642036c33900921aec2aa806d0b3a074435d80ab000a063c9a5406d83f6012435d857305d610349248add28e64b8a024c61f0d76168c35d8555084a0ee431f8049036e0fdc2ce806d270506de14d94548363074400241a58ba21d420a4c5e70291059e0f781a5098a2f9454d816717b5063e91581e482931d6c306412985ae063a092c677059e1aa2078c1f5112a073c49540aba80a1fc4094861b01e203e413e80ab06820ce412e826b11fe0fe421783e1119e15dc34782dd05be04940478149079205120a4c08f21d223c4498412981f2186c19c83f504fa0fc41cf842f124217f41f087230682005c2ad88810252173c2d9871c827b2eec5e68a8f14722f4c06981f323421b2a092c40713b10406172814881e318641b880f9002e03c408088010dce26ac0ec86db0a5e124c21741018fe2168a078c9ab18da154c8cc839f07f60ce456940058c3a0012054c0a9298e4664340896306e902a62ec801704fa1d8405488c50d8102a6380825a8137197c20840478286433200ac201084a03c404d83390c02186c00a8abf0f06011c0b98cf107e60f441c08567074223e2023c2e9028650149f540158c36185410082dd05c61094023810101e2160404d801504f20ce43b782e9159202a40ed8143128e1eac21493ea815310240ff801702e615e409280a929ee14849a5889b089a272a080c1ff181e31ec04591f281e3026c0238647084a09e417182dd05d20b340ff8b6d16c228845ae8b510cee034ca478b6901e222fc35387550eca2dba078c1ff1442137c57281ed017203c204dc2e31675024620e88b2808f10a4171842504f20b74100804725ea107404d404785d20b8c19c8425002a10a459d809104f207fc48194f713ba011c2eb8850812310a41718015084a09e419c876f05d208040ff813d0202024497a8b3b10a20fe455f413d83fe005c44690cd080253dc0d8818b09422cec09e83ff08b904f60628017157e2144393845d0e8e1d341f1836706bd0056212833905c60ba4009801500862cec13c876f13ba04f430d878304422bfc12180ed039a4d2a09ec61b008f1e0c39d82432a4a2db434d802e802b49fc0649405008e080497a827905ba0054212833905c60ba489c91f3140a04f448093eb154e261c8124125894204342bc40ff8eda03fa006c55104b2440409287d5001a1e6c91b40fd81fa125a028c0d50bce01420adc3bf02b506061f184168293052401f8339084a10b45fc4149807e07ec13c8003036e00fc30d800301ef1e0c59d403fa80a2ebc07c8a31007e2edc07b808d1695) (ReplayFast.packedGroup 6 0x197c30d80a704f20cec192832b062602240f58193167507160b58279038a0ce419f866b0c3602243c181c70ec607c40e681e483e3461c12082b72805071e2f6837704e20ad4a0141c5967619ac0b5416f82de176a0c9c16923ea0ec4470416b82d600540388d47040203340e280830325071600e8b3a832701c421689cc82ef10945fc416b8ca6186c4cf861b0ec624e457d842d06760ce41968071164e2f640cc82168113138c044409b85e601c2044c61b084a0224390822300e2186c04483390e41022621684250112240c04d9324811301c43348088818700541754089867219ac04d82790186186c216869701120892061c66b0c3e000c3b1861b165610245c386db083a026c212842d002e272c34b884b07162b7400a8a6b05d5026e13c87630c36026c1618c2f165648acaba840928e61e4c15d801503f6186c17582c70113022459d400b88522d04061800b059a0712061c0f900160b345fc408f81f2289c5748b8b011a2d02005c1c7001600540bb400b8186071c07c8bf902d6023c13c81650015023e5fc808f0ede244c95d83c9027a0ce4723416b82d62f3209ec61b04ae3992061c1c70ede244c07c809b05be23b4061819304f243a4549813c838f071c47681f081870b7c00180410d0a1dbc13c861506da030c55a8303056107c60e382df0271071e5c58ae901f2289c0e39483038e05ac05c81ef03e22b1c89a887d0f4648b413c8a9c83e3009c9f8887d0f4648b413c8b5282d703e451c893b151e2f44874875d02d5071e5a08015038b007486b4177828201148ad417189ca477c65e89648257493419382c30e41044630d841b050d043650f8b4304162d2207ac25704aa3b8a073c0970479038e055807080e747644048ab524ed00c603980e3016600c47f480ab07de0f7424240e39da6261c1f99028806300c4039c987205100c63a8802d1c96057401882cd01f205dc1b083f1209e0fcc76983ef07ba51548258575207229a44868a110b5201cc071903f089e414439086ef14e5038e04b811124de4d82058c64d01e901ae131822702e1018e0fb827c80972a048ca4045808a10b400b804b00860aca025c4e50b25011621282aa803b0aac1708063003a187c30d88e1008a1da40258301059601ac0e3815101ce32b2022c0450556187c031842d12060b8400e861b04f2238415f89b101c5018e15582e100c610b448180b1008a26c406680e38ede09e410081eb04862244086406381620b2c1238063003a186c0e240b19532018e216804500c6199c30f841d05ba0aac46e84290e51018e00e82cb0c36018c01386a323e9018e1708063085a240c3f74063885a240c17082ab04f2080403181eb04860c949a5406396c2007430d91f50c3e10b414d8295089e107426b404b803a186c025806301622602031c2cb01c6012c022801d0c3610b4031819f05420784a04869d0be6022c0138769088d038e025801d0c3e186c035ce8104b23d52025c61f0c36012c12c806b01c602c484340e38c360d1a035c1c70c36012c12c824b007a011416586010a8a04ac071869d13ee097c2b38f7900d63d72095c2cb12461f4c40181c70c36012c12c82e10556054414c80b1025642947ed412b8c3609640a8931b1ebd012e022801d038e187c165861b02563a4c02581f101623a420f8ce9700d61a7412f8e8e8257186c30f801d11d60b2c6c487cf0ef200f417082ab0c0204ac2b3858b13ee1a8c0f882991de907c60a88d890fa6200c3e787790c02159c2c590a50d463aba095c61b0c3e007447582cb1b121f543d7803d008a0b84155815111c204ac9a88eb082570a640358eeb15b23bc2058c2e1053200740e3861f05960aac0a880e70c36180405888eb1ce239d4740856705521a8c169858b1006224a058c61b0c02096401c8eff01623d52073c61b007a039c12c81f12636043c7bf849f02560aa428a911083e3186c3008f5f01623f7a073c03d0c3618044759317021e3a2475880b18ace1a8c1364045855605040e3882b05c202c40f8804504f208040f54045838e0aac47982a7003a187c30d860111c2012c3f080450a8a2822058c61b0c3e071c15591f10e8245b447982a705c2007421680170c020c04470804b0fc226f4851888f008a0de49ac84050a7a533c13c852b07ba039c05840458c3e186c0e382ab11e6007421680170ada01141b383dd01610c0610082e785ea0eb2170c20f0555071e02f8d25085a29c421681c700be098c4819394838f187c30d94cf0c0223840a9819f04f247bc93e85610fc20e5c0e342cb803a010430f82cb0c360dec170803b153e51d41cb82591ffd0b8630d82e100762a7a170c2cb0c3e186c1bd88c905fa278430088f885bb4ef49dc42cb885a240c30d8a1911924a2c030841d0c421a22155c42d011d0a6e47091f507361f820f0c1e105490a560a983a111c10076216801c851b1b848f74209831a08241ec81d524250a26059893484fb25640ba426f8f8e41a41d2944484db15145884267962a0d7212dca51149a12fc52541ff8156041a033c2e904b646040ff801704ce0eac0bb8045077a2adc362855d002e1db407f827d00ce01f2133c1ff02ea05dc02e88e284bf153c258425b87de096c170825f04ce0b9c61f426782ea05dc36289e70286110c372425f85c2199c63d425b83fe07748f983bb008a)) (q (ReplayFast.packedGroup 6 0x1df47fd8a9f0b06095c02180a501fa3f941fb8087033606d407d817700560994140943f1fe5051e12e8232807700ec0384037834600dc4334141822604e2042d0e1029a1a3c04282f90c8626441828cb2810b43840a6868f01da02149f282f71bcd045e08b83c30512252209bc36b1aa504d63df94230e6e1ab2086c155231902d6262919d10f222743dc8877100e220c3ac833324724a940bf81ad0d9e236c05a86fb0c5204d40a381e701a204da054c10d136a02ac30d80a88257032415941158d361262088c74d0629031e06394f0821b010416040f9818e375a016c2990059038e063812a81bf005410740cb9392005a063c1fd002d02b60ee80de80c3000c07c40418846005a012c1ef03da091a00bc0170c36031c03081150ab222040168111015a0d841c9810d07ea0fe40209283119a032c01293490351010600b80ad0082186c06394f922be038a056c1430159010600b8061015604449fc839306c2186c063811504520f5c020802d21f20434063861b0e8a00fc55e898906364efa08acacd00c1010608680c701560fe40ff80410c9602ac1fa83f903fe01046244111802e031c05580a70bd62672086c3f913fa00b2085c38912d5009605581450062071c69b8750802f038c063861b00c2005c08594f9004a0d8416f8140804b0d8430d80ab136208043a58071022602b4568915f01060a542ac802482170454063c0c708320182063c02d0c3602ac08540178c3602ac3a58017018e00b4085c32b0215031e1e984190f4e233a00bc02d0996063c1b0861b0e9610641c9801706520cec05585c50ab62204a2b94f50bc249e42da832703ba09d40389325018e326c0e58c31007e17fc08693490221063e30d874b031e07fc255418f8c360d643a540178156005c05584cb0c360f8403883f903fe156c1df94f5064e49e40e980c721f217fc63a416b84d60672083c1070081014e5b1825f04162da2016c3f507e2117430d80ab014e00b487a8c85067a2c6439f89ed0b6a30c4341805307e2038c0c98c9b0032077416f816b02830fd4561405393920182016c9c90156005c05583f100e22724037861b0e7e0e4c05385590c8e014c05585c50382220411489df061616d46f7876d0a36330c1a181e903a605ac1fa83f9028200b40db8c05124a0d3c12741419636063a08ac61b12e9014e0298115051e0a2ca44861b17c625d203cd15f226601e208ac115015602b416f8070815b02ac8784053815a050430d80ab00e2004c02981ab0a62148c4ba863b0c8a0b74271836308a506ae0a080ab00e20b7c14881ab064a07020d5cacd014e30c49474053828202ac03882df0396138461881ab0522014ca268acc80a7138c02985ce8357186c4ba876706a50506055814121e102b603080ab015a1dac0e7850f0bb20b6c0d581d503c60b220e7c061015602b43b5944d035702ac1f883e107ea106c14f879c815b02ac0e7821080c302ac00bc07107160dec0558061019a005a030c37b0356018430d897507ea53e42a48331015a2c6411a40ad8676186c05586c51862321487a80ad1f5a077464d874a8357186c030837b0a8e0fd41f883e10ab60cec19e89eb03560e2caae845c82232b6c76e40618c36151c0c9837b0e121c442ec85df022217f4030834a871702ac09c437b815612921bcc58729410dde25f91d6811f023c5c841118bfa03940884073815e01ca15dc6370dc609020b3c2410576059a0a3c33701a6051a06cc61b0c023fec7c680d91d6d0dd602193c482b7187c0ad4171920a271a07cc00b0185005e00b80f902e1044607c8110821b03e40864063802e018a12dc0f904b5082600b820881ff005c07f40a981f202a21b9c0f907b5065600b81948463005c118401981f20062159c01705650d1607c834480ab03e402a435981f20d621b8c0f90925091607c8244806b005c01a436d802e26321b3c0f911dd037e00b80de86bf005c493434d81f251e21a5c0171975022e07c808a864f005c3e4431d81f22cd2181c0f910950c0607c841485f703e434b42e181f2306216fc0f9164d0b7600b82fa85b7005c4ed42d3802e243a165c01711d10b1e07c8906858b005c35742c381f243a215fc01712fd0aee00b896c856f03e4a1842b581f24fa2158c01705b50aae00b89588553005c4a94295802e2532146c0f914850a1e07c8a5084fb03e4522427181f22902136c0f91491099e07c8a168057005c015425f81f2288212ac0f91435092e07c8a36848f03e451d424381f22892120c0170a7508fe07c8a3c847b03e4513422781f2291a112c0f9149d085e07c8a2e83e303e450941eb81f228720f2c0f91469076607c8a4a839b03e4516401781f2005a0e3cb1d08e507160ec8bad0a722e9a0b5d2d5097100b60a2875102d600c40168545007a07147f286a302c20b520e2d30b0061064e30d874a82d700c401680ab261640aa0a2c1451c8205ac1f88e4c82d7051472083dd1c8a05ac70a8193098639220c9c14507de39020a2c16b1afa0cbc0ff814482ef103498e416b930e0fcc72040f7838a01c40b5865f02d619ac21681c502ee16345ec82790112186c0c986db246a03da0c9c42d038a05dc2c68bd9164e455c0e9827902d610a404487630c361c7c146819322aa51dc12181cd01d9064e56e823f058a1e0c57e826682ef0714216817702d6) (ReplayFast.packedGroup 6 0xc01a8159115604341e186a306d64e7406e945a806b2fd43cb8be8803b2db41c3833900e2007460580570cd200d200ec06f16da22ac02880dd0121005619d833900b60414030800b01ca00540c68419013a0aac09c401596d2041419c80612aea007400a84bf00960c8c02e86cf0eb2040402d833900e201bc0c2800b06261424254841900ca0f0c0a0822f118d02b68b9874909a606348f683d3242606440564105820a0ce4572957516dd0416080805b06262da437485cd257e097c8eb84bd020a2c248ed8330820b2da4189825f23ae04042e692bf00b60cec082800b16ce039425e818d293233a404e40ad815a0ac420b410580b6106419c813882032da40fa825e80b70cf419c831316d2016c025822703d61d7c2f3957506460a1c146924f06661b3c454889f1142077c084887f100e227425e825b0ce2247c0c681052846070c0f982f104ce040413f917f0cf609c2082c6470ce21a543618b6c80b7016c5728b63020a02cc0c6833b09a606e2082c03f067255d45b481f512ee2dba02dcb6903ea0ce4189810515ca55d406c805d00b6005400e86cf030a03543ac92e1097e4afc43b893504a64a7a06ccb6901b2304c1bb8c0c81b3179c08388a901b2493c610410796d21d7c0fa801710fe1e94422850b0a12497c857918d239e12f4059839d07862524a4340d981aa179c5b4875f03ea2034454924f25ae18344d18bfd0b96171c19981850da647dc856812f04a618b42b180d9021a080c28e869908ce0ab433e410586260c8c1928061161227bc587410184ce0abc13640478d2607e402388d281f7037403840f78296380a079c5e91281037e06e827707260eec06f869f0d464d2483840df95661a7430340dd872601bc9a4800880a31d6c02886a31b89036606c801c8047008c165830281b30a1c61295831825030e5c885cd007d01160228a6715562a848df8aa88037179c00d40c183a200fa001c00306cd019e0018066807f000c01f40bd80060dca05bc003169502be00183ca814b000c09f409f80060dc204bc0030489025600183ea8127000c06e4091800631c2044c00304a101ce00183e480db000c2a3406180062c3202ec00317f5016e0018c108097000c112404580062ab200ec003184d00560018c1e80171d2c001c4250016000c00e400b80e2000e005899b002a03dc02d80450852000c30d83390c3e012c017803716c9016e16b800b8016016c00ec06f003a011421480271682049c5a4848b0eba371420e8b4280b701c4005c33900b6002c59d80030c36187c01780df236e00da02dc0df008a030c001861b15fa232459d4045808a0b9419c805b050a005407b84290006186c3008101011e2cec01b802e80b7052c022c071085246dc00e8279122a23b40484003800610946ff9325000610948db80150089012650381288007187c001403b868a2afa01cc17104e9000e03883390072109401d82c30852000ca41827907ee10a41f984250112186c55f806d009201cc294840d038a023c1be826e807710a400183f3084a00e4044861b19c2051402e805b127600ec1db8e6480b7186c02d405d8852000c212803900e2002c5b2806080b7095c264813c8097009c5a787550a6900ee04480b31692049c05b8c5b126900e600a8070806f0cbc1d387aa802701c40098045084a00e2009c071008600dc009803b04624c9201dc071006e0fdc004835506ea017416f8013236e4c940fd910709f61d040c68517158500de0958071006e00e66ff9324806f0fdc1f1940500e200ac9928393002e00241aa8093014a028c05080870096206485a80391f2e401401b9330807300241c98087002e012c40c90b129be00e47c7874b049a051a01cc0090726005c043804b103242d41aa928d006f1274100889117110026004802b82b601c2004c03b00e200247f880371d6e010c0658ffb00561df47fc8105010e3fbc01e80391ec2016462687f30fa2097444b87b70e9500e658b805b1f1a00e408992fc8073021c01e825d116d00de01d807101963fec059803700b63e3401c825d118100e601c805b80be098c17e939500b6004a01bc00900e200ec0658ffb1fe216a4015877d1ec2322c2308127017a1f340f68601214642d43a5938d04ba4ecc6a94009807601c41f180091f1a00dc01cc0d90e9500de0658ffb0b560f8c75b8095005609746608232801300ec1f18eb700124e947f283df1fee069c07d4009807601c40658ffb00561df47fc809707c63adc01c808722021f543cd80371f1a19940578f6104ba159c238800907be43547fb403787c63adc0658ffb010e44043ea879b006e053204bc03b1f7e01c4015877d1fe2025c75b80c11f1a027c10a803d010d027e04f803b1d6e01c40658ffb00561df43e687d1216a03cc44b83f715c63fdc9ae928c81e700ec7fc807101963fec01580451696180c3028eb70086041c2d483490efa35b485888850f3218c43168fe502121e7c19480ef049503067df877d01fa021c0cd810f1929025e01d807101963fec7f885a906923efc015877d1ff235b401c809722021f343ea87d1216a1e6c44b938d14de03049c890fd0ba6035436681ed01e618143018d530f3e04242b2862d110905361ef8ff6820f15940828fee81f700ec03880cb1ff61bd4015877d19161f4c408831e805700ac1fc81068057))) (q (q (ReplayFast.packedGroup 6 0xa024c05106820cfc024405787c20f8c02b40498092000a02bc66500a60b340388665033e056c47083dd299e054c0c488230fae248a029c783062605a2025c329000500e6574803f170a2e445e5823c800b015c0c580a3264a01c419c8057032e062c01c94e7060e028c992807129260bec0ee800305460014025800b0682088411c866d0696014a025c0570316028c9928071032e00e4a7382a3000a0c1c1a682fb0196002c1a08221047201a42048077229100e6025805703ba002c01c874904ea01840c08085212d018602b81dd03160bec051834d264a012c01c8749001609d4a49806d010a235201cc0570146018400581dd03160bec9928071007217f42fb85fb0e9a0c2c0ed9493069a032c1fb806d00f60e4c8a4845f08f21eec5f08f9f06ca17d44ad407b814e2b12030c0570316028c992872e80af015c038805b00c207ec09d84fa80c3016c02b8071013603f41008351061d016e190800280af0ce402b805b158a0a5c001405b92020994184405780c2016ca49805701962b1419c833f013a01ec042c74f000501ee005800503620bec18182eb181e053c6a1830d061244ec1a280b100ee19b415d85f900d901de0c1941b04810186171800280bb0994005405b87ee103202bc05705ca000a02bc76d102a01c417d809b01fa349400c800a80a7060405e4051854a000a025c4dd002e0812023c1fb031a133c074807109f606e2001d4050005011601a812111c9000619b95110ff221ec43b80011176429a01dd141014e527200ac01520ed00d68ce88790f7207d405a8123078d005633b8335233a21e444e887b11761fec3da88770ebe123c16792cb257a2104092941d0c52043c03a858519061f7c3ee87af11621fdc096864f0506000491c4003967600fc12f803514f200ec03b8003008e2d8a001c003009602a45b68b69006a00544a5951110fa22943d1801703ae497c0a483c301662abc0484015807600d400a8b69008a544443e87a314f201dc0238b6304b2497a023c41916c1011601d806f006a000c02580a9002e234c271899f0cb219a41b0922b014e060c3b3835e807700d4001804b01522db45b480170076234c68c848f09c60d84133922b03ea133402389d100a211ec23a81db03aa10c4418915900890146133836b06fe354c552404784ce538c9418137154900ee12f8003009602a45b68b69002e332c00f4035808e097c01a81510006012c0548b6d002a171c2e58b69002e0144a88887d0f46332c00f810b24be00cc06780d10f5600ec3fe807b00a64d5c3c5405387c6417a028c04b008e014402984e300b9014e17d8003015221440a182011a4a05ca028c003009602a400b805110a201b40a184e3133e0e14029405196d2000c02580a916da1204023825f002e1064271894900a20f0c24a81591815011e12f8003009602a45b68b69002e031c27483ed0c8e51cc915805700b62144023895708f5016e0548b6d01221a9202bc003009613a40c340538cd20aa489040358006012c0548b6d16d2014c02b81eb03de00d44074057802a000c02580a916da161c00b80c709d20e3c05381bf16562b5c3b3836e80a72da4001804b01522db4245858703ea04d401ac2cd0b19007606a875f022d00560018035097a016c0298015030e2da400e8053050e015c0fa95691826106402d405780a60074558801500b62da43af848f036e2db410480571152106496b8c1280af0a1c083805680a700d425e805b00a6017600180a916da2da4247801724561c8405d8a79224219a494086d70589014e02d841900a5016e01a84bd00062da400b804b01521c849158647014e016c048827d0c8e2db45b480170d4a07e4469848f227a113c21f906f18063d5440b84c124e9016e0548b6d0b0e122c30488a3115222ec43f86ab28460b340f49156809700745b74015803a00541434035803a000c01a80a916dd00d60258b69006a024426a40578832304a025cb69006a239c2f38812806b00740018b69002e0a1c0548b6d006a09f4025848f063a099c028c14309c648ac28b82fe80972da4001801d050e02a45b6803504fa1fa42f38419044d00d62458378803b00d4374801d04bd00d62e68b6906361ba420c8035044e07ac02585e702a207cc4e7949f04b60b84247820916d900d6374803480972da418d86e90006089c0f582670bce07dc92788311142062c0c6889d051a096c48d4035803a005420c800316d200d48eb84bd081a036c06c403596d2000c18b81f5006a273c2f38b62806b12f425f80db081a2fda00ec01509ca005400181bf003a01b42028b69002e02cc1f983e3006a12fc5b340358b9a1d7c0fa89cf09aa420449a8d5720d61794067883519f9007603680150006007406281fb0159007626981be802b2b945b4920116dd000e5b48313002a066c01f831b00060a1c19891d1097a130461091db23b2304c1e1815880070074001833900e2478c0668419236d0076001832516d200fc3af80150626007419e833b06720c4c14681d902fe1b4c8e486df10ee0f0c403921f23ee08fc11787231242231c20c808523cd000e01f801506262da4001825f003b47442608b668007005400180b904bd000e12f8b69000621f43d1925f16c5000e5b48015062600fc8e8801704262db436c833d097a1c64053832503360ce4a88848b003a) (ReplayFast.packedGroup 6 0x335402687ab017e0094053817b00ae0e4c01f8031004e123c3fe4029805200ee20c8006805301bc00383930172008c00b81ed007e010c1da803b237a17344bb80291d2900ee01d80451765010e01f803b00de011405c81ed033600140219325020602840248c3918c60ccc0bf80d5040604c404e820105e5012605c80ef0f4a22a4011819b249e002c2f18054806300c45d9403b80de011400380b903da03bc04687a310fa00ec04980a5012a47240cd84bd004e2eb4240848f0f762e9454595570706020c0ca403b808a001c011819b0eda009461880490016020c1008def05d2006401d93790622099411b808113760cc403e836c8093001c03780b901de1e8c43e808d008a066c1da803f1aae54440e28ae1087e558a022c045000e005c0cd8afb00b6017c38d8051009201740d8878280bf005c57d832b0672018406f88d9194d016e6708045002e267a022c66b000500e61b583c0805b012c823402b86320112012c14b005500860fa81f303e1007e0038b41001350140044013800e29d2004c0090726001c59d40098726380c013802d001a46dc0098009002e001c01c8ae3001e21a47344013801a0e4c00382c2801b00240138393000e003401f8ae316920094407400d90420b34006805b07260082006c2cd07260084004802700160e4c189803f00de00b4003825d15c62cfc0938b49004a122ca1193ed003e21f439888a500ca23043044009804e00b400b83931c06001c02f80b700ce049c5a4848b00121a94166864700960142004c151033600b400182e3203a021c0048013001a3b0a033c06f00060aac954405f872646dc013802d1c06001c49d82c31cc501160bf8757098a0112029c1f50216039c09a403388322e72018c217017225dc20c8b9680531e247744007800e00a4016805300be1a4c70183390062032c0198257162500ce01480070d26380c016805306720fcc019405f9336000a029d4050272019c0388223000e00a401680cb0d26380c656833b0ce64f1a014c0290186032c01c8b608053000c029805f000e1a4c1a082e32906136c26e802880a7000c02982cd00bf017c6a3813880bf017c033c0210271017e1948029011d014e01b8b9101960d7419c90470f560c5c0028b7a806f032c01c4033819600ba016c6930181001e019802d0676009c0038067236d001e00180270cce001a019cce10059001e001802d06420cec0198339004600dc02993f9000e009c630806d0046027a029c02d0672000c03f8458806f00b419c8061004e000c190833b0066008c0ed81dd105602244294033805a0cec19c80270eda3184065898f0f0205b436085a10cfe1a042af806105a624dc47e806d02ce0f5407285c303c20b9a016c02d004e0a146f78138805b00b40658033006e014c19787ab074603d2029c037004e0fdc6478002806f0fcc013802d019600dc008802e806700b4065814500a600cc1f980370f5600c405380f70e76035c2a7816305a9014e013802d0022520201cc66b0ca100b601680270072013ea8d80028073009c04780a906720cac32f80cb15f601c432f91b7011623b414580608053106c014402d98c2009a014c3010071008e011806b00e1008e011864700d601a402f800b040e448c134802d236e000c030832105b2331a011c0cb00e6008c014815300f24d22014c0790196008c035802900e605bc05388eb00a601a426e836910d601dc3f0804f005a030c9a68e8280ef01a4211807700d101e60118073019605bc0538069072601e42be8077132501e61c9802300d601cc065816f014e01a44e191b705361cf4634406b80460b34055800b04c6014a016c42300d100a60358079004600a4065816e805301a423180a700d601e403484fd00463104042802d00a623840a9819f23ea1a8c1d0816100510216891806880f301a489182f5045901de20d8e3280d701840488003065201a45e080a70046106c1c880cb0536108c180406980e6005c011805300d247d4351869f00ed01a6034833d067201ac02f84e1004e00ec633407782de029c470406b99c201a6039801700461e0a02bc0f51d91008e1f98069014e01ac1c9805707f2001419d8339045a01c40218b1701ba008c0a8811300f223ec2b08077049a021404d83e926163c1a04dc1791f5618d47c3408585de3e1431a8f0880ef01dc04289871e8502160bc906f0c6a3f7a03bc2ef1fb618d47a7406b80ae28ac670405787e601a4053808501560d0419f800b00d600141358269034a102404d811f0f1e01dc02b82e505ae0b8c84b8abf0782057c0578ab915ae29da02bc085001609a4034833f068209ac204809b023e0fcc05380570146425c2bb80ad05d602c417d89330456147c37085bd25ea2e22056cc61015902c626f80ad878201b2051c085067e002c134834107e6087c15c89050912027405180c9057d028e00283032aca066204dc297125102160028b0300d2024431d8085014e0fcc8918017299e00141c08527034a1e3c03b815d06b6208c4028a2303360c0c14982a705a1024614e8002810b0014034805f162e046c005858d040209a40ba8113198e43cc14e851e80ef1e3c1c083a515ae00c41248fba80d3002c039800504d609a40248339067a0cec030811101da04640b58447057a09cc0d7848900d20d3422d853680d306cc15a40618542)) (q (ReplayFast.packedGroup 5 0x4578800902ca2df2004c01f000a2d240058009004600fc010821d00022bc40088757002e0bb418b891b005a232c2ff88a525ae2e5c1bf820c8027007c0028b49001200fc010821d00022bc40088757002e12f42068b7d13ea0ccc18b8013004e00b420c8b970bce4b5c1ab88a10d2a4f72009c01f000a00040278af0800b00fc00887570002004c00f82b7001200540028ae306c2173420c809715d64ce45978909004a01bc01c4005807e0044002801f002e00241c980210026000ca8d8027091e4fc443d887d1176229401780230b9a182c0158f7d0e6e006c37990790d520ed4410402f897a1af40c693828057123c01640158022001425f800104aa011c0e6400580220004009801f056e00fc0028255024e1734001951b004e123c24d81650485001600880010026007c15b8017001200fc0028ae309ca007408e4005807e467443e88a510f222743ab91d70b9a246c91f8ce500060c4c12785810c8e0d1c17282d7004e123c00a87ab000a2dc2008c0010026007c15b800900422ecc57b802b002200bc0f2803f233a21f43d188830062497c019403183ca00c485780328063079403780eb00e208641a08b791226000a017c17d039207ec01f81e50ebe24d405981bc802300ac000802115ee07ec25e840d17060ccc008817d037500ae010800100962bda008c02100022bdc00f8bb300260adc0048003007e07943af951b004e123c9f8887710fa20fc3d18419173a0354857918d239e467c0f3807502ae04cc02940018042000400f81e500522d3a000c01f005e007c00483930042004c01f8029169221a44a8802b00022cfc018802700060c84172801121f100c601f801500061d3c59e4001a51221f445287a310ee43ec26287570bd203cc13d896f01a6447c97d82610a7e159c8a587e50fb61de49c2858f059e19dc2478000805f00fc10b831b024d007e2118009803e00248db80070042004c01f808f16922b8c007812712a22d3c161886916761d7c90780f1016604840d08e1d006a511a004c00716822ceca8d8008803f318400f4021806e000a009c1f1005e00c401d802f002e29d401180130daa55d419684e901f2038c17586d7212a17fc070401380060ca45458a75002600bc542802103e200fca2a84190166026201dc04f03e200bc018ca63005229d2017ca750846001a014c02f00f600bc014803b017a0dac01d8045000e02e40f6803f006204340468b9c805f00ec0148045000e0e4c05c8023002e07b4005807104ba0b3419c87ab19aa0cbc026804311d600bc01f80310ace086c04687df21462e74416888f0dfa04542c78b230fb1010e01180170672) (q (ReplayFast.packedGroup 2 0x18c1c9934902b60104a6780fb084608046a38891010210641da8009000e008c571800f024e2d245a188690039001e0138007058e29b4351802920b63d047ba8059007a15aa004c04100324e1c11d80fe800f522ca0c8a28800b50140ad800121f2001c0068b408003007c002800115e2013c0098005003e) (ReplayFast.packedGroup 1 0x1800100e2000c002800185c60002002c00507760014000800b04ba00fc4d880cd0106)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30913 : (runProg 6 (evenMask 217) (s30913,get4 s30913 0) p30913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h26 h74 h82 h84 h86 h88 h96 h102 h104 h106 h108
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s30913 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3582,(R Z7662 u108 108),(R u1 Z3 1)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4716,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u102 Z1970 102),(R Z5545 u26 26),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2859,Z6699,Z2859,Z2859⟩⟩,⟨⟨Z176,Z3763,Z7813,Z176⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z4931 u20 20) u84 84),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2248,Z5874,Z2248,Z2248⟩,⟨(R u127 Z3049 127),(R Z6898 u74 74),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4036,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1490,(R Z5087 u86 86),Z1490,Z1490⟩,⟨Z2467,(R Z6119 u74 74),Z2467,Z2467⟩,⟨Z3208,(R Z7067 u74 74),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z622 15),(R Z4294 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1799,(R (R Z5256 u20 20) u84 84),Z1799,Z1799⟩,⟨Z2647,Z6492,Z2647,Z2647⟩,⟨Z3324,Z7397,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3639,Z7688,(R u65 Z27 65)⟩,⟨Z961,(R (R (R Z4770 u20 20) u26 26) u84 84),Z961,Z961⟩,⟨(R u104 Z2062 104),(R Z5580 u26 26),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6729,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z221 65),Z3827,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1338 u74 74) u82 82),(R Z4967 u26 26),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2303,Z5991,Z2303,Z2303⟩,⟨Z3088,Z6940,Z3088,Z3088⟩⟩,⟨⟨Z460,Z4100,Z460,Z460⟩,⟨(R u96 Z1527 96),Z5156,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2526 113),(R Z6156 u74 74),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3228,(R Z7115 u74 74),Z3228,Z3228⟩⟩,⟨⟨Z688,(R Z4418 u26 26),Z688,Z688⟩,⟨Z1832,(R (R Z5300 u20 20) u84 84),Z1832,Z1832⟩,⟨(R Z2697 u84 84),Z6548,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3393,Z7441,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3683,Z7721,(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1071 u86 86),(R Z4813 u26 26),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2112 106),Z5766,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2955 113),Z6829,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3866,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1387,Z5016,Z1387,Z1387⟩,⟨Z2352,(R Z6032 u74 74),Z2352,Z2352⟩,⟨Z3119,Z6978,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z544 79),Z4170,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R (R Z5198 u20 20) u84 84) u86 86),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2543 49),(R Z6276 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3249 127),(R Z7134 u74 74),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z723 u74 74),Z4560,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1868 u108 108),(R (R Z5334 u26 26) u86 86),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2745 113),Z6588,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3460,Z7569,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3732,(R Z7759 u108 108),(R u65 Z118 65)⟩,⟨(R Z1154 u24 24),Z4900,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2191,Z5833,Z2191,Z2191⟩,⟨Z3004,Z6860,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z343 79),Z3978,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1430,Z5053,Z1430,Z1430⟩,⟨Z2390,Z6072,Z2390,Z2390⟩,⟨(R u127 Z3164 127),Z6998,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z581,(R (R Z4222 u20 20) u84 84),Z581,Z581⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R (R Z5225 u20 20) u26 26) u84 84),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2594,Z6428,Z2594,Z2594⟩,⟨(R u127 Z3291 127),Z7333,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4676,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5413 u86 86),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2801 u86 86),Z6627,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3506,Z7631,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R Z7673 u108 108),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4726,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1990,(R Z5550 u26 26),Z1990,Z1990⟩,⟨(R (R Z2882 u24 24) u40 40),Z6708,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z189,Z3771,(R Z7847 u108 108),Z189⟩,⟨Z1280,(R (R Z4935 u20 20) u84 84),Z1280,Z1280⟩,⟨Z2252,Z5938,Z2252,Z2252⟩,⟨(R u127 Z3057 127),Z6919,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,Z4048,Z406,Z406⟩,⟨(R Z1494 u95 95),(R Z5110 u26 26),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R Z2478 u40 40),(R Z6128 u74 74),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3212,(R (R Z7077 u74 74) u108 108),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z646 79),Z4332,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1812,(R (R Z5272 u20 20) u84 84),Z1812,Z1812⟩,⟨Z2668,Z6500,Z2668,Z2668⟩,⟨Z3328,Z7422,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,Z7694,(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R (R Z4776 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5639,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u49 Z2921 49),(R Z6746 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3831,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1343,(R Z4974 u26 26),Z1343,Z1343⟩,⟨Z2319,Z5999,Z2319,Z2319⟩,⟨Z3094,Z6945,Z3094,Z3094⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4112,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u96 Z1538 96),Z5179,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2530 113),(R Z6164 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3234 63),(R Z7119 u74 74),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z693,Z4456,Z693,Z693⟩,⟨(R Z1843 u40 40),(R (R Z5304 u20 20) u84 84),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2706 49),Z6556,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3412,(R Z7448 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3697,(R Z7726 u108 108),(R (R Z87 u74 74) u82 82)⟩,⟨(R u18 Z1081 18),(R Z4820 u26 26),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2135,Z5778,Z2135,Z2135⟩,⟨(R Z2986 u42 42),Z6835,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u102 Z291 102),Z3875,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1392 u95 95),Z5020,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6051,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R Z3123 u108 108),Z6982,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4180,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5204 u20 20) u84 84) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),Z6288,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3254 127),(R Z7151 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4574,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1892 u38 38),(R Z5359 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2764,Z6596,Z2764,Z2764⟩,⟨Z3465,Z7587,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3739,Z7763,(R u65 Z129 65)⟩,⟨(R u88 Z1161 88),Z4911,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2198,Z5856,Z2198,Z2198⟩,⟨(R u106 Z3008 106),Z6878,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z353,(R Z3986 u86 86),Z353,Z353⟩,⟨(R u96 Z1439 96),(R (R Z5063 u20 20) u84 84),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u102 Z2394 102),(R Z6084 u108 108),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3177,Z7007,Z3177,Z3177⟩⟩,⟨⟨Z590,(R (R Z4238 u20 20) u84 84),Z590,Z590⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R (R Z5231 u20 20) u26 26) u84 84),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u49 Z2608 49),Z6444,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3295 127),(R Z7338 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z758,Z4686,Z758,Z758⟩,⟨(R u102 Z1957 102),(R Z5423 u26 26),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2815 63),Z6664,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3525,Z7640,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3602,(R Z7679 u108 108),(R u65 Z19 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),Z4733,(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R u104 Z2006 104),(R Z5563 u26 26),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2886,Z6716,Z2886,Z2886⟩⟩,⟨⟨(R Z193 u84 84),Z3794,Z7852,(R Z193 u84 84)⟩,⟨Z1286,(R Z4944 u86 86),Z1286,Z1286⟩,⟨Z2262,(R Z5959 u74 74),Z2262,Z2262⟩,⟨Z3068,(R Z6927 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4054 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1499 u95 95),Z5122,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2509 49),(R Z6136 u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3218,(R Z7097 u74 74),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z657 79),Z4364,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1817,(R (R Z5276 u20 20) u84 84),Z1817,Z1817⟩,⟨(R Z2672 u20 20),Z6524,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3357,(R Z7429 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3654,Z7701,(R u1 Z37 1)⟩,⟨Z1025,(R (R Z4781 u20 20) u84 84),Z1025,Z1025⟩,⟨Z2083,Z5683,Z2083,Z2083⟩,⟨(R u49 Z2930 49),(R Z6788 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z244,Z3847,Z244,Z244⟩,⟨Z1366,(R Z4978 u26 26),Z1366,Z1366⟩,⟨Z2340,(R Z6012 u108 108),Z2340,Z2340⟩,⟨Z3099,Z6968,Z3099,Z3099⟩⟩,⟨⟨Z512,Z4120,Z512,Z512⟩,⟨(R Z1551 u86 86),Z5183,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2534 113),Z6248,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3238 63),(R Z7124 u74 74),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z706,Z4482,Z706,Z706⟩,⟨Z1848,(R (R Z5308 u20 20) u84 84),Z1848,Z1848⟩,⟨(R u113 Z2727 113),Z6564,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3420,Z7477,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3706,Z7731,(R u1 Z100 1)⟩,⟨Z1085,(R Z4825 u26 26),Z1085,Z1085⟩,⟨(R u106 Z2179 106),Z5783,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6839,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z305 15),Z3880,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R (R Z1415 u20 20) u26 26) u32 32),Z5042,(R (R (R Z1415 u20 20) u26 26) u32 32),(R (R (R Z1415 u20 20) u26 26) u32 32)⟩,⟨(R u102 Z2382 102),Z6056,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3136 63),Z6988,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z565,(R (R (R Z4191 u20 20) u84 84) u86 86),Z565,Z565⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5208 u20 20) u26 26) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6316,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 Z3260 127),(R (R Z7166 u74 74) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4588,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1897,(R Z5380 u86 86),Z1897,Z1897⟩,⟨(R Z2776 u38 38),(R Z6611 u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3491,Z7596,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z146,Z3746,Z7767,Z146⟩,⟨Z1171,Z4919,Z1171,Z1171⟩,⟨Z2230,Z5862,Z2230,Z2230⟩,⟨Z3018,(R Z6885 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4002,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1470,(R (R Z5069 u20 20) u84 84),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6092,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3195,(R Z7028 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4246 u20 20) u84 84),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1782,(R (R Z5235 u20 20) u84 84),Z1782,Z1782⟩,⟨(R u113 Z2623 113),Z6459,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7357 u108 108),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4696,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5515 u26 26),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2840 127),(R Z6679 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3542,Z7644,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,Z7683,(R u65 Z23 65)⟩,⟨(R (R Z938 u17 17) u20 20),Z4749,(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5574 u26 26),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u88 Z2898 88),Z6722,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u1 Z206 1),Z3814,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1321,(R Z4950 u86 86),Z1321,Z1321⟩,⟨(R Z2266 u42 42),Z5983,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3079,Z6934,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z449 65),Z4072,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1510,Z5151,Z1510,Z1510⟩,⟨(R u49 Z2515 49),(R Z6148 u74 74),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3224,(R Z7108 u74 74),Z3224,Z3224⟩⟩,⟨⟨Z669,(R Z4400 u26 26),Z669,Z669⟩,⟨Z1822,(R (R Z5289 u20 20) u84 84),Z1822,Z1822⟩,⟨Z2690,Z6535,Z2690,Z2690⟩,⟨Z3376,Z7433,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3665,Z7709,(R u18 (R u1 Z41 1) 18)⟩,⟨Z1064,(R Z4789 u86 86),Z1064,Z1064⟩,⟨(R Z2105 u42 42),Z5704,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2946 113),Z6816,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z261,Z3855,Z261,Z261⟩,⟨Z1375,Z4992,Z1375,Z1375⟩,⟨Z2345,Z6023,Z2345,Z2345⟩,⟨Z3110,Z6973,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z519 15),(R Z4136 u26 26),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R (R Z5193 u20 20) u84 84) u86 86),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u113 Z2538 113),Z6263,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3244 63),(R Z7128 u74 74),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z719 u74 74),Z4500,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u104 Z1856 104),(R (R Z5312 u20 20) u84 84),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2738 113),Z6572,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3452,Z7484,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3725,Z7737,(R u1 Z104 1)⟩,⟨(R u18 Z1095 18),Z4894,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5788,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u106 Z2997 106),Z6846,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z318 15),Z3885,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1423,Z5047,Z1423,Z1423⟩,⟨(R u106 Z2386 106),Z6064,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3153 127),Z6992,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z576,(R (R Z4202 u20 20) u84 84),Z576,Z576⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5219 u20 20) u84 84),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2572 113),Z6404,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3267 63),(R Z7172 u74 74),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4636,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1906 102),(R Z5406 u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2787 102),Z6619,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3498,Z7620,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3759,(R Z7789 u108 108),(R Z164 u20 20)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R (R Z4923 u20 20) u26 26) u84 84),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R Z2238 u108 108),Z5868,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3031 63),(R Z6890 u74 74),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4026,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1480,(R (R Z5074 u26 26) u86 86),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6100,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3199,Z7034,Z3199,Z3199⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4260 u26 26) u86 86),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1788,(R (R Z5246 u20 20) u84 84),Z1788,Z1788⟩,⟨(R u113 Z2634 113),(R Z6476 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3320,Z7386,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z786 79),Z4706,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5528 u26 26),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z2849 127),(R Z6688 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3560,Z7649,Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,Z7663,(R u1 Z4 1)⟩,⟨(R u79 Z791 79),Z4718,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1975 102),(R Z5546 u26 26),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2860,Z6700,Z2860,Z2860⟩⟩,⟨⟨Z182,Z3764,(R Z7843 u108 108),Z182⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z4932 u20 20) u84 84),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2249,(R Z5882 u74 74),Z2249,Z2249⟩,⟨(R u127 Z3050 127),(R Z6899 u74 74),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4038,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1491,Z5096,Z1491,Z1491⟩,⟨(R Z2475 u40 40),(R Z6120 u74 74),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3209,(R Z7070 u74 74),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z630 15),(R Z4298 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1800,(R (R Z5257 u20 20) u84 84),Z1800,Z1800⟩,⟨Z2652,Z6495,Z2652,Z2652⟩,⟨Z3325,Z7411,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,Z7691,(R u65 Z28 65)⟩,⟨Z962,(R (R Z4771 u20 20) u84 84),Z962,Z962⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5581 u26 26),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u49 Z2914 49),(R Z6736 u74 74),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3828,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1339 u74 74) u82 82),(R Z4969 u26 26),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2304,Z5992,Z2304,Z2304⟩,⟨Z3091,(R Z6941 u108 108),Z3091,Z3091⟩⟩,⟨⟨Z470,Z4104,Z470,Z470⟩,⟨(R u96 Z1529 96),Z5167,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2527 113),(R Z6159 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3229,(R Z7116 u74 74),Z3229,Z3229⟩⟩,⟨⟨Z689,(R Z4419 u26 26),Z689,Z689⟩,⟨Z1833,(R (R Z5301 u20 20) u84 84),Z1833,Z1833⟩,⟨(R Z2698 u84 84),(R Z6551 u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3395,Z7442,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,(R Z7723 u108 108),(R u65 Z62 65)⟩,⟨(R Z1072 u86 86),(R Z4814 u26 26),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2113 106),Z5774,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2956 113),Z6830,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3868,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1388 u95 95),Z5017,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2358,Z6040,Z2358,Z2358⟩,⟨(R Z3120 u108 108),Z6979,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z545 79),Z4174,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R (R (R Z5200 u20 20) u84 84) u86 86),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2544 49),Z6280,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3250 127),(R Z7135 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4568,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1871,(R (R Z5336 u26 26) u86 86),Z1871,Z1871⟩,⟨Z2750,Z6591,Z2750,Z2750⟩,⟨Z3462,(R Z7573 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R Z7760 u108 108),(R u65 Z126 65)⟩,⟨(R u88 Z1156 88),(R (R Z4904 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2192,Z5834,Z2192,Z2192⟩,⟨(R u106 Z3005 106),(R Z6875 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z344 79),Z3980,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u96 Z1432 96),(R (R (R Z5057 u20 20) u84 84) u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6079,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3165 127),Z6999,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z585,(R (R Z4224 u20 20) u84 84),Z585,Z585⟩,⟨(R u102 Z1751 102),(R (R (R Z5227 u20 20) u26 26) u84 84),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2596 49),(R Z6432 u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3292 127),Z7334,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4678,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5414 u86 86),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2806,Z6628,Z2806,Z2806⟩,⟨Z3517,Z7632,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3594,Z7674,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4728,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2001 u40 40),(R Z5560 u26 26),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6711,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z190 u84 84),Z3773,(R Z7848 u108 108),(R Z190 u84 84)⟩,⟨Z1282,(R (R Z4936 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2259,Z5942,Z2259,Z2259⟩,⟨(R u127 Z3061 127),Z6920,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4050,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1495 u95 95),(R Z5111 u26 26),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2479 u40 40),(R Z6131 u74 74),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3214,(R Z7079 u74 74),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z647 79),Z4340,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1813,(R (R Z5273 u20 20) u84 84),Z1813,Z1813⟩,⟨(R Z2669 u20 20),Z6512,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3351,Z7423,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,Z7695,(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R (R Z4778 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5641,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u49 Z2926 49),(R Z6747 u74 74),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3832,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1356,(R Z4975 u26 26),Z1356,Z1356⟩,⟨Z2327,Z6000,Z2327,Z2327⟩,⟨Z3095,Z6959,Z3095,Z3095⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4114,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u96 Z1539 96),Z5180,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u113 Z2531 113),(R Z6168 u74 74),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3235 63),(R Z7120 u74 74),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z694,Z4460,Z694,Z694⟩,⟨(R Z1844 u40 40),(R (R Z5305 u20 20) u84 84),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2707 49),Z6559,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3415,Z7450,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z88,Z3699,Z7727,Z88⟩,⟨(R u18 Z1082 18),(R Z4821 u26 26),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u106 Z2167 106),Z5779,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z2988 u26 26) u42 42),Z6836,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R Z294 u86 86),Z3877,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1393 u95 95),Z5030,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6052,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3124,Z6983,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z556 79),Z4182,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5205 u20 20) u84 84) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6292,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 Z3255 127),(R (R Z7163 u74 74) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4576,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1893 u38 38),(R Z5376 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2766,Z6600,Z2766,Z2766⟩,⟨Z3467,Z7588,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3741,Z7764,(R u65 Z130 65)⟩,⟨(R u88 Z1162 88),Z4915,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2212,Z5857,Z2212,Z2212⟩,⟨(R u106 Z3010 106),Z6881,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z354,(R Z3994 u26 26),Z354,Z354⟩,⟨(R Z1444 u84 84),(R (R Z5065 u20 20) u84 84),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2401,Z6087,Z2401,Z2401⟩,⟨Z3182,Z7024,Z3182,Z3182⟩⟩,⟨⟨Z591,(R (R Z4240 u20 20) u84 84),Z591,Z591⟩,⟨Z1765,(R (R (R Z5232 u20 20) u26 26) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2610 49),Z6448,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3296 127),Z7339,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4688,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1958 102),Z5471,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2826 63),Z6667,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3536,Z7641,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3603,(R Z7680 u108 108),(R u65 Z20 65)⟩,⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R Z4734 u20 20) u84 84),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨(R u104 Z2009 104),(R Z5565 u26 26),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u88 Z2892 88),Z6719,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z194,Z3797,Z194,Z194⟩,⟨Z1287,(R Z4946 u86 86),Z1287,Z1287⟩,⟨(R Z2263 u42 42),(R Z5960 u74 74),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3071,Z6929,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4056 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1500,Z5128,Z1500,Z1500⟩,⟨(R u49 Z2510 49),(R Z6139 u74 74),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3220,(R Z7098 u74 74),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z658 79),(R Z4374 u26 26),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1818,(R (R Z5286 u20 20) u84 84),Z1818,Z1818⟩,⟨(R Z2673 u20 20),Z6527,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3359,Z7430,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3656,Z7702,(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1046 u17 17),(R (R Z4782 u20 20) u84 84),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2095,Z5694,Z2095,Z2095⟩,⟨(R u49 Z2932 49),Z6790,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z247,Z3848,Z247,Z247⟩,⟨Z1369,Z4985,Z1369,Z1369⟩,⟨Z2342,Z6016,Z2342,Z2342⟩,⟨Z3101,Z6970,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4122 u20 20) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5185,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2535 113),Z6255,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3239 63),(R Z7125 u74 74),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z707,Z4492,Z707,Z707⟩,⟨(R u104 Z1850 104),(R (R Z5309 u20 20) u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2731 113),Z6567,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3432,(R Z7480 u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,Z7732,(R u1 Z101 1)⟩,⟨Z1086,Z4879,Z1086,Z1086⟩,⟨(R (R u106 Z2183 106) u108 108),Z5784,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z2992,(R Z6843 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z308 15),Z3881,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5043,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u102 Z2383 102),Z6059,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3140 63),Z6989,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z567,(R (R (R Z4192 u20 20) u84 84) u86 86),Z567,Z567⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5212 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2568 113),Z6336,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7169 u74 74),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4628,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1899 102),(R Z5381 u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2778 u38 38),(R Z6612 u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3493,Z7599,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z148,Z3749,Z7768,Z148⟩,⟨Z1174,Z4920,Z1174,Z1174⟩,⟨Z2235,Z5863,Z2235,Z2235⟩,⟨(R u63 Z3019 63),(R Z6886 u74 74),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4012,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1471,(R (R Z5070 u20 20) u84 84),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6095,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3196,(R Z7029 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4250 u20 20) u84 84),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1783,(R (R Z5237 u20 20) u84 84),Z1783,Z1783⟩,⟨(R u113 Z2624 113),Z6460,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3317,Z7358,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z765 15),Z4698,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5522 u26 26),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2841 127),(R Z6680 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3543,Z7646,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,Z7684,(R u65 Z24 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z4751 u20 20) u84 84),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5576 u26 26),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6726 u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u1 Z207 1),Z3817,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1327,(R Z4951 u86 86),Z1327,Z1327⟩,⟨(R Z2268 u42 42),Z5984,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3085,Z6935,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z450 65),Z4084,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1520,Z5152,Z1520,Z1520⟩,⟨(R u49 Z2518 49),(R (R Z6151 u74 74) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3225,(R Z7110 u74 74),Z3225,Z3225⟩⟩,⟨⟨Z671,(R Z4404 u26 26),Z671,Z671⟩,⟨Z1826,(R (R Z5290 u20 20) u84 84),Z1826,Z1826⟩,⟨Z2694,Z6536,Z2694,Z2694⟩,⟨Z3378,Z7434,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,(R Z7718 u108 108),(R u1 Z42 1)⟩,⟨Z1065,(R Z4795 u86 86),Z1065,Z1065⟩,⟨(R Z2107 u42 42),Z5762,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2947 113),Z6817,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3860,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1376,Z4996,Z1376,Z1376⟩,⟨Z2347,Z6024,Z2347,Z2347⟩,⟨Z3112,Z6974,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z531 15),Z4152,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R (R (R (R Z5194 u20 20) u26 26) u84 84) u86 86),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u113 Z2540 113),Z6264,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3245 63),(R Z7131 u74 74),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R Z720 u74 74),Z4502,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u104 Z1857 104),(R Z5317 u86 86),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2739 113),Z6580,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3455,Z7486,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3726,Z7738,(R u65 Z115 65)⟩,⟨Z1096,Z4897,Z1096,Z1096⟩,⟨(R u106 (R Z2187 u74 74) 106),Z5824,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u106 Z3001 106),(R Z6851 u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z320 15),Z3886,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1424,Z5049,Z1424,Z1424⟩,⟨(R u106 Z2387 106),Z6067,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3154 127),Z6995,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z578,(R (R Z4206 u20 20) u84 84),Z578,Z578⟩,⟨(R Z1735 u38 38),(R (R Z5220 u20 20) u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2573 113),Z6412,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3269 63),Z7296,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4638,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,(R Z5407 u86 86),Z1923,Z1923⟩,⟨(R u102 Z2791 102),Z6620,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3500,(R Z7625 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3760,Z7791,(R Z165 u20 20)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R Z4925 u20 20) u84 84),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R Z2240 u108 108),Z5870,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3037 63),(R Z6891 u74 74),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z390,Z4030,Z390,Z390⟩,⟨Z1481,(R Z5078 u86 86),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6107 u74 74),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3200,Z7036,Z3200,Z3200⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4262 u86 86),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1789,(R (R Z5248 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u113 Z2635 113),Z6477,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3321,(R Z7388 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z4710,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u102 Z1967 102),(R Z5529 u26 26),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2850 127),Z6692,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3575,Z7650,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3587,Z7665,(R u1 Z5 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4720,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1977,(R Z5547 u26 26),Z1977,Z1977⟩,⟨Z2870,Z6703,Z2870,Z2870⟩⟩,⟨⟨Z185,Z3765,(R Z7844 u108 108),Z185⟩,⟨Z1262,(R (R Z4933 u20 20) u84 84),Z1262,Z1262⟩,⟨Z2250,Z5890,Z2250,Z2250⟩,⟨(R u127 Z3051 127),(R Z6900 u74 74),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4040,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1492,(R Z5105 u26 26),Z1492,Z1492⟩,⟨(R Z2476 u40 40),(R Z6123 u74 74),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3210,(R Z7071 u74 74),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z634 15),(R Z4300 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1808,(R (R Z5269 u20 20) u84 84),Z1808,Z1808⟩,⟨Z2658,Z6496,Z2658,Z2658⟩,⟨Z3326,(R Z7418 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,(R Z7692 u108 108),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R (R Z4772 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z5583 u26 26),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u49 Z2917 49),(R Z6737 u74 74),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1340 u74 74) u82 82),(R Z4971 u26 26),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨Z2313,Z5995,Z2313,Z2313⟩,⟨Z3092,Z6943,Z3092,Z3092⟩⟩,⟨⟨(R Z480 u26 26),Z4106,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u96 Z1530 96),Z5168,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2528 113),(R Z6160 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3232 63),(R Z7117 u74 74),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z690,Z4422,Z690,Z690⟩,⟨Z1834,(R (R Z5302 u20 20) u84 84),Z1834,Z1834⟩,⟨(R Z2699 u84 84),(R Z6552 u108 108),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3397,Z7444,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3686,(R Z7724 u108 108),(R u65 Z65 65)⟩,⟨(R Z1074 u86 86),(R Z4816 u26 26),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2115 106),Z5775,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2958 113),Z6831,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3873,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1389 u95 95),Z5018,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2364,Z6043,Z2364,Z2364⟩,⟨(R Z3121 u108 108),Z6980,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z550 79),Z4176,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5202 u20 20) u84 84) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6283,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3251 127),(R Z7136 u74 74),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4570,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1885,(R (R Z5339 u26 26) u86 86),Z1885,Z1885⟩,⟨Z2753,Z6592,Z2753,Z2753⟩,⟨Z3463,Z7584,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R Z7761 u108 108),(R u65 Z127 65)⟩,⟨(R u88 Z1158 88),(R Z4905 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2193,Z5853,Z2193,Z2193⟩,⟨Z3006,(R Z6876 u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z3982 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u96 Z1433 96),(R (R (R Z5059 u20 20) u26 26) u84 84),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6080,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3166 127),(R Z7004 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z587,(R (R Z4232 u20 20) u84 84),Z587,Z587⟩,⟨(R u106 Z1752 106),(R (R (R Z5229 u20 20) u26 26) u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2597 49),Z6436,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3293 127),Z7335,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4680,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1955 102),(R Z5417 u86 86),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2808 63),(R Z6656 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3519,Z7633,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,Z7676,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4730,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2002 u40 40),(R Z5561 u26 26),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6712,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z191 u84 84),Z3774,Z7849,(R Z191 u84 84)⟩,⟨Z1283,(R (R Z4938 u26 26) u86 86),Z1283,Z1283⟩,⟨Z2260,Z5955,Z2260,Z2260⟩,⟨(R u127 Z3062 127),Z6921,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4051,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1496 u95 95),(R Z5112 u26 26),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u104 Z2495 104),(R Z6132 u74 74),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3215,(R Z7080 u74 74),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z648 79),Z4348,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1814,(R (R Z5274 u20 20) u84 84),Z1814,Z1814⟩,⟨(R Z2670 u20 20),(R Z6516 u108 108),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3352,Z7424,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z7697,Z35⟩,⟨Z969,(R (R Z4779 u20 20) u84 84),Z969,Z969⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5670,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u49 Z2927 49),Z6777,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3842,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1357,(R Z4976 u26 26),Z1357,Z1357⟩,⟨Z2328,Z6008,Z2328,Z2328⟩,⟨Z3096,Z6961,Z3096,Z3096⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4116,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u96 Z1542 96),Z5181,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2532 113),Z6236,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3236 63),(R Z7122 u74 74),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z695,Z4464,Z695,Z695⟩,⟨(R u104 Z1845 104),(R (R Z5306 u20 20) u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2712 49),Z6560,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3417,Z7451,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3701,Z7728,(R u1 Z91 1)⟩,⟨(R u18 Z1083 18),(R Z4822 u26 26),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u106 Z2168 106),Z5781,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6837,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z300,Z3878,Z300,Z300⟩,⟨Z1394,Z5032,Z1394,Z1394⟩,⟨(R u106 Z2380 106),Z6053,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3127 63),Z6986,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4184,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5206 u20 20) u84 84) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),Z6311,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3257 127),(R (R Z7164 u74 74) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4580,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1894 u38 38),(R Z5378 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2768,Z6607,Z2768,Z2768⟩,⟨Z3488,Z7591,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3742,Z7765,Z139⟩,⟨(R u88 Z1165 88),Z4916,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2214,Z5858,Z2214,Z2214⟩,⟨(R u106 Z3011 106),Z6882,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z375 u40 40),(R Z3996 u26 26),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1447,(R (R Z5067 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6088,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3188,Z7025,Z3188,Z3188⟩⟩,⟨⟨Z599,(R (R Z4242 u20 20) u84 84),Z599,Z599⟩,⟨Z1770,(R (R (R Z5233 u20 20) u26 26) u84 84),Z1770,Z1770⟩,⟨(R u113 Z2621 113),Z6453,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7349,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4692,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1960 102),Z5486,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2834 127),Z6668,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3538,Z7642,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R Z7681 u108 108),(R u65 Z21 65)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u26 26),(R Z4735 u86 86),(R (R u18 (R Z889 u17 17) 18) u26 26),(R (R u18 (R Z889 u17 17) 18) u26 26)⟩,⟨(R u104 Z2010 104),(R Z5572 u26 26),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6720,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u1 Z200 1),Z3810,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1315,(R Z4948 u86 86),Z1315,Z1315⟩,⟨(R Z2264 u42 42),Z5968,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3074,Z6930,Z3074,Z3074⟩⟩,⟨⟨(R u65 Z446 65),Z4064,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1508,Z5137,Z1508,Z1508⟩,⟨(R u49 Z2511 49),(R Z6140 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3221,(R Z7106 u74 74),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z659 79),(R Z4384 u26 26),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1820,(R (R Z5287 u20 20) u84 84),Z1820,Z1820⟩,⟨Z2681,Z6528,Z2681,Z2681⟩,⟨Z3372,Z7431,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,Z7706,(R u1 Z39 1)⟩,⟨(R Z1048 u17 17),(R (R Z4783 u20 20) u84 84),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2096,Z5696,Z2096,Z2096⟩,⟨(R u113 Z2940 113),Z6791,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z249,Z3849,Z249,Z249⟩,⟨Z1370,Z4987,Z1370,Z1370⟩,⟨Z2343,Z6019,Z2343,Z2343⟩,⟨Z3106,Z6971,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4124 u20 20) u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5188,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2536 113),Z6256,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3240 63),(R Z7126 u74 74),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z711,Z4494,Z711,Z711⟩,⟨(R u104 Z1851 104),(R (R Z5310 u20 20) u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2732 113),Z6568,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3434,(R Z7481 u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,Z7733,(R u1 Z102 1)⟩,⟨(R u18 Z1093 18),Z4890,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z5785,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u106 Z2994 106),Z6844,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z309 15),Z3882,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R (R Z1420 u20 20) u26 26) u32 32),Z5045,(R (R (R Z1420 u20 20) u26 26) u32 32),(R (R (R Z1420 u20 20) u26 26) u32 32)⟩,⟨Z2384,Z6060,Z2384,Z2384⟩,⟨(R u127 Z3151 127),Z6990,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z569,(R (R Z4194 u20 20) u84 84),Z569,Z569⟩,⟨Z1712,(R (R Z5214 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u113 Z2569 113),Z6340,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3265 63),(R Z7170 u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4632,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1900 102),(R Z5393 u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2781,Z6615,Z2781,Z2781⟩,⟨Z3495,Z7602,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z152,Z3756,(R Z7787 u108 108),Z152⟩,⟨(R Z1181 u95 95),(R (R (R Z4921 u20 20) u84 84) u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2236 u108 108),Z5864,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3024 63),(R Z6888 u74 74),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4018,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1478,(R (R Z5071 u20 20) u84 84),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6096,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3197,(R Z7030 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4252 u20 20) u84 84),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1786,(R (R Z5243 u20 20) u84 84),Z1786,Z1786⟩,⟨(R u113 Z2632 113),Z6472,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3318,Z7359,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z767 15),Z4700,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5524 u26 26),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z2846 127),(R Z6683 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3553,(R Z7647 u108 108),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,Z7685,(R u65 Z25 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z4754 u26 26),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5577 u26 26),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u88 Z2903 88),Z6727,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z212 1),Z3823,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1335 u74 74) u82 82),Z4956,(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨Z2295,Z5987,Z2295,Z2295⟩,⟨Z3086,Z6936,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z452 65),Z4092,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1521 u26 26) u32 32),Z5153,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z6152 u74 74) u108 108),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3226,(R (R Z7113 u74 74) u108 108),Z3226,Z3226⟩⟩,⟨⟨Z676,(R Z4406 u26 26),Z676,Z676⟩,⟨Z1827,(R (R Z5291 u20 20) u84 84),Z1827,Z1827⟩,⟨(R Z2695 u84 84),Z6539,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3380,(R Z7439 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3670,Z7719,(R u18 (R u1 Z43 1) 18)⟩,⟨Z1069,(R Z4799 u26 26),Z1069,Z1069⟩,⟨(R Z2108 u42 42),Z5763,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2952 113),(R Z6824 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3861,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1381,Z5013,Z1381,Z1381⟩,⟨Z2348,Z6028,Z2348,Z2348⟩,⟨Z3115,Z6976,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z539 79),Z4160,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R (R (R Z5195 u20 20) u84 84) u86 86),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨Z2541,Z6272,Z2541,Z2541⟩,⟨(R u63 Z3247 63),(R (R Z7132 u74 74) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z721,Z4504,Z721,Z721⟩,⟨Z1860,(R (R Z5327 u26 26) u86 86),Z1860,Z1860⟩,⟨(R u113 Z2743 113),(R Z6583 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3456,Z7488,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3729,Z7739,(R u65 Z116 65)⟩,⟨Z1129,Z4898,Z1129,Z1129⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z5826,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨Z3002,Z6852,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z3907 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u96 Z1426 96),Z5050,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u102 Z2388 102),Z6068,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3162 127),(R Z6996 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z579,(R (R Z4214 u20 20) u84 84),Z579,Z579⟩,⟨(R Z1736 u42 42),(R (R (R Z5222 u20 20) u26 26) u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2575 113),Z6416,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3270 63),Z7305,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4640,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5408 u86 86),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u102 Z2793 102),Z6623,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3503,Z7629,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3761,Z7796,(R Z166 u20 20)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4927 u20 20) u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2241,Z5871,Z2241,Z2241⟩,⟨Z3042,(R Z6892 u74 74),Z3042,Z3042⟩⟩,⟨⟨(R u88 Z391 88),Z4032,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1482,(R Z5083 u86 86),Z1482,Z1482⟩,⟨Z2454,(R Z6108 u74 74),Z2454,Z2454⟩,⟨Z3201,(R Z7056 u74 74),Z3201,Z3201⟩⟩,⟨⟨Z618,(R Z4266 u86 86),Z618,Z618⟩,⟨Z1791,(R (R Z5254 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u113 Z2636 113),Z6484,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3322,(R Z7390 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z788 79),Z4712,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1968 102),(R Z5531 u26 26),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2852 127),Z6695,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3578,(R Z7655 u108 108),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,Z7666,(R u1 Z7 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4724,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1989,(R Z5548 u26 26),Z1989,Z1989⟩,⟨(R Z2880 u40 40),Z6704,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z188 u84 84),Z3767,(R Z7846 u108 108),(R Z188 u84 84)⟩,⟨Z1268,(R (R Z4934 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2251,Z5930,Z2251,Z2251⟩,⟨(R u127 Z3056 127),Z6917,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4044,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1493,(R Z5109 u26 26),Z1493,Z1493⟩,⟨Z2477,(R Z6124 u74 74),Z2477,Z2477⟩,⟨Z3211,(R Z7072 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z645 79),(R Z4302 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1811,(R (R Z5271 u20 20) u84 84),Z1811,Z1811⟩,⟨Z2664,Z6499,Z2664,Z2664⟩,⟨Z3327,Z7420,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,Z7693,(R u65 Z30 65)⟩,⟨(R Z965 u84 84),(R (R Z4774 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z5585 u26 26),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u49 Z2920 49),(R Z6744 u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1341,(R Z4973 u26 26),Z1341,Z1341⟩,⟨Z2318,Z5996,Z2318,Z2318⟩,⟨Z3093,Z6944,Z3093,Z3093⟩⟩,⟨⟨(R Z481 u42 42),Z4108,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1536,Z5178,Z1536,Z1536⟩,⟨(R u113 Z2529 113),(R Z6163 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3233 63),(R Z7118 u74 74),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z691,Z4432,Z691,Z691⟩,⟨Z1838,(R (R Z5303 u20 20) u84 84),Z1838,Z1838⟩,⟨Z2700,Z6555,Z2700,Z2700⟩,⟨Z3399,Z7447,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,(R Z7725 u108 108),(R u65 Z68 65)⟩,⟨Z1075,(R Z4818 u26 26),Z1075,Z1075⟩,⟨(R u106 Z2116 106),Z5777,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2965,(R Z6834 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u102 Z288 102),Z3874,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1390 u95 95),Z5019,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6044,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R Z3122 u108 108),Z6981,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4178,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5203 u20 20) u84 84) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),Z6284,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3253 127),(R Z7144 u74 74),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4572,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1886,(R Z5353 u86 86),Z1886,Z1886⟩,⟨Z2757,Z6595,Z2757,Z2757⟩,⟨Z3464,Z7586,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3737,(R Z7762 u108 108),(R u65 Z128 65)⟩,⟨(R u88 Z1159 88),(R Z4907 u26 26),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2197,Z5855,Z2197,Z2197⟩,⟨(R u106 Z3007 106),(R Z6877 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z349,(R (R Z3984 u20 20) u84 84),Z349,Z349⟩,⟨Z1436,(R (R Z5060 u20 20) u84 84),Z1436,Z1436⟩,⟨(R u106 Z2393 106),(R Z6083 u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3175,Z7006,Z3175,Z3175⟩⟩,⟨⟨Z588,(R (R Z4234 u20 20) u84 84),Z588,Z588⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R (R Z5230 u20 20) u26 26) u84 84),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u49 Z2598 49),Z6440,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7337,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4682,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u102 Z1956 102),(R Z5421 u26 26),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2814 63),Z6660,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3524,(R Z7638 u108 108),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3596,(R Z7678 u108 108),(R (R u1 Z18 1) u17 17)⟩,⟨(R (R (R u18 (R Z886 u17 17) 18) u20 20) u26 26),Z4732,(R (R (R u18 (R Z886 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u26 26)⟩,⟨(R u104 Z2004 104),(R Z5562 u26 26),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6713 u74 74),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z192 u84 84),Z3793,Z7851,(R Z192 u84 84)⟩,⟨Z1285,(R Z4942 u86 86),Z1285,Z1285⟩,⟨Z2261,Z5956,Z2261,Z2261⟩,⟨(R u127 Z3063 127),Z6926,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4052,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1497 u95 95),(R Z5114 u26 26),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2503 u108 108),(R Z6135 u74 74),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3216,(R Z7081 u74 74),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z656 79),Z4356,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1815,(R (R Z5275 u20 20) u84 84),Z1815,Z1815⟩,⟨(R Z2671 u20 20),Z6520,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3355,Z7426,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,(R Z7700 u108 108),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z4780 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u104 Z2081 104),Z5671,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u49 Z2929 49),Z6782,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3843,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1364,(R Z4977 u26 26),Z1364,Z1364⟩,⟨Z2331,(R Z6011 u108 108),Z2331,Z2331⟩,⟨Z3097,(R Z6966 u108 108),Z3097,Z3097⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4118,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1545,Z5182,Z1545,Z1545⟩,⟨(R u113 Z2533 113),Z6244,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3237 63),(R (R Z7123 u74 74) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z705,Z4466,Z705,Z705⟩,⟨Z1847,(R (R Z5307 u20 20) u84 84),Z1847,Z1847⟩,⟨(R u49 Z2719 49),Z6563,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3418,Z7459,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3703,Z7730,(R u1 Z92 1)⟩,⟨Z1084,(R Z4823 u26 26),Z1084,Z1084⟩,⟨(R u106 Z2170 106),Z5782,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6838,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z302 15),Z3879,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1404,Z5034,Z1404,Z1404⟩,⟨(R u106 Z2381 106),Z6055,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3128 63),(R Z6987 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z562,(R (R (R Z4190 u20 20) u84 84) u86 86),Z562,Z562⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5207 u20 20) u84 84) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6312,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3258 127),(R (R Z7165 u74 74) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z736 15),Z4584,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1896 u38 38),(R Z5379 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2774 u38 38),Z6608,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3489,(R Z7592 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3745,Z7766,Z141⟩,⟨Z1167,Z4917,Z1167,Z1167⟩,⟨Z2229,Z5859,Z2229,Z2229⟩,⟨Z3013,Z6883,Z3013,Z3013⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4000,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1452,(R (R Z5068 u20 20) u84 84),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6091,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3194,(R Z7027 u108 108),Z3194,Z3194⟩⟩,⟨⟨Z608,(R (R Z4244 u20 20) u84 84),Z608,Z608⟩,⟨Z1774,(R (R (R Z5234 u20 20) u26 26) u84 84),Z1774,Z1774⟩,⟨(R u113 Z2622 113),Z6456,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7351,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4694,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5495,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2837 127),(R Z6676 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3540,Z7643,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,Z7682,(R u65 Z22 65)⟩,⟨Z917,(R Z4737 u26 26),Z917,Z917⟩,⟨Z2029,(R Z5573 u26 26),Z2029,Z2029⟩,⟨(R u104 Z2897 104),Z6721,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u1 Z201 1),Z3813,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1318,(R Z4949 u86 86),Z1318,Z1318⟩,⟨(R Z2265 u42 42),Z5980,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3075,Z6931,Z3075,Z3075⟩⟩,⟨⟨(R u65 Z447 65),(R Z4068 u26 26),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1509,Z5149,Z1509,Z1509⟩,⟨(R u49 Z2514 49),(R Z6147 u74 74),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3222,(R Z7107 u74 74),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z660 79),(R Z4390 u26 26),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1821,(R (R Z5288 u20 20) u84 84),Z1821,Z1821⟩,⟨Z2687,Z6532,Z2687,Z2687⟩,⟨Z3375,Z7432,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R Z7707 u108 108),(R u1 Z40 1)⟩,⟨Z1063,(R (R Z4785 u26 26) u86 86),Z1063,Z1063⟩,⟨(R Z2104 u42 42),Z5701,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2943 113),Z6807,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z258,Z3854,Z258,Z258⟩,⟨Z1371,Z4989,Z1371,Z1371⟩,⟨Z2344,Z6020,Z2344,Z2344⟩,⟨Z3108,Z6972,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z518 15),(R Z4134 u26 26),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5192,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),Z6260,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3241 63),(R Z7127 u74 74),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z718 u74 74),Z4498,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1854,(R (R Z5311 u20 20) u84 84),Z1854,Z1854⟩,⟨(R u113 Z2733 113),Z6571,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3437,Z7483,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3721,(R Z7736 u108 108),(R u1 Z103 1)⟩,⟨(R u18 Z1094 18),Z4892,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5786,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨Z2995,Z6845,Z2995,Z2995⟩⟩,⟨⟨(R u15 Z315 15),Z3884,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u96 Z1421 96),Z5046,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6063,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u127 Z3152 127),Z6991,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z573,(R (R (R Z4198 u20 20) u26 26) u84 84),Z573,Z573⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5218 u20 20) u84 84),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2570 113),Z6344,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3266 63),(R Z7171 u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4634,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1905 102),(R Z5404 u86 86),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2782 102),Z6616,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3496,Z7611,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z159,Z3758,(R Z7788 u108 108),Z159⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z4922 u20 20) u84 84),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R Z2237 u108 108),Z5865,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3025 63),(R Z6889 u74 74),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4020,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1479,(R (R Z5072 u20 20) u84 84),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6099,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3198,Z7031,Z3198,Z3198⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4258 u26 26) u86 86),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1787,(R (R Z5244 u20 20) u84 84),Z1787,Z1787⟩,⟨(R u113 Z2633 113),(R Z6473 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3319,(R Z7365 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z785 79),Z4704,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5527 u26 26),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z2847 127),(R Z6684 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3559,Z7648,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,Z7687,(R u65 Z26 65)⟩,⟨Z960,(R (R (R Z4768 u20 20) u84 84) u86 86),Z960,Z960⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5578 u26 26),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6728,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u1 Z213 1),Z3826,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1336 u82 82),(R Z4966 u26 26),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2300,Z5988,Z2300,Z2300⟩,⟨Z3087,Z6937,Z3087,Z3087⟩⟩,⟨⟨(R Z455 u74 74),Z4098,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1526 u26 26) u32 32),Z5155,(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨(R u113 Z2525 113),(R Z6155 u74 74),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3227,(R Z7114 u74 74),Z3227,Z3227⟩⟩,⟨⟨Z682,(R Z4408 u26 26),Z682,Z682⟩,⟨Z1828,(R (R Z5299 u20 20) u84 84),Z1828,Z1828⟩,⟨(R Z2696 u84 84),Z6540,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3392,Z7440,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,Z7720,(R u1 Z44 1)⟩,⟨(R Z1070 u86 86),Z4807,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2110 106),Z5764,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2953 113),Z6827,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3863,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1382,Z5015,Z1382,Z1382⟩,⟨Z2351,(R Z6031 u74 74),Z2351,Z2351⟩,⟨(R Z3118 u108 108),(R Z6977 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z543 79),Z4168,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R (R Z5196 u20 20) u84 84) u86 86),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2542 49),(R Z6275 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3248 127),(R Z7133 u74 74),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z722 u74 74),Z4510,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u104 Z1863 104),(R (R Z5330 u26 26) u86 86),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2744 113),(R Z6584 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3458,Z7568,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3730,(R Z7743 u108 108),(R u65 Z117 65)⟩,⟨(R Z1153 u24 24),Z4899,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,Z5828,Z2189,Z2189⟩,⟨(R u106 Z3003 106),Z6853,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z341 79),Z3976,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u96 Z1427 96),Z5052,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u102 Z2389 102),Z6071,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3163 127),Z6997,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z580,(R (R Z4216 u20 20) u84 84),Z580,Z580⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R Z5223 u20 20) u26 26) u84 84),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2593 u82 82),Z6420,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3272 63),Z7330,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4644,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5411 u86 86),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u102 Z2796 102),Z6624,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3505,Z7630,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3762,(R Z7809 u108 108),(R Z167 u20 20)⟩,⟨Z1235,(R (R Z4929 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2247,Z5872,Z2247,Z2247⟩,⟨(R u127 Z3045 127),(R (R Z6896 u74 74) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4034,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1483,(R Z5084 u86 86),Z1483,Z1483⟩,⟨Z2466,(R Z6112 u74 74),Z2466,Z2466⟩,⟨Z3203,(R Z7066 u74 74),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z621 15),(R Z4292 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1796,(R (R Z5255 u20 20) u84 84),Z1796,Z1796⟩,⟨Z2645,Z6488,Z2645,Z2645⟩,⟨Z3323,Z7395,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z789 79),Z4714,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1969 102),(R Z5543 u26 26),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2855,Z6696,Z2855,Z2855⟩,⟨Z3579,Z7658,Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30913 ok30913)
