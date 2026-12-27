import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s34932 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 127550597431344) (lf 57349)) (node (lf 15101075617) (lf 7896134284241535614992) (lf 15101075617) (lf 15101075617)) (node (lf 1802448) (lf 1004403881100640264) (lf 1802448) (lf 1802448)) (node (lf 7986896947) (lf 747672308155727880) (lf 7986896947) (lf 7986896947))) (node (node (lf 5033271307) (lf 3187075) (lf 945859283089244220) (lf 5033271307)) (node (lf 855780147877691534) (lf 1117005965339246616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215052822) (lf 936830092729516052) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956185273) (lf 103358119936012) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013707411) (lf 107214062026798) (lf 12013707411) (lf 12013707411)) (node (lf 4362543129) (lf 1116992774421282870) (lf 4362543129) (lf 4362543129)) (node (lf 1843423) (lf 5906096176) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 8117396136133673811988) (lf 2105583) (lf 2105583))) (node (node (lf 33537051025421) (lf 1008926176385433690) (lf 33537051025421) (lf 33537051025421)) (node (lf 96718788228421268019740704) (lf 7600923349557583544374) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16577781927) (lf 122609505796164) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 6789203553321033809962) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597587) (lf 3490135) (lf 8560226096787239862322) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 819740897712504856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8781650092566125265038) (lf 81370235961356) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724936103172250681444) (lf 1098953083654111240) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1206980094371930116) (lf 79167186206736) (lf 127550328864836) (lf 1206980094371930116)) (node (lf 102816619585683) (lf 927833892684677148) (lf 102816619585683) (lf 102816619585683)) (node (lf 1794139) (lf 1004406082137194534) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 1044936275599491084) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 138549740404771) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 981897979739455566) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1153045214564843680) (lf 134155384815664) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1056893) (lf 9002947938064399990804) (lf 1056893) (lf 1056893))) (node (node (lf 121508719730837) (lf 1008885487810838544) (lf 121508719730837) (lf 121508719730837)) (node (lf 178127595151426) (lf 9298276008120105762874) (lf 178127595151426) (lf 178127595151426)) (node (lf 7449976939) (lf 1004418178912763974) (lf 7449976939) (lf 7449976939)) (node (lf 3227943) (lf 1044932977064558640) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764852231) (lf 3490145) (lf 101160975892536) (lf 4764852231)) (node (lf 15637749927) (lf 123156577386520) (lf 15637749927) (lf 15637749927)) (node (lf 63227757748243) (lf 14965833740) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986798679) (lf 846751501300236296) (lf 7986798679) (lf 7986798679))) (node (node (lf 13892968591) (lf 11274575896) (lf 1098992666073202768) (lf 13892968591)) (node (lf 7852236857) (lf 7084369465202851627036) (lf 7852236857) (lf 7852236857)) (node (lf 1810525) (lf 122606955397162) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 120953527566348) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 18143619751945) (lf 1116988373153112110) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094124061) (lf 8043600166933097791534) (lf 4094124061) (lf 4094124061)) (node (lf 1925351) (lf 1004406083345154104) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 936839987327270950) (lf 3162371) (lf 3162371))) (node (node (lf 778255) (lf 864783497096069136) (lf 778255) (lf 778255)) (node (lf 15503777927) (lf 9298122896727891165262) (lf 15503777927) (lf 15503777927)) (node (lf 1957999) (lf 114356457824336) (lf 1957999) (lf 1957999)) (node (lf 3162419) (lf 936852081955274800) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 1098979471933669432) (lf 9739988966106397196292)) (node (lf 15772016811) (lf 1135007169977434136) (lf 15772016811) (lf 15772016811)) (node (lf 16443400341) (lf 134155384815628) (lf 16443400341) (lf 16443400341)) (node (lf 66528306077785) (lf 1044909887589253128) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 114908697059465) (lf 138546787147800) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107859607) (lf 9150593952646429409308) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766813) (lf 97860763140144) (lf 139103053766813) (lf 139103053766813)) (node (lf 1139548161054572732) (lf 909808493555744788) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3959644179) (lf 1116999922454822970) (lf 3959644179) (lf 3959644179)) (node (lf 16980091037) (lf 7896134300734210031662) (lf 16980091037) (lf 16980091037)) (node (lf 2007269) (lf 891816085010505788) (lf 2007269) (lf 2007269)) (node (lf 3178765) (lf 8560226090190170095654) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 6863008529720864587792) (lf 1318945) (lf 1318945)) (node (lf 14698537163) (lf 122606687084582) (lf 14698537163) (lf 14698537163)) (node (lf 7315726417) (lf 134155384815724) (lf 7315726417) (lf 7315726417)) (node (lf 3375425) (lf 108858899480624) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 90119) (lf 3260747) (lf 8560118010396182773810) (lf 90119)) (node (lf 417827) (lf 9298086833846011674640) (lf 417827) (lf 417827)) (node (lf 61028197556239) (lf 122604673859592) (lf 61028197556239) (lf 61028197556239)) (node (lf 16443662547) (lf 6789167505832317108232) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624270987) (lf 3416479) (lf 1098981670956761148) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 1117010363385823256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999917328870719638) (lf 1044957719029415956) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1121531563521933496) (lf 120952453464076) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013756563) (lf 107214867333178) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719529) (lf 963872586113663034) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843297) (lf 122610311200816) (lf 1843297) (lf 1843297)) (node (lf 2056431) (lf 846758098370002964) (lf 2056431) (lf 2056431))) (node (node (lf 51129237020685) (lf 1135043453861691427) (lf 51129237020685) (lf 51129237020685)) (node (lf 1153027620231151800) (lf 9298023804341949300790) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8121032807) (lf 14965997636) (lf 8121032807) (lf 8121032807)) (node (lf 3440925) (lf 8560118005998136262698) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3277145) (lf 1098976173398622258) (lf 1409359877)) (node (lf 100616656707719) (lf 963856087935844376) (lf 100616656707719) (lf 100616656707719)) (node (lf 53331750412305) (lf 122606686879756) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104933028069) (lf 9002812823478508863496) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154255887) (lf 107213659176976) (lf 127550597431364) (lf 3154255887)) (node (lf 102266796662930) (lf 1116985077034582044) (lf 102266796662930) (lf 102266796662930)) (node (lf 50033349713947) (lf 1004413778718703654) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846250203) (lf 945859281344233484) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838675991) (lf 819750794189783086) (lf 5838675991) (lf 5838675991)) (node (lf 103916399648923) (lf 1008923975550238806) (lf 103916399648923) (lf 103916399648923)) (node (lf 876647) (lf 1004406082942500914) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 81371108933652) (lf 8658034785) (lf 8658034785))) (node (node (lf 990895282853224602) (lf 6420169578360718196752) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1459221259480481796) (lf 9150512907644345892928) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960523) (lf 122608834936902) (lf 7449960523) (lf 7449960523)) (node (lf 3195179) (lf 101159633616944) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10134560903) (lf 3195235) (lf 8560181064089500958776) (lf 10134560903)) (node (lf 12416524425) (lf 837765192095219736) (lf 12416524425) (lf 12416524425)) (node (lf 12470512453668770955282) (lf 114355585286156) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130791) (lf 846751502642413576) (lf 16712130791) (lf 16712130791))) (node (node (lf 26939175854093) (lf 107214597963800) (lf 134148204101720) (lf 26939175854093)) (node (lf 11363716799950966112276) (lf 7084387479601361141788) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 68725987057693) (lf 1004403883382341674) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672121417788) (lf 747678905225494548) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 48932092846101) (lf 878304194132918326) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389140541) (lf 7084387489496965791790) (lf 8389140541) (lf 8389140541)) (node (lf 1925315) (lf 1004413779926663224) (lf 1925315) (lf 1925315)) (node (lf 3227907) (lf 91266713255974) (lf 3227907) (lf 3227907))) (node (node (lf 1319055) (lf 1008898685172187152) (lf 1319055) (lf 1319055)) (node (lf 14027382921) (lf 9150593980134220103758) (lf 14027382921) (lf 14027382921)) (node (lf 909359) (lf 122610311200856) (lf 909359) (lf 909359)) (node (lf 3506485) (lf 103361341259824) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1188963496839159814) (lf 3482023) (lf 1044938474622844988) (lf 1188963496839159814)) (node (lf 102816082649227) (lf 1008908577555300376) (lf 102816082649227) (lf 102816082649227)) (node (lf 16376283284) (lf 105013292957716) (lf 16376283284) (lf 16376283284)) (node (lf 113643749955258445950943320) (lf 828743699054886924) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 114359947894926) (lf 107213659275292) (lf 114359947894926) (lf 114359947894926)) (node (lf 7010591510958326464662) (lf 837765199477293102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980386013) (lf 105015708942384) (lf 16980386013) (lf 16980386013)) (node (lf 1056879) (lf 1044916484390125588) (lf 1056879) (lf 1056879))) (node (node (lf 10537361555) (lf 981891934036115520) (lf 10537361555) (lf 10537361555)) (node (lf 516155) (lf 9298086850338686091310) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 122608163684412) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 1098969576328855590) (lf 3293453) (lf 3293453))) (node (node (lf 6509830173) (lf 9150404794865009737744) (lf 6509830173) (lf 6509830173)) (node (lf 14698504331) (lf 105012487356424) (lf 14698504331) (lf 14698504331)) (node (lf 7315529777) (lf 846751500762972168) (lf 7315529777) (lf 7315529777)) (node (lf 3506497) (lf 1044949469739221040) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 7748479285549995622450) (lf 1106053)) (node (lf 15302197380) (lf 9298122862643030704144) (lf 15302197380) (lf 15302197380)) (node (lf 114912858300615) (lf 1004418174752014344) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315731) (lf 801715503818473480) (lf 16846315731) (lf 16846315731))) (node (node (lf 909820593553129611) (lf 3539325) (lf 1044938474891575356) (lf 909820593553129611)) (node (lf 1369129474381430800) (lf 1135026961187029016) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 66526963769431) (lf 1004396186532397094) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615731) (lf 828760191729549324) (lf 8389615731) (lf 8389615731))) (node (node (lf 1220629) (lf 117660831776854) (lf 1220629) (lf 1220629)) (node (lf 105565532897448) (lf 1135009371954053178) (lf 105565532897448) (lf 105565532897448)) (node (lf 106390194929471084095537232) (lf 127558314950704) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2023647) (lf 8560136008302017871892) (lf 2023647) (lf 2023647))) (node (node (lf 85837127537679366701088780) (lf 92368640606224) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1597507) (lf 9150593966940080570422) (lf 1597507) (lf 1597507)) (node (lf 136904835915945) (lf 127550328922180) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359007) (lf 1044928579286925354) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 846777889579302968) (lf 4630683653)) (node (lf 127005875298439) (lf 1134992876326060056) (lf 127005875298439) (lf 127005875298439)) (node (lf 15101206735) (lf 97862910623756) (lf 15101206735) (lf 15101206735)) (node (lf 1135043461982863588) (lf 7453313342881852227592) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301723143) (lf 878307490117713936) (lf 108858899628102) (lf 5301723143)) (node (lf 1089973376620322962) (lf 7084333436405832597532) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138003542139091) (lf 1004423674323501094) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 127550328700940) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 864786790463569966) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029098) (lf 1117012565630582874) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942187) (lf 1004413779524010034) (lf 942187) (lf 942187)) (node (lf 8657838145) (lf 1098959680724369428) (lf 8657838145) (lf 8657838145))) (node (node (lf 270359) (lf 7600761199080276983824) (lf 270359) (lf 270359)) (node (lf 12027736546106338197510) (lf 9150548936441364922432) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943787) (lf 1044957722653294666) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 945857082320945200) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 936849884811231288) (lf 13355835527)) (node (lf 1044936279962468488) (lf 981880382318559256) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16309248211) (lf 122610311200780) (lf 16309248211) (lf 16309248211)) (node (lf 16577880247) (lf 74774039003144) (lf 16577880247) (lf 16577880247))) (node (node (lf 26939175837705) (lf 107215269134360) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772796967) (lf 9150449837458353291292) (lf 31339772796967) (lf 31339772796967)) (node (lf 1567320846489067548) (lf 1004411579963850794) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 139105067245757) (lf 765693305077186580) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 84628054252200188107210772) (lf 1008913531129298998) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106115557187741) (lf 9150422825756193669166) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315726437) (lf 105015709204536) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 6936804525309719674918) (lf 3326211) (lf 3326211))) (node (node (lf 1269903) (lf 6862972500923845558288) (lf 1269903) (lf 1269903)) (node (lf 13960265864) (lf 9150566962934502342742) (lf 13960265864) (lf 13960265864)) (node (lf 16040911055) (lf 1044957723861254236) (lf 16040911055) (lf 16040911055)) (node (lf 3506487) (lf 5906137136) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9731907717) (lf 3309941) (lf 8560181066288524214332) (lf 9731907717)) (node (lf 1540266) (lf 963875879145439256) (lf 1540266) (lf 1540266)) (node (lf 48934106587207) (lf 1004403881905946644) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445145505848) (lf 1044916484389896204) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1543675923) (lf 878307490923020316) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 981880387553411118) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810589) (lf 122608163455024) (lf 1810589) (lf 1810589)) (node (lf 1007711) (lf 6936777493816350752788) (lf 1007711) (lf 1007711))) (node (node (lf 12550627475) (lf 963883583041880142) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 9298122879135705120814) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 1098983325056270396) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 828755793683021866) (lf 3457297) (lf 3457297))) (node (node (lf 4362346513) (lf 9150422809263519252496) (lf 4362346513) (lf 4362346513)) (node (lf 129207314768011) (lf 860278797419986952) (lf 129207314768011) (lf 129207314768011)) (node (lf 13577380159482921549872) (lf 666607514862911496) (lf 13577380159482921549872) (lf 13577380159482921549872)) (node (lf 3195205) (lf 115455969345584) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3277139) (lf 9002857882564526833714) (lf 1138823)) (node (lf 10846928735012479320070) (lf 9298167898639304491024) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113813078204559) (lf 105012488142856) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 936823494652854280) (lf 2007157) (lf 2007157))) (node (node (lf 9887580933094851559428) (lf 3441023) (lf 111057922768964) (lf 9887580933094851559428)) (node (lf 3959840787) (lf 783718704608559132) (lf 3959840787) (lf 3959840787)) (node (lf 1549304248956297302) (lf 1004400584578973734) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8255332411) (lf 101159633616908) (lf 8255332411) (lf 8255332411))) (node (node (lf 10182728842672787832836) (lf 123158389915744) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136352328261800) (lf 1008911880922333248) (lf 136352328261800) (lf 136352328261800)) (node (lf 1153045214564942032) (lf 14966161456) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1827007) (lf 1098959680724041748) (lf 1827007) (lf 1827007))) (node (node (lf 85837127663781805736230924) (lf 864770297587499024) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 680003) (lf 9298023806540972556346) (lf 680003) (lf 680003)) (node (lf 15638241449) (lf 14966161476) (lf 15638241449) (lf 15638241449)) (node (lf 3490079) (lf 846774590507466800) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3375457) (lf 8117414170323392626744) (lf 1105927)) (node (lf 1035927981128999046) (lf 105564391079960) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1712273) (lf 122607894986764) (lf 1712273) (lf 1712273)) (node (lf 8121147479) (lf 8117396129536604045320) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745239183) (lf 1008913528579162128) (lf 1044949469739286608) (lf 11745239183)) (node (lf 4094058517) (lf 8264925057125391384604) (lf 4094058517) (lf 4094058517)) (node (lf 8191345281055680184474) (lf 122606687453222) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889492573) (lf 120952453791756) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 963870385950048390) (lf 1008901980485435427) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548349) (lf 1135043456814514296) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 105015306715186) (lf 1892581) (lf 1892581)) (node (lf 17249018081) (lf 828753594659766310) (lf 17249018081) (lf 17249018081))) (node (node (lf 221199) (lf 9297861653864642740240) (lf 221199) (lf 221199)) (node (lf 15503843527) (lf 9298276011418640646208) (lf 15503843527) (lf 15503843527)) (node (lf 1126030764498567338) (lf 114355585351760) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3506479) (lf 101162317971504) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7305658333200028598407) (lf 3178861) (lf 101162318233656) (lf 7305658333200028598407)) (node (lf 10994736881380117200906) (lf 837769590141796376) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605092909203) (lf 12818677772) (lf 133605092909203) (lf 133605092909203)) (node (lf 9150697582724241866934) (lf 936823496532164616) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 82209907429028706310520840) (lf 123158389325848) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 93696104730989123407855654) (lf 8265069172313467502620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353243) (lf 1044940128319766570) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606975708) (lf 828743699055116308) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269787) (lf 927848738104918074) (lf 1269787) (lf 1269787)) (node (lf 139100906021021) (lf 8043645202929371578414) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693637) (lf 122607895412792) (lf 7315693637) (lf 7315693637)) (node (lf 3227913) (lf 9002839861568947552294) (lf 3227913) (lf 3227913))) (node (node (lf 1826967) (lf 8043564121643404345360) (lf 1826967) (lf 1826967)) (node (lf 1663051) (lf 9150593986731289870426) (lf 1663051) (lf 1663051)) (node (lf 7449976937) (lf 127558314983528) (lf 7449976937) (lf 7449976937)) (node (lf 3440955) (lf 134148203774000) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1138699) (lf 3424633) (lf 8560199080687033729084) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 1135012667535654936) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 65426915254295) (lf 81370236354580) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905775456441) (lf 828753594659684364) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5570256915) (lf 1116999920441557020) (lf 5570256915) (lf 5570256915)) (node (lf 8120639543) (lf 837769597523804214) (lf 8120639543) (lf 8120639543)) (node (lf 794719) (lf 122608834625584) (lf 794719) (lf 794719)) (node (lf 909407) (lf 6936804515414115024916) (lf 909407) (lf 909407))) (node (node (lf 14698373275) (lf 981902379597906006) (lf 14698373275) (lf 14698373275)) (node (lf 35738222010417) (lf 9298167915131978907694) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638257831) (lf 122608834625604) (lf 15638257831) (lf 15638257831)) (node (lf 3195157) (lf 93464394334250) (lf 3195157) (lf 3195157))) (node (node (lf 12953329821) (lf 8043645186436697161744) (lf 12953329821) (lf 12953329821)) (node (lf 14765654218) (lf 860285394489851912) (lf 14765654218) (lf 14765654218)) (node (lf 7986913395) (lf 7674512142180183867400) (lf 7986913395) (lf 7986913395)) (node (lf 3342661) (lf 134148203937840) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3342663) (lf 1099005860212703280) (lf 90117)) (node (lf 1008911880453062800) (lf 8043708236831480463376) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535523139655) (lf 1004406080123928584) (lf 44535523139655) (lf 44535523139655)) (node (lf 7718199347) (lf 6789149491433807593480) (lf 7718199347) (lf 7718199347))) (node (node (lf 2885902347) (lf 3219847) (lf 990895278289256508) (lf 2885902347)) (node (lf 1071961176664260774) (lf 1135020364117164056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116164807) (lf 1004417076045676564) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284712) (lf 4563795980) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161191059) (lf 100066832859171) (lf 14161191059) (lf 14161191059)) (node (lf 8120705081) (lf 1135007172930797622) (lf 8120705081) (lf 8120705081)) (node (lf 1827035) (lf 14965997616) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 8560117993903508357140) (lf 2105567) (lf 2105567))) (node (node (lf 51129237069837) (lf 1117012567442522202) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557171361) (lf 7896071254737473241142) (lf 106115557171361) (lf 106115557171361)) (node (lf 15503777959) (lf 115461539381316) (lf 15503777959) (lf 15503777959)) (node (lf 3490073) (lf 801734199408476202) (lf 3490073) (lf 3490073)))) (node (node (node (lf 873778601320824964) (lf 3539287) (lf 936846586276347954) (lf 873778601320824964)) (node (lf 100617059377319) (lf 837755296490422296) (lf 100617059377319) (lf 100617059377319)) (node (lf 8781650092016033906830) (lf 122605478772748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028083) (lf 6789203534629336137736) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1171471) (lf 79169333690384) (lf 7248478276) (lf 1171471)) (node (lf 133603213631667) (lf 963862689703706652) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 105014501081126) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 101162317971468) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910035) (lf 138549740404803) (lf 1677910035) (lf 1677910035)) (node (lf 94905178124558541550665754) (lf 1008919577503727694) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 860288695843356722) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 945837292856688660) (lf 8658067553) (lf 8658067553))) (node (node (lf 846764701413228692) (lf 1116971880478343184) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 178125514752004) (lf 7896134310629814681664) (lf 178125514752004) (lf 178125514752004)) (node (lf 8255283307) (lf 122608834773062) (lf 8255283307) (lf 8255283307)) (node (lf 3309863) (lf 97863783039024) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764917767) (lf 3514795) (lf 1044936275599589432) (lf 4764917767)) (node (lf 101716168335497) (lf 136350717116440) (lf 101716168335497) (lf 101716168335497)) (node (lf 12470512453668972421186) (lf 108858027065356) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986798647) (lf 7305757404690416893960) (lf 7986798647) (lf 7986798647))) (node (node (lf 7600842263877932630150) (lf 11274838040) (lf 120953527566424) (lf 7600842263877932630150)) (node (lf 7852204053) (lf 8264961085922410414108) (lf 7852204053) (lf 7852204053)) (node (lf 68725987057755) (lf 860285396771553322) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419804) (lf 127550597431308) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 48930482233365) (lf 1116999921649516590) (lf 48930482233365) (lf 48930482233365)) (node (lf 8389107771) (lf 8264961095818015064110) (lf 8389107771) (lf 8389107771)) (node (lf 1990887) (lf 105015709040696) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 91265371078694) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572614215221262) (lf 927833891879370768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023044231) (lf 8265123242996786741326) (lf 127008023044231) (lf 127008023044231)) (node (lf 909419) (lf 1098992666073096272) (lf 909419) (lf 909419)) (node (lf 3375413) (lf 103359999082544) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 891816085010546748) (lf 9739988966106397196292)) (node (lf 12550758539) (lf 864793387331960856) (lf 12550758539) (lf 12550758539)) (node (lf 16443482261) (lf 860278798225293332) (lf 16443482261) (lf 16443482261)) (node (lf 66528306077753) (lf 9003056017858387312648) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 114909770817673) (lf 138551552344088) (lf 114909770817673) (lf 114909770817673)) (node (lf 135802102669479) (lf 9298167905236374257692) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843421) (lf 105015306240048) (lf 1843421) (lf 1843421)) (node (lf 1153060609204125884) (lf 936830091722620948) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6107127827) (lf 1135014320964337722) (lf 6107127827) (lf 6107127827)) (node (lf 1135012671898730652) (lf 8043708253324154880046) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892455) (lf 1004411581171810364) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 936839989206581286) (lf 3195149) (lf 3195149))) (node (node (lf 2214830105) (lf 7084369458605781860368) (lf 2214830105) (lf 2214830105)) (node (lf 15772278987) (lf 12818571312) (lf 15772278987) (lf 15772278987)) (node (lf 7315726385) (lf 666607512983797768) (lf 7315726385) (lf 7315726385)) (node (lf 3408193) (lf 1098987168514752560) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155655) (lf 3293515) (lf 828760195219259442) (lf 155655)) (node (lf 1384581) (lf 8043744265628499492880) (lf 1384581) (lf 1384581)) (node (lf 100949364644900102929465414) (lf 1004411577682149384) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662515) (lf 765686708007419912) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476885643) (lf 3441021) (lf 8560280145480326545468) (lf 11476885643)) (node (lf 4362477615) (lf 1135024762163740696) (lf 4362477615) (lf 4362477615)) (node (lf 1108007568553951382) (lf 122605479493652) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315186360) (lf 127550328537100) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161240211) (lf 105564391079971) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 981886984623177786) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332555800657) (lf 127550328660016) (lf 53332555800657) (lf 53332555800657)) (node (lf 2056415) (lf 7305757411287486660628) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569877) (lf 1135043453861691459) (lf 51131384569877) (lf 51131384569877)) (node (lf 9445602264933595545760) (lf 7896134305132256542774) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121032805) (lf 120952655151172) (lf 8121032805) (lf 8121032805)) (node (lf 3473693) (lf 9002839863767970807850) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 990889781804892210) (lf 4630585349)) (node (lf 127005875314855) (lf 981870486713761816) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436465169) (lf 12818186252) (lf 5436465169) (lf 5436465169)) (node (lf 16980582645) (lf 6936804508817045258248) (lf 16980582645) (lf 16980582645))) (node (node (lf 5301739535) (lf 878297594512916496) (lf 1099005860212703300) (lf 5301739535)) (node (lf 133053390700723) (lf 1134999475544096796) (lf 133053390700723) (lf 133053390700723)) (node (lf 104576584825608357357961242) (lf 1004418176765280294) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 103359999082508) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691175955) (lf 837765192095219747) (lf 3691175955) (lf 3691175955)) (node (lf 138001394393267) (lf 1117010366607327318) (lf 138001394393267) (lf 138001394393267)) (node (lf 942183) (lf 105015306387506) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 1098959680724205588) (lf 8658034753) (lf 8658034753))) (node (node (lf 990895282651873428) (lf 6715317483540607893520) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630279) (lf 9298086860234290741312) (lf 1630279) (lf 1630279)) (node (lf 8255266891) (lf 1098987168514957382) (lf 8255266891) (lf 8255266891)) (node (lf 3244331) (lf 891813885987192880) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208302727) (lf 3228003) (lf 891813888537444408) (lf 11208302727)) (node (lf 15637881001) (lf 864786790262095896) (lf 15637881001) (lf 15637881001)) (node (lf 14698602707) (lf 115455096930316) (lf 14698602707) (lf 14698602707)) (node (lf 16712130775) (lf 8560136001704948105224) (lf 16712130775) (lf 16712130775))) (node (node (lf 44531361898509) (lf 102258473984024) (lf 1099005860212736104) (lf 44531361898509)) (node (lf 1387172460663029780) (lf 8264979100320919928860) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1567320846489067610) (lf 1004406082405629994) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 114852565098911132447113276) (lf 747678907909849108) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 48932092846089) (lf 878307492667850806) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723839311901) (lf 7896044228741662457902) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990851) (lf 936849883938816056) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 1098969576328527910) (lf 3285391) (lf 3285391))) (node (node (lf 1564833) (lf 1116985076229275664) (lf 1564833) (lf 1564833)) (node (lf 15637995657) (lf 9298167932724164952142) (lf 15637995657) (lf 15637995657)) (node (lf 7449731119) (lf 127558314950744) (lf 7449731119) (lf 7449731119)) (node (lf 3359031) (lf 1098981670956531760) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1188963496839159812) (lf 3506545) (lf 103361341325372) (lf 1188963496839159812)) (node (lf 129205167055019) (lf 1116994970222805016) (lf 129205167055019) (lf 129205167055019)) (node (lf 134155184259220) (lf 122605479002132) (lf 134155184259220) (lf 134155184259220)) (node (lf 113643749955258445950943288) (lf 846758097832804364) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 936836693155233928) (lf 783712100156727324) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9076653869361651925158) (lf 864786797241565230) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304989) (lf 101161445556272) (lf 15101304989) (lf 15101304989)) (node (lf 1056863) (lf 81371108605972) (lf 1056863) (lf 1056863))) (node (node (lf 10537361547) (lf 1008913531800387648) (lf 10537361547) (lf 10537361547)) (node (lf 516151) (lf 8043744282121173909550) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 1044940129527726140) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 1044926380263669798) (lf 3326221) (lf 3326221))) (node (node (lf 2214797329) (lf 9297978747454954586128) (lf 2214797329) (lf 2214797329)) (node (lf 15772246155) (lf 74773166129160) (lf 15772246155) (lf 15772246155)) (node (lf 8657903665) (lf 74772696367112) (lf 8657903665) (lf 8657903665)) (node (lf 3522881) (lf 114356457701424) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 846774592386596914) (lf 1138821)) (node (lf 1368103) (lf 8265123208911926280208) (lf 1368103) (lf 1368103)) (node (lf 131405666967751) (lf 122604674023432) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315699) (lf 828737101985349640) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944059559947) (lf 3359103) (lf 9003056046445689634876) (lf 15944059559947)) (node (lf 1466419) (lf 1117015860944044056) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 105014500917286) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615707) (lf 97863783038988) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946329107) (lf 119859855032410) (lf 1946329107) (lf 1946329107)) (node (lf 1116998273120780456) (lf 927847087629516864) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 106390194929471084095537184) (lf 7248273456) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023615) (lf 846758101054357524) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280084) (lf 783705503086870544) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 9298167919530025418806) (lf 565315) (lf 565315)) (node (lf 15638257833) (lf 127558314950724) (lf 15638257833) (lf 15638257833)) (node (lf 3408159) (lf 9003056036550084984874) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000343173) (lf 3244381) (lf 7305757431078695960632) (lf 10000343173)) (node (lf 819750800968704134) (lf 95668786282520) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14027448465) (lf 122607492284428) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 7674674271766769500168) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 927848735286345744) (lf 1098987168515063878) (lf 5301985295)) (node (lf 4094107699) (lf 7600842270470639566876) (lf 4094107699) (lf 4094107699)) (node (lf 138003407855819) (lf 1044940128051331110) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084845) (lf 7248314380) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282159239) (lf 878307492130979886) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029082) (lf 1135026964140097626) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942147) (lf 1004418177570586674) (lf 942147) (lf 942147)) (node (lf 17249050873) (lf 765703199339659302) (lf 17249050873) (lf 17249050873))) (node (node (lf 270351) (lf 8043483056850111528976) (lf 270351) (lf 270351)) (node (lf 12027736550504384708614) (lf 9298122889031309770816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250187) (lf 1099000918181838922) (lf 16846250187) (lf 16846250187)) (node (lf 3408175) (lf 101160975794224) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 8560235107285029503032) (lf 11208417415)) (node (lf 1400875) (lf 1008901980485435416) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 127556167467020) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 1098953083654275080) (lf 16577781975) (lf 16577781975))) (node (node (lf 44531361882121) (lf 113262784528408) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633258023) (lf 9298023790048298139676) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101305051) (lf 1004417077522071594) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719069) (lf 765693306419363860) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 84628054252196339615170568) (lf 1116999922186387510) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 139101174472891) (lf 9297996778346138517550) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852597349) (lf 122607895248952) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 7305739406784581795878) (lf 3350935) (lf 3350935))) (node (node (lf 1564827) (lf 7084333429808762830864) (lf 1564827) (lf 1564827)) (node (lf 127557309087880) (lf 9298140915524447191126) (lf 127557309087880) (lf 127557309087880)) (node (lf 16040911023) (lf 122610311331932) (lf 16040911023) (lf 16040911023)) (node (lf 3522871) (lf 120952453627952) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11342520453) (lf 3252619) (lf 9002902924058358759484) (lf 11342520453)) (node (lf 1433647) (lf 981890277923356696) (lf 1433647) (lf 1433647)) (node (lf 65426915254355) (lf 860290892853379092) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643749955257345633878072) (lf 81371108376588) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3422724115) (lf 927848736091652124) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 1008901985317683246) (lf 1515577) (lf 1515577)) (node (lf 16980353181) (lf 12818350128) (lf 16980353181) (lf 16980353181)) (node (lf 1007679) (lf 801722103438393364) (lf 1007679) (lf 1007679))) (node (node (lf 14698111123) (lf 1008919579315667022) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 8265123225404600696878) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 1099000917242314812) (lf 16040927463) (lf 16040927463)) (node (lf 3490065) (lf 93463052156970) (lf 3490065) (lf 3490065))) (node (node (lf 6509830161) (lf 9297996761853464100880) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 1004393985495842824) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380159482921353264) (lf 6789068426640514777096) (lf 13577380159482921353264) (lf 13577380159482921353264)) (node (lf 3227973) (lf 1098993765584617520) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204359) (lf 3342675) (lf 97863783186482) (lf 1204359)) (node (lf 10847144912193109418018) (lf 9298275985030361579536) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8781650092566125297862) (lf 122604674187272) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727597867123) (lf 74772696662024) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1206973497100812292) (lf 3473791) (lf 1044949469739221060) (lf 1206973497100812292)) (node (lf 7718002739) (lf 819747501627588636) (lf 7718002739) (lf 7718002739)) (node (lf 1549291054346977304) (lf 860288695038050342) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 8255135803) (lf 936849882931986444) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537312403) (lf 136350717116451) (lf 10537312403) (lf 10537312403)) (node (lf 1531963) (lf 1116998271979421760) (lf 1531963) (lf 1531963)) (node (lf 1013431976714698912) (lf 134148203733040) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 9445859000902036996286) (lf 936830092259754004) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914386186389) (lf 927820693310210064) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630403) (lf 8265069188806141919290) (lf 1630403) (lf 1630403)) (node (lf 16712016041) (lf 134153237332036) (lf 16712016041) (lf 16712016041)) (node (lf 3522847) (lf 97861098684464) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1543577607) (lf 3408225) (lf 8560136028093227171896) (lf 1543577607)) (node (lf 1035927981531652230) (lf 113260972589080) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15101206673) (lf 122608163454988) (lf 15101206673) (lf 15101206673)) (node (lf 8121147447) (lf 8560117987306438590472) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892722831) (lf 1116999919636250640) (lf 114356457766992) (lf 13892722831)) (node (lf 7852236851) (lf 9150368772665060474908) (lf 7852236851) (lf 7852236851)) (node (lf 9224371956933029675162) (lf 1098983323579875366) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 127550328864780) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13745439023113) (lf 1008901980485607470) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575931) (lf 6863008546213539004462) (lf 4362575931) (lf 4362575931)) (node (lf 1925349) (lf 122607492759602) (lf 1925349) (lf 1925349)) (node (lf 17249018049) (lf 846767993437683750) (lf 17249018049) (lf 17249018049))) (node (node (lf 778267) (lf 783718703803252752) (lf 778267) (lf 778267)) (node (lf 13893165191) (lf 8043744299713359953998) (lf 13893165191) (lf 13893165191)) (node (lf 8389501035) (lf 990906273606893648) (lf 8389501035) (lf 8389501035)) (node (lf 3522863) (lf 1098979471933243440) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1122313) (lf 3244397) (lf 990893080339775544) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 864791188308672536) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8929206034056095482002) (lf 7248535564) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 1044909887320686600) (lf 2039929) (lf 2039929))) (node (node (lf 82209907429036952849072140) (lf 136347495456792) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 93696104730989123407855638) (lf 8043744272225569259548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832853149) (lf 1044957720505810986) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606975676) (lf 846758097833033748) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1946378259) (lf 963877535123947578) (lf 1946378259) (lf 1946378259)) (node (lf 12953559197) (lf 8265006131814288850990) (lf 12953559197) (lf 12953559197)) (node (lf 7852564549) (lf 1099000916973879352) (lf 7852564549) (lf 7852564549)) (node (lf 3260681) (lf 8560136018197622521894) (lf 3260681) (lf 3260681))) (node (node (lf 1564815) (lf 8264925050528321617936) (lf 1564815) (lf 1564815)) (node (lf 12175328519692063694914) (lf 9298276025712291807322) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449976881) (lf 1099005860212703327) (lf 7449976881) (lf 7449976881)) (node (lf 3506491) (lf 108857557303344) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1006739467) (lf 3449251) (lf 8560226102284798001212) (lf 1006739467)) (node (lf 91277957943850287122137102) (lf 963883575726948376) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 65426781003847) (lf 122605479165972) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956283625) (lf 91266713174028) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5570453523) (lf 1135014318951071772) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558553) (lf 864791195288076342) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 122609103093808) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 828743699860488212) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8043618171440365453450) (lf 1008923977362178134) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96718788228421268288241712) (lf 9298276001523035996206) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040911047) (lf 111063492804676) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 1044928579018031146) (lf 3277077) (lf 3277077))) (node (node (lf 15100813469) (lf 8265006115321614434320) (lf 15100813469) (lf 15100813469)) (node (lf 1704138) (lf 1004400582565707784) (lf 1704138) (lf 1704138)) (node (lf 7852679251) (lf 8559955857719852957704) (lf 7852679251) (lf 7852679251)) (node (lf 3162439) (lf 1044956066809086000) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 134148204101680) (lf 155653)) (node (lf 319523) (lf 8265069165716397735952) (lf 319523) (lf 319523)) (node (lf 61028197556295) (lf 105012487815176) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 6936723444023752441864) (lf 16577896691) (lf 16577896691))) (node (node (lf 5033517067) (lf 3375485) (lf 1044938474623008828) (lf 5033517067)) (node (lf 1071961176664260750) (lf 981902372551442456) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 118211661586583) (lf 122605479329812) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812360888) (lf 114354578391052) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013723795) (lf 100066832965686) (lf 12013723795) (lf 12013723795)) (node (lf 8120639513) (lf 864793394311331898) (lf 8120639513) (lf 8120639513)) (node (lf 1827031) (lf 120959097602096) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 828743702544842772) (lf 2105535) (lf 2105535))) (node (node (lf 18143888187405) (lf 1117015865977405536) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197728441) (lf 8265006136212335362102) (lf 141300197728441) (lf 141300197728441)) (node (lf 9076870068535266164902) (lf 122609640030276) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375389) (lf 9002812842170206535722) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3178841) (lf 945853785531105330) (lf 1089541)) (node (lf 96218610196615) (lf 864776894657298456) (lf 96218610196615) (lf 96218610196615)) (node (lf 1712209) (lf 105014500835340) (lf 1712209) (lf 1712209)) (node (lf 16712114419) (lf 6936777487219280986120) (lf 16712114419) (lf 16712114419))) (node (node (lf 1140973579) (lf 107212047581200) (lf 1044956066809086020) (lf 1140973579)) (node (lf 133602945163411) (lf 981877088213221404) (lf 133602945163411) (lf 133602945163411)) (node (lf 67626206978131) (lf 122606687125542) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846315739) (lf 1098979471933243404) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677910023) (lf 138551552704636) (lf 1677910023) (lf 1677910023)) (node (lf 94905178124558541550600218) (lf 1117005968560816206) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876645) (lf 1004403883919212594) (lf 876645) (lf 876645)) (node (lf 8658067521) (lf 990873288056700948) (lf 8658067521) (lf 8658067521))) (node (node (lf 990879889489084564) (lf 1134986279256260624) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1459221259480481796) (lf 8043708263219759530048) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742795) (lf 1004423676470984774) (lf 7315742795) (lf 7315742795)) (node (lf 3326247) (lf 1098976173398310960) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 101162318069816) (lf 4765048839)) (node (lf 128105521160359) (lf 138549740404760) (lf 128105521160359) (lf 128105521160359)) (node (lf 12470404365078690807826) (lf 122608834625548) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986667575) (lf 7674692286165279014920) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 13087604760) (lf 127550597431384) (lf 1187857)) (node (lf 7852236821) (lf 9150404801462079504412) (lf 7852236821) (lf 7852236821)) (node (lf 53332555816989) (lf 1004400584847409194) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419772) (lf 1099005860212703244) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 31337759285257) (lf 1135002771930857507) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860061) (lf 9150404811357684154414) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 122607895085112) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 990883183661023270) (lf 3195139) (lf 3195139))) (node (node (lf 1319067) (lf 963862688898400272) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 9150566958536455831630) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909415) (lf 1044957723190165586) (lf 909415) (lf 909415)) (node (lf 3391797) (lf 990895278289027120) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1188959098322862084) (lf 3441009) (lf 945859281344299068) (lf 1188959098322862084)) (node (lf 15772115115) (lf 963872580610506776) (lf 15772115115) (lf 15772115115)) (node (lf 16376365266) (lf 1004393986301149204) (lf 16376365266) (lf 16376365266)) (node (lf 66528305946681) (lf 1098953083654602760) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 87970662170760) (lf 92369446002716) (lf 87970662170760) (lf 87970662170760)) (node (lf 100617327796375) (lf 9298275991627431346204) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980386013) (lf 122607492284464) (lf 16980386013) (lf 16980386013)) (node (lf 1056891) (lf 81369766428692) (lf 1056891) (lf 1056891))) (node (node (lf 3959644171) (lf 927848738507571264) (lf 3959644171) (lf 3959644171)) (node (lf 1564735) (lf 8265069182209072152622) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 1004413780195098684) (lf 7449944167) (lf 7449944167)) (node (lf 3244301) (lf 1044926379995103270) (lf 3244301) (lf 3244301))) (node (node (lf 2214830097) (lf 8043600150440423374864) (lf 2214830097) (lf 2214830097)) (node (lf 13893197963) (lf 105015709261880) (lf 13893197963) (lf 13893197963)) (node (lf 8657936465) (lf 74770012012552) (lf 8657936465) (lf 8657936465)) (node (lf 3440961) (lf 111056580591664) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3359055) (lf 9002839868166017318962) (lf 155659)) (node (lf 1876137) (lf 8265105194513416765456) (lf 1876137) (lf 1876137)) (node (lf 100949364644900102929465358) (lf 1004413776705437704) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880275) (lf 8560054936911655288840) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624369291) (lf 3473789) (lf 990895279363031100) (lf 13624369291)) (node (lf 3288719377) (lf 1008926169741606936) (lf 3288719377) (lf 3288719377)) (node (lf 1108007568553853078) (lf 1099000914557960212) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410180968632) (lf 7248150540) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14161436819) (lf 105564391104576) (lf 14161436819) (lf 14161436819)) (node (lf 136901614297257) (lf 1008908582387449914) (lf 136901614297257) (lf 136901614297257)) (node (lf 70925010313305) (lf 127556167467056) (lf 70925010313305) (lf 70925010313305)) (node (lf 2056383) (lf 7748479269057321205780) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569869) (lf 1135043458626453624) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231151776) (lf 8265069186607118663734) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1621361843598311524) (lf 122610311200836) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3490077) (lf 93465736675370) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 9003056040948131495986) (lf 1409392645)) (node (lf 100617059360903) (lf 1008892084880637976) (lf 100617059360903) (lf 100617059360903)) (node (lf 6510223377) (lf 14965669900) (lf 6510223377) (lf 6510223377)) (node (lf 16712114405) (lf 828737102790721544) (lf 16712114405) (lf 16712114405))) (node (node (lf 3154239499) (lf 878301992559493136) (lf 134148204101700) (lf 3154239499)) (node (lf 133053122240658) (lf 6715398554930970476572) (lf 133053122240658) (lf 133053122240658)) (node (lf 104576584825608357357895706) (lf 122606687289382) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 1044938474622779404) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838921751) (lf 837765192699297838) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 1135024765116842070) (lf 102816351084699) (lf 102816351084699)) (node (lf 843843) (lf 122607492431922) (lf 843843) (lf 843843)) (node (lf 1056865) (lf 1044916484659019796) (lf 1056865) (lf 1056865))) (node (node (lf 990895282853224596) (lf 6862891436130552741904) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12027736550504854511682) (lf 8043744292016778559552) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181262891) (lf 1099000917913403462) (lf 7181262891) (lf 7181262891)) (node (lf 3309867) (lf 909828284765110320) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355786375) (lf 3309923) (lf 936849883469054008) (lf 13355786375)) (node (lf 15637749897) (lf 927837185984806936) (lf 15637749897) (lf 15637749897)) (node (lf 16309215443) (lf 6376062988) (lf 16309215443) (lf 16309215443)) (node (lf 16712130743) (lf 846751503984590856) (lf 16712130743) (lf 16712130743))) (node (node (lf 26939175854089) (lf 102259078152216) (lf 26939175854089) (lf 26939175854089)) (node (lf 1387172460931514388) (lf 9150422815860589019164) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 1567305453124927516) (lf 105014769516586) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 114852675792886373586534460) (lf 747678909252026388) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 84626873552489231146975240) (lf 927848737836482614) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389107741) (lf 8043618181331607306286) (lf 8389107741) (lf 8389107741)) (node (lf 1089999768121016514) (lf 1004417078461595704) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3293443) (lf 6789203551122010554406) (lf 3293443) (lf 3293443))) (node (node (lf 1826977) (lf 1134999474738790416) (lf 1826977) (lf 1826977)) (node (lf 15638077577) (lf 9298276019115222040654) (lf 15638077577) (lf 15638077577)) (node (lf 16040943823) (lf 7248535640) (lf 16040943823) (lf 16040943823)) (node (lf 3408183) (lf 108856349327408) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9731907719) (lf 3539313) (lf 7453376421863937851452) (lf 9731907719)) (node (lf 1053944579064422538) (lf 1135009369000722456) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16376365204) (lf 1004400583371014164) (lf 16376365204) (lf 16376365204)) (node (lf 113643749955258445950812216) (lf 936830091722391564) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 114359947894920) (lf 878301993364799516) (lf 114359947894920) (lf 114359947894920)) (node (lf 9076653869361651925142) (lf 927837192024866862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218653) (lf 122607894986800) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007735) (lf 1098959680723877908) (lf 1007735) (lf 1007735))) (node (node (lf 12550643867) (lf 1116999922857476160) (lf 12550643867) (lf 12550643867)) (node (lf 516143) (lf 8265105211006091182126) (lf 516143) (lf 516143)) (node (lf 7449927719) (lf 1044957721713770556) (lf 7449927719) (lf 7449927719)) (node (lf 3375377) (lf 1098969576329019430) (lf 3375377) (lf 3375377))) (node (node (lf 4362346521) (lf 7084387473004291375120) (lf 4362346521) (lf 4362346521)) (node (lf 129207314800843) (lf 122604673400840) (lf 129207314800843) (lf 129207314800843)) (node (lf 7047094321) (lf 1044909887320064008) (lf 7047094321) (lf 7047094321)) (node (lf 3547567) (lf 1098992666072973360) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3162451) (lf 8560136024794692288562) (lf 1204357)) (node (lf 30239724199943) (lf 9298140877041540218896) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912858267791) (lf 1004423672310235144) (lf 114912858267791) (lf 114912858267791)) (node (lf 16309182643) (lf 846751500763267080) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944059559941) (lf 3383707) (lf 1098981670956924988) (lf 15944059559941)) (node (lf 3959873587) (lf 1135030259721961496) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882073) (lf 122606686961702) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615675) (lf 1098976173398310924) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946361877) (lf 123156577386531) (lf 1946361877) (lf 1946361877)) (node (lf 136352328261814) (lf 963875884648546368) (lf 136352328261814) (lf 136352328261814)) (node (lf 106390194929471084095471648) (lf 12818677808) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1958111) (lf 9002857866071852417044) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280076) (lf 819734300642705424) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 9298276005921082507318) (lf 581699) (lf 581699)) (node (lf 16712016101) (lf 12818677828) (lf 16712016101) (lf 16712016101)) (node (lf 3440927) (lf 1098971775352274986) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122437) (lf 3277149) (lf 7748479288848530505784) (lf 1122437)) (node (lf 1035927981531660455) (lf 100066832859160) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 15101206735) (lf 105015708942348) (lf 15101206735) (lf 15101206735)) (node (lf 8121147507) (lf 7748461248061741924360) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731956875) (lf 963877532305375248) (lf 1044946171204403274) (lf 9731956875)) (node (lf 3825623061) (lf 7895990175650529263644) (lf 3825623061) (lf 3825623061)) (node (lf 120410684874907) (lf 1044957720237375526) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732019293) (lf 1044949469739221004) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14429642887) (lf 927848737299611694) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150619963546) (lf 1117015864165466208) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942115) (lf 122607492595762) (lf 942115) (lf 942115)) (node (lf 17249050849) (lf 765703203366191142) (lf 17249050849) (lf 17249050849))) (node (node (lf 778273) (lf 8264843985735028801552) (lf 778273) (lf 778273)) (node (lf 98531217821735768159698950) (lf 9150593972437638709312) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250155) (lf 945870277333106768) (lf 16846250155) (lf 16846250155)) (node (lf 3440943) (lf 990893079265738800) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 945857084065988664) (lf 13355901063)) (node (lf 58827831894059) (lf 1116988373152940056) (lf 58827831894059) (lf 58827831894059)) (node (lf 16309182611) (lf 127550328922124) (lf 16309182611) (lf 16309182611)) (node (lf 16577781943) (lf 909801898767892488) (lf 16577781943) (lf 16577781943))) (node (node (lf 44533509398541) (lf 117660831105048) (lf 44533509398541) (lf 44533509398541)) (node (lf 65424633159703) (lf 7896134290838605381660) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305051) (lf 122606955724842) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719037) (lf 765693307761541140) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 84628054252200188107210760) (lf 1135014320695902262) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107357) (lf 7600923345159537033262) (lf 12685107357) (lf 12685107357)) (node (lf 7047258181) (lf 1044957721445335096) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 8560118003799113007142) (lf 3178761) (lf 3178761))) (node (node (lf 1826971) (lf 7600842263873569800208) (lf 1826971) (lf 1826971)) (node (lf 15570878600) (lf 9298167937122211463254) (lf 15570878600) (lf 15570878600)) (node (lf 16040714415) (lf 127556167499880) (lf 16040714415) (lf 16040714415)) (node (lf 3359035) (lf 127550328700976) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11342585993) (lf 3375481) (lf 7748542341442337062972) (lf 11342585993)) (node (lf 26941189349415) (lf 1008911876090232856) (lf 26941189349415) (lf 26941189349415)) (node (lf 48934106587159) (lf 1004406080929234964) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775554793) (lf 1098959680723648524) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5570207763) (lf 963877533110681628) (lf 5570207763) (lf 5570207763)) (node (lf 4362543159) (lf 1116988376374771758) (lf 4362543159) (lf 4362543159)) (node (lf 16980353181) (lf 6375899184) (lf 16980353181) (lf 16980353181)) (node (lf 974959) (lf 801722104780570644) (lf 974959) (lf 974959))) (node (node (lf 12550627467) (lf 1117005970372755534) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 9150566940944269787182) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 108864469516356) (lf 16577798375) (lf 16577798375)) (node (lf 3522833) (lf 909820588183650346) (lf 3522833) (lf 3522833))) (node (node (lf 6510092321) (lf 7600923328666862616592) (lf 6510092321) (lf 6510092321)) (node (lf 14832771275) (lf 105012487651336) (lf 14832771275) (lf 14832771275)) (node (lf 13577380159482652917808) (lf 6936642379230459625480) (lf 13577380159482652917808) (lf 13577380159482652917808)) (node (lf 3260741) (lf 127550328864816) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1098976173398458418) (lf 1597575)) (node (lf 10847144907794593103878) (lf 92369445945368) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8191291231262545068174) (lf 1098953083654496264) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867109) (lf 1044909887320358920) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1206980094371930122) (lf 3506559) (lf 114356457701444) (lf 1206980094371930122)) (node (lf 63225878437907) (lf 837761900137103388) (lf 63225878437907) (lf 63225878437907)) (node (lf 1549304248486510616) (lf 1004403883113906214) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16980599027) (lf 101160975794188) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537312389) (lf 136350717116483) (lf 10537312389) (lf 10537312389)) (node (lf 67623924949035) (lf 1135012670488936512) (lf 67623924949035) (lf 67623924949035)) (node (lf 1153045214564941984) (lf 134153237332016) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105473) (lf 8560226080294565445652) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230805) (lf 963849490866044944) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663171) (lf 9150566947541339553850) (lf 1663171) (lf 1663171)) (node (lf 1117020816129425576) (lf 134148203995204) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162407) (lf 936846584397054000) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 846777892263657528) (lf 2617319431)) (node (lf 12416524455) (lf 117659019165720) (lf 12416524455) (lf 12416524455)) (node (lf 15101206673) (lf 12818350092) (lf 15101206673) (lf 15101206673)) (node (lf 7986896983) (lf 828737105475076104) (lf 7986896983) (lf 7986896983))) (node (node (lf 11745222795) (lf 1135014318145765392) (lf 1044949470007853136) (lf 11745222795)) (node (lf 7852154901) (lf 9297942725255005323292) (lf 7852154901) (lf 7852154901)) (node (lf 9224371956933029609626) (lf 1099000915765919782) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 7248478220) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 48929945346069) (lf 1008913530592428078) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738222026781) (lf 7084369475098456277038) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 1099000916571226162) (lf 1990885) (lf 1990885)) (node (lf 17248821441) (lf 91264028901414) (lf 17248821441) (lf 17248821441))) (node (node (lf 188431) (lf 819747500822282256) (lf 188431) (lf 188431)) (node (lf 15503909063) (lf 8265105228598277226574) (lf 15503909063) (lf 15503909063)) (node (lf 8389501029) (lf 1044949469739343952) (lf 8389501029) (lf 8389501029)) (node (lf 3211569) (lf 103358656905264) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13745036271623) (lf 3309933) (lf 1044936275868319800) (lf 13745036271623)) (node (lf 12550791339) (lf 1008906378532012056) (lf 12550791339) (lf 12550791339)) (node (lf 16443482323) (lf 14966161420) (lf 16443482323) (lf 16443482323)) (node (lf 66528440393833) (lf 74774039166984) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 82209907429036952849072136) (lf 136352529055768) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93696104730989123407757334) (lf 8265105201110486532124) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353243) (lf 122606955888682) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345000124) (lf 81368424251412) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3959660571) (lf 981891933633462330) (lf 3959660571) (lf 3959660571)) (node (lf 16980123837) (lf 9150449847353957941294) (lf 16980123837) (lf 16980123837)) (node (lf 16443580645) (lf 105015977476156) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 846767996659007526) (lf 3293449) (lf 3293449))) (node (node (lf 1826959) (lf 9150368766067990708240) (lf 1826959) (lf 1826959)) (node (lf 12175328513094792527882) (lf 9298276029010826690656) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449944113) (lf 1099005867393450088) (lf 7449944113) (lf 7449944113)) (node (lf 3522875) (lf 990900775847247920) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1812045835) (lf 3506553) (lf 936852083834486844) (lf 1812045835)) (node (lf 96218744414351) (lf 981897974504865816) (lf 96218744414351) (lf 96218744414351)) (node (lf 47834326425623) (lf 1004411578487455764) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956283577) (lf 97859890708492) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10134659219) (lf 95668786282531) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 963870387090407478) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 114354578513968) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 7305739396888977145876) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 1117010368419266646) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 7084387493895012302902) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 122609103093828) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 93465736511530) (lf 3326229) (lf 3326229))) (node (node (lf 12953329809) (lf 9150449830861283524624) (lf 12953329809) (lf 12953329809)) (node (lf 14765654218) (lf 828737102455177224) (lf 14765654218) (lf 14765654218)) (node (lf 7852679219) (lf 666607518889443336) (lf 7852679219) (lf 7852679219)) (node (lf 3211591) (lf 120953527566384) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 6936804531906789441586) (lf 286725)) (node (lf 352291) (lf 9150512881256066826256) (lf 352291) (lf 352291)) (node (lf 43435743043599) (lf 74773166587912) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846332147) (lf 747672312182259720) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476787339) (lf 3391869) (lf 103361341489212) (lf 11476787339)) (node (lf 1071961176664227982) (lf 1008923970718318616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553951430) (lf 1004423673115541524) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284664) (lf 5905973260) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161207443) (lf 102265856147491) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023577) (lf 927843789094633530) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827023) (lf 120952655151152) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 9002839851673342902292) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 1135030264486920288) (lf 33537050976269) (lf 33537050976269)) (node (lf 869299194305118368) (lf 9150449851752004452406) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1908841) (lf 6376063044) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 828755794488393770) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3211609) (lf 97863783350322) (lf 872488965)) (node (lf 127005338443943) (lf 927827290380009496) (lf 127005338443943) (lf 127005338443943)) (node (lf 6510223439) (lf 91265840758796) (lf 6510223439) (lf 6510223439)) (node (lf 16980549875) (lf 801715507710803976) (lf 16980549875) (lf 16980549875))) (node (node (lf 1140973575) (lf 878287698908119056) (lf 120953527566404) (lf 1140973575)) (node (lf 133603213598867) (lf 1008898685977493532) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278171) (lf 1004411579695415334) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846315707) (lf 891816085010481164) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691192343) (lf 819750793317302307) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648939) (lf 1135020367070330958) (lf 103916399648939) (lf 103916399648939)) (node (lf 942181) (lf 860290894866645042) (lf 942181) (lf 942181)) (node (lf 1056889) (lf 1044916484390453268) (lf 1056889) (lf 1056889))) (node (node (lf 8117414157133615939732) (lf 756690508969115664) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1459221259480481796) (lf 8265069192104676802624) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742763) (lf 1044957722384859206) (lf 7315742763) (lf 7315742763)) (node (lf 3162411) (lf 846777889042399280) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9597689991) (lf 3162467) (lf 891813887195267128) (lf 9597689991)) (node (lf 128104447402121) (lf 819750793317302296) (lf 128104447402121) (lf 128104447402121)) (node (lf 12470512451469747699730) (lf 111057050353676) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130803) (lf 7748479262460251439112) (lf 16712130803) (lf 16712130803))) (node (node (lf 9346855575561) (lf 107214061027352) (lf 1099005860212703320) (lf 9346855575561)) (node (lf 1387172460931514418) (lf 9297978754052024352796) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 68725718605853) (lf 860288695306485802) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 134148204101644) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 48929945329673) (lf 1135014320159031342) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575901) (lf 9297978763947629002798) (lf 4362575901) (lf 4362575901)) (node (lf 1990891) (lf 1004411580903374904) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 1044926379994775590) (lf 3219847) (lf 3219847))) (node (node (lf 1319063) (lf 981877087407915024) (lf 1319063) (lf 1319063)) (node (lf 15638077639) (lf 9298140911126400680014) (lf 15638077639) (lf 15638077639)) (node (lf 909391) (lf 1099000918718709842) (lf 909391) (lf 909391)) (node (lf 3424565) (lf 1044938474622779440) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1188963496369373188) (lf 3457393) (lf 990895278289092668) (lf 1188963496369373188)) (node (lf 15771984011) (lf 981886979388424216) (lf 15771984011) (lf 15771984011)) (node (lf 14765670548) (lf 1004396185324437524) (lf 14765670548) (lf 14765670548)) (node (lf 66527500640313) (lf 81367081844748) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 114358941237384) (lf 92369446264860) (lf 114358941237384) (lf 114358941237384)) (node (lf 135801968418983) (lf 819750800967778350) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101304989) (lf 101159298072624) (lf 15101304989) (lf 15101304989)) (node (lf 1056887) (lf 990873288056373268) (lf 1056887) (lf 1056887))) (node (node (lf 6107389979) (lf 963877535526600768) (lf 6107389979) (lf 6107389979)) (node (lf 532543) (lf 9150512897748741242926) (lf 532543) (lf 532543)) (node (lf 7986815079) (lf 1004418178241675324) (lf 7986815079) (lf 7986815079)) (node (lf 3260685) (lf 91266713583654) (lf 3260685) (lf 3260685))) (node (node (lf 4362346525) (lf 8264961079325340647440) (lf 4362346525) (lf 4362346525)) (node (lf 15772377291) (lf 127558314950719) (lf 15772377291) (lf 15772377291)) (node (lf 8657936433) (lf 828737101985054728) (lf 8657936433) (lf 8657936433)) (node (lf 3473729) (lf 114355115524144) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 7305757427780161077298) (lf 77978150488493595035746308)) (node (lf 1876101) (lf 9150548910053085855760) (lf 1876101) (lf 1876101)) (node (lf 100949364644900102929432590) (lf 936823495659749384) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 765686710691774472) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624500363) (lf 3506557) (lf 9003002003250161090620) (lf 13624500363)) (node (lf 4362477585) (lf 1117012562409111576) (lf 4362477585) (lf 4362477585)) (node (lf 9076798001593970114710) (lf 860280998456541222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 134148203610124) (lf 2056315) (lf 2056315))) (node (node (lf 7748434236364146507923) (lf 113262785265742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184553) (lf 1116994973444538426) (lf 136902151184553) (lf 136902151184553)) (node (lf 53332555800609) (lf 127550328922160) (lf 53332555800609) (lf 53332555800609)) (node (lf 2023663) (lf 846758099712180244) (lf 2023663) (lf 2023663))) (node (node (lf 85835946946058649289785356) (lf 702640708586242064) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1153027620231119008) (lf 8265123229802647207990) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16712016103) (lf 127556167467076) (lf 16712016103) (lf 16712016103)) (node (lf 3522845) (lf 8560226092389193351210) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 1098976173398786098) (lf 4630618117)) (node (lf 127005875364007) (lf 1116978477548142616) (lf 127005875364007) (lf 127005875364007)) (node (lf 1712335) (lf 105015306240012) (lf 1712335) (lf 1712335)) (node (lf 16980549861) (lf 7305739390291907379208) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301723147) (lf 878304191582781456) (lf 1044943972181147718) (lf 5301723147)) (node (lf 133053390676114) (lf 6862972507520915324956) (lf 133053390676114) (lf 133053390676114)) (node (lf 121510733439179) (lf 990896932522786854) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 103361341259788) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159251) (lf 864786790262095907) (lf 12282159251) (lf 12282159251)) (node (lf 7010609527555859234970) (lf 1008926174573494362) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843811) (lf 1004411580500721714) (lf 843811) (lf 843811)) (node (lf 1056833) (lf 9003056024455457079316) (lf 1056833) (lf 1056833))) (node (node (lf 270363) (lf 7084252365015470014480) (lf 270363) (lf 270363)) (node (lf 12027664488512300269574) (lf 8265105220901695832128) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943819) (lf 1044946177043005514) (lf 16040943819) (lf 16040943819)) (node (lf 3326251) (lf 936849882931986480) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 8560226100085774745656) (lf 11208351879)) (node (lf 128105521160329) (lf 963865983540641816) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430134419) (lf 120952655151116) (lf 14430134419) (lf 14430134419)) (node (lf 16577880279) (lf 9002857859474782650376) (lf 16577880279) (lf 16577880279))) (node (node (lf 18143082815497) (lf 107214866432024) (lf 18143082815497) (lf 18143082815497)) (node (lf 1499191) (lf 9297996768450533867548) (lf 1499191) (lf 1499191)) (node (lf 1567320846287716380) (lf 122606955561002) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 139105067245789) (lf 765693303735009300) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 84628054144109948558278664) (lf 963877534855512118) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12953559227) (lf 8264979110216524578862) (lf 12953559227) (lf 12953559227)) (node (lf 1876069) (lf 1004418177973239864) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 9002812839971183280166) (lf 3318163) (lf 3318163))) (node (node (lf 1269911) (lf 6715398548333900709904) (lf 1269911) (lf 1269911)) (node (lf 15570960582) (lf 8265123247394833252438) (lf 15570960582) (lf 15570960582)) (node (lf 16040943791) (lf 14966161496) (lf 16040943791) (lf 16040943791)) (node (lf 3424567) (lf 114354578554928) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11342520455) (lf 3277173) (lf 8117459208518689669180) (lf 11342520455)) (node (lf 1548459) (lf 927847081589604376) (lf 1548459) (lf 1548459)) (node (lf 1761367) (lf 860288693830090772) (lf 1761367) (lf 1761367)) (node (lf 113643491687329514818043960) (lf 81369766199308) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1204243) (lf 878304192388087836) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 963865989043896366) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2072797) (lf 105015977410608) (lf 2072797) (lf 2072797)) (node (lf 1007727) (lf 6789203541226405904404) (lf 1007727) (lf 1007727))) (node (node (lf 14698127515) (lf 1135014321366990912) (lf 14698127515) (lf 14698127515)) (node (lf 1581247) (lf 9150548926545760272430) (lf 1581247) (lf 1581247)) (node (lf 7986798631) (lf 122608163848252) (lf 7986798631) (lf 7986798631)) (node (lf 3408145) (lf 801734195516145706) (lf 3408145) (lf 3408145))) (node (node (lf 6509830169) (lf 8264979093723850162192) (lf 6509830169) (lf 6509830169)) (node (lf 120410416439435) (lf 1004384089891045384) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380159482921549904) (lf 74774038544392) (lf 13577380159482921549904) (lf 13577380159482921549904)) (node (lf 3178821) (lf 115454627168304) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3195219) (lf 846774593728774194) (lf 1597573)) (node (lf 56628540203047) (lf 9150593946049359642640) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405532717255) (lf 1044957718224109576) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224480056519836713138) (lf 74771354484744) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887580933094851559428) (lf 3408255) (lf 108858899480644) (lf 9887580933094851559428)) (node (lf 3691405331) (lf 1135043453861691416) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769369) (lf 860285396503117862) (lf 66526963769369) (lf 66526963769369)) (node (lf 8255332443) (lf 846777889042399244) (lf 8255332443) (lf 8255332443))) (node (node (lf 1677893637) (lf 123156577386563) (lf 1677893637) (lf 1677893637)) (node (lf 136351858475176) (lf 981890283158061120) (lf 136351858475176) (lf 136351858475176)) (node (lf 106390194929471083827036192) (lf 7248535600) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1958079) (lf 81371108769812) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663780156267462668) (lf 837748699420622864) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 614467) (lf 9150449853951027707962) (lf 614467) (lf 614467)) (node (lf 136904835899561) (lf 7248535620) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473695) (lf 828760191729549360) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1220741) (lf 3318163) (lf 846777890921480248) (lf 1220741)) (node (lf 1035923583082487942) (lf 102265856147480) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1843409) (lf 101161445556236) (lf 1843409) (lf 1843409)) (node (lf 8121147495) (lf 828737104132898824) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731956871) (lf 981891930814890000) (lf 111057922883658) (lf 9731956871)) (node (lf 7852204083) (lf 8043564128240474112028) (lf 7852204083) (lf 7852204083)) (node (lf 9224371956933029675210) (lf 105014501408806) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889558125) (lf 114356457701388) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429905047) (lf 963877534318641198) (lf 14429905047) (lf 14429905047)) (node (lf 9224227823600260169882) (lf 1135030262674980960) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 1044957721042681906) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050817) (lf 801731996492890150) (lf 17249050817) (lf 17249050817))) (node (node (lf 221207) (lf 9150287701274697891856) (lf 221207) (lf 221207)) (node (lf 14430101703) (lf 9298167925027583557696) (lf 14430101703) (lf 14430101703)) (node (lf 15772246187) (lf 1004418179583852624) (lf 15772246187) (lf 15772246187)) (node (lf 3457327) (lf 1044936275599491120) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3342697) (lf 1044936275599753272) (lf 13356032135)) (node (lf 10994736874783047434250) (lf 1135002771930857496) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410953375891) (lf 127558314950668) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 936823495189987336) (lf 16577650871) (lf 16577650871))) (node (node (lf 44533509398537) (lf 119859854393368) (lf 44533509398537) (lf 44533509398537)) (node (lf 93694038668630720082395158) (lf 8043708243428550230044) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810651) (lf 1004423674591936554) (lf 1810651) (lf 1810651)) (node (lf 139104664395965) (lf 801722100888240148) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 84628054252200188107194376) (lf 878307492936286266) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091067) (lf 7896071250339426730030) (lf 16980091067) (lf 16980091067)) (node (lf 7852630117) (lf 105015709368376) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 828753598149492774) (lf 3211529) (lf 3211529))) (node (node (lf 1237135) (lf 7895990169053459496976) (lf 1237135) (lf 1237135)) (node (lf 15570960520) (lf 9298276023513268551766) (lf 15570960520) (lf 15570960520)) (node (lf 1076488969238724782) (lf 127550597431391) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3391803) (lf 7248314416) (lf 3391803) (lf 3391803)))) (node (node (node (lf 756683911430455428) (lf 3408249) (lf 8117477222917199183932) (lf 756683911430455428)) (node (lf 61026049810471) (lf 1116998268757737496) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426915254343) (lf 105013293121556) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775554745) (lf 91262686642188) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3422773267) (lf 1008913529384468508) (lf 3422773267) (lf 3422773267)) (node (lf 3825655833) (lf 1135002774884286510) (lf 3825655833) (lf 3825655833)) (node (lf 1826911) (lf 14965833776) (lf 1826911) (lf 1826911)) (node (lf 974943) (lf 9002812830075578630164) (lf 974943) (lf 974943))) (node (node (lf 14698111115) (lf 1135020368882270286) (lf 14698111115) (lf 14698111115)) (node (lf 1581121) (lf 9150593962542034059310) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 108858027065412) (lf 15638257863) (lf 15638257863)) (node (lf 3178773) (lf 936842186350526506) (lf 3178773) (lf 3178773))) (node (node (lf 10805813393) (lf 7896071233846752313360) (lf 10805813393) (lf 10805813393)) (node (lf 14765654218) (lf 122604673695752) (lf 14765654218) (lf 14765654218)) (node (lf 1990771) (lf 666607516205088776) (lf 1990771) (lf 1990771)) (node (lf 3293509) (lf 7248478256) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 891810590002561074) (lf 1204363)) (node (lf 10847144912192639614982) (lf 783712100156669976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8781650092566125297806) (lf 1099000913752653832) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389599349) (lf 74774038839304) (lf 8389599349) (lf 8389599349))) (node (node (lf 1206980094170578948) (lf 3539327) (lf 115455969345604) (lf 1206980094170578948)) (node (lf 92487031319406406267060242) (lf 864783497901375516) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1549304248956297240) (lf 860290894061338662) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16980599019) (lf 990893079265738764) (lf 16980599019) (lf 16980599019))) (node (node (lf 85771907383428) (lf 136352529449080) (lf 85771907383428) (lf 85771907383428)) (node (lf 94902964506261946789871642) (lf 963883581229940814) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9445746397716005126304) (lf 134148203995184) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8658067577) (lf 936830093601931284) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914654638229) (lf 981863889643962384) (lf 103914654638229) (lf 103914654638229)) (node (lf 1728707) (lf 9298167921729048674362) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 134155384815684) (lf 1925227) (lf 1925227)) (node (lf 3211559) (lf 97862440861744) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 9002857885863061717048) (lf 4764803079)) (node (lf 11342766217) (lf 119858042454040) (lf 11342766217) (lf 11342766217)) (node (lf 1728595) (lf 6375899148) (lf 1728595) (lf 1728595)) (node (lf 7986896951) (lf 9002839845076273135624) (lf 7986896951) (lf 7986896951))) (node (node (lf 11745222791) (lf 107212852920344) (lf 9003056057440805912656) (lf 11745222791)) (node (lf 4094107669) (lf 6863008536317934354460) (lf 4094107669) (lf 4094107669)) (node (lf 9224371956382669815962) (lf 105014769352746) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 1044956066809085964) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 48929945346057) (lf 1116988373152940067) (lf 48929945346057) (lf 48929945346057)) (node (lf 68723839311931) (lf 7600878309163263246382) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 860290895269298232) (lf 1876163) (lf 1876163)) (node (lf 1157563659344150720) (lf 891803990382477350) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 778263) (lf 837761899331797008) (lf 778263) (lf 778263)) (node (lf 14430036103) (lf 9150548944137946316878) (lf 14430036103) (lf 14430036103)) (node (lf 1639378441399517284) (lf 1044957723055947856) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3326257) (lf 891816085010481200) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13745036271621) (lf 3342701) (lf 9003056044246666379320) (lf 13745036271621)) (node (lf 11745452171) (lf 1116992771199516696) (lf 11745452171) (lf 11745452171)) (node (lf 14832787605) (lf 134148203995148) (lf 14832787605) (lf 14832787605)) (node (lf 66528440295513) (lf 990866692060708872) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 82209907429036952849055752) (lf 138546786885656) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 101717107957927) (lf 9150566931048665137180) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 1099000916034355242) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606779068) (lf 891794094777827348) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6107144219) (lf 1008913531397734458) (lf 6107144219) (lf 6107144219)) (node (lf 139101174472861) (lf 9298023799943902789678) (lf 139101174472861) (lf 139101174472861)) (node (lf 1908965) (lf 122608163520572) (lf 1908965) (lf 1908965)) (node (lf 3326217) (lf 91266713419814) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627507527822) (lf 9297942718657935556624) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328519691862294538) (lf 122604673818632) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8657936489) (lf 134148204101727) (lf 8657936489) (lf 8657936489)) (node (lf 3350935) (lf 1044943972181000240) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2885787659) (lf 3539321) (lf 8560235109484052758588) (lf 2885787659)) (node (lf 131403384971431) (lf 1008919572671741976) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215151126) (lf 1004413777510744084) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641238713) (lf 101158828245004) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10403094675) (lf 95668786454574) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136281) (lf 1008906383364194358) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 122609640030256) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 7674674278363839266836) (lf 2105591) (lf 2105591))) (node (node (lf 15944730714125) (lf 1135024766928781398) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788228421268288176160) (lf 9150422830154240180278) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16577781959) (lf 114355585286212) (lf 16577781959) (lf 16577781959)) (node (lf 3375385) (lf 1098971775351783466) (lf 3375385) (lf 3375385))) (node (node (lf 15100813457) (lf 9298023783451228373008) (lf 15100813457) (lf 15100813457)) (node (lf 1802442) (lf 860288693024784392) (lf 1802442) (lf 1802442)) (node (lf 7986896979) (lf 9002677715489687502856) (lf 7986896979) (lf 7986896979)) (node (lf 3260743) (lf 1098999263142838320) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p34932 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe6c904521f8ac2463a8d1c1f9234544be282912ea2770dcc89d521d8aba18c290dc151243320f43c0c87b0f01485e3d582390af20f52073c43901cd485614080bf017201da3c9c7930385484e01883a8a42315742ce920f8a8618c2410c84310411f3e43d87cea41b061c6f74235846608d40088539042121c63fb8870a41707e41c6468d80961a32904c0570b060f12903c0bf017a008a902c4f90e62144a773cee71f8a061c74450db82ea436a901c1e7067a48060ae8192a3ff07a442281930f1f1fb43c751ed83ea47b228bc4f90a2d47f641e887990f621e28fdc5790b3947e602591f7806601da8fac6ff0e0e1b628f9c39f08d147c62828653077a12328f7c3d507ae10441e251ed89f21cc4289916306fd47ae1ce85b70a990cce1b88332a3d300d402580768f5f169c03f853704ae213c3ef87aea3cf006c03b51e5809608e28f1c5810afa1c6a8f0c25d0661477e1468b5ca3bb1a8c19951db8e6e0e2a8ecc569007e163403391d790aa1d7641b875ca22715e411a47b1a2261ec2300c0a904f50b4e2b7860105a614dc10f8753109d0cd61b88334a3ab0dc43518334a3a705b40d451d18e3e187c36351cf83ee03a2143c375050d47361b781f9070d46e68dc91c0a39715542c651c98b4e16b484c51c7850647162e985cf0a99470e238849ca383081c03f8258a37f0f5c1ea84130789439e1eb90e707a946f68de814b028e39a28dece9d028a39ba1c7c73d071d0e9e2aa83a6a37708f4176823aa37344343b051b7a36e384c0698e7ea36f035406b8de6a36b3b6470981471f6546ce01b811ea3631c1c37e868aa35f1c8436351ad86e2181c3058336874b00bc1d251ab8c12119a3a1c5590b4e0e4c103807f005e1d0a3fbc8370fed43ce2b0863090971fe43bec7df0ef91eae2c190f28ee31cdc36f412b885a07cc39684f90b920db4054831b107220fc44a88690f221ec4449877110ce469c13d80db01ba17cc2fa82530ad600f403f80270b4e154412c87ad0f5620dc439874d10961e840078537043e04ac31f81c30df605643478334a3531cf4100838ca34f17241b6828d015209e28d2c0b901d1468e1af91a18e6e0e328cfc72506f9467627c872d085a14528cdc1fd071946661c983a58ab20e928a4c07f229120662ab8818a32f45d4399871aa32b0e6c2838505078945ce0ff91728a431cf429051938cf21a0438d47c1810a095a076c8810f81039e07681c901cd464676e81471fa1463e01b82108a4314041008520a31b043422d42db86d60b6a8c5c02b074a018c8c4c7570fe1457e1b3915ea30f00ac1d251858736014406083c4a3070b7c8795181804643dc15282eca2ff22543d8517d89f214540c8917b907645e64448786a2ef17d4889880ca2eb1a7c34e854ca2e702e407551718b5e175a8b7c36f0e760c2c1c7516d86de0e3a8b5c55d0cfe16728b4c15f0959107e28380c1083d459e35284510975459627c81f522be14548b1c7e91083210c420516186ba1b6a8afc1f50701457634d81670645456e28084e70a39456628183710d5a1c6a8abc58f0d05455631586dca2a7185408682ac835b02e40fe80e4835706ac0e281aca28314dc8a085bea2a315c402283b28eaf220c3ab514fa266157c82b468d80ae0f52344c68d0dfe1a228a6c151103a22543bf5143a28641628a5c6bb0b7d452601380d30135451e3fd87eea28b0c6c15743a187260e828a1c5e12099450642c8881108d0ea61c983a8a27f06342675133a266416289ec3a50b7e44de3f9885b90e6216a3d3d1370f4d1d0e12c87a70e861fbc1d4513b8cae04dc176513981a2026a89bc8810fdd44d671b80d11f6544ce2f18fb2a263156c01883a8a25f195c09b848aa25b07a40e185130f22225441c477b90c21dea895c1c3105a22243c94805900a22043b051298cea19ec38d512783120282892c1290c72055433891238f06210c43e51218392071c143870f05dd447e3e5889510e9447635084baa237140429042e18af20914170911980a608e288bc79d023d443e2d285be8f3b03fc07e81de800f15ac00386e38b1a443c3ce441f8baa107a142c37505091b8637086fd0dc51e96283841e8ea71d4c3d24801906e200288ac6fb0bea224c889c89510c5444644088048ff71d0c3fd4007800e00042b5821ca21f2204428510d91021e9a884c5a72211206635e85be8e971d2c40c48538ad20ec23a3c74710a5442e2c6852b0c411ff63a387fca21321642df5107900a220442c480b8e4217d23cfc8830f3d0a061ba82808e9f1d3c40551058f3e220c3d451038e4e19b2880c8810f3943fe43987aaa1fb15ac2c650fb907e43e64348770826b04c409a8022a1ef04cc0978022871b0dbc1c650f58d4205bc25d50f380ae08e2878c35103f20e32877c7d5112a22121bfc36706fd43b608082aca1d71c14380825f05092e1e5c3830305ea2c025c3cb1b05f22bea52dd0e9170e0c1417c8a5a970f43a45c382f714ed43a618182f50602297a873c42f078943962f685e920b9438e08090e18c160ab286fc1c7039e06a286ec1c903a206a286dc7050dfa098c19a50d98e0a1bf40b68332a1a7434c458828d1265435e145828f13a1435686a85e90bc23f1a86acfc90bda4242869c28b051e22aa868c28b051e2772867c7030dfa05e425d43a387260e8a866c1f506f9) (ReplayFast.packedGroup 6 0x183e307871aa5d3172c13c52e783f2474a972d22307fd4b8e3808286a5c31fa496fc8410a2d4b763a78798a5b716d413652d9889612ec383848aa5af094c13851d584ba4a5c0e891d4a5ab0d2c392837ea5a71324968c7230a294b3e12e86fd0e020cd40e8929689d313a436f412b851a04aa966d2970e120cd2965c69506494b268a98332a58f21bc3f152c59022213a276c735086e13b2961c4eb03f64b0639e851ca57f027c2c687470ec54af627592bb83f6146a93ac16f24e9491692285f2a4e710bc93952b98a2e48640aa52b7823a069295ac3d9081949ee350927aa5671cd42748518a56343ec28b52af86fa490c0aa52ada1ee0bba955c0b3081d4aa639a84e9086e1462953c6ad097d4a960ad8192a54743dc17452a1885a0a3c929524f8b8e493a94fc4370a414a761bf926501b54a6e3538171054e0cda935c5c9051649aa94cc0b9252f0974142526ba4d64a5643685f2a527138c28c4793a2f21e4a448c78f11214a460b3869b06494a3e0ca923701b54a362788464a517059c25652898172473a943c04b046d4a1611b82f0a46348c428a52838af208da276c1fb09da147a940c3ab0b0e49fe02d83d4a4fb05bc25e527b889612da93cc5c7081949de0af84c70d2612b293ac3e10979495e0f49256a4e70f8420f527187c249be0bc86ad097949b60f48514a4d7079c934c72f06fd499e21c80e8a4cb1dcc3f4526381720a12930c73106fd497e01a8210a4bb0f641ff525b8c5e1b6292cc3d90756102a92bd19d22f6065292ac8410f71494e398837f24a3458c28a524f81561032926d2450be9492e43385f490db1fac43652498e821fba923c03523dd491691f8516a4871e0c3f452418a2a48fe420886aa47b20343b6523b8baa0a1291cc80d081d48de87c878aa46b1d2c3fa52338d2612aa918c6c9245f21bc41d522da33a48ae87d80dca45310e48c6438f86de0e3a913c7f70f31489601b91ef8abe08428f0cfb91ee23ea43a18e7ea38f1d4441c51bb808e01240ef519f8386213a8c5c77510d9461e00c8076a3031304236517d876e12328b4c0ab01b9459609b8657225e1134178810d055d455e39184c90a25455621b911a8fbb1f74422514b821a1854157513d8d8e155c364412b86e204aa896c39d23dd1ebe10387aea24f46ec11b512586e64602890c4f92259442e1c9913ca19b154c88542d3840a0b4a44fc375238d22760f4917c91370e4c8c54899892a449244ac02d224d22262ab914a910f0d9c8b243a780560e9a300c36d0c01220e1ba91e091030d9c8cf487b8726461a3e0c5ad0f8121ce27d916890d3072c8904853872a214a421c64922ad20de399915487030d9c1c0427986da09e212cc20704b1096e103825a84af081c12b451589f214521d6c39507590ece1ca83b285bb0dac16e421f840a087a10dc20504350876102821c8433081410c4221840a088213dc36d04f50f761cb83dc85b30dac16c42d786d60b5a190c36906410a7e104829e905f0d9c866437d86ce0df21bdc36706f51fb601883a2888f0e6422343af872a0eba1d8c39507610ed61ca83b488870e64221444587321112256c4fb0959103627f840c8f2b1fb43ca47eb8fda1faa3eec7ed0fb91f4e3f687d28f771fb43dd47758fda1dd20e1c84303851e36421878c9023210c40847df908620ba3b9c8430ee51e0e4218782801f1f7c00747bf8fbe1efa3b5c7df0ed51d7e3ef875e8e9b20dc3a64769906e1da2433c86910cd203e434880e8f6f21a43db47c790f61f1a40fc87b103d21be4448886905b222441647d791121f5a3e2c8890f89212644a88488ea322543a8482b912a20aa40ec8951039203644a880c8fab22543ea47cb912a1f2a430c86110dd20d6430883490532184414483390e620ca3b2c8730ec9209e44188268f7b220c3de48479102211a3a0c8810e81205644088148df7226c37d4897913e1bea449c8970df5213e44e86fa909b226437d484991261bea29bc8490a6d211e42385368f37213c29b4799909a14da0e1c79903851e5e3cb81c28f2b1e6c0e147918f2a070a3a8c7910385003e3a8800e8e9b1d3400747498e92003a3a2c745001d1d063a0800e8f0f07a427c8515107622243c3815d0326221c34a86c7107222543ea82bd0645488e1f992218822100218fc369063d0c8e1b48322864b0da419244ab89f612aa23fc4fd08fd120627e8480881713fc205440f89fe103a1efc39707bd0f6e1cb83da88930e64224451389f2144a288c4f90a2148160fa9204a23b140c88e51e9847e47a28edc36f23b50e3e100838ea3bb0dc48ee51838b06460a8cec1f32339457e398915ea31b07f48d251678c2a4632898c3932261456e0fd915aa2bb0da48ae5151872a454287ac50322cd138627090f485070dd4141428986ea0a22211c507084512de28184b687e70e741f9441d8a0e107220dc50708351086283842085d70dcc17542ef86e60bba178c37305e10cde1b8833686630dc4198432f86e20cba22dc39f08b5123e282848e891b1414246448b8a0a122a174c37305d10bb61b982eca1d702f487550f186e243c21e2c39b0789121e282848689131414244438986de0e221c5c36f07150e1e1b783868a3b140428e44bf8a0612fa25dc503097512e628184b8897b140c25e451b8a02146a28cc5010a31147e280851ea413)) (q (ReplayFast.packedGroup 6 0x13fc05981c299471ff43a24c9f932a0bf44cc4c9b86e60dd464bc58300ae08ea649c14b00cd323e2b483ac98c7020404f4c25821a185415847058e0a30940178ca28e0b1c146498cb718c650646478c9b0496178c6594c8f86e20dcc15a82c31976325c5f8c60b05551c1665b870519760dcc1b8937f192e327c3828cbb0aae32bc1b9837126fe325ca0c836f06c61ac4a198c8f192630942d3807f0b7e21743b4809b01a22fc412482b7193532be65b837306e24dfc64b87052866323c0be8cbb0b4e50d40d08c25195e01fc44492f1013d50d664f8cbaa86732ec1378c9f8576327aa12c07f013d1c1665b9433194615648cc87f310b61c141378c25191e01fc2d394248e0b309464f837306e24dfc64b870508c632ba386c5a723811c1638683710e0a072c0e983730982063436081a90dbe2b1c14a8acea86732dc3b587f92332328aa18c7f7075150be32d8314a85b15a4a15c03f076550a62b491caa84f180c07d8446a84b0dc41b785bf013e508e358941f82fa0d8a189d41f062550861b9836f0621507e38287130d055066a0c8c970e0a0dcc389836f283e32ec15e82b718c6326c8c783130b2a1a0aa0fd419192e0dcc1b7921f18c60ad41888c9aa83b00d4a0dc561042150661b8837305560aa429e9417802a0842a0ac37306ea012c119538d8b924e329f1c49527c5504e1a48880a8230da434a8848a81f0cfc0968645052a0bd416d8881281b1f2c3f0529d8e5e07c4147929ca8171164247460f8c26183aa04c6950d914d0e01192072685501e313862f23895016142828704c2089c2a6540383921e92a00c0b325d52e661a68b98a7ff21043ef8515035e12b29bcc4c30d261c8c0f492d3069a4de29c3c1f301564e1c28b53fd83ee06a29fdc03d0056019c9fcd18907454fde0bc86ad09754fd6399862b0d0d4dee391937aa7e71ce434340b7816a02dc01144e789ce4fa639c93e8a4cb49941c053f182ba4fbe34a83228a3f080428f53ed8caa0bc29f5c723098614529f4c1fb0a394c260f9842926114f9e18793daa7cb13240ca53e3825218e423f53e18f9e1f629efc7d711254f7691786cca7b71cec8b653d9892e124c5eb478b90ce1e2a9ebc63b05fe19aa9e2c2ff27894f5617f812727a718ec16e53d1a7a2417433290caa7a3198433390609cdf062c0c68e6ea79f171c42453cd826e123a9e5c4c314614f260f78154a78f18e433653c5824e4ae2083c10b020e077a9e1c49114514f0654b849115154efe2258486a5731ca40f7849725714ef627881a8a77707b41a4872506020df29dcc37102da077a9dbc16d06694ed60b783e709794ece2788400a7632a5c2618a8e82d313c495b81690045281e503842d08562f22503ca17084e281a9d7c5d501821082438c55b075221c4310536b825a4daa9d6c19f0f394eae3eb87e2a64f4c9c1d453a980ea03aa930c1f524c14a2e34d928aa74f13d436f53a582da47729d1c2f513d14e860f891a70e5e45fc3f08380a73f13bc9a852f990924be29cec0ab03ca10a4969939ba1f6036a9ccc12d0c8a070c3e882daa19f1bf486753978896122a8e3c4f9092604a48e38516819b05741b481e5019a063c06480d10f224e563c0814c819b1e243c287810ea203340a65393807a087a9b6c5d526d94e4608a81e303254e3e34986c8a71b0a342f9538b851a2aea9c4c7830fa14d569aa8192825f04bc1745387881a4e16407883ea3a70d548e95383886e146a0b4c169023606929c0c29522b94dde0969376a6ff0404154537d826e12329bdc51326f348bc363537789fa0da4322829505b61f4c44b5375815602a45b352318e4648c29b9c287044a08b418b5371a40e0a1a9b4d36908961c1c25d536f873e0e7425c536d81820a1a0dec1bd01b94dae32282daa6d3112c25c848b07d204d29b3c35b07194d8621b9360a6cb0fa40bb84bca6c7006c08f536189c6146a9adc3e126b54d7e3ca8812a6bb1e340c9451f8e7a147a9adc6fd0e0212f40e887a4973b1a543498b9ca46f037491b8192a6b30c248b686ff0e024cea9abc89103294d563c687daa6a7135c9a8c3e107ed4d3e2e482130c014d363c08790a6971e4c0c953498aaa0ea29a3c4d709794d161ec83faa4e3135c938478789921e1a9a1c25f05094d061b487d50ea20c8c090829305d94cfe0e884bca67b472c29bc7470a6d4b26111828305021c3c96452dd881e10342b492dd07bd4cee11182872593075c17750cf82f24b24867533985560aa408490f4a66f112c897533582c20c8a967c34f259d48ee060923aa6670ea4998c09b265f1dac3fc532d8ff20ea2995c259007a4ca63a687aca54b044c95253278b1a4c963a387f0a64709bc14253218d564c7e1328334a63b00cc8dd8022a63700cc8dd8076a633186421f8468a62f0f8428d8519038a1bf425e53158fbe057c34981c308ea12aa989c4ef0dbd494e0fa9252a603098c9805311903e20f2987d0f7062d4c36416883aa6171e343f453098156036a983c55f0496463a967d2cf04ba0e340e281c925994c163849296a607207441c8516a6030a8401152cb82ba4b2a0b5c16902d6008a965c34525954bfe0fe91a0a5fb05bc0d452fba1f21e5a97cc8630be54bde0b4811b034d4bd628b921902ad4bce37f87070dbd4bc63b5885ea5df090490f52ed8c9e1c6a975c5cb0819) (q (ReplayFast.packedGroup 6 0x141427b85030a0e1864231845d1912371407a847108e6369c9048cb50a1a1fb43f787f90fea44043b58829069a1ba453f8a8d093e1a4c38f91d11116221443c88490cd6172c2b682f904351ba66c98031094a141428185070dd236c41fa8dbf2906315c2a083f3011e336c21694388dd3141c2829209196a081407a8d9300620e4c1ec8c5701021d0401e8c170a1f0f241fd450d806204643bd87f50fd9142e28085070a1502c62868c891bb2129426086dd17ce140427b85030a0e13bc2788a9111be23845418a951462057c0f4850f08ba364c6e28dcb0062466407a847108ea1fbc05787510f2e20e440780b1081e1ba428a40b18a022a542838427150502be05780b10e81143e25284ef0e061c443418501152a14149e08dca8a1b129438185010a0a1c442778463152a372c34193c08a1729fc2488a80894f14042818a8d0dba1c0c3888dcb0d062a3a252ca8714e651046e88501152a140c54885071506344436e8be709ee11846e58dc508ea11cc285850f0a1a129c2528dbf087226942e380ab233d2a1ea2085011ba2140ca688a2a94e737442808503288228ac0e681d5034a37646e885010a06510451594d906b629cc3928a871a220ce430c82f30222315ca6d84c3105e1f9423087c71b8a364c16494770ab200bca4054db9ba253642808503288228ac62b8dd906b629cc0be8a8705e6141c53f8d930ab200bc1d487f90ed60284a60c28f298129ce280850314ea130c53954d99ba235b43608dd8a9af4b1c3624d119ba2377468894cb8d763762688d4cb1ba21404281944114561c540ee8d1104de0d6c1428a790516295aa65cdd1288214042818a2b039a07540d454418e161c0c36c94cb1912374436e8501039a075462b81a5031228b43159441145d535628285032955534e00c83f2a9972a1ca6594d30e160764381871123661b6408085610c560d74a0c82f10629534e1b094ca951f124454754cb8e161c0c36f4a87950e534ca658ddca9a71c0c3888a870d0a37746e885010a06533c9d8861f1aaa1c0c0e6830322da29e2a67ca950c3e2a4a515ca2b299e2a342648a90a99f13142638a94a88312446e5512582020d541574a879ba22a1c89281d90e061c442b094d1299e0bb43059440a99f44946aa87030e22438c69b82b31ada0d6c3458a5aa24b35543818501039a1c442818a2b18ae062464491b3006e1a2c00f8021003643cc89294b9a2da296a543cdd1150e3554a5c8d6d0e06073462b94cf191206243158a2f060645b451254cf83b21c0c38891b30d1604041ae82ed14b552e615f82b3191252b469b4a878e161c0c36f835f06b235540ec87110c56189c52d94d105da046c15746dd8e06140428281cd0a0652e46aa8a85150e533c6e884c5098628a454586dd0c562a241818a7106be0e2aa68c1cd03aa069236ec70b0e06141438886850dba2a241af830314e1533e6c984ef0a0a52e46aa87030e22372c3458a890cca3774231845d1912371407a87ed0fde205422385f721e54ba605992e8a99b0bbc15554cb8e161c0c30c86d8a99348fc28a54c78a0a140c26184c915b5212e4258118a98b209c3f854c38eca1d62a60c72f0b8e07c4215924ba4960e02a5fc72d085a467491fd23f0be91d263b28748a7bf1a6c9ef9380a97b00f444d54bb8e5e0deaa5cc505297228f2925d24b0fcd52e668885050a022a1c2838a7b0e2a077438181cd084e1cb462b94b9182e090c1438a4f051629c41c6834f06b60ce41ae8a6514521e1c54554b983ba14140e6805b01ca03444ce54b783ea1cc434984c30692504ca5ad2c70d8d52ce2b5803d296309d410e54af8206116aa56c101236552ae1cf9166a8e751cc0324c45988a482461454a98d5a05e419a53cba3fa19b2515ca2b279628b2a53c55528b928365068a0ea94b011410e54a38af2523aa50c7d706451d9e3bd8766a93f150c11c549d81a2526e040809aa93301f43a0549782de12faa4ac56b007a0872a49c081292316941ee548f85be08e2a46c6a30db5522e2b59392a91315a42c654878f3e1d12a42c2df05594f3632b93cca9070f1402683d6a90348d41d4547f85a230d2a3ed46f0cd951ee96a87510fc151e61688d56a8ef03ec3018448a8eb051c0335473851a0872a38c5a70b7d51be3f5887ea8b351648e5546d8e560e02a35c03d28d30ea4a33d18900cd1d4e3a987f8a8cb519442e85bea8cb1fdc8985463807a513aa30c37106e62fc2a2fc37106e64dfa444c5a711115176333858ca8b702041ee54378b4e169466c94371b5d516642a87f707412fa65f4802b004e30f25f4cc05005e2fa2a2bc7630eae019264dc28d051e292a382c70519361c141b983750482444aa2ad3f900c9514e304854ca8a301fc0408ccd286e35eaa27c02b07524624032544d80561fe43f8875f0e8e019c17f91caa8631e9c1d45415a862215264dd41519360f52a0ac23f28291e463e78790a89703ec3a0544982524f1ca23d12302a11ec6146938d0f621802a22c03f00cd510e0688064a8831a2c318543f8a8e18c2189c37306de0c4aa1ec03f028a019aa1dc2ab0552150c00d823aa87301fc04d543786e20dd4a1ac5b7011e09b229bc5370b1950ce2d38846a83308f48c752dfa5be1f4265dc497179d32de3a587fe9967124c5ec4a0d892a125c5064a0f941e268c2498a16995f) (ReplayFast.packedGroup 6 0xd140f285d90bbe159c0c9878f112d334622f85510a1617dc668802f07521fbc8868cdb0bf6180c2318d3d19be04048a2870c99b717841fa8db699a3117c6d48d84991317841fa8d80911315ac2b48cda90e74c948e54533814e142c4448533199e00bc2a885050a0e0ea43f88747264e50a42b58cd124123242299c889014e154410388730a6614ac2fb8be7191248d46c24c898a561544017932690e7222405385510e161c0c3888dd90db21a0c8938dcb191221ca893c5a7040e15446aa8d8d1b3e1aec4c591409bb3169c10385511bb22f9c9139126a46b4ac4428858ca44f169c03f855109ee00bc91385650ace15ac43983a922161d0c3f787f90d721ad41b4910d0ed6225c12b94390bc61eec3004dd98b4e081c2a8850b0e321c540ee81d90e22140c28385430a8e182430583f30032465489392270ad615a46ec52278726169c10385512679449e6c28d55073214da6eccca7050a449a6e5c3930b4e081c6e4d227074933562d3807f005e154428084f70a06141c8858d9907521ae435a86350fde1fe4886876b0e1a095ca1294390bc20da426384c9015217645e192c525d5222628580a71b96198466a8d891b9214361c9850d1111372e053850b1b7e372c2f18cc09b971584053865b0aa2081c2d38dcb17ce18c435885bf10b221743fb83a11b0a35541cc92b09b9707742858715050a1c640ec87110a06141c2a185f70a8e182c1f98019224e46546e5802f1b31372e2a88d791aaa33dc652839504ea1eba6ccc5a7040e15441c983a90fde16244234d19804e476260dc0a7183633762aa8d989837306c0178d989837029c6d18dd90fe21d1c645932d0b1a36642858cdd00fe306c91a8de09837487c6e786671ab2092468c8dcb183548d691a8d98a65b1414283856b0ad2315a97dc7f90ed650e2958c5a7221a211c38686030bf60c6c69684a51b3d48e616492378f8e1f626ecc3a91b3136c6080811e9b47368c053802f1b3200bc6d84da98bf637626d1c0a71b52368c2a98d99075248d63f887471b9e14142838661239650a42b58c569bbb100c1d84dd1851a2d226d1c3ff1b4636a46e84dd988c6367a6e8c4631bc1372e2aa8dc581a24cca6d4cda307fe029c6d484631b7f178c6904da9814e36a42d28dbe9b53029c6d48dbf8bc633ea6d4c3ff1b46029c2a8845f098202046d883a91b521fbc3fc87f30bc2178c2ec805b22221dac42d8cff29260f7ca4d809f103212a405580cf07aa064c1d592390f0936c62f18cf69b5302042a883a90fde1fe43f985e10bc644443b5885b19fe524c1ef949b013e206425480ab1b4f079491b4da5a5f603726d1cc8b014e178c6354c7d8a0a141c2b5856918ca482463e4d93a6be10326b6c429015607cc95880dc9aab1414283856b0ad232949048d789a6f48241ea4cdb8a0a141c65692091b4532262aa852b0ad615a460b802f0a0a141c1d487f510c2188435d8c57997248246d44c178a0a141c65e92091b592f9e2828503295d21ce28285070ad615a465892091b4904f6017809f0ed64cb2058c101055d02be32d91ca814f02bc0588561027a029c6448dcb0292051c6aa8143182d029e0538d9318ae00bc05780b108c2118c6e28dd11b960e8c3f787f90fea20543b58835013e13340068493088904f60538d9318ae00bc057817d027a322423091b31b8a040469b83a3246a51da09ec1150161029e05780b1027a37442318c89022a029a0a1c24924bd029e6c98c57005e029c1d187f90ed6318a09ecd9318ae00bc05383a30ff21dac04080af094637142308c890312027a053cd9318ae00bc0578db10a16336c03f80a71b8a118422e8c891ba206241d187f90ed6027a053cc571b62142c66d807f040e364c0178393015e02c45f384f71ada37442318c891b96050c09e80f51bb246643f787f90e821dac03f802f0e86027c04d81670d3621cc053912a9adb315c2858cdb00fe364c01783a30ff21dac6ec85590b4e027c263910a9a230624a124cbba84a4cbc8cc4cb390f221321d8c0450ae20ec2547c497177d02be6c980af005e315a203c38d063102be547843f080e02ba543d1fd0ce102be0578a8f087e11946ee861f016214042828dcb092a125c2778bd4815f32246ee8a8f0bf62a1c2ad83a90fea21843f78815072602c45f387030a0213dc38885070c42532c6e88dd90d7a35b40d08dcb0d0646cc0778101088e34dc094849304122f2457080af03c6057c9a54a8f9bba156c1d487f510c214142818dc5073e459c69b85fd057a322422f8dcb1ba22a3ca658620951f3774058870b0e0614042828495092e187c36c8bd4950f02c438185010a0a1c442818dcb0d062a1c6598bd0950f14042828503092a32ea539c12903de124c391921b0a25203e02691948dd315641d046dd8d6218c22b6c5592215143642e87f70749142e2818507094f023c2db83f2894b040423ec60b055d11ee3fa83a2881300b407a839910960e92203c11108d102c60588dca843711f423d8407080a467a058c4a509e202c426086dd17ce1c0c27b87110436377425386830d26142c2868723092228bc46e815f03d20d342b68dc508d211d4239811103261e14415875110921024256456d8a0a140c8b3845f1a6e0af4644450d8436377438887030d0602c43588501299d086e6c984a50162130436e8be70a02)))) (q (q (ReplayFast.packedGroup 6 0xbdc4d149c39386414621389c8a09f439482885e3209d5376a6e80e8a55f07b49575511a2960bc2a87c4dd0db154360bc8336aa17015c11b5509a31201aaa83c43707ad54163e287cca81b1cac0f6940caa0707b4a80c37d28de19c29e5c61f2796145aa7fc61f278d0ca619482aea9f707bc24b863b024e1ca4a7d54fd89ae112c23254fb8a2e20f478fc7810f9e21e49818151057a19b278ecf1f1e3942e685c85e321753c7e2f685e91e593c7678f85e31e3953e638f861f0cd953de31d8127233d53d6025804905e153ce39481ef092e145aa78c75d0f5953be3d1880122a153b6015856ca5c307d4970540da7aa50341be54eb81ae513aa70c1ed29c153a69af87a7074951ae015946aa9cf13c423654e5822a486e90d8516a9c705440db818ea9c3125c97054df81a2513aa6ec0bb0bad48169029163105d4b8639892e1105d536e0fe916ca9b300bca68c56b264d533e01f944e950f041c22d47a1950e145a050c7650f41027631d867080070284001809ca99747f428b4cb3996619c2a63c0b9050152be6688064a94f042415654498ad65122a40c00d013d1de616f8779291d51ce43a866ca89300aca20d367287b00f43f787f922021d7ca3953278aaa4c9aa02c49528914e668e29404a70f13f49cc52f583de4bd28e3c1ef238d4dce05f9372a67b193c99e442988524e1a3d8c5c90f614f960f493e4a4d71cbc935478786861e1a6ecc1e91bb136860f98da09923124464854338aaa484aa05c56b294d4fc601783a8a21f15648874caf86da32ba9d0c28f27414ade27892b6a4b713bc92d52a183e64a8291ac13324694ed6327940aa5ab0d149f852d389be4ed293ac1e725a9368e0f492d2996b137c93a43a587260e923e0c2070f8120be398882e886310c46d144e18a0613821d6c3ad19694f067c782751ec14df60e281d101d14d9e2aa887aa6bf01fc2d38256a697156c1d4533d8a9604d401183bf09194cce32b937ca65b15cc2ba871aa62f07e49b352c189b64b02981c63b05b54bfe1aa92eb84ba52a2962c515270a103a960c44b256305bc25d527f839e071c0d252478b5e0fca921c05103bd48d611482eea44f15ac10e5167849a491a8a2d21f231e157c18951278c1e0aba885c5070176077a6ecc4c50a25235646a854c9b97079c0f881ed131d32c62488cb09b6f07d40f68a9285930a541644db386ba4bfa6d4c5cd0a99368e26a93169b430a34054842d27364672443c731110d3666055842b0b8e103a100c2012581360638087090db1355639986829a2307e41c54cf98b8e52fa66ec1e90325336e0f9842927d533560f4819499631ca49e34cab908a1fac8af4ca99b66142c66f4c918e5207bc98193e298af11c4a134be18a0a140c56ec60908b520762f18dce8ffb302c1d5858707aa14bc1d646978c1618c2299d3c7103a21d2254c561047a08421d6ccad18160eac1d385050a06161c62b8ca9194a0f3c1ea8555075a0e7c8b38c9909520ea43fc877d18360af465e845d0c1232c422d853301e630a40c481190aaa12549934533802a32c41d487f310b61fe43be87ef22221fec1d98009001600e421c853302fa04640a4807704923272299c5010a0a32e488785a5298e0f7c2638adc895300c460d43ad994a155460583a7195611c41d688170e961ff43fa83b300020ea21d6cc0b195611c465285550b0e315c6548be1074e13dc6148533005a02041d480f50fde1fe422384450ff61dac2ff869709520ecc1d680430082101465c809f030a070c2ef884e98af302c1d5858718ae0fd41e74c578b0e30a42998cb10a163244652855500620ea43fc8c290ed63442622c53d0421305e014943c9817305c2f18c0a982f14142838c56981714142838cf924123252444c11118350e9e2c385630ad615a41d38c0b101e306c2b58569074e302c2b18ca7047e497c297853d182e0b0c16282bd19aa36846aa452f847e5072296c45b08d10e9e44485690ad614b42978563074e355466e8ca7232a00e46cc8029028e0ae40798cdb19421d543a0826f188a01fc6484cdd8b0e141c282920924fd0e9e02d85690ad6158c28285070b0e0e9c66a8d81182e182c69b81d90e22329c17791950ef3006c15643a7a9aa36640888469111236642b5856929aa337407a81470ac6182c1d38339005204440e681d5188a068c0c38a1d023208f43bc8ca70eae336a1d3c56b0ad236642b183a71b431c540ee8ca71ac60b7c15682ab00360c9c142823a874f22240a380290a5a158c66d875f0ff20e9a6ccc5871835355628285071aa936062c382c3183535566979209193133762828507195648246d04cdba32a00e40334c0b8a0a141c605920917e5335628285071a8e482464e4c458a0a141c62243a7874e3552668d1010ea9322616f82aa98ff31fc2858c66990f520c1e74c838aa2337263ec2070aa250ca62ec5e319e1306e29980a7185a178c62e4b9d82a2490c1be45339b4614cc0538c1b173a17841fa8c82973b14cc60d8da30a16319c0538c7d0aa20f646438c7b005e33549934533814e306c6d185331912029c6d18c1b0a662e746684cd382964fea668c50b07ea17846694b9d814e306c2a8802f1b4614cc1d487f90ed61fbc886839319a2130438184f70e22140c103807f0b4e118c6cc870d0136442ca1288470d060da418d8b9d02ba) (ReplayFast.packedGroup 6 0x226639481ef113218e406b95950ce158b6147962cac670a3c5ab5625851627da8efd62521a2477ab18c28d148d58be52a828d1345326e64d89990516264ab16c28d16b558ae529828d134114b626b852cac5358a4147828d16b6125c5ae5629ac4a125cb13c9db051627eab12d0d113f955f6387957d1b51588eb108b7709262dbab10c497092a2db2b0fc10308c958768a584a508cd586e72480d11d553c6e72b8f1b2099586650b8a1b099226dab0bc60921e5585614a9354ac2701d4073561186822e5aad4c1150d2a56a2aa2c6952a8a21d29d3c7090e020d849d3560f84c60242afac72f06f957c6124823f05dd57ae23e95dba29611a2532c72b06f928a62488a8b14ca1e1c51455d3aba6576caf8849114e20a2c52755db892e1254aed55d3aba657d424995eaac1b0454a8f507d8af60f1283dd07d0bc641eab05c0bb083954063959500ac131564a315125a24a52b2b03d0590bc6415aa81c72b2a05533e2ac94ceac0b113c2455603821a122a85cd0b92c0317b42f490c4abff0d345dc4f1b828a3c6aafec1f701c957ee396951eabcf14e4af340598032004411490f700b157e615c900cabef40fc77c82bd200d57d653b828b14a957ce512834d14f157c653a828b14a519ceab78672959f0cec1a38349159d57be08a9354973b04a45ce55ed862a08f417855c98c165722af5cb6f05162ec2aedd5db16d946fe8df857b07a957a6138833304d9579e29d85d6abcb1564a2755e3868e0d2457255e18516577e1a383491579577619b8362aba72ed41458b76ab23574cac855db85162ebaaecc60b21e5575e14a936aabab27fca0889ecaba715cc2be8250aba3130c5ac55cf8922293aae6c46708da182431855cb88ca040c08f55c9a6b211a2ae3c13726b20bc28d6d1ad0c61571626b84b6ab3b071cace55c3a1de5022ae0c555289d56fe08a81e30e3e187caa755bd968e569c5a055bb82be070aad3c693098e057cad355638c3e1ca4ab15121898a057c89055b989ae4fda0aac1270c7607bc30f94fb01ae0552410c8210fd1511e31c8129288e19c2acfc1e32b3d56de380915aab6b1c2438086daab67135c25d557989b655e278fc1270c763c7aad8c4c108d556be40887e8ab5b10941eb55ab83ce0d1c1be55a9824e0b2414a95450f85569e0c9889191224742aa7c1270c76553aad2c1c70915568e17682eb026608daad0c723022a1324a8f4f9182523e42acfc115288d56760eb80e8ab371c2422593cd096e15ec1f09170a8fb0c1c9dd861f28f9566630f8cb0ab2f0d040665595a3fa5522ac9c1c50719563e38f958eab2308ec128511d839e4472ac7c1e92b0556363848701274d562e0fb958aa7c710fc9f1558b817610cc0745389822a0a540a89389260554ce24b81ef024e1c9ca7d81150bda54cc0a8558983ae4e5aac3c4f1035556168fe866eab070d34ac1551f83c6144c41e883b0f0245e4a8f8150ab07132430f9563aac6144aac0d4110d2a0d1444286c6aaff15cc2ce5355a5aa0d140ae9354aafb0edcab34da98ba236a2abdc30117393ca62f18f029e4f3ca42f18f26aaf311449585173887a01d48b94b9d83da2e72abbc7012a5555d64088d98a9cb049c0f782f729c92e7608a8347173955ce226848aaae3088c1868250aadf0e7c1cd8486aadb18942a65359873e18542a6486986124d641118868aad71c0438782fd8b361a2a04ec2fd013955a622684688dcf18542344673826a1232337c6730dce19baab3c44d090d144630f87290a21559644291d08a231444ab1c83d107621e4437866d0dda4742ab0cb7916f653ec5a3555f8d26057c363955d9122064aaadc12715f555661ec9400aaaf21e44379534a9c30c1ca7055358c3e54d2aaac7cf05b5554e2b090acaaa3132426189af258227e225ec16f09be12f23a4c749013d553ea23866caa9b0bcc184866d0c7626529efc4fb27bd552e5a18295169d547608a951caa93125c3948516aa8b1f2caa25547803e006c06155458faa0b5c13a8320913b045418284970e52227490d5543826e0bc2aa0c115069a368c264883d10761e048bc814f036e3372a8ec34d2a3954fe394861f27b911fe096847ea7bb13246d1834d27b954f609480ccaa7707bc28b883b22f2045490d92f5036e03440c753df86d64f7a8ffd1ff0a292bf6093812915f954e60f781eb139154de2498b2aaa6b1b14376866ca37746ec0b453c9822a05429e2c1270e4e4f149e485ed2a671e0c43e809caa63135428c552f838a12eaa96c4c906964812a95c437252522760db889caa53049c981474580ca1d5c3a252518e62494441752df8e524b7aa93c63909014b7e0f792deaa4b1cb428b53d5824e054296fd3d5092e4b7a9e0c79d02714d3631d82ff0ce1396e72d85e31cb93e469a681509ed74f042f48f6b04ea3e42a91c4272789448e3598848876b15c41da4155892e1ca40aa91230cd9548609b82eea94b15c4a52551b838e1232194c109065120b60f3834b110106c641687e2835f07fc21d80e88333057c9ab938e832f065c0d7819882af187c39087890f1a21e444791d10d9a1bb4a8d415382ae06c40a9551f836e064aa8ec4c91b4645ec0cc551b8bc619aaa8cc61f022a3c52a8bc7230f0d545690491850501537627883fea34b4694a6e52af8e564abaa89d513060a0be44ca551393d2)) (q (ReplayFast.packedGroup 6 0x55464d91df060a07ac1478727051a590cb25861f069a0454a0295a72b2a4cdc5ac4b9d892a2e724f4d61302aa326cb3d89e92c9e278408a9313274652844e98dd10fb205741b491df0e0213949ef962d09fa125409481510efe1d4428c80b3086a27d2a50d1df0e4e1c2438096272c5257ec26084c513f2566c36c962d0c3250129d1d61302aa27a46e88c9b2c9e477c14593a327bf04dc387912f229657b489d53a3ac5a1254b1b4dd186ae3742989c3391ba31c24380931293d3584c64d91df02aa58e4b27861f2cf61c9c38789e1022a0d34ad394052c4a04dc4f4939713f127a64f0834d02ae589cb3d81152b4e0a2cb3c89d893c3594c4d747d9a1ae27b2165d67f135e0d144f64155ac260b2c19c89e1069e0d744f487d902aa58c4393828d2cba287c5248a572c560a5434a92d504021f54260956482ab05540f5828d155a2d1c08a95bd02ae4e8c5a14157860a125cad041558c760bfc2e08727051a055c55e8aaf02aa2ae49d193df156d055e14682ff03d63744a9981150c3e569ca5082010982055c0c9815d09a62d32a50c2ff169e552c16495052a51374609382ff16a6045414a815d2b2e54a437894a10f991f66b179659051a049c17b8b5115762dec14a811525aa565c3ec86f72aa927a62e0951313d237444ca898f132e2694393836b0c760a5434a92d50fb21f5c3e78893037e4c0a6e8c9e92a2637444d589eb03c6599c08a89e72b4e27949d1c4d3040137464f495130e02374424b952b143227bc4da95a913b5374609389e90c76544c6e889a9137226b4a7c82952a893746adf8dd0a71313041004dd183c6049c9c489f293d358bc4f489b713e2286c0f18115052a4d5426082012c31278616583392c26477c64d8ed329ca4e8c1ab89e1092e1254b1395012b2927860f5812705fe2784b25811502a21dfc3e59529052a37429d1d4e52c26326c8ef8ed305960ce438093a3092e59ca9d1c1eb27462784b2154e5ac26326c76991df05fe5394b28550189ca1c0438785190a3a071c24683c7077e0f24ac8540dab864b2a165d57705954e8e38f863b05fe51f4adf964aa55f071c28e49e18c760bfca808587024e0bfc957940d00b6084cb4242cb8e020b2c179838914b50b2e4f082cb041a584c9d196272c561c041c681c704e216c4387828d127a5534b10848d2afa15ec2eb554d851a2ae408a8b430e4e07acb2096692a9d4e8e4f082cb041a584c9d1842d0e02326c1c681c703e609c42d8828d19361c3c5238a1f118e18ecaa68491149e55cc8f8854caa9b1ca428b958f107a295c43c9582a7470b2c4f0956113c20b2cb098ed3085a53ea4f0c2cb2c261c0438791df2c5e58fc1c681c72cb6035413885b12cc658ea165c20b2c261c04387951327460b2cb13962b136a22e41c681e3038a071c0e4963d2c6a122c246844f0af60edc1df9689004645c42d8809085974e8cb0995130e121c0438794e507120e3412581c7059627844c784272cd659244cd49e1892e5802165d6132a264e8ca7282cb131e1c041c681c703c20e24b0982710b625a24aa642cb8e020e340f09549107645e441e87c70f02125c0e2870929f626ac08a966702a24584b2281b70c32130466e82cb06820a4c8ee89e0a9cb326c7699633092e18ec09394fb0bda567a9d1d6132a260834384870123be58bc50b89e9136e0e3439681c704e216c4b4494e5140e59849d1563d93ce049c4da81152c7a05443bf87cb2a520a4c14a91dd13dd598e249968b2d0e598ab45d63f092645f4b3156898e1e58d4b249687a3e2175ab24d17d2c694e8eb178a17117626dc50d96190e5a04541a6951f2afa58d2769d64927453b2e76582751da52b4e1a0834315a52e5e1a48343172d5a1618a8250ad0702ac0548b64ad030d34ad34b9f869a2e7aac8c3152b2159fe19f834b135959f62f685e9219513a6384870109d159ee0f681e3135d59e626a959aacef078cb3ac1152c2959cea959626ace32d7c1a18b48acdf07d428b566d82da0d541995639ac7227faac1d6690cd95586384842d051a53ec24b81f30e52142455695832cc25582b35c1e90e52560cb3089a4aa9b1ca4ac18517134a20f443c954d2cd318648b0566783de125c39495832a6627aab32c1ef092e1ca438487012a76599444e5649851e5922b32c4c106721b7ab2dc7092cc2596ab31c28d16dd596e0f7965aacc30d742778770acbf1ca4b2ec28d085a287c524878714ad596e146842d157654745bd5659851a2d12b2bd12f2c6959561828c9a8f431ca431c84910f41594e14589a8aca355dcb13564fac9e27f41828998ac9f0c0418189a2ac9b21243598668ac970a34558551baa36446ab21c28d16bd0ed602283b4a747590c4f14c9fa746327c18382ff13c54e8e9d189fcac930a3459e4a678d261a5453356478e464b12b22c35d0ee157561a483471371540e27183f69133540c44c9594aa071ca427c96250c7219c4a8195d510e959061469641157158ee1468b77157658ec5a256438516273aa71c1e3022a538ab20cb432b7e2de2b1fc28d16ed58f650c89a113ce56fc4da51618e121c048b0563b8e5a5392b1cc28b13bd56a630f95a8ab3f0a2c39389af2b3e19c2b1bc9d31352275c3978b9cac6b2834507962b09222672b19c9a92a66273ab16d5952c4b58944eb5627ac5a589aacac28d2c65) (q (ReplayFast.packedGroup 6 0x1074384933ea54f05e4953511fa69a447ca9446a58d4a1aa42a640eb848e03aab4dc0bb08415a662ba864f0a9937362f08dccad27178c67a4dcdacf6154c6cb96931b995a5e39c8518ad2b13fc27d84fd09f22f3c1db8bc2ad2309cc64b4d178bda345a687cd0f0abe36442f08d969a1f59ec2a78d0f2d225a4e27e84f90cc20e84a628498ad2317846e6568d88be312a687d68d0abe17a4687568f809a0f3ab46c55f1bad5a2e27d84fd0bf6110a265c4fb09f21aec2654825902a20921edc4ff09f616941ed4c8f89fe13f464756899052126ab43c4fb09fa03d422256858206008ab3fc03f075d59ee68f85e91bbd020e886808304b205843a055c389ea570ab3cc737071159ce2d283deacd7009c032544d8ad600f43f7944d2cd344049c95311aa4a4c44240566789920d2c95056658e5a1452ae3c0b32b8d598e92f92878a724a1a928c1f524a1597e1b9864d0e350b76319870f05ba084c1435403a806146ab2ec7010841596e329848cacb31844306871a8c0b181c302871aacaf046c08e9206aca30bd414a882f1aa74eac1904d519aa635440ef56498c92191c2a656438b8e10ac2f9526583e24992b20c639092a19c2b1fc64b0d0558f6325963b876e45f40eb8420a4cb499406e5637851e5392a93c129092a549ab1ac73b29b558ce2c79632ac5f1cb4b1756338b2a45d236cc7330db158c6393842d2c5e20f441f887910ce19a437a85f4ac5f07cc2168516a2bf0c1c8af56298c463552035c64b091901a6035800100d1589621a8518ac3315fc38d56139ff20aec7cf56019f6a3ee435d8fbaabf757ec147828b137557ee575828d138157be39c851c8097008c903804b050d57b658d828f139557861ce83fe95bb11b456e8466aba307c41bf55c78b965004acd827aa707499406d44eb89d607ec9c1529d88564a72ae1c3610dc152d61a48725296a4eeaadec4ef0dc1544609b9333225e542ca8855b7a1aa3f02ad4c62b1aa9567e97494012b3720443dc52958ffa029a1bdc72f252a0deaa64c72d03d25322acaca9905162a7aac8c189031a3b6aaaec39b2ab9563e54f8b1d068a2c12ac1cb37098e2a9aabcc029075155ce0f5967aaacf193cab9552985fe54a2ab2c64f2acd4aae2e592aaa69700ac9a555618d4a55e2a90c6572a41542e2c1950aa76b04c49da52d38d524b4a9d2c3592749086e27f821aa62b13ec98a4d9389fe364a9b4d36f26d14e7e217939ea1cf4f7c87351bfa7be46faa82d5052a4955762bd854caaab1ca42895137a26e0e82aa8c02f25f74bec1d4554fa94e19943339002aa9b571c897554b966a2ca424a8a40aa930edc9995545839e12ea419c8330fe554f604684b502f554ee00680989617057c0ae8b0aaa6f02e40724baf975e2ed2920c72d248217caa8fd51f163128f6a9b8a43092228f2a9bc4972a6d49360fa924c8baf157cabf44138af6104c2eb54cba4d221b4a65457d8afa08daa99c03f1135547e1458af2a2e31cb4a644f758b4a3dd220bc41722e1542643d802b2a115416396923eaa030bfcaa74cdd82be131466e54e58e5e0e025d7cbaf092a29d2a65c72f0be5529e7d98ff50cc63fe2922c72d248952860fa87310a2e458c93045f18e5e17c4a3ec86d24d14f7e1cd83d4a7970e6c1e853c7821a11a29d1c25d02da0d5419a538b8d2a05749c553958d26057c26384aaa7175574364537b8206185a3eecda30fba4b2a989c33b17414bd619a94a706614ac61a686930d8d3a9671f80d11d4948e639493ca99631ca424894cb196148be6e895e1069a592a74dd303036e0c8a6e8c28f2c8533563ed80d50f1a33524fcc61f13f24eea648d22f23a127e6a37866e913351bca7c47d99d3603447194787869a27fa274c05b27290556022821e80b305549d381552b6e584c3808155262e326c02c91df2c4e125c39481eb0e024c5c384828f051a10b4b219549107a20ec43c886f060a187ca7c93c70cde1bb4aca85e30d864b04ae8405982aa4e9c0aa96130e024c5c8ef964f0f0e1c0498b963919361c242e081ef092e016419c83552ac6130426184e925824ac4b168899087e17b464844e99ba227e202cc7090e024c5c64d849703de13a476996390c3e1c9c02c87d906861a549bd84c1098606ac08894052c4a4b04aa88dd18516276202cc701262e434c384816d06660a8c15093b70b62098c387820b041a008c87b854d2be215ec02c89e989e24372274c701262e13a43c3d15b2c4d13a631d836b2c721c9c38485c109f207bc24b94fb1e3e51f44268693084e27e465a89f482ab584c38487010e1e05542748309071245b41c78339069e0d740f081c5038e0bb4149914b13d21e1cb17965f2c551e1e3c3938b051a2ae455e8305092e558c26084c309762ada3c3c787051a0c1408a8dd116f22d3c30f923925a937461828727092e10b4a9d4787ac7e0a34396842d16a21e1c5bd49e9acae27a4b17898f132e2694b15861f0d2a13249bd49e993d226dc4dc89b5060a558c26084c3097626ca4f4c9e90e4e0c1408a8dd1098212ec97a8a192b4e284a97ad5a1098a28526e8d51f14324d544f749e993e2286cb0c95ee89d3584c64d89e902aa3744147828d2c964bd4b098c9b022a477c18284e906720d5c9ef8b492c5a13f4a9e52f5822a477c39383052c4e58a421692f501a259926e8d61313d2) (ReplayFast.packedGroup 6 0x74a42fc02d030e027a0e9c37506e250d46bd8d95187a16941378d5d17a234ac0e98be917a6526c6cd876b10be20620e9c26f1aba074c10ac2150576366a10ad21f04920acc6a141d39aba0dd41b894351af630f4a28839719e61c1410281cb03a60dcc1b78c77034600b4079818729361d843a0821505162b025e9c37506e250d46bd8c3d28a20e5c3828205180a2fa401e949b0ec21d0407d80f31b06118463b4bd1a8c2517c6cd82c518ed2f1e382824904963014a4a8d8e978b007c009811e97830b445234bbf85a2350a5ddc3791a852e8e382827519992b6e0f681f113412b5eac88e6703163a0253ec02f0745280e99783a28de3363437880a70aaa306c01883a90fde1fe43b583ff221a36343788c1b0062142c66b8c511ba64d7ca1c828d1a112206103887780fe1d02378c6f107fd21d617b8ed28de336348b38c150056142c66b8c511ba601fc2ac86f10def4cc443d46f181a2342227bd14710a513a6392830311021f94aab87e2883b265414a899687df0be414a86950c3e0fbc3e182c687df1f2c3ea8e9a85f758bc8b19636837f071c8b641bb8c96121a0bcc62d2ad905ce0b981bb09c613fc20e84fb084a05cc2908ba507de186437881b50dd6146c95d851903fe29f456b87390e6a280c5e28bc7051e0c1c1a58179070106ee0b984d515a905e637b94d682e710741f784ff09fa13e45de84e915b62b640df83bd02e6161c27f84fb09f22f0c27e8bbd0c3206ec0da86eb089644bc5c68a7f02f2189c312956717962f240e78115069a4f5c87a887d09824d720bcc4f909fe25cc2a684fd177a13ec5e1844b225e2e342c386a50c321bc437582fb09ee2f249eb887510ee1f2c437952905262e8c0bc829517352e8e4b986a5097e12ec8f584c109b20cdc5e58b9b068a1b1a27bc44b09ee192c33f939717ca073c89485af097d05de0bb96a682e713f427c84ff083a2ef427d8bc3089606fc1df8973084a0f5c5d1817702e6008c0198bba974713f427c84ff083a2ef427d8bc3089613a44b981bf077a1a94ad942fb85e60bfc17d8ba317922e9c5d6c64b0e761a2a0dfc41d09fe13ec27c8bc3084a0f3c1e8805b09fa2ef49998b8d0b0e0fbc30c81b5037e1bac53f8ba3175a192c5e493d710fa1e0c0a6844b02222eee26b8466975b13fc27c84fd177a13ec9df8bc297470bfcb524adb883a13fc27d84f91786137c56ac42508012a1641984cc89d315841f7448da6ae1b1a20ec48d083a109426b935a891b10742128a85091a13a439e85f117451be60fe838689d3109420e84fb09f213f4274448d883a13ec27e84f9084a1234274c5f1179d123654284fd083a13ec274873d175a1bdc1f7848d0aba2b52246c4fd09f625e420e848d0e0210949b084e317764d34a0146f787de186437b81b50dd617842f486f8950b107427484fb09fa13e45e7873917a113a620e84250be1123620e8bc10e7a1cd439c8bbf091a13f427d8bd1175a2f4c1f786190dee1bac5428ba309d2161c335887f0fd64eea274c4fd09f62f4c0da81bf084a4af456d93bb07ae045427487e4891b10741f786090e021bfc212848c97832efc1f78609083a1c0437f84fb09fa13e42128bcf091b0edc2464bbf87de182420e87010dfa10941f0841b1a0e1e92246d33f0841107620e8bc107de1094246441d97820edc5e09565177e2f0420e84fb09f2345c6878981084a36a421081d707c6596c2a64d1787de10942ae83ce9a1f10941fb441d978210941f083b708392f065e08bbf09f213f427d8bcf084a4d425e0cbbf09fa13e427d84d7179d2efe2718bbe891b11742464bbf884a14625d1c4fb09fa2eb41838a8495ab345c6eb4a0182f21ab419946f9870251bc335448d876e5a72229c39d26990fbe212848d07de54c422983ef091a109437f84d3272e071c28d45f18e021bfcb1d445387de123427f84fd08a617c439c8431177d17c621283ef2a621232229c42507de14842468dcd2cf61be427f81bb036a1bac27e84531746134c95992bb0a362f0453d8ad503fe0c1c1a58a0106fa0a3c3f485f10f1a1aec0c984b5822211b2229c3ef086212321f7c3ef2d3e12321f7d6a1091a343c27b8425073e4d1c1e8845308a236a420d842107de12d425781c903b64c742365347873e5a842468d0f084a0ee435284511b5215341f687a503a24d1ab53c17300455a96591859b17915a8e27c84ff09fa53f45de56a189fe13e427e8bbd29fa1232b4fc4d708c957161f395c49a0f074420c84be891b13fc27d84fd09f210942468d07179e2f0cb4a969d8912121c0eb870f08414c2e39c952a9a0f1234271846494174c2c1be448d89f613f4212969d091a282c9598bd294171094b4e852109fa13ec2468bad1b9a59ec37c81b5257a2b6c1a58d0709821aec28d85f103fe0a3c5054d0789fa123427d969d084a14845d684e30a3607fc505828f1a0d1236212969d091a0edc27f84fb2d3e4acc5e3569f89fe1094b3d8dcd2d3a12341db84fb26c229f40ff8a03257a2b5c2908ba50df206ec0da834b09c654ac39c846d178a0444183828f14ca17c43f486bb26b912369b081c7091a1bfca954bbb89fe13ec27e81c7039247c45dd83b90ba21082b4ec4f909f613fc5e184fd179e0e7c68784252d2a55f421081d72cb645f4387864f08364d361f1854ca67f075c247441d8836))))) (q (q (q (ReplayFast.packedGroup 6 0x441a8b9c39b050648ec1408d810e1e41f422c9206a28b2dbc5bb849314a9441e01780d5287136062a38d80a1d30724143445987360ef4098848b08b21532296c52d08d93a6e27184009baf1bfcad24dd3805e01fc04d87610ed644343fc82570a4a0ea26e6d14b227536de325848a9593057c5644d9b83d2131428a4d9583fe4d826c7c1792c7d36361b5863b109d360e32b954290e721cc9b34d8184c2227a6bdc343052a4e049f0936a9aeb15aca2e4d5d829651126a1c03d1925110601f83990ff61d04220942c95832b049044d2bad121ffa687c2392226013c1424d09873200fc238800f1036111a683c0ab03ce0d9c27f963729821fa4add87e710ce1fa44088773051e1cbc0f896430b8e02ac2a8840d01b6169404985bf220e59ca3c8c1270f2254a263bc15d068a06520ccc4c703312b260f484c52cca4c342554a6b939a0a3c58e4a5fa35618c246dc27526bd1cd65678ad315910ff69bf846885b300f4a6f42d786ba0e320d9c7e9102210ac2e380ab256a0ff2075c2d7036603ac16c873513460a3c53b8a4323464b3c4348c5106ba28bc5358a5f05560e341a08295202e07242f18287048a405239ac0eb11ba02e4521820d27310c7e9d5831e85b30b5c0d982d881d70b5c0d980eb05b31cdc39a8a77051e31dc4d140eb85ae1a740d9837501d6268c1478a7706ba0e3446d86da81d70dd40d982d70d3a02e4143828504a610e407586db1486342438d82d914ee4a6453580e903fe341a684c1cd275103ae109853d0c0a34240e680eb23f50b6619c81b301720a14129828705ae468ca6d8353145e29ac0ae82d89a134a543024cd58a0a4bb216cc2f3042618cc1718a5f052a0c7c9f082d891b7073430242d785ae29dc46d828f1345236e16b8a7711b606cc63bc0b9050e0a141298a432532341c53543218fba109407442d785ae48a44d142d7952e236c549872303e64b3c5358695064220e441d87d522f221bc16b8a2f09920d140ae92d503260af436342d7a59e29ac34a81b306b647341798343148621a452f829505ad0c861908a4310d2297a190ca9711b62a4c9678a6b18ee0d0c14a8321145e07e48ce93b102de4ef263bc33906b628bc14a83218992368c0ae8cd525a90b5e41e88390f9e1f541918321036e094c16b821305052a2622595b891b7236c4d1828f253e29da46dd173148506ce0d995771525190e147842b299506be05c81ae8367175454087090b82142439684270366190c54b8c7711b6130426493b1145e05bc93e93fd07b2268c055840d101a218c2f986c103522a240fc8a7698ef190c54b81b30baa2a0421385090e020ce45448a77069e4c5c5359517145d236e2ea8a81084e1cb438088db0a2a21143f58d0918ee29da684c643152e06cc384926924ea0cfc51793a314d531de3218a970baa2a042138701262e28bc695827091b707a40fa8a2f241629da321c643145e56343218a2f0366142419c835f151229da321c1e90366175454084270e5a342428a88450fd6190c53b834724d1190e46e940722c106ce28481b3152e342463b41b38baa2a042138d0f145e06cc4d1828f14ee4b3c32141b38366290a321d51714d506ce2ea8a81084e343c5178d2b298e368c42287eb107621bc8bc883903d21cb427f85c104e6236c1118a5f0c7e29ac96781b314ed18fe3ea84c90d2a057496583452822502489e93e50c7e190c3d74d2b84a609743ee8a6a9a1f175454084270e5a14243848701262e4e8c53b8a6b1b6e343c19f86950a2a290c92888391076211417987d510de1fac8d781b3056e4b24129832098ef2a4c63b93a7145d31de2ea8a81084e1cb40f48515107221143ea87eb1a56268c1478a7714864b3c434835d14d6297c14a834118ed34ae3878db314ee0d1cafa8a5b14860bcc11192c905d6094c12e829314d6345e0ae831e9a1f0a3c4d180b914862a4c3848d0f298e089468b8d09152d345e26088dd0d6213249d88a2f26ca05bc0fb816895132a4c2ea8a81084e1c242e0873109f236dc1b3926124a6532c3f487e10982210440895251a122a5c9d884c90d6a28bc424927d25820f64544847788ee102a687c2531526175454084270e2a0dd446e828f1346097412f8d0914d62a5c9d887dd145e05bcafe81f72375342626088dd280e3602683ca930426088c52f8295067636dc39890e92ca20df437687e50f9e0b620d9c37714b6504a06fc0332d09036606c81b301bd33ce1b581270f29187630e85bd0d85335e055929c999b145498684ac98ef05748ce88390faa09c4129831e98a30d74b3c4c3d86860fba60acb1d15560a2c19e8af704ba2c42602c7090e2a1c04996916a97d30c2c5f2c64d0d152f4e14685c917a31cb4b17842d247d165e2c885970a992f1e9e081de81334cbc04c4bbf8ab215542ad90ca9777150429d859c9747151429f859c958344bc3d547bd8c9a0bb210ad4870439074e61e81d3199a36546798ba326be1ea43cf8705294a35d46ca8cf30bc6363c1e581d3199a36546798ba326be1eb43b49451180a2fa489c41d399e630f40e980d1180a09bc6ae8bd11a56085456041d383a609bc6ae41d383a61c141b9837517a234ac56087bd15ce45145df47bd987a2f446958ac128a21ef404d821517d11ef60e98cf30ec21d8c88087bd178e2eec1484ac1857231da0e9ccf3051a) (ReplayFast.packedGroup 6 0x22b2a2ec39f073a4a9c45b869309de22f2a29c0c1116613fc1ce839f28a622b41b58ba311761ca431d85c7084e531c41c88490d1e525c45b869309ea22f25d1c73b262d244e9d4891317461cec98b93bc9747030445985c709fe22ec393945d174621a4456948706d618ec4248201107222e421394c7a9e62292a2ec8bb018222cc4548869115a08049ef945d1171521e2a58021073a0e7c34784b7116e1a6c34988af117a0ab48ee545d80b6548c452545390d222a2489d3a9277a468c4894cdb8e4e1cb44c2491383f2244c9f3945092274d6c060839b073e0d6c98b92cf23521c7437f873b121e249448989091232247c27f80ab0b8e336c349836902ce07cc41c8841109e1d4431c8121091e2442a28c54b0a7e0e7c3188464a3b707e49ed435f83f20d7c8ed543f86ba1b829dec021002e0e7c9de540d852a4b52a04c8bf28070bfca7d5173868a45ca9fec77301b94f9624988bea7af0a5447d8021002e238c08f8127022a0bdcacb8ed6a3bb1cdc1a9959323b94f46277896ea7831d043aa8066a763192cab7494b87360e7c31d863912964f344b353a9a75210dc9d853bd823e119a9d8c39d2a054ea64589365073a4ea49d5c4ef07fd4ea60608965085625ac478896f1b4620ec437917909920e741ff834d09ae25a43498cdd235e4e9e08893698c3247ca9b2c39d29b903062ea80c0a6bb255c34992a712d103061cd839d0182108a9adc16f26dd4d5e1858388a6a30c2c32682ed038e45ba6a9c6951aa54d362f487dca68f0a3c58c533f82ea583a998ca9d155630f454d532f83d213148ff5231899207a4918408d811a0fca57dc30105ee2bea987c4d726d14c364e4828d15e54bb61cd83bd28a636da965d52d134d4aee1a68156a56b28cc1468990a1d343a41c652a3877a195caa652898dfa185a8ddc64d27e945ce39184c92819451629d943ea1371a8cb224153822a054a78ecd8317d304348974b8393220a3c51c4b01826236da531c087011216e23d3c70f0e021a2a3cec35b23990de6216951685c71cec5f441ff83fe01d417183c90796413c1bc86890f3a1e9c521830116351e9e03a803507920e6c0fe94db0dfe03a48c680b52a164ab458082f714850de60ff8075283907fe171803507920f2c026839b237608fc0ff87a72172413c84d8a5b0d12158453182f702923b4c78e91731b0203f4081826f2c9236dc83d868b06f21ce45c184931709298e01a83cb05c60f2482787a72376013411f81ff2172426c52d86890ac20e6c64d91731b0209bc12e964920f61a2c1bc873314f20d0c531509ba09e007c1cd952121364ab4080857f1e3a0f140a4936d1935408609896049ec304c42278db68f4f01341e583c9006a0b8c8dd823f03fe0e6c3d3868923621cec2b083890d1609bc387857f0c9659241e28a0f87c616e23d3d04f217214841068c510f4e0e1c1c481c703921bfc38082ef050e544c7b0828d0f3a18c4ab396212b9e58aa3d3cc51041a413c85c852106de09bc8b980590f4e1bfc3888a0f0f3a18143184a0f9ec254848a2828d141d3d86a89828d1ec11e9e827801f07364ab4a89828d0f4e3d8652a8bc185ee2d123d3c28d209e42e43ce86670c621a5c3d3854701aa11647b090212c422f028ddc035009a01da3ced0b9209e199c9e886650bd242fa171c04d006a092403b879d079246341714c15954e2aa424b8a1c85c709248dd87ab05c61e7475a83c907960c649448d550d061c04931929904de41ec60a87350696563a83dd0d520f546ee3ce80b91d6a09241e594c7050e09bc38787010d06466c18c479d84921e7492f4a3d947a552a3cec249006a01343ce8076a17b2bd414689ca8f3b14e4124950b03fe007c75a8035079201341cd879d06220c641b990f70c9a46ec9e382f08f3b0134124950b03fe3ad41e483cb25461e741c282708f3b36cc0fe8539071a0d3c85e879d078a192c32b8316a17b42f407481f703fa0d8c138479d86de14e48ca801f002a0e6c341930f256a4aec85e879d08d14aee85e8106a56b14e48ca853d0a760f14af3848b0e36115c35752a38492497c29d853903fe007c1e4804d04de4a8cace937d233646340fe80e901761bfc37e83c52c0657a2951c04d03fe005403b50bd88320fea85dc7090505427639b948ca137007c00a92a29f1f0b4410f4f6b8afe192c1e241ff9ed607fa7b1c555074107fe0ff8f8f0aaa0f241e5909b1ec642ec2b590bd0b1a21543fb909ca17b199c330904f1d6a430284ec55527e23ada84dc5ed03fd3e3e7b581ff079217b484e4f6b8bc607fa761c2750b4e489c00482569d6b0924a0e47a79d8617a475a41ff809a0e6c01a8023256a0f241cd804d006a008c95d83cb079242e41cd804d006a008c7b587a700ea02dc51991cf2b3a4df40748091153207840fe81ff07b22baca8f872f092e124c57a8aef076e192c57695a9272e109c57b8af10992057c3498ccc8f4f00d403b90b900f2092482792cb1326326c2908c512c56295c21690bd21363e3c2dd85bd04ae1e9c1d052cb82923c748d982710342100295dc08f07f54ad6903825f05014a761d2802f266121d643a8c9aa4530f142a083f2a3770e6c8dd810301fe03f40809229062e0c646c181fd22160f1293ec4ef08d948a66db83c5221607f4188864d05e146ee8d980b7239d46ae01783a9265e)) (q (ReplayFast.packedGroup 6 0x8e2190c4690dae119a158c46307fd06b62ac887a818317242e389750182250a04ec39b07aa0c842cd93cb086e336c21784390b0e109404e81ad072200744558935056224f21c8c39b064202747ed8e1b007e3f441ea859b279610dc66d842f0872161c2128403072222cc45c95e50b8e07d4922440392ea26142e3924c87230e6c190809d1fb6386c01f8fd1279610bc21b83d50b0e0e440f8802b05f658c4183855b28d10e464b994c1060e23620d6c39b064202747ed8e1b007e3f441ea859b279610dc66d842f0872161c21285c90bea219443c81ad17a60e444b98985025a0c0ca6041ad9176513c0d6855b0cd10e462c38bd3130a152c1258c51130e43cc30f8ff8813b0e6c1ea859b279610dc66d842f0872161c212809d21a60e4445c828d12790e461c88bd32c5e250c41e8879080618cc31c956f126d100e338866905e6314430f8946872313e445988bb1156171c1b681ad298e20f441c883f10f2219c2f786712c9a0bcc62888bc835b18cc31c956f116902761cd839f003a0a3c45d88b903ea549441e8879013a22b49e688b5035a2292190c39b07aa161c9e58425086e10e421789191152243c39681f32a4a2f4c2e3883f1202219c00e828f0be90b7638386fd0d0d0ac6b1785c7247d05562b88154835b0c1c3d0412dabc24f44096936511e1055e0f9842d248104b61ce815712d604b40f288b108760fea096c2b1025a25b438f832105ba0074499836d1296055c4b58391112e05740d6439189f613fc4b4843112c90ac615881e102ae4d844b542b186420e7c1ce8957254e25a40af812d12da1c7c4a5801d12660db416e84fb112e06b60d6879507220ac44b34391824222ba190c39d073e1a549ae415785ba04b44b6871f12960074499836d073a0e7c27c81e90992055c28988391082213ca08935c85bb00742e4893282af125c468412d835a0074499836d025a25ac27c872303d213249d8896702ae25a40af869305ba4c54435832112ca172c427847308f244ac2554321803a0e6c1ce842f2c160f3c20d88b10b0e1704869842d0be90b769d88967003a24cc1b69121056304a446841ad803a24cc1cd839d015202cc45889650866582a0abc12d12d60e6c1ce839f254e135c25b936f0e120744211896512ae0d14264817d0d620e6c1ce83632a2e41bc2019076825b05f427193bc803b0b7409682b1003a03044b281ad12d6109c09682b105ba0074478839f073a055c953896902be25bc0d6896b0e460d340f484c723fe4e9c9bc415782ae06b60d7812c82af04b415882dd003a255c4b788f1073a25aca8b80b9884a0fea00ec0c10042005c1cd839f03fa4b3c08f801d23520e341c3873b05e602e447988f9117e23ec47b84270a22187c0f793cd196223d205cc1fd071a1c0493182530a9614fc39d86310e3a46a496781570172261c4c2951911b1055e1a6834112c502e696780b912c625840ab88ce817307a42a5853f0c6207f405c80c1073e0574190897711c6109c08a95b123fd007600b8021023e4b3c0fe80b906ea00742a2839f06720e449f3916f2c6a08e417982870e1e1c540d6918d00b6109421e956f0272077c2338159098223a431f88e3119e545c46c463f83c604549c8878922f21e0441d814d2cca18fa288c8ef11f630f447643918a9614fc31880170042047c8f942dd825a0e74277843907ed0ac609681f70172499a096d3a9122604b415884f111d20e4406088f308560b7418788f9117e500c27188f685bb0e4406088f3085613041c788f7233a20f43e7838f11ee0b749f3940911f10b761c788f7039222fc09382f728060b7447c873b05f90ac609693a912264d5c158851110d2468c4744511a34623b2247c1f927cd0ac629f92cf09820e44158801710d20842158c8ed12aa25240fc92c3262e0d6c1a1838712a21cec21682f312a6125c288412da752244c1c884c101820e6c1cf81e5114e4b3c09682b1124a24244a6894909fe02ac1a1811506d2057434a81930f0a1e343a8888f024204a48e8894f12a6192c24749098a96008415781e501820e6c1cf93cd10d24d4448f890f12122444182849509fe02ac1b4815d022a3e42492c95510d22492158c12d259e0e4406082b092b3125c2498975276225c2158c0210a960b3c158817d12b225dc4b184ff27ad25660f284c1281a256427f80ab069a1e4c0af84d712b91e4e093836b0f264e42a06c1e5098259d2096c391018204b405588d2825b0e440969357919221a46c6c53f002e0842096c0c107de4b3c096815d119d0fbe27f88d2825b4b3c1b581e511c6233c1a2812d03861f6ca06412d8a9614fc2a4854507360e7c090812d11aa123c32583ef11b922de3878282915f0e6c1cf8488914f13bc489463f87360e7c093812912a24f344bd43918722138c45c4391a8a6229c0f480c1116613042e3872d084e145441d884122f20e4445d873b018222cc27f839b073e4b3c45788a506d2057431f884f0c6622dc9ab838d115a071c322848f116922de19c93908c7f0e741cf868f0d2a1a6c45e88b70e6e0d74ac984be8723363445783690e5a1304a2988a703d2030445984270a2a20ec4379179108220e42e384ff04e60e444548869115a18fc31d88bd109e137434d88b69b1b1cb42609453114e07a406088b3084e145442085c709fe517445488691b1a) (q (ReplayFast.packedGroup 6 0xd3c1c4439d805651a21cdc30703da58da1afc11519b907de655966e833307bc90d41638e5237620a6d2192aa904b60fb953681f307cc91540c982be1a4c27d81990d92223c44681c310ce03242f940c1868a4802010c163246500760ac8ccc802f008400b839f0182119c088811f018205349d89451029a4ec41cd839f279a03042a58021055a11949d28619003a0bcc1af8a5a803b04b41cd839f029a12240e380c12ade1bfc28e870f073a075c21180f90e0e12dc090863327624f341f788dd12a6260c4b081ef02ce0a5416d87d10f9a32bc3e2894305920cec00e43ef825a0e6c1cf814d0912071c060956f0dfe1474387839d03ae108c07c84ff0e0e12dc0908633279a125c39488c911ae233c1b5869b052a4c0c3e687cf0f8a213416485cb06761442096c39b073e053424481c7018255bc37f851d02424ec49e68021002e23644c2895105fe119423386190222438c1f78987023e4e944af829526061f343e282c90676468c09643ef81820e7c0a693b108ca152c29f86dc85af1cdc16b43df8b8e190a0a6c0c107be05344bd83ef09da4fa4a2843ef81824ef20a6c0c1277a03040a683ef09da51420a6c43d01820e741cf846508ce139c315811111b2261c09481ed27760c043f28781029a016c1fb93df087210bc2c388b9298203e21efc0c107360e7c28484650c3211cc24983df277a18ac9ad88e3114a130c3918ba3025a07d41a488a7111e2314420859b08f21452239c0c1073e119430c854b0a7e15242a288d5092e25f49de862b26b625fc4bc84c3112e10f65d1812c87df236424a898487bf124425f40f992e6256446940c1818203e4248865b07de16a207cc0c10a1203e423983ef0f4103e61f780c101f219a41cf839d0a96008415792a7055a14fc00b8211061a46ec0be853f002e08441f780c10a1200841cd91b323e618641ef8493114a238c9bc859b08f10f7e2a5853f0a92151424688d481f305f41f7843d0182008407c88a9236647cc30c862b07be124c246c97f069a16aa1efc02102fa46cc2a5853f0a9215141cd839f11aa20941ef82b5202211c480740f987de030433480f907de10f406088b1091a25fc24988e2891b030421e83ef02fa00841a6848d092646cc9b485aa91631ccc315948c904b05f401091b323e60d3431588e2891b14fc00b821107362094124824b07a903e606081e902fa0fbc21e84c10a96008429f85490a8a22a48d991f30c3218ac45988d5119e238c458834102ba1c8c34a848d094203e2459c3ef0182124c4ad897f068216aa458c53f002e084446b88cf11c652dc1a0812d061e20961cd839f200e40cc81a91c308e203ec3018825088d22a61f780c10cd325f425fc49311b910f625f93b1018214241ce843d23e6186431588a90926238c23984d707f619a445248a9867213042a5853f0a92151446a897f0b5623d426d835b112e04b225fc54b087a47cc36b90f28183030427184ef130e236419c84f111ee135c4c0815f0d26130421e939123e61e3430c8721111e1b1a060c4e309e223dc26b898109de03044bd84bf117a22ec01788a9117a23dc010849f022a46cc1ef449f893e22bea6283a2915322f401788b50102261c32d83a30ff21dac45781112b4e079404d44bf89c613bc4c384f1069a23da060c4e32762261446c80c1097d20b6397828b0be9144600e88c687df4ec406084e307de22cc25fc49709e223da1f7c4f111f103061cd956f0e1e0e741cf848903ae108c0e78707097e22c41b58633276213bc28883ef19b620b44c2898312ea263406084f90d26109c42788411b3520b60f1839b073a108c1b5849705fe26044b9898709f6057c2e3869329ee212405987e1105a24f21f7c39d11b2237446b88d307de238c394869307f610946cd93cf107116ae0f7872309820454aaf88a88b53152c29f85490a8a25f424b88d488e713c49f288f687bf0e6c1cf8f0b08e23c3207cc39b073e22d404088bd005e0e8c3f787f52222205443083df2ce6149429885a90b5642040f484fd098211c423984491ac203d407c81931e161e14231884920e61c8c31048bd87360e7c832847120c522ee1cd839f1d4e11c475448b587360e741cf906d08e241d2459c4f1117d1446ab786ff07360e7c2888488905b00744168a65067a4a5c4b148b187360e7c9d893cd1192254c24b84e312a122be2a5853f073e18c423448ad8c9a1a1a455c1e702be064a454c4d712f1229e34987250d8d229646b84931301225e2a5853f0a92151446a897912fe1a4ca5a443d8042005c21e47a189e223d2334c42526f114460e39154887b068408f421b8c9a0baa04ec21b013a36341268510843714fc00b8211073a086c04e824d216a3f942f190b687bb09248c7421b813a086c2ac855522ce431210dc6690b4a10f4040802f0a7e005c1d4856d0fde1fe43fd910122221dac1ee96730136027c349815f03ca1c84108809d07360e7c126823f0f423f6c7f78d011e86086c8a847a18bc60a3485794a51ec919a621e8081005e02741cd90b107521fbc3fc91010ed6026c6c6823f1fee3d9c14694a48c7f156c2ab90a28bdf05b4197443d8a7e005c21e82108a233f44255d0a10bc6428a23cc425079d10f6743809d049a3aec2f18ebc887742142f190868867581c7d9441b81a202042ac86f688071cec1c443918482) (ReplayFast.packedGroup 6 0x1c0c34381d905da16ac0578703039a52e25f3c5ab015e1304233846503b21c0c0e68711243e4bbc2cd82ef297116ae05781dd03b207340ea8d511d763c2c69285ab193a2f9c65b8d4e97cf02bc2d58c9d1d763a9c6a284611ab6156c1d087ef0ff21fec3b58be71a9a37746a4850b199230e48838cec97cf02bc6a28ea708c2356c2ad83a10fde440475d85ab193a01141e68c01294a513c1468cec8b5702bc7858d2503b21c441768ebb1d4e35140ea81dd039a35445f387030b56300401583a30fde205462b8d4f08c21a1c786c24123f53c2e75380af03b2130428287110a0652ac23290e325de0bba773ccc918721d0c6ac4ebb815e35146a383cb18020f1c6a68577232a00e40578d590ab253ac6764ea7815e130428285030a0e2b7400d8ea71a8e3aa62bb83c49d4f02bc6a28c710fda1fe43af80311d4e0f346a68ced0bd23562753c0af03aa07740ec81cd1aa23584a228c00996f11c46dd8cb7284d2e1617b8b849b0307740ec81cd03aa36025f3c55d17cd3766019811e97cf130429e8be69b1f4c1c44440af815e13046c7846d17ce14f4a0c4d8f815e084c94a82451b1d370e2aa94589b83130c5524dbd89821414281850707ae2b74026801f245136ee23891509b1b034c37b40af9b1a02bc1258889230102be6c6824b1836222405382491b7607340ee80e50ac213046de8c0928661fc43a38c09074e02bc52f4dbd898207540e681a5074e36f4439865b14bd36f6280850319ee31040c480d1136726e44d984c3136936ee0e682d71b1a092c31588890982076428287110a060c541788db9a956119a6dacc03028e35a26d4cbfb26ce34b26c6cd8d1b1f4c1c2af84c10a0a140c108801515b9363644484c10a0a140c2368add0ac2505a6c0cd51182605146424d7f8b2615326b0c147029230026a5c0a7252a3406a26936699bb07d424886391131302e01e8c0a99b720d42674caf82520662655c1ef060a32c2640cd3b057a37825f3c46d17ce1192624c03d007e302a607cd8529aa34b2602c4ef0c5647d24fcc30513f119164a6801688ff191423f4a8f867e481253dd50b266525e64bc8a81092229ea4bcc493151d111e07a8446826325e40988488973b157433f869695b719841d087f50fe221843a390cc95af1f9c43387210b9210b4b33938d15ae17d2514c761284922363a3948b059e28a242ec15f1119204eb1f86fd25811eee271846c8eeb07cc06d475d8e5a17d22dfc1f301520a3439684f90b92204c40687bb0eea218c8d3827b01ba036c9c685f5007a009c2d385510b7e216442e910d22021d743b4870d2916019ca12815d19e52b5e2de828d0b9207cc054872d09f20db43f487e110821dcc8bf962f0a2a037406d91a704f61ad4013807f0ad6212432f92be95a7125431c830529f128a6a17858c931b015492149878b2a163c2a649858e5a49b2362c7210c3e0c0c36292c72975260e10991e30af24a524c0c44b272e136488e497f82be07a4666497d885a07cc916497b885641424bcc4872666193c156444981ea11224bbc4d30a3a071c9cb497581ba036c01f80270102019ca61809e92e70d840d54971a9de055249bc579126d25be305856108fa0aac00a8223042125b6014947492d715ecb0c496988aa182c087489986062264a094017802e4dc24b3c0171b01259600b8d8e81bf005c06f4597802e165a0bcc01702f11a9600b86a492c7005cb4c4177802e05da025c0170095258600b965682d7005c0b5495f802e58ca4aec0172c91256e00b92ac92b3005c9804957802e55f24aac0171b51254e00b940692a3005c9a140b7802e02da4a7c017273105a600b8168929b005c8e2494b802e4c7244fc017113d252600b9196928f005c8ba4943802e43da09ac0170269008e00b80228a9b005c2a6493d89e2474a308c343270112c630884b108b524de00b91290b6a05e249ac355023d233e29e88ce917f0bfc45f4669869619a2416c5c9105924ce1ab91d48e2f1c5c60249258d42543a17dc1f505f522ee39588ba923f1ce494949198ab64fc2489c1f515b524460f89636921f08fcb3149098c8e58a2480c173190123ee0b98d7e91f305cc60748f782e636f247ac1731b7523ce0b98d4a91e305cc62448ef82e63702476c1731b6923a60b98dc291c705cc6dc48dd802e481a46cc7291451235e1b594f691ab1c7ca9a48d3868a4e2a468c1e923fd233e2a195c89193131caaf48c785f23c7a462c1e92a8122760f7889c917f125c9e248bd85e6553a45dc307173922e617c95be916b0d34ad048b383c65472454c72327b9229e1b59386914b0cec5694897a4765452446c4c72721095619182550649212e2dd884690674e6c28a4825805e50923e6c30f08051f160fc92fc84ab095416947a185021c040e4916c8dbb20cc1d046cd81564992365c4c924a50f7e0f883de8cd3131c45341bf85d60ba437f81be8c87173c14445f38d9a1b9436545cb892e558a2d5c579048e47922d4c0170c561c1cb198d548a97171c2464511806214422a4c70f0e021a0a2a2c6490b0914fe01880f50a23212c1d444ed839207440d244bf95ae3b9a25bc1450292386a246c72f2495027600b86250c5a4e6200bc017013911e61468e1288e70c3c62841f78e6207da21ec59b04a10bf639c82fc88470d9c0af947a87df1934177439f8e76)))) (q (q (ReplayFast.packedGroup 6 0xae4224840708c631c2224cc8d0e322222203cc1b0cfe0ce420340c9864e117c15e80c91a8235cc75a8c03005211240539295007a36d4033875f0ff24d9c6af44498cfe101e1258703039a101a064c45f057a0a4c19381dd03b207340ea871101920bb46ad85610892029c6a88475193a141e12083910022084223ac32722ce300405786f108ba353c01e8475196e351a23ac32722ce300461c8d45078e353406995e51ab1112619380af0de20af46ad845d1a9e07740ec81cd03aa1ff42248d47196e3542224c327187200b42b08587064e02bc37886d703ba07643818505039a075438885071aa21a2c31885431a8a203c1e28555075230046b0803928cd032622f8be1014e0e9c15e80f304121c540ee80c904923ad4137925f050a337c6cf853918c23484487807f072600c44078cbd1b5a09d402282148193117c5f08bef039a0774072845f02224a5405786f10dae117405383a70a02315c5fb8c23182630245ef8c1117da155430183a90fde1fc440a8747088e11242c685eb08ea125424885ed0bc6177429f8a95134206140644c23990600f41d385010a0a308c6208d8901a2051c4b689a1133a1d7c24888570b19308e1d3944097ef029c5fb8cf71a0600f42aa9579182f46244b64bef97c2029c15e82931b7e32025f0c2bd05261c540ee91670abe092c1378211050a00445f08c610222315c6408cdf1a42367c60f855900fe37125f0c0af0de2076438886d70cfe18c418b8543250916ae4d0899d0922268a22fc3270b56117c63889f798361c540ee81cd22ce092c1378bef18ca0a146338c2318d6039413a80d11375117e1048327015e1bc422f88891b1e353c1cc80fb22ce3774600826f1ab2327461c8cc919da00f4013807f13074ca446d487780224d8a38cd3071ab516ae1938d4118ea4c1c60d4327815e1bc45f0845d0b56157c8b387190e2a1c2c0ee870313ee2fdc67f8399190a3394305846318d60afc01480f519e230b468183271306090460b432785e6076438882ef192a0aac102803d19260c9c3aa8877198132164fb8be1015e1bc415a846318d527de38181cd05e645b42d5916703ba07643888c9f01ca32841768d4b190a2fbc61189f70296034417a89949a970764179871105da16ac8b382b518662fec068814519a7265417a899899432f842d5855f0e321c5438581dd0e0632844c182410422004400a8237252e11f2650cbe10c1607342d581d905e61c0c8b6855f0e220bbc52d82ad002a166c10849f797de0734179870322da077428085051846039406889fb13ee26642498d80993f0fe45f04c998d6215b25f0c5ab0abe459c17981dd03b21c0c0e6871117c2084c1778c99231e45b466982b7058232840728ccf1866339464f8bfa999f02bc66786f0993f03442cd8c9e99431c0c0e682f322da1c440ec82ef22ce07746018cf101ca328461d4cd38e06073417985ab22da1c440ec8be104260bbc8b381dd183e34840728c61194303443438c9e99330bcc38881d917c2084c17785ab22ce1c0c0e68c991942334c51a82f522da28e2650c5ab0abe3264108801505e61c440ec8be104260bbc16182b7058231ec6368c2318ea0aa4137831b18ce1d0c6454c99839a07642d582f30e222f8410982ef0e0645b42cd8a5a97c316ac05786f117c20b0c15b82c118ca377464c8ca1199f04040d091b298cb157c38a81dd18ca31d41208579182f09bc10882851817004411b4be18b56157c38a81dd197a37741208579191a084415f80111ae64c8c11b45ab814e306c16185ab252a1dde69085e31bc116ae179871103b2084c1778703039a1a2ca5c44a38cce4c9a1fcc0af08c61bc2057c5ab111202bc2d58c1b07f2052415a8d4a815f16ac60d85ab014e02bc6a294330ff21dac01884c118720ffc0c4850b284a33221fcc4a3181630242d58c1b1112302c05784c103b21c4460b929504260bbc6678189005a2f843bb91011af20f246de83f89af316ac94a80af1a8a222426085050a0635e40aa82d11b7234b2667cc0b1881305e2d58c1b181602bc6a282c31b3d302e60580310b56306a5f0c11901de03cc07a8be121c234ca605c5ab014e15541d487f10e8e22246058c17199e502c6a5c4c108ce535469a4ccf8b56222405784c10a0a140c6dc8d24982f16ac60d80a70aaa0ea43fc877d015e03cc08c82b5182d302e2d5888909824a5423644a38b56306c08884a3199e53542d580a7015e302c6a28d250aaa03cc2888c17831230e2605c1110946333ca6a805b0b56029c605875f0ff20ad46d44c0b8052019c60b8c0a999f02bc2d595b11a9e352c6c244a38b560444057843f2b624a5425193fb1a89128e2d580a70222016c21f95b1252a00f401480670eaa4404a4a8ea7094635f42858d4b199e09d467b4d7d8b5602bc6a48d4b1af93a9e05785ab252a084c2818251147d334e6ad8cd3191937762af8241231d334e0a28c1e98af315c018802b17dd315e63d802918112f9e28285071d5116ae2d58be729aa315c6698c7b056a34b2669cddd0a0a13042818c5715ba03bc5f394d50b56334c636814900621fb43fc877d023206246194cd39bba1414260850318ae2b7400d81d9015e1c445f394d505da16ac15a839122ce31946698bee872315e41c84ddd98ae2f9ca6a85ab1a6a0ad46424c5797ce53542308711015e) (ReplayFast.packedGroup 6 0x25ae7da81891cfd252e09a848892930f9c515428982f20a2249bd0f507e5243ea1c88810ec111d623a82ac911716cc1f9488982ee0fa4048417582ea05c40114825828a542240ec0272271203ea79916322bd1ff622595c484d309a40ba92cc8eef014c02781de8e37109c4d0410d821a1854a4247198056363238ac55321f91c4601985ea8e17077c0b585ea8e07192c34546f18cae04dca888f1d004602dc0ba81de8c1f2c842618b26814f029c4c64605814e24da2f6c0a712d517ae05391168a7f029c5e3450f814e449a285c0a72cb1141605386048a07029cb2f4501814e4cb223ac0a70c1d117e05393ac8893029c9dc4107814e041a20dc0a712950fe6053931a875b029c8f143a7814e464a1cbc0a712910e2e0539128867b029c38d41df814e077a193c1e7067a282c90142c7814e5964543428992ba1a1a10bc7392c7d07761a5925083b310b459141d582be4cba064c3d10aee1672057c53d0b39029e05380c903aa076438a81dd0492459c1378143075a0a1494340a7819207640ea83391b1e27dc38a81dd014e09bc125855f050a08440088be7250632b464a8bf3197232946148ca7028e15640689532814f076406480af0e061c440538683075a08f418b82df05110326281850501920b1c67294ab03b2363c10b42c78426077438a8287064e07646c7803d03aa0ce44fb80af01920b1c0a3838b014e25b4234875f087e1fe49b38c0e871707646c780af03aa0324137824b146611a413a94d519890b1e0ec8d8f015e03242828503058e34d2193c21303ba1c5414380af03aa076438185010a0a1c441c5824922ce09bc0538683064e09d457a8af315de178c2488dce871707646c780af0192141428182c717f50c9e0ec8d8f015e03242828503198a0b1ea558468851307640ea83391b1e27dc05780c91902178c6724217815e11a20e6c661264d02be0ec81d5015e1bc436b8289173a029c1d39295042e118c75a95d918ae196c0e69327181107360e681dd01ca029c6118bf685131864064832703aa0ce416387c71116085c05786f10dae07640ee8501039a140c69a8c331d6a2fec67280e5028e03444d2899f13421a4c39186c6842f075405786f10dae118c0ec80c918362e746364215848a528a0eac0c9015e1bc410b81d508ba535469e41d5842e076406481d51a7a34cc6948eb50ac22fec10a80a7252a34b41d381d91b1e0324636802926ce50f4672421583b2363c0648c6d005203d41cc824b042234b40088be7186634bc0c3803f072e33142858d311a76106c67241d5842e07646c7870b03aa08541c583350512459c125855f0422315c008801517ce11f46d68c8d1b8e318466f8c1f1b3e0e5401f80f5030e0e5e440876110490a2638581d507160cd410a8217072e306c016818707f2029c1448dc719be307c6cf839901ea081c03f8c4924924d9a1fcc1d91d6a337c6cf8cbb1bc10e5e053821703b20e5c75a8776872f1c2c0ea838b066a085c63082899836029c0ec871503ba1404282860b0ac24a5423e8c8905560054144821106120c345fb95d310390e2e10a821703b2363c38181cd03aa068c1c580a718360e9c3bb8eb5252a0e341cb8c2d17da00a4a208c40872f07740ec81cd1d6a039460d80a70a160e5c606808110be1dac3fc943318110e5e94a821303ba1c5414380a71836142c62483f9072e33ea1fccc1b030e03444f0439781020e5c016820519fe03d43a0876110bd0e2e129821703b2363c38181cd22ce092c62b838d071632a46308c1f1b3e378420d8d208717076433f8318842b085c0ec8d8f015e1bc46b38c751ae60e6407a821509de2e7210ac38b1876142c6b2808103b2363c63a82171ae63ad4601802901920c9c16387c30f9607743818505039a029c94a83a71892081410a874d04e61e8c9c9936b19e20e34072962c8717085c6b985610c16076438a870b03ba140428281d5066a11f464482ab002a0a241088309061a33c4ae98d68842f140c28281d91b1e0e2ca55821718360b140538c5d1add0e2e0648d29058a31b210bc55f03b2092c108801117ce459c6c78c57042e0b146b38c031abe30ec6b1839901ea156c01f83a90fde1fe43b588811996142c6b2949d19e1085e0ec91671b1e315c63a8c7b0ab60ea43f9885b1916156c35e910f28e231fa0ecc0c9064e1c5438581dd03b21c0c28281cd03aa1c442818d252956353c1cc838b1ab617ec1fc8d41058a31c460d91671bba30041778c9d050e33b49bf8205066a142c6a48d590db630e407285570b4a1af4068914113d6085c4ef43f984de0c9c1fc9167180203246928ccf18e200a428185052956353c07a855f18720e6438a81dd199235646768285080e3274120857918160842203c07f040e00f44c143f9864e029c61c826f19923564193838b1ab60e9c281850501923494a558d4f0bf60e6463e87ef074a35121c5c32701923494305871103b20e2c94a821305de0ab400a82ab015e1bc4381856104220fe436b868b2bb10fe638a870b03aa1c4419a84070a161534128850f0b090e2e1938d45019234941fc8c7103aa07740ec81cd1aa2459c6b0844906360e2c1378ee687171c2c0ee8703039a07541c5833504ba33b40728c9a8893157430581d90e2211f4155801505de090410844078e16075498f40c9864e02bc37880c90576)) (q (ReplayFast.packedGroup 6 0x19e42c786f1234a0fcc1d384d709661192604c3cf1ed634f4378c5af181112e61ad87c487f302dc1b784b907962eec1fc937d2b3a07f4074910b016a34f21fcc0b7062e4ccc05783fb1ab61bc41fc83e115ba14b4277921c8de335146b940bb817603a21fccd5b06de00cc6ec807703f2011c1fc84210e02482a373d25f0a7634f225cc317016e12e41e783fb083203a46c244b98a4207648c681fd079e01c4036950b0de2520c29c925e816f459c6948319016e0fec1f18ea7016e361418c85492d360c443268d551b025674038806d07f60f94011937d2b163714178950b1a5e4a6467d90d4816f3ad418883191b0a5674038806d07f615246e38023016e023c8e792631bb212e41e7920929061b9c9f644b9811e0fac03c80c500d636dc1de8d4b09724d6418d8d630a9e37826e3c31106323614ace8f61079e48246e394829d4f0f3c1dc8178854b0a941784deb9116491c2814de39dbe3f8c1628fbe9ac7358c018802f1ccd37866f083a91d063f5c7b985a713ed37863fc876b01363a2c2f08e8c9b9f17847fb4cc199820c041828b1a9b9b09741b14dc7a7da371608093c69b7f045404c471b8e36266a6c2c03523de36126dec5b50b622fca6dccd5b09e23762464c115119131ee3998c7a9b6b3ae40c38f249b5b44041104da98fba2c126b0c2611ac1367e0ef827d07dd35060ff8d408dcf1b9c2964d8f9f7239fc7d98fa91f6e3eac0178559075215a43f787fb076610dc2378a3c9b1b3ee47d785e11f6d36261f18c869b0b5a3c03b408b82da022a6c0c7070dfa1a0a6bccd79286935f68a383b09af3280425340af8a8602ba6b9cbbb1a7912c625883a69adf35146ad804b2bf535a61318022917b22f4a538fb70cc23eea45fd2b5261a22fc4e1c9bd051a2b9a4bdcfa120060af477441d9938625ec0ec4d6788b611926b2c9550841358e741802d1db93586117854c9abf19444ad4cb999723e626adc01523cd3566236846909a6116a6a3d50b0b06225a1fccd4703360fe2657c493195d25fe262897e95af0a3c56b442383ce108a2dfc42d0b7d259e29d8966997700bc65d48cf8a8e233a622c03718891ff60f491568d531aa43fe4269817a09a26a8c42b249d353e039806f0045236624b88d88f27078c3c94d07a5da01aa3c8c42b1a0d1bde01586f6884713ec211453586d61e42220c5350881020e10380829a9b4a8c999461d8e4e18726a5c6572a21352620f950a9a8f376407f83f89a8b004c8c342a782e20a9a3d7c5fd0f5d350603b80190ce628f269ec3fb07e6135c20045cb83c6172a667d4f5199d34ee0ae93909a6b250c1764d33abfe2b42622cc450161076e0ed8bb69a630d5c8a583208917142c2454d2f84de5772656ca9314d232b454a4b85970a0c0417a8a5c854f0a9c19a4d2d8212077a694c1ff079d349618783629a432de45a18b77187a2d3a681c71f0c3e19aa5cccb37069a2a9a153c265054e0cca452c8a5173133fe09a848a8117022c136410788ce041c56e44b1896211b267dcacf2b1d30e661c833c99ef07b4274c34909d124de49b854c99e31a8419e4ced8e121b7a378c3730de1339693f811d19bd29ee6c1950b279912e653d8d8282ef05dc25c4cdf839e02444a14099805e026453e4cd5aa4e2c52668c33502e211d41984ccf86e6250c01181df02120bc2649cc931631332e5968a4509262cda619c54d0ca630ca664c37103bd33161df8022998328e41818a42997b29141828b38896312c42344cb99f960af476d4cad987a2972654c5550aa23f5a653c1eb1369329617f89bc982719441764c0f9826303a650c1d705c20a1a64fc3fb080213542534c9d8c3e284264ac65105e131d617b8b90978331d41828bc098eb31d452a4459a67a11649da4c939472124c58a4c8d8d561a9c4c34c8b8a0245aa644ca532c422dda642cb0d0d2a2cda338c7270ce1320e19b86a71845288617c8a20832f45ec0cb4c818a0a142c23446878e1e1c043434be997d244ea63fc5772cb531f6353833698e31c1c6384c7b92ba1a0a63ac2f9148d31c62dc865098db1ab4a864c6b8ad615a47a945cb822a5a020edc61f1769072e0f785ca81cb072c0ed80e498cf4824632cdcd225d3186277840098bb141487943ad828e38f2027c37505060a1402783ac98af013c11c4c49980a56a2620c7330a0529ce2648a72875b0eb411c4c3b83d207944e44131a2a604c25c2cb8514e929e653c8bb698733354329854c976718ec17c923894f329e42498bb298670ef42c24c2d99a2019a4fec9fb13c627f496f8998985307bc4cc4c238d56153260fc3750bda461260dc0d100d1304e8de8de3029237aa608c4ef08c9303e8de8de68ca31954328854c8b5728342d54c0d88c6100229fc19b0a7d302e2e985cf02f21522604c5b30679300e317854c97e719dc33e833c821f043c46e4bc79436285c45a89b688bf117c0cf819b178d2fbe5f9814b17dd2fee5fd8c03212619948424c038cc6199c8444c01870e0e240e492e297f740fc81d8661206d2fde76881451f0d2fce6fa81491c912fbe0a28f0e97db1ccc36d4be79636124458a4be18d7e133a5efc1472af214443fc800b0ebe25b25e3c13903bd0a9e153854c96431cdc87440e983fa03a2543c1010045282e35d86c11f9527de8dc943893c305dc25d498d8122008a4c1c2650b71) (q (ReplayFast.packedGroup 6 0x4eda75fc94305e13aee0c38ebe90432084a934ae38dfe1c1c3878c388217042ca9e4acb95c60d0c56549b5936a10ac56c47138e0e1c3c3898c38844308841564eb996ba0c145254ea781a23e9274ec73103a93a067d38e2b01a23a5a703ce0705860adc7784e079e2a0ad480c4deb806200ac6fa4087814e077c04380229bc344d474e4dd9a86a09c26e7cb1906922cda35dcfcb1f921aec7e24dc79c0e09d47074dc19cce034c7714a8f939227044e68a8f137d36f64e089c9259627323c3d5d50f0e26ba6dcc9c1134e0d2c4e64cdf83ae337a6d2cdb91b4a29d26dcc30506022ed26d6c2bb058a3bba6d2c3031525363e5828343163936160f289a09afb07cc0f4898e97b3131c5ec4c7f89923702545ca8b152a124454b4c038c4e300a4bfc97f2955258e10d8710891731fc2a68963091535ce08d895082f7006c0bd4d6f9c66051c77f4d41886a3daa25bd1b51a8212da6b3cea907a112de7d984b71dc91f668db87d91f5d35662a383f507ce359a6a4c5010a9935164c889cb060e2702687c5791a1d190e234846d09ae52aa135c26b0c8505ee00c817b0eed22be32882ea893b22bc24e4d41829605246f84d2dab46444a694c02b00c534462aa855920b933ee781905f057a4022678c55d0b3933ae4c385b10b6a0e2a673d33314252f565ee849517a9336e6a49208999f07b4a724cc98872318257dc56b10e51c4657d8710997b10bcb1e4a138f5644640354581898e284a244d12f0f56121c2448581223131c62e49244988b042419a404980920aba604c73b1a212f969fb9153140129c61a0834d174128d659a842d139525fe23484af08d925c6238897092335a0c93248bf84c21942321c8dd0c8514fe29f8a1908562f2a29fc427085a2822229c6830a16261a224c5c90b8e2aca196c69312fd07fe538849114ed06ee1dc8452808f011c7db41058d425982071c42d0e3503867f38dcf1fe901de3878c7080e314e4907406d8dfe0e22025cee3058a3fb2024c1051a59011e2f08fb8808301c41e6804700e20cb4025804103fe1cec171804901c2038c03681bb2c690126196804b1ab64c5c6ec404780e210e4196804b006635146ad91f900ee3764024804703f21e7498b8449062e1bfc6228cce865b0cb4020804b006601c46ad83cd2bf635bc6ec870f0e02302c8ad8d410632330429f48538e722f92074c0e914811c4651a82f514711b9e08a88d081d303a450e46cd9b7a05e229fd14f24bd02de1ad81aa809701c421c804b19e2507405b40e9946e545c52240b7809601040ff805b0a7e0e3c92f91e901d242f405b914f147a4ccc45f453f8096356c660853f24be14f48a78d59147914fe0208d4503fe00d46b7870f0ce513de39a834d14d5012ea0e807100960f342a494211ab613dc39d963f190214b227bc04b00e20f342a48041006a35ba025d41d008207fc0258316808301c402084391a8906ee18b831106de1cec1c687110a7e06ec230963e88371b3c350888b07fd0cb621c807086530ca4157832d04e10106038843900810886084810519920aaa020cd5b00820dbc110803323f2376403b81f90092011c20d8449033606748e6838d0dfe1cec18b82f108fa452c2324221a83a01c4020929f04420f241e68d5b084a11b423484ef09e2454c01a925f00ee14f4024852d00d619cc18b86ff117a0e241a784cf197a2cd458795171551133e76c8fbb057a3e5a110d41d00e20f24025d3331ab614b429e925e808301c41e483cd1ab6109402086e7006647e403b842f1b72012c1888cf080970ffc023804900720b3c32683ef29ea0bcc025867d08c211f49fb8dea809756a41ff83d900d63764273817d0066016c2a48d8108ca1a0c02585450c2a116c8a5871d09420f9c224854d033e153c9db825309ee214cacf822107423f447e98fd70d8229e436689de84431fbc3fa9101106a133c110891917c315c47ef44cf9e923d1436084ce923315ac11044f79f923ef47e38e811f7e3cec27b83a50ad2567c6d687ee90a7214c7ea8fdf1e8e35f41d0485392320e847e68fd31fae214c3608cdb0ffd24663f787f50ff620d44298fe317c23f7227bcfcb1f7a3f1c7408fbf09ee2462373c0410dce33c2464ccbb1ee11b9e03883c91ab60c44999925f1d6a14f42964043aae62322020c07107920f34212805b063233046758ce71f5239fc7d58fb91b1e0e9401780090072010402187f900ee1dac0198ed9013e026c0f2817f1b4901c68b3807087f316bc2d983a7177503a601a9215018b09bc60040719a5201c205dc129148101c6074807107f63a147e7802f1b0a03148c680bb0df233ec7bb8feb0ab24bea05dd1671b0a03140388fe91f9e3fac2ac8e851fce3ad47f68661017503a601a91ef01d10a262aa9429005e5052074cd2901d20bcc01a8c09198103a66c280c500e23f3c7428faf0632196c01a91ef1fd23fac65480bb9d6a3fb401783a90ff21fd43f9876b10c2216ca1c8f7704de3f0440c86bd0a62188205bc305256902d62c7828880e301c405a80bb1b0902d61fc807101d202d437340719aaa361403880b7181202dc6608fb90bc2459c7db4d5583fe459c1e74cf1806a30268f7925f0ac21a221fcce9b03b107f639b8cf0816f0fec05b8d8507f21cec0fe80e9016a0dbc6044cfb869e50d2604d59d26fa442c0368c090cfe) (ReplayFast.packedGroup 6 0xbac305854c92bf257c5f642598b4e09624b1c963198121b6343957e905b0a2ca3e882c8e4b0a2c416886d24c11b2639286c899db1c046764b2186ba2c828f2c59512c90b2614a82c9246e4b528f1d1e3154e2cdc594844b2321478e8f184c9098a2cb42258b32a3c72a8c555844b18fd47561ec8d50849f093c02050839cb6386a4bbc4d3089625dc28e87072a5d3c3e88094b09d573aac70e4da9953e36a458e4eab828e3ba2737d2ab2b364ba2032c06523ae52226dac6ff251115ee2bd8e6f1b6915ee7878eab0312420a20bc57b082d473e02a8138a38b03d43a24a0b890a04e235fc6bf141640127ffcffd0d7a3ffa8e1c4a7065d46f60c38eb2a3770af47b74745872a00fc3a24f758aae154480146598ad6087a306c5a71ee9120e241857f0c1a19628dcc6ed0cd541ee83d95b6a36f156437b51b59b064fb41e24c3398662aa2853c03d1c5519c68fe8670a14b3f4c85285e3214d46ae3518beca34b0204b3951958b4e46525dfc05700451d9e3b381188aa72efc2a990ab0aae42a22a9c5510aa642b28d1ce65058a37f28cbcf17058a42b28cac55728c9448e31595bc9a5300ac9fc8d28980b151c6e84b93980a4fd2258c67f09612e3ea1a93aa95872e4c56184c7171d13460c484d0985317648914a75922630a24fdc91314ea07ac4fd5193a00a3e8c15e8eeaa323131c2648b2ea19b4334a9c8a409b0b078c6c2518d95d20a344df42c7858e551c22d4a75922630a453a51899f1a01fc759518784ce09c28c0c01f089e33fa098d333026141de2cd83d69e2b399c74782bd1cf93bbe78a842d1ddd372e37686c2985307cc6144475a0ee11d260fcf4b1d920af479b4b918336047a5bfcc1f050d2b166e58a2481d703ac17b8ac517222dfca8b8b94a2eb13e427e84ff177945be33f9210a2c7458c7e1516b9f2e3e9c15c8ed8a2c73b9415c8f9ea2bf007c153826c9da31bfc76846c38e3e1b0a8abca2d278628ba736c0d11cd902d64ae80b50d15455666f83eea29f166c34441cb860a072a862c653218945361a892e6a2831ce438141fd86de07f284ec353213944e603a80e684ab1bb412a51358e3e5932672c1d719c917ee2fd8d0888b314f422c512b83ca4a3a69bc55b2355101e01384068d8b0d2436245c38b8617144234c339662131459a4bd992f22b62572cd3704a12b862268c3295bf2f645708ae509862b7a894c24b04920f5a893c4f1295926d696790bc826b073c0eb8134936326d421689b0a0733be40c6818b1cd126c64d889b482d705ac0d44bdb823a046c0114bd997b213242628bda988b0ab462282aa9df33be481c81891d2d44865e0828d2a25447666f82eca2372cd457f82ff14812b6e2a98ada9bf305240a58df89afb07bc6be51198cc61c5288bc8dd2227253414249ed851a27b2389c6ff0e2501361e783d7009a47da885cf0316220d0455550dda3f602bc44f40c981920f5a4aac6510a9a25542c9822b07721612869d0dd21a5381e70395f6a1fb0bac17486ff255d43de15682a7055543d61ea83d7086a0f12876cfa71f760aec7cb50dda1ba3bb415f8fcaa1bb0b041618edaa1ab59548ef50d39f4e3eec1628ed8a19b54e46be50c5877a121a1bdc6ef06f542de3e79528a16b172452647a5851e592a299c9550f49120624a8639025214cc24050b1844a254211dc951047542be7e386611f95428600a9089a90a150ca4750818ad6370a7f7d1df1fde326a83bc371055101ce0398d4f20eb097c5cf507389220a342d5506fa6fe36c4836c1f912792afe0e4911a80eb01d40204a4f949e0d0c5119403157d419657b828d139937462328f2b08b532266e89638942f227c94d8b9e93e3464470b40b789e202da4f7c9ef13e2285a248cc892c46124452a506394e22364565410f88aa043a78acf1513f5414602880c2a07f32341995029ac4e477c24b8c9a9e57587c2364ac7a6622aa24f8c9b71436545c4f84a4f9462500c56349ef949e27bca0189ab257627aa779cef321123cac15c902888ab227c22a8b9e978f227c9da8b9f91ba0a02566cbc7134529c65388ae506862b32565cacb06822e7a5eccbd917b940de463883c8a2f07a428b501396722cd42648aa89de73bcc16282bd20253bce77982bb1e1d40d650b89ef9432279c61e89ee949f26544d18997187a2692248c491092e293a819d6131f8540468c282869837051c60d500f88da1194803c10323653fbe24a962c8f0f48bc3c34f1d9e3a0f5a7f2c0090ded35ce08e8d729fc70cec54e4fdd9a8e3f727efc03728323d4a7eec89f0a86225a57dcfc71c2a3ef457d8f3a8097012c7e047538ea6522a7dfd4ad236603f417848b7a28a325418a410f850207440eb810e854b22dc1524f918d1a08ea7c3c3d7082a0f527b2cc0b05053d4e141889f05021c3c38488dd02024dea7a2c8dd05093c9679d8e1527f63ef2152c89f0502075c15288dc9e070d347814f1f87563662699d5e31a653c7621a8d36959f0d0c19d8a78914b020437b47358e6a2b3c4524f15884e10b44fa4f0ba1c6454c2334f0386862a72778c61508c93bbe2158ba68e371c6c2158a7e909f17244274ee7948a28fc2618a409dbf21dc1e242318356437c86e811d27da08c43854ed18e0216124d8c42713612636094914d2a4d04d6048813487770eec20a84111319184e9bf90ed0c26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39cc44d8f13182e3b5478b8391042a4a0c1678ef51ac217dc6a38f2301f629f43f780ed06820a7a6a3c6091a530aec6ff4c17a5ae226e125930701ea39cc78b91671bfa486c008826f1dd63b540688dd304e609d49418ecc8c7f034406b8eb681eb03d415e8c170c7e226a38bd2110e2e2eec6a4463f849619fc31f80f522ce351c2af8e5523f634a272acfc9030e3a326a3d20d1c9934a60a38d47030e03447ae906b007a34a26a3c2b91d5d305e1258c171a123b1a60bc26f0c7e092c8b3921b004a004469b8e65215a40147ca80d1182e4a0c1398dd29a6f092c684c67f0317062c1ae83188317092c8b741138912351a07ac63f243600942af91670226062c4128e2720363a4c80b867f031209bc8158fa31f061b5c103807f0c6211742fb902501ea342480f83c72046280c883418b8c7e092c8b394212436009400a80112112062c1378c8b1d8e305c7324c8b88fa0d5c5ce4c17828e42b47b690051f2a00f406894bd00c6148c78787548317062c37b889ba12a061c76346f7973a1b4c3678c8a822718fc125921b002a0044983916702260ce40c38e95202e37bc9a590890ff239ec3af803d12d9044e31f824b243600540089167182e09bc37b889b0312044c6f74c17a02e39348358eaf231642240a38f5d297a03447e446f78c7e459c137889b02261bdc72f489b9c4e406c7498fa31f06051c2ad80d11a6e226c811803f078e407a37bc26f0c7e092c8b3921b002a004484481131ca237bc70f8e0f1b8e44c469b87ef1cb244343e083f51ca9044e90d8011002a092c844826f004a051c37b81131d8201fc030411381a23f5c7be8f4922620e4c01e87ef0226220237bceb31cf64d2c01e8c1680c3051c7608f350dee018472e8e7a9e6b3f5c72e8f489d833e3479a8e5d8ab652f237bc1470dee01867af803d04ea01843aa910d2202095c29494b08def156c37b463f8496459c90d8015002239748518ebd030e062484390c31fee0344760902721123d9c01e91b9219218fca2751b98dae2e72760c24b1d7a061c843818921860af486486d722dd32ce1b5863b196505060a0813b233d062e8dc818b030e3b028dcceaf0312423280bd017030e3a4a007c09300ba003a75dcebb031606247564ebb9d76422a783cf070801462e2ab855b20d544de70a81471f85441621793aea07319847a34065807e01927ffd13728e10326064855f07ad3cc61de83d49b3f172413d4d858dca46e236fd4e91d9d06164a386de81e301fc2ac87190726169c0c2817f004e15b443d86f70e421fbc063910d26be17242fa886b038603c401d88808433441410c44598a8e1162668c3991ffd29d60158d4293f727ec2848a74916f07a46c242338472150c29c91130465222634b88b680870d34021432986e23342084c109065120de1ba8d9e89e7006444444b989be12e21acc6a309e60d6441b46d98c561b62797c8c501a222ca780c36b0e3e18ec37d4d7fa3ae25b22ccc5991afd3be60f181e503ce266274fd0391df23a7c0c38f0082ef4fdca1a81769e4303748c5875c9e3318b42ca86888b7346c43d385b89ceb00b41d487f90efa39d409e4eed805a217c0c38e75801a04626ffcf311dda3cbc7908dff1dda3c6479885591cea03448de521981a248562aa91bca39b199c0a591d89e5f178c79751bd9fca513a790c3cd1e423cc42f48eec994700fc651942ca36f034ca314c5783ae0bb462b4581899216028c0c723195d3ffe104944a9baf482417546bf870e375c1c446bb8d761afc7ff50ed84924732816ccad18eb0c1463a4f99a05a3e62853d1810e0e1c3c2dc871280db0c248e68bc5295a0c240368d34911b1fbc3f89101111940be2ac839ca05b3f2c15b8fa6a03b47345d18316a03310b4a01500da1da0acc1608824935f1e944d74fa58566338a371d4371ba91a66371948a853b1a6414e93349ea3097c13f870f0416256a799cf491e6639dc65d8f3c9e9f3e6c76e82bd1fb1184e0b68613065d2e4607f8b909def429c7a84ea7ab9649f274ad1bd1e2d24d6080893526fd1b0e26086c2846f002401c825704e608da571c35b03f204740b548ad8e760c2c4564883a60a220a243cae3090d337e66f807705dd38a618d941e904b3a544128e2922ce4862412cea7201a40bc7d280d1203a15642f1902d20323d3c6ee88251ded40668178fa5203a0344b044f85a98650e2753d02f1d4e4c1c90a902c9d4f43fc714902f1d4e406474a826f1f0a3e9480e807f01a246da90cd2192059486e12591eea43340bc90ac5e31f493a9e77b90ff1c5240bc74a8187203a156443d87f90ed63a9c00150ff8492010204fc07f21fe1d9442d870d013e0d14a38520f8d2a0d149185207847a0c62783c3ff085e129a6d6cdad2bf23c1a902c3d508220f5a901cdd907fd3ae675c83030602295227ad0df07dd138692a91a686c3570c1b0827109ea25cc23084e12756129c900c42f080147fea7984972b0947f606d877513f5382e3398cc5a30233121c0c91307011a7e34f826c9a931b4c36785051a9119ae395866a91933ee473f88c91f510656a1292f128e1032e0dc80cb03292fde5fb8e0a8ef314f429c8778957f454c9fb9338884347f421a83b70be22afc21051fd886a0edc380870f2a3547de39687271669053624b81ef029a05426b3cd6707ad47ce02080e6a3cf) (ReplayFast.packedGroup 6 0x97419781d1110508662b5869882e30974134833502e2082c0118215844a2e7a0e9c30f05ae43ca098d00d1f3104365f48bbe81f70a34054877481eb3be4ab98ac481cb039461580e503a600bc07a870501f633a42b5837306de296c32d932681f703d42c380fb01ca1c1407a856b03a60dcc1b78bf5285e21ca072c13101ca01d41ba80f502620dcc1b7810c826303d42c380fb01ea1c140e985550262316416c8c188263178c07a410d90ea178c6ab40e581ea161c382821306ea0dbc12880e52bf503ee1248eb5062503d60e980f5026203ec629802f1baa1b8c64c80f5026203ec1b88d6b06de1cd40e980f5021a04c407d8cd91baa15641ba8371286a36bc629808102fa04f207dc271042a08d413b80fb28be34fc10c8d2684ef08d410a8c7301f634fc10c8d2728c20b0c6b8423586ea0dc4a1a821506e20dd41b7823506c232241a18349046f27b45a4423586e20dbc9d58734826303d46868131260e33bc0988ce928be3e92098c0fb02610436129810c826331a467782bf19d1043613880f583a6043407a8131042a09bc07d837306ea0dbc64d8875186a31bc6638d57022a32ea10cc70506e60dd41b782d11da504c607a8c69021a04c4a308d1d058603ec674413199c631a407d82b519d103ee125942081eb1c1408680fb18563454a2f8ce3260e33a4168826f197e459c5fa803d0432074c2ac83930b4e0b4c03f8719005e2f8c19c82b702623474067846301ea341210cc21926bd04c64fb8299121d03ee10a945f03a60e4c382837306ea0dbc983916704de3b4c11a80fb02620b4417a8cc317f209d406889d282631c146918cc702622ffa11ac70528fe30ba10ac07501c904360e98d0d18a600bc086418ba862236a098c297080d0436382837106de09bc6ea8cd90ab2236c3d6910d0ed22164a12942328e103ee38294791a7103d63828277040a0dc41b2837306de20b45be831d053244543a086b9221103b62bc8d2c81cf140434540a19d1a034c7f540978e2633fa032d41b002a11f2016c1310c85002e04b802d20d601848548eb301423944005918f2aa63f5c06882bb20361de40328f5e8017428c016906b1d2a3c5c75980a11ca2009c0a38fd701a2002a050c041012f02841248e51012e00a4088823d1ebe00f4016906b1d663a5407d40a1849239440508fd6812f09247288fd7012e02860688eb2812f3c5c04b8461213e0924030823d1ebe00b47598e51215215ac01e966b04e21d54050910121c60b3c9c940a1a03642a4728803d2cd61d54880949504e6009c6688081213248146bc40978492394411e8f5f1fae018485490ad1d660344032d0a3007a1984b3591d70e2900b6137802d21fe3942016ceb3004e3e34103918900c242a404b8f5f047a3f5c068802d046a542c16f909720361d140798f17231e153caa990a30cc20192016c0971ebe3f5c11e8eb301a2009c02d91891f1a00b405080e71e2e3e1407a40e7847a0184854918f243e554c85185490cc2039c4e540a1a4763e341039263050a028478b8037231e2374aa980ef0206427c8518ac10bf6425a050c1151321025e75980611fae42a401e80271f1a0344a5794b2805b3acc0168fd70492394411e8f5f00c242a4137802701a23e348c494b30142025a016c06121523acc0168f17231e09bc0208fd70a72153caa98f8d231239440688027012e1d843b1910d22021d1c3ab94b31ebe428c330966b0b1a14a411b402d81da406c0168eb5057a42b2016c26f1ca23acc01691891fae034404b87630eae03d67eb8c1b214503b6759806104de3f5c7c691890082081c01690a91ca2034404b8761220252cc7af810d2306427c8e2909680c3459c125921b00220054012829f01ea394475980ed04de3f5c8c480d1031642b410a901b21120184851421581ea062c85682bd053d062e1258d0901db092c07a81d3053e03b490d8015260e41ac29282711fae062c10a4525a32e41aa10ac2b9203503d68b3824b01ea37bc076921b004a004470f821504de383c03f9425027a1d84292910d04ae09cc9418dc6842b459c07a93071c9a468c125827101ea459c7268e1f18320a7c076921b002a4c1c0c582b91c4d062e37b847d173a06ac12e875a81f7515c00140f5853e03b490d8025260e03d410a871701f6062c2fb80d12325062e81382bd219103ee125867f031619fc12593072842157c90d801304e203ec52f8ced06321dc459091dd0d3d1c5e10a93070496508414f80ed2436009400a87170eca40147fb8c8b028e3f2453e87f90efa1dac776476581a217dc86486f708fa2e74645897319da24cc3add09b2b291c5e90d821501ea0a7c07680250ab61c5c06885f728c63d9a38bc55b1fee051c73a421581ea0a7c076921b004a005475e8e7b007a051c4b68bdf0eaa1d6c291855b22021dec763821f02320b3c07990e11d2503d614f921b0022092c10a80f51d260af4763867f0572062c75745f7828e002e2fb80630012002c3b380968bef1d6c3ac877b0eca54ec08c40f5a4360094076829f01ea03447fb81470fda1fe43be876b2902046214fc0ed2436009498391671bfa3c5c7398eeb01a203d6501800281db4c1c8b380f51bfa39cc07680d11dd503ee2af824b0cfe1c5a076d30701ea459c6fe921b004a03b4766803d28aa3c5a076c24b0abe4c1c90d801101ea)) (q (ReplayFast.packedGroup 6 0x7e40d3484d8cee0f74311862912992126141826f21d120a689d83c50afe375a413c3051751206e53782f717011b4e36786d30679205e0f18305279114e629c853b23c920260f981e5145920165d5828f1411200e232850b1ba11ffe11e950a878715fc1e187a5a042008a31fc9671abd0eb60a483ac814318fc05040d79b82035c73645819366160450a84c514311e5e06894ce8f2b1e94b2947938f262a7c1a08b048f270d1c7f1475b86ae12946984751945e0c0c5124235a1f658ba0ffcbaf03fe124c24b8bb0800b001411a474b800a3c0237dc00519650506002814081e3001407846eb800a30a236ec005233d1a1600292f88ccb001489a4535800a1e4a293c0050a6913fe0028cf289fb001446b44fb800a560227cc0052821033600280cc899700149a0449b800a213224cc0050f2d070e00281c288f700143a84457800a1e52222c0050df5110e002889287d3001442443dd8daa1b4419e43dba4ba35421e5ca5b11910ab65438d34848f48245bf41c18ad622320dac5691e7d06b6354871282e71a1432682ac800b0f6c27d84f909fe05cc26b83ff07c200144b98466800b001415881ac82e705cc5e14005800a10bc00281b5035a11841e58437225e13fc27d84f9171a2f0c9fb86a91736091c24384f909fe00140da81ad08c20f2c21b84fb17864fdc5cd86a9225e2e341de8179180607020d2c9770dfe06921e5c3cb07b710dc00243cb89f613f427c917507c22f3a123c1ad09fe13e4316862f03832f2461e8bca836b0fd40024173885e00160d68005181a2402002c1ad036a23b422e800502e600bc27d84f911ea0624266883508f506d600281732d0e1d2c3fa83a511dd069637e874482e723ec21783db000a091c47d83cb18f205cc27f84fb036a070437584f9178605bc1f48a0509be06ac0d2833914fe07e45d3828f2ba21fa43b983dd01b90fa612384f907b613fc63c807514fe301c1eec1471b0d0f6e21b88fa879731e421b84ff09f210bc56c818909fe13e46c584fb09ae2f0a1dac80518c5091e47d8005048e132c0d680370ac20ffc208843707ea5a548ba83e9077a0efc3528456848f35dc47d8247076a0f3460343b5804e00fc48888030ebe510c67a42479b225a4c6cb4005987e091c0028c430936312c62683db184206b427d84fd09f21584a568c3128ee206c40b874b0ebe209c3fa83cb093231543339367186e0f745f54247800a310c478817d048e0e8c0158664848f1b7462784fb09f22a12002c2470ff61fbc3ff874b07b630840d684fb09fa11846258443088a149c00283a8848f0f6c61083b51222323c6138beb18aa091c3ad43cb989a0f6c61081ad07964bbc9838beb184e29d461b46dd87b63084265c4630359126e1ed8c2108c206b21edc8f109fa13e46268c3f00620f6c62a85550752132c3fa8c431052126c0a3866587922faa1edcc4d11e20f341e38beb07b6310a265c8e928650f6e27e84f9028e34ac48841ad8cca30fc0d6855b07b6199462d8c4f0dba132a1edc8e30cca06b41fa8c5b187e311c1ed880922221d2c3f7913118425a2cb4648e391e219964b681ad11de238c2ab88fb005e0ea449987f511ee20a427e84f90932126c33288f322ce4c1c47c8147120125ce2259174876b13fc27e83b492db13fc27d84f9086e10bcb518bc2926713f427c8661093253147b148e9a28e323a1d7c17d295906b66ef8d1f11d206b42f18932835b36ac0d68c1d075e1fec3f78d9d074a317a1d7c8e9191e0f346ed41ad89fe13f401f83af0ff61fbc0d68d9c92670f1c6ed491189fe13f4b3f490f8ab23f94af241a782da0d440d341a38116068a46ec9112b5e366244dc1f127052256179879c9107187c08a8dfe88af008c22b89e091030d0469d4585a5e616140c24873845e4fb242cc0d11129213e0948b288ffb1a8cb3040e7822a0b62072c0e501cd1f060728d48890f039424346cd81ca1b32258c0e509610b1e07282c684630394118448b81ca122a043c0e5010d0126072804882f703940bd43f981ca0fe2378c0e50de1114e0728452820f0394083477981ca30e23bbc0e519011d9e0728c5c88bf039422f476581ca2fca3b1c0e50eed1c2e072870a814f039405345ed81ca17b22f5c0e50bd5143e072850e8a170394285450581ca1412280c0e50a010e9e07283a6872f03941cb438b81ca0e2a19ec0e50679077e07281de8eb701d48fc4757851e10b4a504745a72e112caa2460581ca09fc302471981ca33aa38bc4c903d2368c8bd8c768e0b37e478d46f7857234a2371c1e327a91ae6009801f002d17de00985f68d3f0c1c5324699847a0834105829e8bf70d04a7145f7803e41d200bd0b1002d077626481dc8ba3192c9cb419785264d4206ac11509920d3479787fd01aa065a2a7c30918a114ce4408a288a4b04a439884932af50a8600a82a11a6908961128734894717440bc44079d06061c7de4375837614ca1b9cf770e863faa1b8c2cf22a50dbe0c48e7486cb08f43bc821085b33c2416c8f111e26178c76d43358cc237fa197c55928621f02189d10d22023b0a16fc54d04da1a9c8af42d985b2459c6fa42d99db63c4c2ac887b0ff21dac73580d1103a0024af242d38ad2128a14fc25d142d0a661479274852f131c34987e310de474213bc30529fd09a613282631abd08d61b6884e844b) (q (ReplayFast.packedGroup 6 0xf845538c3b02be12ec27788e92cc20d741fb909b0dc24bcc06591f70d1e1a74586862f06d206ec6b291050146075c579917d0b922ca431c80bb0db912ee21280b90a420f840ec93b30a422a9c9a98b3723222e641fd815f07b249dc418878f272229021f0c425276610b44d38c61139a0fec1ec927710621e3c1a6835f132102e621283e118c202e21f0c425268a10b421293b307c2076458c8aa726a62cbc0d88c61166d0a662c383ce83630a640d8927687c3109474d40b9884a4ecc4d389c1139a36e405c83d907c2138c9b0952b123e26440e286fd019617b43f287e9103e1f7c93b89c7034a12ec9f189c487c30f644e089a703ce27340ec89c907c213244e389c1134e27346dc869324ee20c441587eb110a49a42f486c892db1804995827892c710bc0004933abe2010224dc8790935186e30d8cc0923b2e5c9898bb880ef01dc75f491b858a3b5a37bc6f71971240605383d491f721bc22148f98b9252fa046c08d2385217635589828f830d3442e40fb885a03ea10ac0110429039632480e48eb70afc6d644f3802613ca22cc64f08b10cc635583308dd71d6c34b42a1803e0a8234fc55f1e1917b60f6869e8bbf13bc753450b802a429a163c50b058d010e0be80428a4b0d6c80e4423872a328a036c03700d90c9e2ef86ea851715743e041af85e6258a05acf19016904b60e381d70091032e0968b35253e2c6c065828b15ea57b409681af1669032e0968b35084610940968b35257a04b459a92b3019504b60968aa9064e2ce42928b0f06f223ea292c12d064e032c1a7891b123a04b428483272026149457a913911e6272a292c327025a4b3c06543278a12332451a88f916360c9c292812d06ae17b49758c3315520d1c92945ed91f20c9c664850913960d5c0968aa9123a246c57a812b233a130461993f70dc22a2423085ec91f333244e5832706ae1a8c48e891b259e2bd4095919d09825912292c9b52bd90c9e587812d155214248fb8327163636cc51a96610d420d0459888f903a90c9e0968aa914860ddc28491f709de330418c88f90a4a0c9c3cb8b2b186621dc22586a1006e2782448c8910fb504b64998b1b025a24441b08b390a12240492994a109862cc40b78a4300820c6451e84b7006e4c3a499c91106c22ce41ad91f3139607cc4998af509722cc413893eb04a61382096c12d23e642f4499d3170e021e749b98d73016d04b658d95ed05162bd4020812c9203240458d4911884a4eca0c8c83d10761e048bc8151036e0642480c3491671032e4808b391552032c6ca8900819757b40658423886e0002065cb1b24ea1fa43c68a430696079c6ca89cb08562c94210843116562cc409484c70196108a480caa916362ce459a966711f744e44e548f99486045455448f786b603a247ac6190e42161c37586330d0515f64a6857c8df3155437c48f3825646722daca2f06022b422d8c5b10b6a0e9a478cfb91c263ea47d685a529d923be312871891db26fc1478b0491d316a427786d8913b2bfc58187dd15f117365538aa323022aaa119c23305010cc61328330894715242e684a28ce719344ad410daa42043433942e185c2211a448c84127d50c8e34a829506860c8a436ca711596293c44e8341069a29b242ac695112203023fbc35121e20a4c86c437383925972079c077223903263d38544809723c49a540018002459c0644001819200047718fcf0062012c7f68fe71fd215542b081431f5e1be42978f4081930f5c7f380011dc638640a38fcf11de012c7f680f31f3a182c8f7801508fa0c6c0648e851f9e012c7f6871906e503ce7e78e850b0e3f9c0008ee31c32051c67e80f31fd6156428882b901e23f041378f76809700047718fe71f9e00c4025803522ce3fa43309349057a1fc47ce874710da0d9438a8f4080973f3c0008ee30c3233f470c88ed1d0a012c1378f7703be3faa000c7f71fda000470c8fe71f9e4d2c47687f91fd21d7c9838faf14ea23ca3fbc0011c323fac7f387f71fd24c1c9778faf1e82052c01e902f1f9d1fde47680019fce459c7f490ff1f5e23a490f823f1e823f3ca05885122021fdc0008659059e0b448718f9c8fef3f9c87f8faf11d2487c11f8f4122ce3fa47e7940b10aa1fdc8cc8fea91d343fc8b38fe911d23fb2477c24111dd23ce6ee8f4091e31fe43af8a7489f7159c27d48efa7f63d02476c58707ad23a67d78fcf0aaa3a1401783a90fe21d1c88c871b1e8121b61618fae8ea71d4c9b3449989321edc13c471b80ea47a2382cf1b0e0a35ba37ccd75264a4d2230dc3ef0e21143e095962e857f0b0415f8dfe88671be42018c0122410b96172850f2286415a172c2e51c6e0f34219450f85ca459c71b42e5a0b244cc82b8fb305ca411c1e385e920990b9601f805b1bc2579482042e18c6a1a4430d871f07d251ca071c0e30e3508e6839838f1fdd014e120805283bf03c465d40538af2014c11c82e525060b840eb92250abe077c6d68e0704de21b414241df83ae157c029928323f6157430286252225066e0cd819f03bd069626981a486570cf4195850e8bdb12fcae9857a8a0314042f683d491c707fc14785aa91af05740e187db064905ee0bd8238912707cc790488d8152037491e94008d970d2c36547979db23bec7828e691e52223477f83cd078e37cc3cb8efc911b3c142f48ed8834f) (ReplayFast.packedGroup 6 0xffc27a8fc6806741a4848803305b200c48cc87f90812392c3b5907b07ea422c42c8fc6881300cc16c82c3212641a42b082b5202a42140a4909105e641ec01a852f1d5a09c42f383f5011e16dc75d8d5f08122a2a2f3cead20d200cc16c82c321263f1c2978f5b212200c48cc87f310b61fe43b587ef2222440483c83ff0102524c887949b098259cc2f3828d0d261b1ca529575111d00ce019863fa122392c7568fc701a2243c83444f59c96034483d855907ea229483c403389ea00cc90f9093056e52b480a44f5a12200cc11f8f5b1d5a41a483d83c9074a41c4a5687ef008a15c480a91011f1d00ce17980411f8e43b438d8361006644e431f856108361e9c562887508c613d2562c961050d18fe179868917f6477c106863f14b52aa60a382d89517454c83f4365847a0d92542d151294a11bc13982388ba305bc2e88a7fa61e071c95b449986da126253ec0950b7a4762311c60b0c4634ba3a6c123024a1d3253ac037055929b612e90bb2745297e9a69172949f0a5417a833b1aa6504a521c20b041a088c31f4a3582ba070a46ad4f3107621bc41e8879060a125c1a1861f11aa178c8ff40cd822a0d04066438b871633c22a1c5430af2533250bc3630e6a0b6250aca4b022a2ac2502c59724491b161ab91aa86f71b141a4837a9407394c1618df693ef319c64b49b1874a21ec6f3418b9c7a38b40c58de68e831284ac18c7f098a2aaa220ca8b27b22f52010c5a50ad20e542a88847007e0e54888874108820084b39495f8d4a27823c5c80b0f160302382c705170523ee01b8a86912735449c2919c8f0f413c6c6451b8e6a0a7c3c34519abb20b8c5f843738a320dcc28d484986062a023d0c34914891dc6054828d12f9133e26782c3056e3b5a189c7ef2012402c7c083131e991d467418eb10bc63aca33fc30d04560322335cc2516020aa211bd0d7046d17fe12e8c6c8b63100c266c73b233609c42ff866b12be0c2c18782f30e7616c44c3921b0022004c00a91a924160e341c881c50cfe0aa41368ef31092175426684692ad211440748ccb01ce2a745528a9b0e3335ec551467f919e40fa335d307080517fe08384028b6b1bacb3c86968b671e8414141af8ea20c142da40ed8b3619d4083840304e21c6430581af0c0a03b2223c107198231449084055833601545ed441b8d2e451422343978b9202a4216889286eb188c4a6839685e310bc1ba42318cd651bca3641fd934a286424b8a1a820f19fc122867f020e092c90841079a6e08c433f855d09de1cdc67692f30ee2426c0c281fd2c3a164c2bb8579062e0bc499981c703ae041c5e29201083511f601b85ea846313c4118835b0cfe09161258318846319fc2ae8231063209141b090df111108c62ae867f0462092c2ce423183f219fc2c9831725ce4bdc23e82308b5f589c8ef8cb12c591446a89842d2059141e50389b101c604541828796899b26c429f80e701c5111e4578a5a880b171c8bb9278831b57ec000418b99763822029c0531c6638f42f48e1280a72ff430c8e2d1bce00bc172805309820fd471e8e31010216941e383a50ada38bc3f787f90e42444440a876b292659cc202869308c611743cb8e3510be11c422391af0bfe23ea029ce3d07fe379c71685590aba0fd402993f10fde20540c5857923d618243058e351c4651dc2508f06831738b42ac8de707ea38e49f887f5106a1fbc3fd80531c06062c09e800d078e3c1c1728e2f094236ec8a884cd1c6a124c23085110f2d062e6f3818d04de38aa029ce131bce00bc2ac8e0900a6062c70140538aba15e402985af0a9a182c283860713ed141e2ae870f05da141a2d7c5b30b5e27de1c5869e93db007c56e49cba00e30424dac5031a1d26ce1aa8270935f32348d8418f818e063a4c1c4c1213525de952896c92e70c3c604483383e620ca377c59b061e2eb2372c6e50dde17d24add0af15f5254e4d389c909922732073c34d01cd22de45b8d7d194d24ce2a8858c923f10ac8b444bb8e7612ea45fc88f11631f7c9a292768ba7173c34385d302f1212e3258cc4904307b4410946c9063130419c92528f2b191c30b478f80220064116895a8c071e544d744298b8e1cb42144399a67622fc96442499ea24b2206fd035051a348203ac0410f1e459c03a803505a60924037823f229e08343ce838f18a222c44188bc51b62037c4128399123e41cc600826f1ea50e6610488b120063eec45e8f751e963fcc6ba856b05a20e64301885110962e52418c78f049208fc418491fa2ce01d401a85e30bd2417c85f912108660f241378bc691633fe42f190c69063459c1698dff08d2454c41288310bc63eec7fc8fd91ac61be47a54831856a417a3c7c041049208fc3ce81bf295a1e3c0e389330dfe1d6c1c4478f8082092411f81bf0f3a52b41c3875b869e576a31fd2c904be18fa169d0ad22ce43fc8308ec7005e432c3ad90c10792432416990b28eb759f480247138d12032a322c713012e4084226864486cb0d9400890a086a70d4c458451383de144c8bd888086eb0dd46b241a789e2069a0dec1bd25711b8e17f86e28dc310dcb4b46dd9bf6034473846c98eb6381a34ec69d0cc639840a28f2c8d3b37fc0a28e648977257434543e192a60f7205dc305019502e621280b90a4207649a980bb165e10b44e340bb884a02e429081d92766)))) (q (q (ReplayFast.packedGroup 6 0x19343c789c1055a303c06883910dba178c6fe43918292396a1c5caf50082079c172838b0f2e051c71d85e307590e2e90f82aa86eb1e9c345804f04c22572064c0c902f10c7e0f391b085bb13dc33642ab83ce1a22151c2a90556006ca4f41e78546259c0f3873b22da0724143857302f21a1a0f3c2a312ce079c2b981790d0e079e57a82dd05460a0c143825304ba075c1f7861b0f2623b439581e7019a0a3caad42dd85ba0d8453582a314da259c3438283050e094c0e881c903ae20dc38882e50b2a261c4ae93f313f623b418f956719250c7e527828f13790b7647782a30ba60a0a151c5790c0a157c13782a306aa0b744b786250efd0b76151922529cd0a8e18f91ef00220e44326860504de48ec00a855f244a459c1ba93f305ba0d8c32382a30afa261c42e838b03b21c121c5c3c72666356216ec60504de1ccc16e431fa3de00441c89225259e0c7c9a843758aba15e433a83750c0a0d8c4d785d307151816912827104ba181418f86c88c8f163c3bf85470c8e315c142870101691dfe4a691131a1e193462b42dd85ba1a1c4da82828ebb4d1c4e4472b934e0a3c54f46e386c22bda336c26f0c1f00cc2f1906b1d5e010490c821e863f452c4b7846883cf269c4e089bd02ba1cbc0f3837d052a0c7a1bfc05b06fe494ca5087e90fce130440888670c1e171c3ae858707fe49641ea460f8c1e2a8451d84970926032c2e88b1e876b020426183b52ce517b62fb889f0416116222bc36d0152115a25ac3b91da111fe0ba8332855b00dc4a8801f055907f623f929f03f911fe0fe87d310fe208c42289eb17c627fc4d289c70e5218ec24b866d138e07bc24b955509821864093847f26061f443c184b502a111fe4e381ef092e5554260861917d626e42c0846d02221b8c3bf87cb08fe53f44cf447f88fe10fc9fb95d713e507f64f589ff067225c44d285ed0fca1cac3f581fc905f10dca8147eb886e3a6a395c1ed0e56231a3e9c9eb17c627fc19c87eb0fa625c4532882f03ce271c27589b88fa71f4c4f589ff17d254a44d24be9869e2fa25f5c35117d30a544f94be385f227fa480c90121e909f613e894e8b0b33b42c24bd5846e2e6c51a8c3d15b10cd677483351dc9220e54586031736220c51a418da27206320fed13903f92f3e89c8cd28a0f44e42834237a27208da11cd139047116be89c85ae91c744e4471451ba272146a382d1390e09144689c8510979744e482848b7a27222da4a9d13912a5037e89c80de817344e405c48eda27223b25e3d1392a8d160689c8580900b44e440240f5a27203d24e1d1391385180e89c860294d744e45354bc3a27247f21c0d139070121d689c887493f744e44fd4bbfa2724632163d139058d2ec689c9028951f44e45474bafa2723bba026d13900992eb689c9120975744e47f74b9fa2724332566d13915992e7689c90d4973744e464449efa27227ba5cbd13920e52e0e89c92b4970344e48324b7da2724c32071d13901c513de89c84f6967344e46de4b35a27235f229fd1390a7d2cc689c8d44808744e40214b2ba272356a592d139217916ae89c85aa963744e464e4b0fa27232920ecd13903b127f689c89fc95f344e4af64af5a2722e0a489d1391225107689c841c95bb44e4afd4ad9a2723b4a165d1390595283689c8a0c95a344e4b274ac5a27258b2545d13919352a1689c9626946b44e48ef4a1ba27254e250cd1392a25281e89c8a06818744e40614a11a2724342101d1390405274689c89d0914744e445148a1a27222824e2d139138926ee89c89ba937b44e44de49a7a272269a4e0d139138127ce89c89f2937f44e44df4997a272265a4ecd13913b126a689c89a8939f44e44e749dfa272277a4e9d13913a5276e89c89da941344e450449d5a27227524cdd139133527d689c89f4934b44e44d249c9a27227224c8d1391321279e89c89e693cb44e44f249d7a272275a4c9d1391325277689c89dc934344e44d0499da27226724cad1391329268e89c89a2939b44e44e649eba27227aa4ffd1391435278e89c89e2935b44e44d6498fa272263a4d5d139135526de89c89b6933344e44cc49b9a27226e24e3d1391431267e89c8a1092e344e44ff490fa272271a452d139133d216626d87c4904f0c0441347418e822ccc63f8b2e8b3b157c2ce477b8ab226c23b0c36914691c4e26995ee823300c408c877b0fea50cc8cc90008c7f0fd4000457185b23cec7e38fa71f863ef401886f8888f22f438944398bc600ca170c3a50fde15541c98207232a1624170437188de439a10fce4d01da00cc2f18e1481db03b41258e2b0482381431f8e490872087c7278461078e391c7218971059e0b448718e24843f18fc6f48e4901da092c71582411c0a0adc71283c71c82390c72683a50ae201143f787fb220236ec10f83711c8d10e607684470c7e0f1c7218e4d0496392470a82411c0a10e47208deb0ab20ea43f787fb22022a12223c59b01db111c91282d90c7e0f1c0768e4f057a00b471240ed820e03b471544479bd239048f78015244a157c31f83c723f616740578e431c0a158c0228e4d074a1fbc3fd83b308de14b408384471c5518fe7228e150bd239322f3c3931b9106f6a79883f21f206f227acc9125a10b862ec82e0881300843b042e18b760b82019c033207643fc31f40339d5a41a484884090066) (ReplayFast.packedGroup 6 0x178c0688eae8027013caec806b002605441408283017e175c47d8159259e576a0acc06b2476076402780cb0e5629ac3ae951702b1054602795d900d648ec0ec80cb06ca1a7c0a882a3259e1cac535875d170e54fc30f817b8bc6417a0a8c06b247607640a880e9259e2bd20a8c04106ca01ac116801305ce29d4117804f2bb21a7c2a9923b03224b3c8a5912f08d60f141e983f502a205ea0c8c04f01961cac53592bb0eb90546020804f019601ac139837702a105ee03582730ea22fdc03f91c904ae1eb43b4881d140638b20a8c3a10fde1fe488687bf052205440bd86dd032237b4706935f1cc106460a280d11d4105ee2f186631c7a486475141519bfe3a940a2869d0bc6398a009c04f019601ac009801f0bee097c91d81d902a21a7c108853d055e0c6c967872b14d61d740acd53f0c3e178c8558f930e863b120a8c04f2bb101ae0358add23522df45c18151122205ea0a8c06b15ba46a45be804f164a2e0c24b8151051a47dc0ac815305e6269c08a80b9195e2714793804f02a60c5c01b90071b6229ea0acc06b15ba46a40278b2502b2054c083858705e6054418b8b7d23ee2e0c5cf828d092e269c45a8115139a511c84e8d4b138905660a9806b009e2b745dd81f9260e068c138415382a20a3402780cb02b2054c03589c123521e745be89a725762e0a0acc153139a31444e0415386ee2b720a8c04f019605445798add137610b45c18305092e53cc41e883b0f0245e40bd8a9902b203540a98b8101a247742fd8bbe82f7013c06594f3107621bc41e8879092e0c1403583611702187c46a94f90cde2efc37685e30d864b9a0acc15115e626ec035804f01962b742168b8329e620f43c08497060a07cc54c94ad01aa04540a98b8105b203441a0819113062efa0a8c06b23522b720a1c61f10fa223c6c291d0817b1c7c31c8495093609da035c0bd15ba0d6c0354137a3c644ba05ec04f01960ce456e835d069e2e045df8b83257604540f18b7d27122152027c04f15ba1cec5c180bd022a078c09b8c5107120e3c5c0834f16fa1c845df84c911a617a4a8b4137809e2b745c180bd022a0bcc18589c3026e18640a1833906ba0d3c5c082c9177d050e0a18137009e2e0c05e80e70c562e020a1d21f026f013c56e8b830616270c05e8ba3026e00dc08f8db101fe050c2d891a916fa448c6c08b8106661324b3b8bbe8287013c56e8ba3006e047c7b08b830616270c09382f3017a078c1c1834f08fa2efc0518295019a057445389c4826f013c56e8b830616270c09382f3017a2e8c09b835d069e2e045df80cd2cee13041008952826f013c5c180bd022a039c16c8b8106821b145df40bd809e2b745d1806b95320a344d3404f826e013c0f3806b260e539a035c06b04de04dc0278549050a07440e480bd017e05a2035c27103ce01ac027836114d605440a1866d260e561a0a8c137009e4e8c6468d80826f079c33b867d020e01ac027836114d63ad42b083d501da050c307826f1fba0c4409b8d070de253720a1c34311d903b612e89b2809f01ac0f3804f020e03b475a856107aa050c1388fdd06c63cc40a887650b9e253468381cf0c4505463038c228287097408382dc81db19dc0838909109a18a44a6827102861d94369825f04c20f5435092e4809f03b40a88d810a9205643998c4104de013a0acc1510a923604076806b03ce0d8c1379297050607441b28d2e82a3079c03580ed02f605441fc85cf10ba0d8a0a8c06b02a211b4234817b048e109453580ed0672130412783630abe163c4c3935918fa056457a87bb0e561d7439086e6849f01ac0bd8dcd01d9091e0f3868102a20fec1fc84af048e175491d83a70eee0974357424787e6004c90d417b82a249f2076c15103ce09c4130817b0d02486c2af801501da56d4650848b096103b60f3817b049e0544035827104ba13dc50b80ed08d2452c779814715e905ee138825d00d636045f682dc82a3401c0208151243e0f54035854902f6091c5608733055a0a0a0bdc5491b020f54035936d24761eac12e8c4105b9054698381e680d7079c185831f020e133403587090b9e05442348037126a1e544c3415186ea2e8c80381e706164b3c03585d50b9e0c7c2b984cd070605ec2fb83f307f601ac2e781e7063e13345d1830b259e261c1ae81072ad211b43dd84c1084a0ce417980e902a2045454d8a9d154a1c64555415181d22bf45cf85cd1616064c3c491790f0220ec0a8966519962bfcb0a8b0c86eb01ac2e7831f08a2261a035c73b03ce0c2c18f81070cf20e9c2668383259e2e8c2c785950d4a05ec4b3845303ce0c7c266828304a60a1c05180410e760c2c083867919420dd41e8842500d64b3c1d3835d06722e8c17984690222210c232859509821a94a9580e90b9a2274585853486eb1eac2bb89672022114c6db431f83ce0c2c39d92cf00820f543d5896726da091c33b831f18160cf4282828716425624357431f981601041ea83d7084a079c39d830b0f564db4123867712ce4b3c5d182f3067a1414143828321d22c8434786af0146072412983390e262e7c07484d715fa0ffc25984670222173444e836b11ae2c445848a731619091e3418d810a92192c12342ad84ba0b72155c0d11cb5079e18f82ab03ce18b4156873b05c60dd2156c2ab0c4a18b44a6804103ce2bd41c587110602)) (q (ReplayFast.packedGroup 6 0x1434aa8870d284a51c48a485c3019e1e2a006c2bd1c2233840ef8f6e8013095c0c490d301ee3f2c1b282931e9600fc8018dff1fb200c42aa8e8f074a061ca6887ef0fe604f42ec9101013e0024006807b244e196413c87b5216e04620c4c03f040e0a4c13783391fb2095c80185551bfe3dfc2d38fd900623a3c12d807f0ada04f434a818925aa43bc8d7420784de3dfc1038fd904ae400c2aa8dff0062209401f85a71d1e096c03f856d053604f439085d90bce062427d425b9fb21d0c74742578b0e3f6468d8dff22ce3884747803f074a077c3fc8f7f1ff21df43b5826f028e3bb47e542418ad600f46bf858c843b3d0c81c8f4a840b087c01985e30017002ca248f5c839b2f5caeb8ba083772d1c14689ea8227044c5cd4145a26e0b62089c343046d03de65c86f712362092050c94305d1026676e8ecf0ab23ffa03cc2030bd501a62b581cc807f00fc70f871b1fee3d2401f8e1f1d1a3f5c01790ff1f721be48b39000807f00fc03485610142506404c8fb880d301e40349001200a19847fb40a180d23d2474690011fae32a407b9462813301e403490010cce3fda03cc03f1d1a009c01b80692002344c7eb8ca926ce1fbc3fa87f1221a21843a381451f72340499394291e9214a429585670aca3f8402b80a1200a044c7d18a87037601e47be86210e42026406987b10d0a1a5412d4099875e0262089c0a1022640120ddc0a1200a05147dc826f05823f22050c06920023f5c0a28fb91a023d249b387f10e8e50a47f08057007e3a3401393270a521fbc8868037242a02840dd826f1f920acc7d181011ad212920ddc03f0ac23a3401b8f7d00fe095c8e082730636325c4fb84a5082203ca0a2cfd7007e3a34013803700d240040a29005095253447a4414580d240047eb93670fe21d1c38a8f4906ca3e8c089c5fd00d240047eb93670fe21d1c38a87f510c21fbc8868ca91d1a009c31082bb1f9209bc7be955100fe034c99385290e421ec412b40698b0e01a41e3811280d301a40308fb880d302847eb802b07461fe43af8ff7029601a2089c2051fc100fe01f811300c24002089c145073a00fc70f81131f460d940dd41139dd6044c15e900482270e740a28e1f022606ee7a480f71d19044e01f8ca9073a3f5c77592130ff21dac3af8e1f005208f474681bb288a019c1b78fe100123ff442f8fc904de117408941bb9dd60e7470f81471fed0516746839d1c3e32a47eb8eeb289e54240048dbe807f3fdc1ce8e1f1dd63ee4014803f1e92350c3af87f9043900fe01f8fe11f720dc434f865b1dd60e7470f814506e20f1c7eb82b51f46015c014849d08de3aa432188cf0aba06ec1208cda86e33bac7eb839d1c3e160c02b8145005240043338371093900fe1ce8e1f08a600fc80044539dd60e7470f8fb9005232a48e6439d9fee3f5c7758031008243fc7dc823f049a3d2437c9000843b1fb47eb4205a0023fdc01fcfd700560814802855b07521fe43af803f073a051c6ae8eeb260e3ee2102c03f0056041c7dc8ff7029635741ce87550ebe148c3fd87f928561fb42388eeb08c23fc207bc56b018e033c0698027007a08146898ca91fae0e4c993887b073a1c9c3f7910129160874093938d10ca21ac3e781c32a5203dca4c44518a5259a20dac56b03690f4e18a8a5b05c90f4605580a926ea5a0c4078a4c875b209c4248a6e874f0c1417243978c060454545439187ea413a0c5c0891795055602981551aaa3ea20aac053079a410c82285e31f51014e7168e3d031609bc10f8397031615644d887f310b6379c1d380531c7e20642d28e31011e168c2d0859f0a621af470180370fde44043fd802f057621c471187270722161c2af83ad1abe38bc8a981551c6a36ec37d43a7874e0f4410f826f03150f461628796872f0e5c70943ad9c2617a41e38e328317062c1d3ce3f00a7014c1c8c3911c75062e1d38e091c5a379c286807f0b4e081c0178559074a1d0c0c5929d0fde1fcc0f2815d221a216c04f819326be51c43c2828d01521724390935522fe13e42fe8d9f0ade179a1d3cde71c1201fc7169131253a1fbc886847926bd0e5e2f18e3b0482013c34f43918bc6384a1c5c62b0d110dd62c886490d150d2e013805d0e910cf61058016853b1724054836d03e6549407c8c7117a6068c41c884500ba017c8bf91a70c02169c03f832901060a74514432989fe11eca45874d0f450a76054815d02b625b212cc5a700fe009c03393c10eaa1d648868847013e0a7412c431f8b521b620e8c73903a10b9e5e895250dea19c216fc62b0e66543a16ec6f509190b4e1808886825704ac28a42c98a060cf4194826512b90ab619d83470602288a151c28d072d0a5e2c8867e842b0c1c410408d94020232029c10700a5006e00d82148523013c57c427785a6399202cc05900d5093e1a58296801f017c0074247868a2152112c339044908d600f82de845f1254a23422d8ca2479a086c6570219079e1868a4283a3138cb1241a3885a08d43ba41919736187c51a40f9885a03e4b174159979e0c0417b89e282a30d8c39a8afa816327c40588ff521023d0a058ceab1b8615ac70081471d91004e009806b04ba013c0a8914b242202bc058846882a3004c0ac804102a10566035825d04a627244d389cd14be26fa0a8c01300d6097488580bf04de004a05fc033043e) (q (ReplayFast.packedGroup 6 0x1d687f814900ea459c3448151031201ac51a871b041a05da0a8c27100ea052487f91670d1200d402d871b088e08347a9815102f6403c260819914322f043b8818f069e296a0c7c18f071e3144816419982aa065679c90811f6d063e52d83d306c605547db8fbb0d622b6a0bdc17d0f3a0f2a0a8ccdf22760bac09780a1115e1bfc38791b307e206844014075a1fe01d4087c4cf001101d60a490ff006a016c020823f049a08348a7810f146a06fc03a8bad02aa1e5c89882bd0625052687f8271006a196c0a4807502f611b48b388bd008208fc106810f02a213c4441417b829201d402d82770cb643fc8b388bd03122e740bd4189806a010411f820d1ea5052602090ff04e205248b388bd0cb600d411f820d1ea606240c8836102a2403a0c4c23f006a08347a9916721fe05de1c7879d037e46cc8078bad05ca0e442858b96829343fc138803508da11a48b388bd008208fc106845502920546260865b06720d741b084e515162a14301872717622e74b064149917a196c0c881bf175a0b943308cfa823b0b847bc411984e62eb208bc305220503c626181ca80973a0c7478e871cfe37940258e7681c308f40e08ec881b30c3c3778ae4813313c423340898f1a05740c78760807710b43968d9b107e219c87c88390faa45fc422815f098a07cc1b685c90152115c6cf91a701f61dc49c694bf007615ac03f80950aa20ca412c4061811201840f584eb06c22f74216800101322ee4a7288870fd22044260842f07fe47545e64099a0da0d842758bdd01b2110404c8b9500c210b40008089007e05f45d0829501c23e5c18b80f11dae014473e84f129fa3e6c7838cbb1edd03c60a381171c220f341218f9b1f42534479b40e1984a2fc41fe40d986c202645ca812700c213ac5ee842d0e5a022417d962f03322ee441e81110f9e03640d38ba1052a0b6c7cf863320420aa206cc36117ae07343fb936a8133018427583610112026406c8bb910d2032a06ccbdd05f61104aa4933301c22f3204cc06109d60d845ee842d0e5a02240f5803f02fa2dec2e480a9019602645dc93a1091a499444d855100be065204cc1f900c213ac1b08bdd085a26244c58309070e0d4414e8c65088102261b082f301120c043ce8bb881130bcc275836123b602241808bb681130bcc8ed806109d600fc1b0830101122c7406c814914f2453c2e8912f09e23c1c230809881b32c742cd842d000258bc41c883f22fe43e4078805b079203647e88ff505123f6a078c59b2ae210f49a78b5e81130c041b082f323b60bdc5c4406186c227fc04486fd00c20d84078897109d6271c0be84f106020b94249899f25823c1c464408980c20d8427580b50112109429f83e309e20fda044c06106c203c44b884eb016a271c18082d305ca1304249899f0c961bc41ff406186c203c44b884eb138e1cb417983810fd22104408811909d60d844e381ef0dfe1c04340867d00c2124c4cf881309e232f4236853f1412047470583ff1e0e02241ec82852802277a08cc4eb06c2271c39680f112e20bcc1c087e9108207bc4e6859b00c2124c4cf963f00a2244444384c10a72192c1ff927f0de2341a030d525084a0182078c361091e2732070c3ab11b9035e390842f031a49cc20f8b1707b20cb2069caa7085a269a04fc6cb13922c8c217818d24e6107c59783d90361018685c80e080a3027c028921f006e12a487f80d3020e21dca56811f08c603f40308071061e035c101870b01e2105420040f1861e196c5e38699044a3494102815081af43fc083950680c3118402880d3006e047c07e80f110ee43fc083806101ae1c2a078d567160243ca06bcf8707890186069803710ee047c07e8051243e43fc083806121e6559c87340619ec20c3c83b83c5086a080a028c05108c60182028c0d310ee118c31584610ac200dc0698051225e035c4a396450629035e5e283c280a3487c313856100a2253c2318461006e0f1483e857f07ba09c40bb8f0680a3189c315921f006e12a487f80d3020e07240eb805103a652b418a8f872369034e08e846108c60d8408390ff0952158406984e703f608040388315111244bc0e7890081a70ac404f921f0ac20474254846101a619f433b8625061a1bc42a680d707822f6a06bc019011e022413890c508bd034e231836121e64514ab09223003217dc5718417018f1cfc3b3409fa1fe041c1ea4061a4420ac2016d0030d7a00ca012c5e1007d000e00482c50672434c0018ee901ee0d94764856b1ac60cd49938edc801b161c8b3800d05260094869826f007e358c004802d06d2018416180639dba37c4733807b1d9d018602987971f5239fc7b880f1119100b68f082c31dba399c3a18ece804b11a4006824b0abe185401685770a9a0f1c1fc83fa8007002403085572436009400683650526459c76e8df11cce3b241d2803d0fde1fe43fa87f30ff61d7c3b5886110b601ec767826f05b2206435e85290a621694770809f00c6000c0f184bf0c7e179443891671be2092c17985870cb608bc2ce942b0aee378a04fce670b0e002406980c701ae0f1c6f1862107621c9c202407b874a1fcc42d87f90ed61fbc88685570a1a5544386942528e2033c9aa400da2ce161c00480f71e9e133c13783930ab601846b18f15074a1fbc3fc87f3221a1dac42d800d1be23b5c76782090bfa) (ReplayFast.packedGroup 6 0x3ad4022815522ce3444297800705ca3a8c7ab905d0ad601bc82a84612c2e1e5c0a486b10fea1fc422e88350e8e416c8e5836f092e1342037c0731d6a01148b3852f1eae028c80582e5196e412c1e48786809301cc8b3852f008a028c75a82e5007e3e5c79c8fb71f6217840008cb707923eaa01ad00b2012178c7cb400780e618ac051804900b63ad402281550ac2186401a941d0a5e459c03791b100ea09bc23f8073283a00d430c8eb50ac2011402d81550092028c315852f22ce01bc03a826f0f9a196c0ca87a71a22001c01981130e6a27a41434007819200bc73c8e97000e09cc08940c9a9a2178c7ab40758cb606540b891b101921e9c14181750f4e0a0c688865b046e12ec39d85b90de20e441d092010fde1fc47b5910d0e8e01d482e8f551d42236c7c44175852a2b641c7879d097616e41c8840107ce10940bd41719d223d34a6c9008819305d419b40a38092011403985611d6a00d4305941d0a5e438c5f8824d0f2e0c6c14f8189014646c40648c4523c20d541cb40c980e6028c75a941d049a46c43d3804921c2007c5f8852f0ac209bc13282c9054e032425a83c91a79028e03980492bb213bc785404980e63ad40228561006a028c305941d0a5e01bc1268a4303120124aec86eb04e225645c7404987de069c0e381d704e20124892831b06aa1e5c1cb91e0814701cc75a8561006a1c6c0b840458146011432d80730ac23ad401a941d0a5e01bc0b88a5b14320e3c628879d018a585c8799145175a2f0430380a9031e0d3c23f418f8cb6286402d851100020f24243817711b203e20bbc65b060a32b20b8c2e9115e02840e781d70a82151c13381770121028e022865b00e6158475a803500b65074aec86eb00de59e41388a5b15a22564521961d1d72130427287711b49011603985611d6a00d4022941d0a5e01bc1268189014657640c78a5b0dd60d8413894ad035e25642b882ad2c21028e0398eb5283a09340c4806f0a5e182c2b080350f4e46c40518271034e2fc487b817105923b4425a88750e720f240d08000834f0fbc4ac812c814701cc75a852f0c1600d489280a317e257ac00f8672814709bc0398355034e3c2c26080a2834f01cca0e852f049a3ad43d3828323620e2c0c4860b0ac200d402d91550ce65484429850302ee0a5c25a83c9034200043018b9b150a2a2c5628493118906860718301175d028e039941d0a5e093475a87a705060624305805b10ea056478580a309c62e12051c50912fa080c05182208313158462885b5073e1462022c073006a0114a0d417787d61532022c0730ac23ad411f8189008a05dc9858a5a82ef086c87e84e5083501160c48177049a08fc03780730ac23ad40d0836108361e9c10d8159170a10b400083c90a8a01140bc918701df2f6cac34045847e01cc2b08eb5031205dc0d083610836093410d8159170a10b400083c9019208fc0398eb50ac206241b0841b02ee086c0ac842d00020f24137817702fa08fc03983611e66158475a8189083609342dc806f07d6353c5ed80ef1ac60114a688be1034d01161378e831f9a3dcc1ca80450a65069e9938fa1056a3ba20d0c24d047e01bc03985611d6a00d410181a10c56296c521952105d222bc05082eb03ae151c1338bc50dfe1c3c17884f304e20b1c19041a180e6158475a8035083646c410d8159170a10b400083c9085e066406482711d6a259c1988d790e6a0ac42b841999a5e05d41b1418982ee093411f806f00e6158475a803500b60e3c628879d037e03140cc8403097609bc2dc81a103120f241fa8ffb214a06d46e141a180e63ad46288561049a016c01a806f02ee0e3c3ce823f037e03140cc84bb27ce0784201826f0b721bbc0d381a107ce16020d3c1a705ee25220d3c3e7158506861ec805b085a00041e483e7145610bc0d081a701560bdc59f41a7885a037407c876d092620346a88b60834310b4054888d054603e40da8dc309263e6c79e82d1171506662b0961700e228645e080a9033225f4260895f15bd066663a8a92818b03142d94177847e01cc75a8177031e06fc2198bad04de16ca0c7ca351486296a0bbc24d047e01cc2b08eb50f4e46c410d81770792063c290873922822dfc43a418f880213041fd83d9031e066425d86ef0a820fb4643419990ea05645c2936d051e224c40d418f831221d44b3936d0bee0fca0c4c4bb0dde15046c4417780e63ad4126838b0f4e08fc2b08619079e10940bb833904de0a0c43a838f0f3a12ec9f3873b069e16e40f0868b0c660f9c0bd836b05ee28ac0c48a57051a26920c4c72114ce46bc447888510820fa4b3285c914a505ee0dd817b051a279c4f29379135505ee0dd8b4316824de45564177849a08fc0398eb50f9a21d44b380c88293055468892130f2d01d6635858c80e700d403a8149008201bc0398db111f6098c097d14b251901ce03a81490e3643fc8b3868904de04c4039801f1e56040c097817718021afc0a841778082083438d803507a605dc4b3864509c6238a0bbc03502a22ec44a584210792327a039c041041a01bc38d90ff006a353c6b491b300e6099c1b0879d115e2f520a4c07504de052487f86c882a308e45d682e4829301d401a8dc5008201bc6b495ea80eb43fc03a8035029211a48a980410e360834a90897f19bd05261388075006a36c489281a11de1))))) (q (q (q (ReplayFast.packedGroup 6 0x2a7c58e861f2a7e132495d93790b7a13d458b869101ae2c4c44980a500d6004c2ff4075960a270421681f300de01d41b08b1d0d2a13d426083ff24020f645898a39092e10a203acb05138210b4037865b153e0d8c1bc84ef07fe48041ec8b130156171c4498429081a13145f385bf162e0324575406f819601bc273806f09e22c640658075163a27041ff920107b22c4c07584290986324c2e88b1681f306e40b0816503460d2c07c406f938201bc5828075163a2a7c1bc8b192616032a03ac8e9019501be065807500de2c74399862b124901be03a806f02e6074658c86ad1382137c65a84bd27ee2c4c1ec84290896324a0b9c9c100de2c64216872100ea12841488a9f1b46132441c883f101a43e443380d71626224cb218cf91b324c248d285bd100e1d1ca44406f819601bc03acb17019601d49858b1880eb01d458985c7138202ac2158a3903d60a443968173153e131467c897d25024b120b9c9c100ea2c4c0658359163a130c27880ea80eb032c03a81d1163101d60658075162a01ce217807280eb27042168a390522242c48684932c5e0a7441d8aeb22f24db412e80cb00ea2a7c9d183550bde1bf435586a72b0e0404a428a05243e05ca03aca3901961f041af80751639075e882842f031906c637a86412a0a24cc922418b89c258ba053c0a7078905660918422829352b45e280a081c716e40bc40b38832062a042c42d26f1009601289a12616038a012c1b1131e02144cc83470e5e02cc01288a5029226940ac842511621fa444792750bd24e3a0acc34703ba4de41618e9c829323a4071c08513321cbc05981b1131e009445289a315a20d1cad5824f134a4aa427789a115aa4942042c0850167009445281b1131e131426389a125522692042c085069e1ff44d280b323522682059c1b10a12021496789930b920db41a78025114a263c059842501c601344d18693069a22fc8e8404d869e16c43e6873b07ae0f3c03984a305c6013459583b90eee11d4296833102f102ce01288a50d2606c459a872d131e366c5648839087e0fa405989a302921cec8b8924111ea4de2059c63b0c722654897899c810b4a7c4d089970362263c04289a5068a0094452869b2a2e109445887db111e45748d791d1083a186445689a2810b06c44c7835d09de56f41a0908d18a23f140838438804b021401281af01c500960d881d7134a02142128159034a134c4ce851f2d2e266407a8a8b15a2268c30f8639004a08c2042c1e113424a7c0d8898f03ae26941a681e1134205644c985c909422284451899901ea2a2c93a926b105a1fa43f085bd0b7620448bf87d509aa10c44cd80b325d250041ec808524de4b744cb829b25a907864c881b1131e075c4d2834d02b20784a8b8997069e13243e689a30c3e135c9fb9617211d07860d8898f13322a2c36541d7a5522684350815909ba0b7cb2289991516075c56881f70b56260435494fd0ca6300a0ebd2a9273e038a0acc159134a4aa493980e302b2269495489a10d4206c44c784dd05be59144cc8ad1068e4b842d580c9036905660ac89a103a7135421b840082b314240ac927301c505660d8898f02b21b2c0e9899882b3074c0ac899883a706c44c792cf2a2e265a0acc1b1131e0ddc0ee8af515a2079c0ac41b189d6075c0d88361134a07844cc89fb03a64bfc4cb81e315ea079c4ca940f0ba226720f1c1b103a613ac0f081d706c226944cc834913424bfc4cb92731336171c07184df0e5a4984a5087e90fc2204427c85d107fe26741ec847683a706c41b089a503c226641a484eb1342264c54592610fd2136c40881af07fe266c07195588363074c45281d709d62684261891109e23c1c5d184eb134226641a4925324a22a2c0d88af483c32e8c0ebc1d703c212e445241e189d60d844d289a10e5a1a4c26181e1111e13c41ff93b307b210949ff41e189d626841b089a509861a4c4d184f103ae07e430f91af0686474c4cb41d793460d844d2861f09d626844cc8ad119ba52dc4ce88a502df05bc26d8a7f25b1074e1b089a4839b0c0c17d41bb8156171c397828f03e20d9c3f487e10fce1dcc4088867123e103cb21805d0ad216f42dd85370b1a1a4442883e90ff618f41d941b589b24bcc4c041b185e64b240ac41af885e4d4a0c2c4ef2b7a18bc0c241ad800e09420d3c36d2c5e2f4c41e8839064e21e488141a1841a24dc1ff418f97464c5c3ce835b0e024dcc6b981aa81930324a7e40659806019443941898c5e189c4a741758e0243ac9b98bdb016d02962dd81550e5a1e6c3cc875f0e9e05d49ce8833014a52420bad19d107e43e441c880d03e60254a2d8d99288a247a089c11304e105c612e827082ab16242e294c882931f340274113841635a2075d25d112503261f0862f0359028e003805280eb0ce48914073997a17c429c895680df1354370404986ba448a022d495007a30b201ac5c9051a1324a5f403181d62eb2003c06f00e63ad4022805b02aa1ba4003804900de178c0398eb5008a028c2979167006a1fbc40a910d000e012403782e51eaa3a8482988db196e51dc7c4904909420f24783839107f5001e037805b00e63ad4022815522ce34442b0852f000e0b9423086092c2e1e5c0a486b118a200c43f9845d10b615b4a3887872552167c1e48c031da21614137889f17623dc2037c05b00e6) (ReplayFast.packedGroup 6 0x20409e8839107a21e404285dd028607cc2168bb30bc620ec437804d0f3a0d6c1848859148e2d0426181fa82871c8c284804d092e197c5d884f9149212441a890f121b61bfc1058e0a827b10b4284919d2c5e53cc1048bb0810b0204284804d010a125c5d8879d05e60c24681863b148d021604086b1010a06440428eb90cdd021630f88950cdd02060428abb0102055441e883b10f221bc09e85e30286287c24b81fb8c3e372c08b414382aa20e440684c109862adc0d783db156504f6216861f143e0c148ff408191d6055441f886703f643e441c882b101a10b40f98143007e00043608a1f085e2acc48f93091b32354402f8081027907ee21687230bea258c22441438286055621694f3143d050e21681f3107220fc40690f9007e00042178ab30156247c9848d991aa2009c4ba83b5039502962ec83e8810b07ec0a1966716ba10b449884c902aa467441c87d5107621bc1108b49125e07cc1a692bb0c3e54fc27a80850b7a1a44052889324e22d52110c4c90e461a541a287170fba483c96a86c70c3a1eba0fdc143099246741bc883b22f207ec5a8834f14aa1f040738b75295a28020fdc42d069a132495d861f26f207ec528834f09ae3f120a1c34d09921c8c284842d233a0de441e88391076210443c917910de050c11788a90d8e176c2f186ed0de608845cb866484431424110422f8a12187c110cb9701aa29520a1c1430c3e2d445448b750f8229520a1c8a926f2178c0a18b75257629420a1c14315122d420a1c34d0992050c99b8bc0810b02145ac421b86c22aea108c4c9098626a425c89d8841f081c249807313ad082626484c3143e12e45284207884e10b44ea41fb804a0de452441ef83e607bc01241f5885a07ea0c6d26125421fa4260881107b501d69a989d880df131c037404d80ea004c026929f15e501d60268af306ee02e421b818c809b01ac03a8013137610b402680cb101e28ca03ac9bb03e610b447e88ff00d601d454c804d019607d457b861f0992545c95d953f069a4de457485bd09ea2bc43489271014a224c57641f5946601d454c872d137610b40828af11b3620ec8bc84c511021ff45744075946607e44dd842d009a032ca79883d10f202eca018ae70dc60134065959915de24f46a5404d83ea01341ad8a3310b201d2026c1f500922bdc0268a3283eb01ac00989bb03e61cb421681fb15ee1b2c54c80d7069228cc020837f03e901d64dd842d00d62bc403a801303f62bdc100c4c305a507ee8918831063d01d657889bb03d601d457481fb02ce1a6c39689bb085a130c66683d92a2e537454c407586a62bdc836804d937610b40f5806b15321b2c2648da3002620e441f9517101a43e4574807515da10bc02641fb91d22bda0fac9bb085a01ac0fa84c112fa02ac576842f1cae124c0398aee83eb1cb44dd81eb00d607d49008aef15da124c6b641f5937601ac1ff807307b22bb46a8923d123d079e1b0921083c7171c40540118b3601042cd804f03c612dc2cd804f03c6003431586750cf6163c2ca8587004a0844008801503ce23bc0bc82710de20fec1ff94dd085e13040fa832b10ba0d8c9ed9351039208cc52094bf19f242d20fac04f004a161c2e094bf1481079e33d952a83c7166c91241e184920e620eec57507ba48420ecc6511d7d075e1399434826b04d46db412d8aea04b42a141d395162e6c5428875116a180a0e8ca5b07a63eac7cb8f39196e3ec20dcc7270e5e1cb45da41b593be0d244e941ab9aa22c8a0d1cae30f8a534a0c5ce9929da3a8a0c2c2dd046105ce39b835d030905860dd94c081d7157c86e405399820c6407584250026244c0be941306921fa442080cb00a653cc3ae405380a63e9a075c02515ea0104660817d00260c641a48e8100a709bc464404782ca1424009873103ea01040238489089611342278053092e032c07583d5077e542c6058d7312a213c410784ed1e0e444a075c5791426339caa483c703b20002029c509007e0d840be8991148a3b9c51f842d0b7a13c47448fd30d2603aa023c16500820d84009873103ea05f40b0804702e6264421680d70f420dfc029417382ca010491284b682cb0a4424b8af4808f0584a908013088e1c44023888702de01041b085091dce487c25b416180260bcc0b28025092e0a440b780b902c2221a0b2c2f300260a3c216888702de0586260831122ca3c1c4d9405386c2004c029816106021e820b0c21f00a60d546328710827b102463140eb827a01f40408ccc81af10bc9d940c9876e075a03accf91b324a0448f406f8d264e5498c91ae8027004c58c84eb153e01d458b806f00262c649548b1d0b9628e203ac01303a62c62009c509002601d40648b1d0992130c54f8b1703a2363a064c07500260ce40648361153d01d64e0919d107a207c216806f00ea0f644498b131472035c0eb407580ea537454f4075802605f403a879281af0eac1db8cd480eb004c19c807504e1004e00989c1085a01bc32d827100ea2c1406b8361163a13c40d58a3919820c6490f88d52c01035e009827100ea2c1412989c1085a2a7c6d4815d0192467492b88390faa4a440038b17043e13740688fc4819301bc32d89c1098a2c5c9cf93ab16260f6421481b517cd01d6129806f13820974575818b092e28e2009c9c1085a07cc284806f1216243403a835506ae)) (q (ReplayFast.packedGroup 6 0x53e263814e82d31cbc4ed8377150a57443f1886f0fd21f7c3c684c109e2135c55c8b73029f22ac088806e828710dc6b340f9851e03e45b18a4d034a0c1c5b082152c820eac14c40f9851e138c2188a5108420dcc5b583ab042901ce0a6814f01f22d7c19d80f9029a2e6c5af92610fd2210452b817313be045c0c6807316d103e608b80f9029a053c0b4814306f22ac20a1d66702de050c26084c3156e287c0268493156a192c9df87450d52166c1de86fd12c905a60a6814f009a274c16589a90992545c21280250b36083c85c91ec81f3053c08b814d01f2274c19f802502ab07bc18093bb0fd2210406b820725c24fac24989d90ba2275a0a1c33f254103e621681f3022e05340a7804d028658bc41e88390f9e1f54415816f09e259c407c818502aa05a45ac84c325224574945825305260f6467287bc82d34b4cab08597035a08ac106854c82ab05340a78155167a21d40b44185829a053c02682f3061a055459e81698ba2575c5ab40f9829a053c0b78931125e58bc41c87d502fa01340b4830d167a292c07c832282d313c40a6814f02de24c4497962f10721f540f9817d0d2a013452580f906464fbc1928b3d0526094c326923509961ef405581cf038e33945aa83e502d105be216833f051e52820a1c117009a10b40b781f3029a053c2e88343030a055495084c302864eca0c2c30d18c905be0b7814d029e2b145ab833f031a035c5b0416f829a053c2498a8b14960cfc0c680d7149905360a7816f0309045e08b814c830b07940268a5703d206f452a8a53071e0c240c241e9804a4a7c5d18a5306f2287a0f2d2a914a601240de4185987a291a0b7c14f02de06140f281e916f62de44ef81eb009a4b0c55e838f02ba0c245a382950a4e02ac290843516d107a60b7818503ca053c02692a916ee153c1ae8b4306c209c414a8ab904a654a41a093e11a2d0796026929f08e62de20c2c185037b0294042814c830b012402686ef0b360c3c0b78b7109260b8c17282f7168d05ce4ef8b71092658ba0b7d29f0d6205bc0408173092206146328d20830b01341848d2082e7020494f8b770d6201346908309074d05be0268163861e1cec1ba859b05c63e440d6414f829e2d440b18117169e05bc2758aae82df27440f2814f16a2058c08b8b4f16a61c9c5248305022a187c2e59405169a06945a54163829e4aa40428b4e829f4c2c0b1814f16a5058e0268473046e2d244e892a903ea2d3a0a7c9d1169e10b40a78b49046e599c1a4875724a62abc2618b4d0ba22d2c2498a48829f0134187814f23b62aba0a7cb4f02c6274421681f30e4224b4495817d0992261441e883b0f0245e45249391254a045445981b702de0bdc59d9351295a05cc5a58493029e0354007803f0ff20e9476e41738dde01320b7c9d1085a013465786ef1695058e0268339069a25cc5574155967a2d245ac88910c2105360408b7a810b01340428eb90a9e2f02042c14d02aa02140b18729014a292c24b94f3280620f441c8b3d0f0220341b08ab1142a205c657812116ae195c8be8b551e3e4cca0b1c21b0e5a05345ae8a5502aa04546578b6f05ae071c8f88172829b05341b08abb06ee28d452a873102aa021408a834703aa06345ba939f16cd05361b0808502aa058c1bb8a8b2552287c75c8347039a221c0a68491098213140c686ff0e0e1c3c329864f14a2293492d8779141e47ac93d4163892e0c1c17d4155885a02120a6d2a925c249442488981029a131455d8497143d05365ba849714a104f6225813d1302431460191f482870a3c217818d16c504f61f3927a822f02040528b5f17360214216880f14ad029604080a514ae021404080a5085a1ca40f9804d092e53cc41e81170612231c5a34117892e0e9a052c729010a0d74138836104a6029450f842d020a29446cd88390faa045c3fe8a48822f0d0494840a5809a0d842a78bc1010a029480c8aac814b041424b804d0a9e1ca40f98115014a2d0426285130ffa2cea052c4970e52049ca80814d0c321304a1f4085810201344ee89df0e4e02940428361135207a408b883d0a9e273c4638024822f1c9c0b1851713b24e7c10340a593ba02044ef872713a60c0c05289a92b561fa4420811680eb109403a8206822f045c2128c60822f53cc01240a581020d844ef4085892e0092040c08113ba02144e98025092e0d2467b89f90bc25382042c0250e46084404292bb1351021602681ef0f3a00941848497139e40dcaaa4081809a07cc0408085085a02940fc879d06b60c245a2885916ea4fac41c87d50c2224f45a840a58a120294248808514aa2d7451a842d010205bc1008b74814b021452a8b5d06020bea042c117010a07cc21680a5126224bc525849729e620f441c8879101a3ae45d98ad3037a0b9c91c8b3d16ae162c2c486f50c6a49142dd8799100250ac6cc954916a9029608b80851d72187c21681f30e460d9ca3682fb110e0dec0c287e10d6a197c0524117810a02040f9842d0c3e045c24b94f3060a32aca0191ff247220e40de858b0b121bd431a880d248a16ec026879d00020c2449489270f3210bc4008b3f2856366208bc1f9009a1e741848a47187a24f45244085810210b4147813d107a20e441d887910de02142f185dd0286055454586b10a121cfc02c819111aa07ec08b8237098618cc8ac8b5882ab) (q (ReplayFast.packedGroup 6 0xec1b08a1c803b0134012929f148210b400e834f11ed0076026929f001e29140128a41085a1cb40f7805b00e607e425c94dd229a06a451f8ee714ce0f6400e4073948a0094520842d0e5a07bc46188c1143a03a4264812a80b70094520842d1186230426088f309e203a2026c025253e003c021828d009a1f341388253234e1ecc437805b152a2a4c390861f00e6130427884d7145a4ac454640738d7657641ff92011af1016e007802504e2094c8d387b91082082c10687cd051a10b48ce8001098210bc1ff95cd1af201b4837404d801e4a7c0218025051a00fc19c834f06b60134039842d000210bc03a8a31144e288c2de86950102130402d4081885a0a342e480a91b4252fc3b8964709ea346202dc00f051a10b4000842f0e5a0d6c05483ff07b2571c44684050426016c2c3820d201e0364ae68051035901d6012828d00ea237c4708a830b7e00ec6a88a9107b2135c1ff4075804a10b414685c9015216ec6d184c92a2e20e441d8da10ee2232c466917f22f2024c04a897680e70134012828d0b9202a41b68a95145a29a4390869502ba01cc6cf821300ea1f6c3eb87610886048431982d514ba0c24177407586464fbc52e8293061206fa039c15d0d2a1ee43d987b70ec21f5c222812106464fbc3198a5d05260c24176404d90120092021c35d04e204142778f06801f1fac007402385ca051c051400f80860234011808111d22d7c02189d3085a01d4039835515621cb419c8a1503aa2d640268a4b126224bc5448b57085a368c41f8867107621bc39684c911a2056c0db88b30cb607cc2498a73118a0354179800f229e215c30c81b10be646bc98885bd29121b92040c075069e053203ac04300ea1ac40398081009a0214326830d246a0a840894085808601d4040804d0f9a010c03a86b100e607bc01189d3149610b40428b5927d620ec8bc87c11562561c2788f070c250216358807309ae2f9203ac02300ea2d7c0219123010901d602687cd008602940b4404380462d6c0a68075127a008c5ad814d069e013403a838d0dfe0b5c5bc804306122d0c3e6816904e2098c5298ab901ce22e443b80370f4a124203ac02316b605343fe802316b607e455c804d029a0d3c3e6816914a6010c1848b4316f2172c45c8b7315121242021c02316b60534529834f04e2098c3ce9679070e0e2455c8b79038a1bf40738333006e21dc543402380460ddc04680f9150a010c2758602808703e41bb802301de023454292a9173628449dd87e510f22b4c0c8828f0e5e010c03a40f9804603bc18081ed199e1f943f488790ee6204407c81172552053c4d48abb157a2b4c55a8421156610ac6cc9169250253020a7c4eb022f03e401180ef0602333c3f48773011a07b455c8159022e1fa440887e502aa05840a7415993b6247c0ac4161804602344ed84912a9205cc999414f8046053c01180ef011a05a44ed8939127621e418081ed15a622644fc84e90c6a18dc2c585bb0f322004a1688dd02b3035c5b24155804603bc046816906ee1f1c18081ed0e5e0c545a180a306c2231c5bc81470c3e0b3208bc349029d03e607c802301de02344ed8115068e0c0466787e910221e3408b8b73115613041ff920107b235445b24117804603e40b0811701de02340b488bb1272276c1808ccf0fd220443b981ed0e5e0ddc9cf815507a22d9448c854b17861e440ac8d9882c3008c077808d02d222ec5b686b10b962dcc544844b225e348207cc02301de0c0466787e90f1a4aa407c89dd127e25045bd87c116ea10c45b3842b02c103e695480ef068e0c0466787e910221dcc0f688bb01f2277c4a28b7108422da42158cd70f2236648b494c102b3024c04a815881f303bc45d85cb00ea138c0778301199e1f9443c872f086e06cc07c40ef80460ddc07780f5143e3ae40128a8b14aa0234a368a530fc64aa44378a570c3e19a45288437086213540d98a4c82db1cbcae887e710ce1fa4408877303e210ac1ef8cd71b3245a453e81e282d302345bb415593b610ac0d78b64829f0d8408bc11716f103be011808d09d6294a046c085022d01d64eb81a513b1008e011804d0b3601d414781f102d2448c32d872f26162de449d8939069200cc93487e90fc61f9c0b7878d0ee61f7c408886f10ce2ae40a78b73035e2d94215964322d236640dd8a7d19ad008e03a828f02d2448c039842d01de221c260802302aa06140b6932101ae53740468271157e3c1a0c2c28f009a577c0c68185085e44a20c2cab32cce2da20aac02300ea0a3c21680ef110e13040b4912300e601342cd914f1e3255ac8d8862525ea0b248678f06804705a48918073009a166c326830d246a1a2c150804d21b6082c01140ef80ea05a48918073009a166c17983012ad646c40aa864d246a140c52b966721b603bc50f415586020bd45234075a616276c0b4912313be0ddc01293bb036a01d40aa89a882e70eac6cc8b6482d323a40b4807306aa06144ef81731351061619c88e902d201cc1aa828f085a0634000842f16d22acc0b9c33902d2599c03a93bb004901d6b3387e90fc621043c687df10de368c0a7807482d30ce4474872f06ee4c2c5bc8a8513b657443f487e30f1a1f7c408886f02d205bc55c814f16e606bc1ed8b6482df1f9c4338377261624e449d89db150a196c06b93b314a62d9421281bb03c5) (ReplayFast.packedGroup 6 0xd43908021008e004c0408ba301a62a6c54e8041007e000417b8695052a16f42178aa10b8e4ddc5518f610cd63e7c7cd8e1117be46cc76b406f86b613c405b94dd01ae068c29d918e80bf0174010801300860c5c3ce8ac680bb00ec040804700264b3c007806b00ba032c03a8497062e0b9202ec013259e003c1a7803b006a1c840108081008e286c021805d134e239447380d3025613045f2874080bb2e8c009403b8042011c0098aa71746004c0108047154e0d6c01a80430102032c01d906d00ba1e740ba920a80bb321400785c9161a0da405e8d4b165100ee02380130042149455340358102010c0098047166e0084555803b006a01bc4e6919d107245fc422842d1242248c50d805d16220da403e800f00d617240548da10ee2469c300917100fe017c194407d8086004c0108aab09e2063a037c9cd1242248c02e8b1102ce2164599405d91e6014e967800e806b00ec009802100862aac260914d006900ee021802115560d6c0094035808613040108aab0026063c90140218086008401a8b110682010c0108035162205741b48047139a2cdc216872d02fa020437389cd166e10b43968a1b0e8206bc59380ab238e2cb48f194fd0d5244bc8628b0302f213fc065884529e500d60218021008e273459b89211246004c967834f001e01ac287803b19962a24599402182fa02040238a1b0026010c01089c912a602e46d19517107626fc8bc92cf069e003c03585c924820d3445987c1272201f494e890f09ae419a010c081008e004c010804f01964aec03592cf009e032c58680bb0b9603340298b2e804302e40be8081008e286c0098043004200d4007809f014a01745978b991436245c34980b5015217241b689150e4244ac049809500de03043c28863110a064c2fa938d235e44f40a085670b7619742fc8536818302a42e4836d22fe20ac23d91a7095a048c2d6896c80df286c06e8da70eda1dbc088882b10de01ba05ac0a90b920db43908345000a03743b6876f22fe1f5427c847b10de09ec09280c880bb02a41b68917143602d45868c85000a03743b6805308f500161a280a90b920db4390805d01821ee43ed888f000a09ec064d13d04a903063c681c30276030205ac0a90b92286c1a794a904a6014c24c40a58152011c0be80811436004c0af815d165e2c341a78a01295202343dc877301b605fc0c094ad05b1027e05485c902fa286c2608741035e2c8c029809f02ba060c58680db069e1db4a54917f0119027e054836d24ba364a029c1270252027c57f40358102004c0238a1b00421c840be8043259e00045868c85085e0da40ae8b230b8e02ac01a84c10e82014c06584fd15fe0ffc1ec80c91b25027e99b8b2880a7011c0098001085e2c8c9678b0d02ba0da404083ff0e76171c50d83d907ce364c05a812706162bfa01ad2cf161a0d140ae8a1b006a032c08a853526aa065c57f4035a59e2c3450d8115048d00866d184c92a2e20e441f880d105643e401a800f259e00fc00089070b7a10bc583939d19f2224c6cc891f004e024c010856910a24aec2c640359b4620fc43390f9107245fc26487210b9200d43b880fb0152469c9c6827b0aa215ac38687a90f3e1d1ca45858d05fe18ec24b81a6808f4a7c009c7eb0102004c0f68043008e014c0528b3713922a9c93a87e90fce1dcc40888670172027c6cc891f2502078a064d337109d02960098301002607b4a7287e50fd21f1c42080a505f6467424984c10e82478c23293f70c321e4c23381110599029600981ed0e5e254c05c851480a7011c0098043009e0a3c3ae816516622ce2023c0130086011c027806b14d60a3c3ae816500a633040768a8f09821002023c043014a373c05280430102035421280c901b2124c0238acf1611036600980e901010326009808101aa109405283390086032400980d901d30c040fb40d9802607b40768271001e094c04680a927421ee40a593fc81ab00040528013008610b4064c349139902964888013010207b493487e910220324a5094dd01ae0f6405240c9802602040f692690fd22044000842f29ba0f640528493008e27140c68b1e814b06ac4e4408d84a609748d3800e81132c8400740758102032c17f8497161e01d448289030539010e04092a91436010c009830106c223a40658319014602344e4875d154e0e6c08a8347074e13bc3f48a3d027e04f40448f0723c10236021808100260c0417284971726032a042c9a711ce2394069829c810300940408a41085a021400e808d143a4b3c51b951700862912046c085003a0d8452292cf146e1a5404680cb004a0204520842d03de12e4773834309e902360428ba3010a00740128081148210b4967804901d1021600980850672023489187a0811b021400987a1019602140098081148200941a381cd06c23052042caf5002600940408a41085a528492984c1011a0c7c51e80c9010902360408a4115ea0094216801324a649845228ee715ae003c9398085831a28ea040d30b253e020406592a9148a330430f831925523eec21b92110f0d020694f8af480eb10b488d40739fea1544033cff51c363f4411e887b03823d0a02dc5c90152055c3b88da1233a16ec013883922fe367c13c803d238253c4033404d83fa26dc4d58c3d1359007694f800f009a01ac520801d118623040128105147e)))) (q (q (ReplayFast.packedGroup 6 0x31940868355178901160098057011e01cc13880850126017c1728037000e000c1068175030203f402295671e3901ce02b808f00e601da047c1ad002501de02f8037126a09bc05d800317220ce4088800700ee0d8408d80db033e04ec0cd87630e1e17043808709014a2f6c90b813907aa456c9608091041a12141d5955d13f656b40dc83d90c2e186416687c90f8e20443f2840b06fa20145d38ba5175203c453740778426017c01b893500ae09bc0018b9106720b940888007014603d45e2900710ee485c106809b19060d8c35892a911c656b404b859f0bbe062c30c80d1059a27f43e387e52be901ce0b9801280bf015c00180a30046009402ec0d11d42178c751405780ae481c0038319062a000c02f827100e60334064912907aa10941d5805d06c205fc091871f0902537427880d3011e16dc99b922280bb033400380f5200e3efc43b912f0caa43d402e407384e2014418c820b041a481c18a8157012a024c32881d9025e3efa02fc05700a20c64105820d240e001c18a800304de041c06680c907aa0eac02f836106aa05fc09191650e3e1204069405f978a52b443b894300ee48148da405780ae09c4001805f00e6561c0a540738006015c138805f019a001c07381232a0e13bc0a3857a80bf0c64105820d240e0c540ab8095012619440ec8943119e452c0b0846908ce1b4c444405d81921c9c06580d302d232bc0bf811506c2052a02bc3190416481c18a820d04de041419c8007000644a41ea84250756015c0a5836109d60d540bf89fb22ca05a202bc0cd022a063c76592a9028d01160a388e3012a113c04b402d9f521e5c01f8fbb21a609bc0168f710d624652021c0071a1600cc1378190805f001c6f88ee91cce3b7407083a4800700fc00186b1005e028c0038fb70aa239fc0138fa9136215b43fa85a7106a3dc41378fa709de3c1c7da84a1227d00be001802f00a218bc313804304e2094c903800706320c5401f807307aa0eac6b1836125521ac402b80450ada167c4aa8d4d09de07fc2d584bf11ba2f62022cd631c2e3cf476e89f1080e017c02240579faa3a2c77480331c3a15640c38bde8087000c9548361062a00bc0289207000e18bc10183570dd61b5436886d71b0631849d5842f08ce0f54280810b014d00be00183611396000c18c92072b7a00fc00380091eea34c403480668007000c01780370086118490f846321e606b401586070d1a09c44f08f068087001c45e8fa907aa065402b802b04e204c47d388fb04c62472017c02d2bb200ac8b5402da1a600ae13788c91c524782001c03f062a0c641678007240e08340018051008600ac016802f043a198402e402f807e2bec35e8d3300c22a5a016cf751faa3a2c70e8f47005a0e84013856d08a21fba015c00700a2010c01f8f7504de041c017802b1e86017670d87531fa1010e71090031e961d4c7ec402b805e198402e866106da2b6c1d08dc30d661adc3fc85670aca15ac222876b1c0239dc3db802b0085017670b82191e7900be7ea8e8b1c3a3d1c7bd8393005e518ca3585a7197614343a181eb0ada1a540ae800480070c641069207062a000caec88891b06073c0e3813300e2001c8df8901018d000e001803f1eea002418c820b240e001c894846900ce01a48a588cf021237140ab836d12b6001c1ea803f04de0d541dd81910cc202c402e41919faa3a2c7748e1d03be3dea0c7c0c9084a048c0bf871f059a1f243e3884110221f946d192ab2b56032c21a828d13e905c6003820480d3358c4bd8c1f00d23d3a03ac27300e9003e0b8800e81d703ac007416384e6058a00ec2730039063613981d283130784007417b84e605ea032c065001d05461398150830b062400740c5818a003a059c273016501ae139806a82a709cc0a941838bda003a0c0c27d001d05fe139819082fb09cc5ea4175867a003a0b9ca43001d05be13989f682db09cc11c416984e616ba06fc27301bd059e322800e82cb09cc3ff4161929a003a0afc27325b5056e35c800e82b309cc6ec4017802e003a0abc699001d006e00d800e82ab0894007414f8bee003a0a6c2730469022e139808a829709cc301414784e62ec20a0c27322bd04f688b800e82773d14007413784e62eaa095c2731f2104a622a800e824f09cc20b412584e62e72091c273173504861398b96822f3d9400741079fbe003a082c2a5001d03ee7a9800e81f309ac00740ef9942003a076c96f001d027604e800e81d3259c00740dd84e650ea06dc961001d03669b6800e81af09cc20940d584e62b6202cc27300b1034e1398ac4819b09cc54540cb84e62a12064c2731469030e434800e8183225c00740bd929e003a05dd23b001d02e644f800e816b461400740ad8502003a055c283001d02962e7800e813f09cc061409b844e003a04ac261001d024e12f800e810b09fc007408184e609b203fc223001d01f66a082fc8047008c3cb407587aa02cc1ff406fa35a0d8a02fc0252742289202ec025145e2a5c53b816d1501010e0218d9e808f00cc2f18fbc808702a4056809a80832aa410f403b802202ba01ac68901c61184897912c8043041c983800c8027004c037803b0102010c0098047004200d4020805d0196125c069805f259e187c7818cab039604dc551405f801e01ac042405d8e760c2c32680110d15010602f804f00ba) (q (ReplayFast.packedGroup 6 0x8f41068009006e000c08f810301fe52b45e2830900a20bcc0888019235209c412991290aa611941ea842509820eac2178029003a22dc01783310666025c34780312066420c14684ab159a518c4c68b1b1ed100c61298121141a1104737808d0b9225e43db8bc90e962e32017c02f008240ca017c9ef116e0a3473791a70f722104b328acb215e2f22014c00900a2000c00994ad006e047c081823d041a00648d4912908ca13042128bc50612014c07489ef012e00a402190328053418c0b8895a8033004c11e820d001200dc0018bc510ee01441c1826f08fa03ec7c3809e8013000c004879d000e0024047800900063144009820d041600bc014827108060e1c1c48071228a576487981c5038e1bf43808c13066625a40ba823b00320202014c013000600a40b180090006004c014801d04de0d3c017820b041a314403895d9096e005c114913b225a03ca014c013000600bc01493e703920272014c009002609bc05d802f00060d3c07680c318a20e3c28389ef005200cc018830505f228840bb8a6106f22962019c03f00660ad473386df1db900ce73e8f6f29d23e6a014c00900060e3c0618c51069e09bc05d850713de028c3cb87d900520174464803307ea25aa017c003002600bc01c801d008a0afc5f74045800600e400e8009004500e600490d30006100c0618039057e02fc50c40398006030c029800921a6100c628838f0f2e43944f78e81058a3a92017c0090d12004c004800318a20d3c017801d007209bc105820d08d2403c1eb914b07ea03ca01cc0dd021e005e00b81190f2d00be0048013041a082c137802e806700fc7d48f71065e3eb2017c0bb08d22b94227844d027900b622c90e68013000c05b800300120d74138802d2b7a598435186cf03ae0ffa016c00300120d748d081c704e201240298095003e0c5c03295bc803f08f40174009800e0bcc00183d707aa00d4019816500260074184820d0416002430c8071228a1a5c318961701ae181c3b3871d0e7a0e141388141005a007cae6800707ae109426b80411ad200e421d8f27051a12ac72d817b05722b34ae0911e803f04841df8113003e037a016c27104a6000c00e83d507560f5c212814522c639bc0588497092a2b2c1318097085e2ef2004c003000e0f5401a803302ca004c106820b061211a48a98483001209c48d48ef301ee048401682671c150026001800707aa00d4019816500260c242349153003a0db41eb842505e60d3c1378009253e010614689ee801300fc6b189f11e2a307c4bd800929a201a408e8334806b0c3c00940338006014c00383d507ae1094009823d06120834105814f01d2059cae684c1006601c434b80c104de46a44f78041006a010eb0d82ab10d901068b19063028a3c92019c14f01d2059c0018053000e0f5c212855308d2452c094803304de46a477989ef006b418c05f4033807e358c07b8f4f1e2a00241d4826f0fde44349af91bb1d9d00be16b81c9030a4584044402d80b2454c57081211de5007e020849714e1005e08a828d0099002e0af82708007000c00580170d12189478c808f0d1a1e9c01b800728360f542c18179003e017c0958bdb04ce00d200fc15b017a212c05a40178006004c186800b00a23604003912907aa00b4017800300160144009801f000e08f41068549006e005c08380e90202046c1378c7b02aa081200fc00300260c3400580511b02007c003912907aa00b4017c037085e00bc08d94dd251a02cc8a9966d02b201540cd8019141500be43b8bc5013e01e2016c73909ce085c21a88431dbd007e028820d0a9200dc32d80170202046c003823d020e03a41378c7b02aa2bea005c00b011e000c34691b1003e013cab5802d000e082c1eb83d50b0605e4873842f1ec2212c00b83eb14c64cfc0b7402d8006002c344401f803e000c0058007011e0f54346858302f2004c10590e710960fac13380e2803f00fc005800700ae00b2005c00b000e0f5a005c0030cb600bc0278007047a083410580430c56007c13886cd0ac6561c28d8033043e370c023800a803f000c021862b000e0f54017804f0416083411e82f304de045c06681230fd6032c00f846701320fd40a58135022a29cc069401f8c4a19dc33e845d07fe049c378876515c212cc22d801f2445010e001802f009e082c106823d061a010c89195870a3605c2021c00308d2454c23685491b02001c1ea804f041609bc05580cd18924c2c2788199031a032c1df8062805f000c32d800707aa01cc315802f04e21b342c18afb2b0e02c4022402f800601cc312862d0c56358c003803f0cb60ce413780431952004c017823d00ce02e403a8467098202641fa80b106c61834012831b00ee127c02d856c80ef385c1208f3c80eb18b433b867d07aa11741ff842f024e1bc43b28ae1096627b444540738006154c23480130012001c186823d00ce454c03440638926034a02fc3d707aa1a2443b807d08c601d403c4045abe60d241a38a308007000c022812500060114179808f0426001c56880a91b3e1ee440883d507ae0eac21292ab085e0eb202bc2f30012434c6b182c3056e09bc031404580060bcc0478cc100fe296a001c00300ae028c02f803705ca023c1098045019a032409b8147027e10840d292a902fe01cc13884a7105d01ce0888339059a1f0c3e593d301aa) (ReplayFast.packedGroup 5 0xc912800b00221a7c2af8037002a09c40078a5b15a20624134828d03ae04c489383fe801f002c172800f0033000c005801100321fac0a340198012000c912800b00221a7c01b801504e203a40a780d90b3211644718437193d003e005800905ca028c001922500221a7c00a827104a600fc7d48f391f4e00647dd81310ab2518c35e94ad003e13ac0308361092e4e840ed4009802a09c4001800b0022157c34f80090042164c0078a5b083608b42db93aa801f000c005801504e2002401080110d3e028c3cb80230032009400d80cd01a20ae40b9800f17e23a42010c01119822eec2eb859d03ce484401182e50aea4aa41458e9f1e0e26048ab40098006002c008869f0abe005400686c9004e082c2c986c9001a00440108008804f000c0058011007616740a9800f0259007e0058173001e4dfa00dd03d1dee40bc8184019807e3ea479c855928d50056001800b0022005400c80370abe47bc00d8a5b024a062200dc0371722000c8f7826f0abe3774005801105ca007c0a3816d255254840be83550035007e01b80030016004405680ab01f6060c0e4870108c61474471401b80de05fc7c582751eb1006600a80030016004401b8ddd0abe09bc00d84610dd6006435892a906c201e45e280a10c4e296c0e880b9016623c200dc015000609bc01f855f1bba00dc0888339001600442c380fb0096001452d8ad12a42172400d8da517a210b439281fe803700dc2758148800b028c7d48fbb0ef63ce47b88027072615643f7803d28c614342d3874300f632eca358083019e15b418e8004802b0054137801f0006002c008869f0abe00840b9818301b2006c1e9814311c5008606681250045007e001800b0022054c07540158006358c00680030016004400a820b0b26157c375869f007e00643588c030b3e15b49d583eb1f52028452d40198006002c008841b005500562eb81dd0b39002e00180190016000c125855f23de175c34f8021177602bc035801501de014c1578c95062d00662cd80128017000c1258245009e0082004c4691b8a57ac07c93588007001c001800b0f3a000c004800b03f200dc1ad827100260c2498b870100a2046c42c817507aa00641df84f102d5006608d91cf010e0674602808a8017001c004800300161cec01a87030d1246c407280130f9a09bc43b912d01c5002e004800b002606b4a56887700320f5c1ea9691085e20a200cc0090016000c00991b302062f1443b94ad006e31440d6809b07ae0f5400c802d21e5006604d820d1e56006413781811b6a0e2200cc0c107ea142a005c009000601440098bc500320d7439b801f213a002c36d40198026))) (q (ReplayFast.packedGroup 3 0x2f146d8811f0dfe1a7c0368131020633fc0a880c4800b00240008037001631441c780030f3a04440088587069e1a7ca5691b304de03140df8bc502063cac00e84c1000a054408c80df12960edc1728497078e281c3ec89ee800b00fc0258005143223e463a40098002000c0058011001a002415f869f018a007408c8bef0016000400180110d3e1d6c0df40098016000c00080110d3e0314011801c8003001c001800b0022005413880090abe1a7c9128593001e000452d822d0b6e0ac2000c0090006002c008800f08c21a7c1728019014600fc7d48e7f1e723ec42ac91b7136200043f783c70ff636ec7d5400f8012) (q (ReplayFast.packedGroup 2 0x31443ce80090b2618c48a286090d3e0314116801d001a09c435f814d02a246cc25b400d80160004004820b000600440028c510f3a1a7c062855d0b264514116801d069e00345c88bc508c648040d0400d802e12da004c00b0002000c0028c5100224842002c0010006002c008800900261e7401b80050712) (ReplayFast.packedGroup 0 0x380010006002c00880050aba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34932 : (runProg 6 (evenMask 217) (s34932,get4 s34932 0) p34932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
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
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h56 h70 h76 h82 h86 h88 h90 h100 h102 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34932 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R (R Z7564 u88 88) u118 118),(R u1 Z3 1)⟩,⟨(R u79 Z794 79),Z4877,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R u102 (R (R Z1976 u70 70) u98 98) 102) u118 118),Z5984,(R (R u102 (R (R Z1976 u70 70) u98 98) 102) u118 118),(R (R u102 (R (R Z1976 u70 70) u98 98) 102) u118 118)⟩,⟨(R u49 Z2927 49),(R Z6765 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3866,(R Z7721 u118 118),(R u1 Z201 1)⟩,⟨(R Z1176 u88 88),(R Z5034 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2214,Z6143,Z2214,Z2214⟩,⟨Z3115,(R (R Z6948 u70 70) u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z440 65),(R Z4196 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1406 26),(R Z5245 u20 20),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6381 u88 88) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),Z7114,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z679,Z4696,Z679,Z679⟩,⟨Z1631,Z5600,Z1631,Z1631⟩,⟨(R u113 Z2635 113),(R Z6544 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3434,Z7411,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,Z7615,(R u65 Z32 65)⟩,⟨Z943,(R Z4908 u76 76),Z943,Z943⟩,⟨Z2028,(R Z6031 u70 70),Z2028,Z2028⟩,⟨(R Z2986 u42 42),(R Z6805 u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z3973 u76 76),(R (R Z7760 u98 98) u108 108),(R (R Z273 u22 22) u38 38)⟩,⟨Z1273,(R Z5065 u20 20),Z1273,Z1273⟩,⟨Z2295,Z6252,Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R Z6979 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z512,(R Z4249 u20 20),Z512,Z512⟩,⟨Z1469,(R Z5287 u20 20),Z1469,Z1469⟩,⟨(R Z2505 u108 108),(R Z6400 u88 88),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 (R u56 Z3266 56) 63),Z7157,(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨Z716,(R Z4747 u76 76),Z716,Z716⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5707,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2701 49),Z6580,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3501,(R Z7498 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3762,(R (R Z7647 u98 98) u108 108),(R u1 Z101 1)⟩,⟨(R u82 Z1000 82),(R (R Z4933 u20 20) u76 76),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2099,(R (R Z6064 u70 70) u98 98),Z2099,Z2099⟩,⟨(R u63 Z3035 63),(R Z6829 u98 98),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4053 u20 20) u76 76),(R Z7832 u118 118),(R u79 Z346 79)⟩,⟨(R u26 Z1301 26),Z5116,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2348,(R Z6296 u88 88),Z2348,Z2348⟩,⟨Z3197,(R (R Z7032 u70 70) u118 118),Z3197,Z3197⟩⟩,⟨⟨Z576,Z4363,Z576,Z576⟩,⟨(R u26 Z1506 26),Z5438,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2530 113),Z6452,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R Z7313 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z739 15),(R Z4773 u20 20),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u100 Z1801 100),Z5827,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2806,(R Z6647 u118 118),Z2806,Z2806⟩,⟨Z3553,(R Z7515 u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3823,(R Z7687 u118 118),(R Z162 u20 20)⟩,⟨(R u86 Z1053 86),(R Z4990 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u106 Z2172 106),(R Z6100 u70 70),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3085,(R Z6881 u118 118),Z3085,Z3085⟩⟩,⟨⟨Z386,(R Z4119 u76 76),Z386,Z386⟩,⟨Z1375,Z5188,Z1375,Z1375⟩,⟨Z2384,(R Z6349 u88 88),Z2384,Z2384⟩,⟨(R Z3228 u118 118),(R Z7087 u88 88),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z630 15),Z4508,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u86 Z1546 86),Z5482,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6497,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3372,Z7380,Z3372,Z3372⟩⟩,⟨⟨Z758,Z4826,Z758,Z758⟩,⟨(R u102 Z1899 102),Z5890,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u56 Z2871 56),(R Z6712 u118 118),(R u56 Z2871 56),(R u56 Z2871 56)⟩,⟨Z3614,(R (R Z7537 u88 88) u118 118),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3666,Z7575,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4882,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1993,(R Z5992 u98 98),Z1993,Z1993⟩,⟨(R u113 Z2946 113),Z6781,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R Z7726 u108 108),(R u65 Z233 65)⟩,⟨Z1181,(R Z5045 u76 76),Z1181,Z1181⟩,⟨(R Z2237 u108 108),Z6160,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3121 u108 108),(R (R Z6955 u70 70) u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4208 u20 20),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1425,(R Z5252 u20 20),Z1425,Z1425⟩,⟨Z2454,(R Z6388 u88 88),Z2454,Z2454⟩,⟨(R u127 Z3254 127),(R Z7118 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z689,Z4729,Z689,Z689⟩,⟨(R Z1654 u88 88),Z5607,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u56 Z2652 56),(R (R Z6552 u98 98) u108 108),(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3454,Z7431,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,(R Z7626 u108 108),(R u1 Z37 1)⟩,⟨Z951,(R Z4915 u76 76),Z951,Z951⟩,⟨Z2039,(R Z6040 u70 70),Z2039,Z2039⟩,⟨Z3002,Z6817,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z308 15),(R Z3984 u20 20),(R (R Z7766 u98 98) u118 118),(R u15 Z308 15)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5071 u20 20),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2313,Z6264,Z2313,Z2313⟩,⟨(R u127 Z3164 127),(R Z6986 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4319,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1479,(R Z5299 u20 20),Z1479,Z1479⟩,⟨(R u49 Z2514 49),Z6408,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),(R (R Z7165 u108 108) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z721 u70 70),Z4753,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5730,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2712 49),(R Z6596 u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3519,(R (R Z7502 u88 88) u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,Z7657,(R u65 Z116 65)⟩,⟨(R u82 Z1010 82),(R Z4954 u76 76),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z2108 u42 42),(R Z6075 u70 70),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3049 127),(R Z6834 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z356,(R Z4072 u76 76),(R (R Z7848 u108 108) u118 118),Z356⟩,⟨(R u26 Z1311 26),Z5127,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2364,Z6304,Z2364,Z2364⟩,⟨Z3201,(R Z7054 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z581,Z4424,Z581,Z581⟩,⟨(R u26 Z1513 26),Z5443,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2535 113),Z6464,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3321,(R (R Z7318 u88 88) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z744 79),(R Z4780 u20 20),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1851 100),Z5833,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u63 (R u56 Z2815 56) 63),(R Z6676 u108 108),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,⟨Z3569,(R (R Z7520 u88 88) u118 118),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3830,(R Z7694 u98 98),(R (R Z166 u20 20) u36 36)⟩,⟨Z1063,(R Z4998 u76 76),Z1063,Z1063⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z6114 u88 88),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3092,(R Z6889 u70 70),Z3092,Z3092⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z4124 u20 20),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1388,(R Z5210 u20 20),Z1388,Z1388⟩,⟨(R u102 Z2388 102),(R Z6354 u88 88),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3234 63),(R Z7092 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4536,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5487,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6516 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,(R Z7391 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z762 15),Z4836,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1906 102),(R Z5954 u70 70),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u56 Z2875 56),(R Z6720 u70 70),(R u56 Z2875 56),(R u56 Z2875 56)⟩,⟨Z3618,(R Z7549 u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,Z7582,(R u65 Z19 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z4893,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2004,Z6008,Z2004,Z2004⟩,⟨(R u113 Z2955 113),(R Z6793 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3879,(R Z7730 u118 118),(R Z244 u70 70)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5050 u76 76),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2248,Z6236,Z2248,Z2248⟩,⟨(R u63 Z3125 63),(R Z6959 u70 70),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z459,(R Z4232 u20 20),Z459,Z459⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5257 u20 20),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2475,(R Z6392 u88 88),Z2475,Z2475⟩,⟨(R u127 Z3258 127),Z7125,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z693,(R (R Z4734 u20 20) u76 76),Z693,Z693⟩,⟨Z1659,Z5648,Z1659,Z1659⟩,⟨Z2682,(R Z6559 u98 98),Z2682,Z2682⟩,⟨Z3460,(R Z7486 u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R Z7633 u98 98),(R u1 Z44 1)⟩,⟨Z963,(R Z4920 u76 76),Z963,Z963⟩,⟨(R u102 Z2058 102),(R Z6051 u70 70),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z3013 u90 90),Z6821,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z318 15),Z4008,(R (R Z7789 u108 108) u118 118),(R u15 Z318 15)⟩,⟨(R Z1287 u81 81),Z5091,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2327,Z6280,Z2327,Z2327⟩,⟨Z3177,(R (R Z6998 u70 70) u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z551 79),Z4327,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1495,(R Z5305 u20 20),Z1495,Z1495⟩,⟨(R u49 Z2518 49),Z6420,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3274 63),(R Z7172 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4760,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1788 u36 36),Z5741,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2739 113),Z6620,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3536,(R Z7506 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,(R Z7671 u118 118),(R u65 Z127 65)⟩,⟨(R Z1021 u88 88),(R Z4961 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u106 Z2115 106),(R Z6088 u70 70),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3057 127),(R (R Z6846 u98 98) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z365,(R Z4080 u76 76),Z365,Z365⟩,⟨Z1343,Z5146,Z1343,Z1343⟩,⟨(R (R Z2374 u38 38) u42 42),Z6316,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3210,(R Z7072 u98 98),Z3210,Z3210⟩⟩,⟨⟨Z588,Z4456,Z588,Z588⟩,⟨Z1529,Z5452,Z1529,Z1529⟩,⟨(R u49 Z2542 49),(R Z6474 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,Z7332,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z748 79),Z4801,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),Z5855,(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨(R u127 Z2849 127),Z6692,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3578,(R (R (R Z7526 u88 88) u98 98) u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3848,Z7702,(R u100 Z180 100)⟩,⟨(R (R (R u86 (R Z1126 u70 70) 86) u88 88) u118 118),(R Z5006 u76 76),(R (R (R u86 (R Z1126 u70 70) 86) u88 88) u118 118),(R (R (R u86 (R Z1126 u70 70) 86) u88 88) u118 118)⟩,⟨Z2191,Z6124,Z2191,Z2191⟩,⟨Z3096,(R Z6898 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z408 1),Z4148,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1393,(R Z5217 u20 20),Z1393,Z1393⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6360 u88 88),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3239 63),Z7096,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4628,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5498,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),Z6530,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,(R Z7399 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z766 15),Z4847,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1917,Z5966,Z1917,Z1917⟩,⟨(R u56 Z2881 56),(R Z6734 u88 88),(R u56 Z2881 56),(R u56 Z2881 56)⟩,⟨Z3633,(R (R Z7555 u88 88) u118 118),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3703,Z7587,(R u65 Z24 65)⟩,⟨(R Z938 u20 20),Z4900,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2016,(R Z6022 u118 118),Z2016,Z2016⟩,⟨Z2965,(R Z6799 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z269 u38 38),Z3883,(R (R Z7746 u98 98) u118 118),(R Z269 u38 38)⟩,⟨(R u26 Z1241 26),(R Z5058 u20 20),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6244,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u63 Z3137 63),(R (R Z6972 u70 70) u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4240 u20 20),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5264 u20 20),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R Z2501 u108 108),(R (R Z6396 u88 88) u118 118),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3262 127),(R Z7136 u98 98),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z697,(R Z4740 u76 76),Z697,Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5662,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2689 100),(R (R Z6564 u98 98) u118 118),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3465,(R Z7490 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z7639,Z88⟩,⟨(R Z967 u81 81),(R (R Z4926 u20 20) u76 76),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 (R u100 Z2069 100) 102),(R Z6056 u70 70),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u63 Z3024 63),Z6825,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4036,(R Z7824 u108 108),(R u79 Z334 79)⟩,⟨(R u26 Z1294 26),Z5098,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2343,(R Z6288 u118 118),Z2343,Z2343⟩,⟨Z3191,(R (R Z7027 u70 70) u108 108),Z3191,Z3191⟩⟩,⟨⟨(R Z562 u76 76),Z4353,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1500,(R Z5312 u20 20),Z1500,Z1500⟩,⟨(R u113 Z2525 113),(R Z6442 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3296 127),(R Z7308 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4767,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1797 100),Z5752,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2750 u118 118),(R Z6635 u108 108),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3542,(R (R Z7510 u88 88) u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z139,Z3810,(R (R Z7680 u108 108) u118 118),Z139⟩,⟨(R Z1048 u22 22),(R Z4979 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2125,(R (R Z6094 u70 70) u118 118),Z2125,Z2125⟩,⟨Z3068,(R Z6867 u118 118),Z3068,Z3068⟩⟩,⟨⟨Z376,(R Z4108 u76 76),Z376,Z376⟩,⟨Z1363,Z5168,Z1363,Z1363⟩,⟨(R u106 Z2380 106),Z6338,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3224 u118 118),(R Z7083 u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z618,Z4484,Z618,Z618⟩,⟨Z1536,Z5459,Z1536,Z1536⟩,⟨(R u49 Z2547 49),(R Z6488 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3353,Z7342,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z753 79),Z4808,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1871,Z5864,Z1871,Z1871⟩,⟨(R u56 Z2860 56),(R Z6704 u118 118),(R u56 Z2860 56),(R u56 Z2860 56)⟩,⟨Z3593,(R (R Z7530 u88 88) u98 98),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z194,Z3860,Z7709,Z194⟩,⟨Z1153,(R Z5011 u76 76),Z1153,Z1153⟩,⟨Z2199,(R Z6131 u98 98),Z2199,Z2199⟩,⟨Z3106,(R Z6920 u70 70),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z424 1),Z4184,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1398 26),(R Z5235 u20 20),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6368 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3244 63),Z7107,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4676,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1617,Z5505,Z1617,Z1617⟩,⟨(R u113 Z2624 113),(R Z6536 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3413,(R (R Z7406 u88 88) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z787 79),Z4854,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 (R (R Z1972 u70 70) u98 98) 102),Z5978,(R u102 (R (R Z1972 u70 70) u98 98) 102),(R u102 (R (R Z1972 u70 70) u98 98) 102)⟩,⟨(R u49 Z2914 49),Z6741,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3641,(R (R Z7560 u88 88) u108 108),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R Z7565 u88 88),(R u1 Z4 1)⟩,⟨(R Z810 u76 76),Z4878,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1978,Z5988,Z1978,Z1978⟩,⟨(R u49 Z2932 49),Z6767,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3868,(R Z7723 u108 108),(R u1 Z211 1)⟩,⟨(R Z1177 u88 88),(R Z5035 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2229,Z6144,Z2229,Z2229⟩,⟨(R Z3118 u108 108),(R (R (R Z6949 u70 70) u88 88) u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4201 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1407 26),(R Z5246 u20 20),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6384 u88 88) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),Z7115,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z680,Z4704,Z680,Z680⟩,⟨Z1644,Z5602,Z1644,Z1644⟩,⟨(R u113 Z2636 113),(R Z6546 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3437,(R Z7421 u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3724,(R Z7616 u118 118),(R (R u65 Z34 65) u81 81)⟩,⟨Z948,(R Z4909 u76 76),Z948,Z948⟩,⟨Z2029,(R Z6032 u70 70),Z2029,Z2029⟩,⟨Z2992,Z6806,Z2992,Z2992⟩⟩,⟨⟨Z300,(R Z3975 u76 76),(R (R (R Z7761 u98 98) u108 108) u118 118),Z300⟩,⟨Z1274,(R Z5067 u20 20),Z1274,Z1274⟩,⟨Z2300,(R Z6254 u98 98),Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R (R Z6980 u70 70) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4251 u20 20),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1470,(R Z5288 u20 20),Z1470,Z1470⟩,⟨(R u49 Z2509 49),Z6402,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3267 63),(R Z7161 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z718 u70 70),(R Z4749 u76 76),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5726,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2705 49),(R Z6584 u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3505,(R (R Z7499 u88 88) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3763,(R Z7649 u98 98),(R u1 Z103 1)⟩,⟨Z1004,(R (R Z4935 u20 20) u76 76),Z1004,Z1004⟩,⟨(R Z2104 u42 42),(R Z6067 u70 70),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3036 63),Z6830,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z349,(R (R Z4055 u20 20) u76 76),(R (R Z7844 u108 108) u118 118),Z349⟩,⟨(R u26 Z1304 26),Z5123,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2351,Z6298,Z2351,Z2351⟩,⟨Z3198,(R (R Z7034 u70 70) u118 118),Z3198,Z3198⟩⟩,⟨⟨Z578,Z4364,Z578,Z578⟩,⟨(R u26 Z1507 26),Z5439,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2531 113),(R Z6454 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R (R Z7315 u88 88) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z741 15),(R Z4776 u20 20),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1811,Z5828,Z1811,Z1811⟩,⟨(R u63 (R u56 Z2808 56) 63),Z6651,(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩,⟨Z3563,(R (R Z7517 u88 88) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3826,(R Z7688 u98 98),(R Z163 u36 36)⟩,⟨(R u86 Z1057 86),(R Z4991 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2181 106),Z6106,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3086,Z6882,Z3086,Z3086⟩⟩,⟨⟨Z397,(R Z4120 u76 76),Z397,Z397⟩,⟨Z1376,Z5189,Z1376,Z1376⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z6350 u88 88),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R Z3229 u118 118),(R Z7088 u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z631 15),Z4512,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1549 u90 90),Z5483,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2594,Z6500,Z2594,Z2594⟩,⟨Z3373,(R Z7381 u118 118),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z759 15),Z4827,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1900 102),(R Z5899 u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u56 Z2872 56),(R Z6713 u70 70),(R u56 Z2872 56),(R u56 Z2872 56)⟩,⟨Z3615,(R Z7538 u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3668,(R Z7576 u118 118),(R u1 Z9 1)⟩,⟨(R u86 (R u82 Z902 82) 86),Z4889,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z1998,Z5996,Z1998,Z1998⟩,⟨(R u113 Z2947 113),(R Z6783 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3876,Z7727,(R u65 Z237 65)⟩,⟨(R u56 Z1191 56),(R Z5046 u76 76),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2238 u108 108),(R Z6164 u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3122 u108 108),(R (R Z6956 u70 70) u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4209 u20 20),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1427,(R Z5253 u20 20),Z1427,Z1427⟩,⟨Z2465,(R Z6389 u88 88),Z2465,Z2465⟩,⟨(R u127 Z3255 127),Z7119,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z690,Z4731,Z690,Z690⟩,⟨Z1655,Z5626,Z1655,Z1655⟩,⟨(R u56 Z2658 56),(R Z6555 u98 98),(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3455,Z7433,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R Z7628 u118 118),(R u1 Z39 1)⟩,⟨Z952,(R Z4916 u76 76),Z952,Z952⟩,⟨(R u56 Z2040 56),(R (R Z6046 u70 70) u88 88),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u106 Z3003 106),Z6818,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z309 15),Z3992,(R Z7767 u98 98),(R u15 Z309 15)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5072 u20 20),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2318,Z6272,Z2318,Z2318⟩,⟨(R u127 Z3165 127),(R (R Z6987 u70 70) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4321,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1480,(R Z5301 u20 20),Z1480,Z1480⟩,⟨(R u49 Z2515 49),(R Z6410 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),(R Z7166 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z722 u70 70),Z4755,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1765,Z5731,Z1765,Z1765⟩,⟨(R u49 Z2717 49),Z6599,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3521,(R Z7503 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,(R Z7658 u118 118),(R u65 Z117 65)⟩,⟨(R u82 Z1011 82),(R Z4955 u76 76),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u106 Z2110 106),(R Z6079 u70 70),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3050 127),Z6836,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z357,(R Z4073 u76 76),(R Z7852 u118 118),Z357⟩,⟨(R u26 (R Z1312 u18 18) 26),Z5134,(R u26 (R Z1312 u18 18) 26),(R u26 (R Z1312 u18 18) 26)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6308,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3202,(R Z7063 u108 108),Z3202,Z3202⟩⟩,⟨⟨Z585,Z4428,Z585,Z585⟩,⟨Z1516,Z5448,Z1516,Z1516⟩,⟨(R u113 Z2537 113),Z6467,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,(R Z7319 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z745 79),(R Z4782 u20 20),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1854 100),Z5834,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 Z2826 63),(R Z6680 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3572,(R Z7521 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3831,(R (R Z7695 u98 98) u118 118),(R (R Z167 u20 20) u36 36)⟩,⟨Z1064,(R Z5000 u76 76),Z1064,Z1064⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6116 u88 88),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3093,(R Z6890 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R Z404 u88 88),Z4129,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1389,(R Z5211 u20 20),Z1389,Z1389⟩,⟨(R u102 Z2389 102),(R Z6355 u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3235 63),(R (R Z7093 u88 88) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4540,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5494,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),Z6522,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,(R Z7395 u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z763 15),Z4837,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1907 102),(R Z5955 u70 70),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u56 Z2877 56),(R (R Z6726 u70 70) u108 108),(R u56 Z2877 56),(R u56 Z2877 56)⟩,⟨Z3619,(R (R Z7550 u88 88) u118 118),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R Z7583 u108 108),(R u65 Z20 65)⟩,⟨Z917,Z4894,Z917,Z917⟩,⟨Z2009,(R Z6012 u108 108),Z2009,Z2009⟩,⟨(R u113 Z2956 113),(R Z6794 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z249,Z3880,Z7731,Z249⟩,⟨Z1235,(R Z5052 u76 76),Z1235,Z1235⟩,⟨Z2249,(R Z6238 u88 88),Z2249,Z2249⟩,⟨(R u63 Z3127 63),(R (R Z6969 u70 70) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4236 u20 20),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R Z1442 u90 90),(R Z5260 u20 20),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2477,(R (R Z6393 u88 88) u118 118),Z2477,Z2477⟩,⟨(R u127 Z3259 127),(R Z7126 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z694,(R Z4736 u76 76),Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5649,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2683 100),(R Z6560 u98 98),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3462,Z7487,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3745,Z7634,(R u65 Z63 65)⟩,⟨(R Z964 u81 81),(R (R Z4922 u20 20) u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z2060 102),(R Z6052 u70 70),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3018,Z6822,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),Z4020,(R Z7796 u118 118),(R u15 Z320 15)⟩,⟨(R u26 Z1289 26),Z5094,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2338,Z6282,Z2338,Z2338⟩,⟨Z3182,(R (R (R Z6999 u70 70) u98 98) u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z555 79),Z4328,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1496,(R Z5306 u20 20),Z1496,Z1496⟩,⟨(R u49 Z2521 49),Z6428,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3291 127),(R Z7293 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4763,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1789 u36 36),Z5742,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2743 113),Z6628,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3538,(R (R Z7507 u88 88) u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,Z7675,(R u65 Z128 65)⟩,⟨Z1023,(R Z4962 u76 76),Z1023,Z1023⟩,⟨(R u106 Z2116 106),(R Z6090 u70 70),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3061 127),(R Z6847 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z366,(R Z4092 u76 76),Z366,Z366⟩,⟨Z1356,Z5147,Z1356,Z1356⟩,⟨(R u106 Z2375 106),Z6324,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3215,(R Z7077 u108 108),Z3215,Z3215⟩⟩,⟨⟨Z589,Z4464,Z589,Z589⟩,⟨Z1530,Z5453,Z1530,Z1530⟩,⟨(R u49 Z2543 49),(R Z6476 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3328,Z7334,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z749 79),Z4802,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 (R Z1867 u98 98) 100),Z5856,(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨(R u127 Z2850 127),(R Z6696 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3579,(R (R Z7527 u88 88) u98 98),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3854,Z7704,(R u100 Z183 100)⟩,⟨Z1129,(R Z5007 u76 76),Z1129,Z1129⟩,⟨Z2192,Z6126,Z2192,Z2192⟩,⟨Z3097,(R (R Z6899 u70 70) u118 118),Z3097,Z3097⟩⟩,⟨⟨(R u1 Z414 1),Z4160,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,(R Z5218 u20 20),Z1394,Z1394⟩,⟨(R u106 Z2393 106),(R (R Z6362 u88 88) u98 98),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3240 63),(R Z7102 u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4636,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5499,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),Z6532,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3397,(R (R Z7401 u88 88) u98 98),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z767 15),Z4848,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1923,Z5968,Z1923,Z1923⟩,⟨(R u56 Z2883 56),Z6736,(R u56 Z2883 56),(R u56 Z2883 56)⟩,⟨Z3635,(R Z7556 u88 88),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3706,(R (R Z7595 u98 98) u118 118),(R u65 Z25 65)⟩,⟨(R Z939 u20 20),Z4903,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2024,(R Z6024 u118 118),Z2024,Z2024⟩,⟨Z2966,(R (R Z6801 u88 88) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3884,(R Z7751 u98 98),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1242 26),(R Z5060 u20 20),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6246,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u63 Z3140 63),(R Z6975 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4245 u20 20),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1447,(R Z5266 u20 20),Z1447,Z1447⟩,⟨(R Z2502 u108 108),(R Z6397 u88 88),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3263 127),(R Z7153 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z703,(R Z4743 u76 76),Z703,Z703⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5683,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2693 100),(R Z6566 u98 98),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3467,(R (R Z7491 u88 88) u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,Z7640,(R u1 Z90 1)⟩,⟨(R Z969 u81 81),(R (R Z4929 u20 20) u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z2071 102),(R Z6060 u70 70),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u63 Z3025 63),Z6826,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4044,(R (R Z7825 u108 108) u118 118),(R u79 Z335 79)⟩,⟨(R u26 Z1295 26),Z5100,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2344,Z6290,Z2344,Z2344⟩,⟨Z3194,(R (R Z7028 u70 70) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z567,Z4355,Z567,Z567⟩,⟨(R u26 Z1501 26),Z5431,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2526 113),(R Z6444 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3297 127),(R Z7309 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4769 u20 20),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1798 100),Z5823,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u56 Z2755 56),Z6639,(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3543,(R Z7511 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z141,Z3813,(R Z7683 u118 118),Z141⟩,⟨Z1049,(R Z4980 u76 76),Z1049,Z1049⟩,⟨Z2135,(R (R Z6095 u70 70) u118 118),Z2135,Z2135⟩,⟨Z3071,(R Z6875 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z377,(R Z4115 u76 76),Z377,Z377⟩,⟨Z1364,Z5178,Z1364,Z1364⟩,⟨(R u106 Z2381 106),Z6340,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3225 u118 118),(R Z7084 u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z619 15),Z4492,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u86 Z1540 86),Z5460,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2549 49),Z6492,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3355,Z7350,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z754 79),Z4809,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1892 u38 38),Z5868,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u56 Z2863 56),Z6707,(R u56 Z2863 56),(R u56 Z2863 56)⟩,⟨Z3595,(R (R Z7534 u88 88) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3861,Z7715,(R u1 Z195 1)⟩,⟨Z1154,(R Z5030 u76 76),Z1154,Z1154⟩,⟨Z2203,(R Z6132 u98 98),Z2203,Z2203⟩,⟨Z3108,(R (R Z6930 u70 70) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z426 1),Z4188,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1400,(R Z5236 u20 20),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6372 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7108 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z669,Z4680,Z669,Z669⟩,⟨Z1628,Z5508,Z1628,Z1628⟩,⟨(R u113 Z2632 113),(R Z6538 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3417,(R Z7408 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z788 79),Z4855,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u102 (R (R Z1973 u70 70) u98 98) 102) u118 118),Z5980,(R (R u102 (R (R Z1973 u70 70) u98 98) 102) u118 118),(R (R u102 (R (R Z1973 u70 70) u98 98) 102) u118 118)⟩,⟨(R u49 Z2920 49),Z6745,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3642,(R Z7561 u88 88),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R (R Z7566 u88 88) u118 118),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4879,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1989,(R Z5990 u98 98),Z1989,Z1989⟩,⟨(R u113 Z2940 113),Z6768,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3873,(R Z7724 u108 108),(R u1 Z213 1)⟩,⟨(R Z1179 u88 88),(R Z5042 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2230,(R Z6152 u108 108),Z2230,Z2230⟩,⟨Z3119,(R (R Z6952 u70 70) u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z446 65),(R Z4203 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1410 26),(R Z5247 u20 20),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6386 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),(R Z7116 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z682,Z4716,Z682,Z682⟩,⟨Z1645,Z5604,Z1645,Z1645⟩,⟨Z2645,(R Z6548 u98 98),Z2645,Z2645⟩,⟨Z3451,Z7422,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3725,(R Z7621 u118 118),Z35⟩,⟨Z949,(R Z4910 u76 76),Z949,Z949⟩,⟨Z2030,(R Z6038 u70 70),Z2030,Z2030⟩,⟨(R u106 Z2994 106),Z6807,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z302 15),(R Z3976 u76 76),(R Z7763 u98 98),(R u15 Z302 15)⟩,⟨Z1277,(R Z5068 u20 20),Z1277,Z1277⟩,⟨Z2301,(R Z6256 u98 98),Z2301,Z2301⟩,⟨(R u127 Z3162 127),(R Z6981 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4252 u20 20),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1471,(R Z5290 u20 20),Z1471,Z1471⟩,⟨(R u49 Z2510 49),Z6404,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3268 63),(R Z7163 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4750 u76 76),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5727,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2706 49),Z6588,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3506,(R Z7500 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R (R Z7650 u98 98) u118 118),(R u1 Z104 1)⟩,⟨Z1005,(R (R Z4936 u20 20) u76 76),Z1005,Z1005⟩,⟨(R Z2105 u42 42),(R Z6068 u70 70),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3037 63),Z6832,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z353,(R (R Z4056 u20 20) u76 76),(R (R Z7846 u108 108) u118 118),Z353⟩,⟨(R u26 Z1307 26),Z5125,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2352,Z6300,Z2352,Z2352⟩,⟨Z3199,(R Z7035 u70 70),Z3199,Z3199⟩⟩,⟨⟨Z579,Z4365,Z579,Z579⟩,⟨Z1510,Z5441,Z1510,Z1510⟩,⟨(R u113 Z2532 113),(R Z6456 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3319,(R Z7316 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z742 79),(R Z4778 u20 20),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,Z5830,Z1817,Z1817⟩,⟨(R u63 (R u56 Z2811 56) 63),Z6664,(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩,⟨Z3564,(R Z7518 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3828,(R Z7691 u98 98),(R (R Z164 u20 20) u36 36)⟩,⟨(R u86 Z1058 86),(R Z4996 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z6108,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨Z3087,(R Z6883 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4121 u20 20),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1381,Z5192,Z1381,Z1381⟩,⟨(R u106 Z2386 106),(R Z6352 u88 88),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3232 63),(R (R Z7090 u88 88) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4524,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1553,Z5484,Z1553,Z1553⟩,⟨(R u49 Z2595 49),Z6504,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3375,(R Z7389 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z760 15),Z4833,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1901 102),Z5907,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u56 Z2873 56),(R (R Z6717 u70 70) u88 88),(R u56 Z2873 56),(R u56 Z2873 56)⟩,⟨Z3616,(R (R Z7541 u88 88) u108 108),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3680,Z7577,(R u1 Z12 1)⟩,⟨(R u86 (R u82 Z903 82) 86),Z4890,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2001,Z6000,Z2001,Z2001⟩,⟨(R u113 Z2952 113),Z6790,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3877,(R Z7728 u118 118),(R u65 Z238 65)⟩,⟨(R u56 Z1192 56),(R Z5047 u76 76),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R Z2240 u108 108),Z6168,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3123 u108 108),(R (R (R Z6957 u70 70) u88 88) u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4211 u20 20),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1429,(R Z5254 u20 20),Z1429,Z1429⟩,⟨Z2466,(R Z6390 u88 88),Z2466,Z2466⟩,⟨(R u127 Z3256 127),Z7122,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z691,Z4732,Z691,Z691⟩,⟨(R Z1656 u88 88),Z5628,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6556 u98 98),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3456,(R (R Z7451 u98 98) u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,Z7631,(R u1 Z40 1)⟩,⟨Z960,(R Z4917 u76 76),Z960,Z960⟩,⟨(R u56 Z2050 56),(R (R Z6048 u70 70) u88 88),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u106 Z3005 106),(R Z6819 u98 98),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z314 15),Z4000,(R (R Z7768 u98 98) u118 118),(R u15 Z314 15)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5089,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2319,(R Z6276 u108 108),Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R Z6989 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4323,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1490,(R Z5302 u20 20),Z1490,Z1490⟩,⟨(R u49 Z2516 49),(R Z6412 u98 98),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 (R u56 Z3272 56) 63),(R Z7170 u118 118),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨(R Z723 u70 70),Z4756,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R Z1786 u36 36),Z5738,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2719 49),Z6600,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3524,(R Z7504 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R Z7668 u108 108),(R u65 Z118 65)⟩,⟨(R u82 Z1012 82),(R Z4958 u76 76),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u106 Z2112 106),(R (R Z6083 u70 70) u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3051 127),(R Z6837 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z359,(R Z4075 u76 76),Z359,Z359⟩,⟨(R u26 (R Z1314 u18 18) 26),Z5136,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6310 u98 98),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3203,(R Z7066 u118 118),Z3203,Z3203⟩⟩,⟨⟨Z586,Z4440,Z586,Z586⟩,⟨(R u26 Z1519 26),Z5449,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6468,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3325,Z7320,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z746 79),(R Z4783 u20 20),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1863 100),Z5837,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u127 Z2846 127),(R (R Z6683 u108 108) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3574,(R (R Z7522 u88 88) u98 98),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3832,Z7697,(R u100 Z174 100)⟩,⟨(R Z1075 u81 81),(R Z5001 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z6120,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z3094,(R Z6894 u70 70),Z3094,Z3094⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4140,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1390,(R Z5214 u20 20),Z1390,Z1390⟩,⟨Z2390,(R Z6356 u88 88),Z2390,Z2390⟩,⟨(R u63 Z3237 63),(R Z7094 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4548,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5495,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2607 49),Z6524,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3392,(R Z7397 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z764 15),Z4838,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1911,(R Z5956 u70 70),Z1911,Z1911⟩,⟨(R u56 Z2878 56),(R Z6728 u70 70),(R u56 Z2878 56),(R u56 Z2878 56)⟩,⟨Z3620,(R Z7551 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3697,Z7585,(R u65 Z21 65)⟩,⟨Z934,Z4897,Z934,Z934⟩,⟨Z2010,Z6016,Z2010,Z2010⟩,⟨(R u113 Z2958 113),(R Z6795 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z258,Z3881,(R Z7732 u118 118),Z258⟩,⟨(R u26 Z1236 26),(R Z5053 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2252,(R Z6240 u88 88),Z2252,Z2252⟩,⟨(R u63 Z3128 63),(R Z6970 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4237 u20 20),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5262 u20 20),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2478,(R (R Z6394 u88 88) u118 118),Z2478,Z2478⟩,⟨(R u127 Z3260 127),Z7127,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z695,(R Z4738 u76 76),Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5652,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2687 100),(R (R Z6562 u98 98) u118 118),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3463,(R Z7488 u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3746,Z7637,(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z965 u81 81),(R (R Z4924 u20 20) u76 76),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u100 Z2061 100),(R Z6054 u70 70),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u63 Z3019 63),Z6823,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4028,(R Z7809 u108 108),(R u79 Z328 79)⟩,⟨(R u26 Z1291 26),Z5096,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2339,Z6284,Z2339,Z2339⟩,⟨Z3185,(R Z7019 u70 70),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z556 79),Z4340,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1497,(R Z5308 u20 20),Z1497,Z1497⟩,⟨(R u49 Z2522 49),(R Z6432 u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3293 127),(R Z7305 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4764,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1791,Z5748,Z1791,Z1791⟩,⟨(R u113 Z2744 113),Z6631,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3539,(R Z7508 u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R Z7676 u118 118),(R u65 Z129 65)⟩,⟨Z1038,(R Z4964 u76 76),Z1038,Z1038⟩,⟨(R u106 Z2119 106),(R Z6091 u70 70),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3062 127),(R Z6861 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z369,(R Z4100 u76 76),Z369,Z369⟩,⟨Z1361,Z5166,Z1361,Z1361⟩,⟨(R u102 Z2376 102),(R Z6332 u108 108),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3216,(R Z7080 u118 118),Z3216,Z3216⟩⟩,⟨⟨Z590,Z4468,Z590,Z590⟩,⟨(R u86 Z1534 86),Z5456,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2544 49),Z6484,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3351,Z7340,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z750 79),Z4805,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z5859,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u127 Z2852 127),(R Z6702 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3589,(R (R Z7528 u88 88) u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3858,Z7706,(R u100 Z186 100)⟩,⟨Z1130,(R Z5008 u76 76),Z1130,Z1130⟩,⟨Z2193,Z6128,Z2193,Z2193⟩,⟨Z3099,(R Z6900 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R u1 Z415 1),Z4168,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1395 26),(R Z5220 u20 20),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u102 Z2394 102),(R (R Z6363 u88 88) u98 98),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3241 63),(R Z7105 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4644,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5501,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),(R Z6534 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3399,(R Z7403 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z768 15),Z4851,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1952 102),(R Z5974 u88 88),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u56 Z2884 56),Z6737,(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨Z3637,(R (R Z7558 u88 88) u108 108),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R Z7596 u98 98),(R u65 Z27 65)⟩,⟨(R Z940 u20 20),(R (R Z4904 u20 20) u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2025,Z6027,Z2025,Z2025⟩,⟨Z2976,(R Z6803 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3885,(R (R Z7752 u98 98) u118 118),(R (R Z271 u22 22) u38 38)⟩,⟨Z1254,(R Z5061 u20 20),Z1254,Z1254⟩,⟨(R (R Z2266 u36 36) u42 42),Z6248,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3151 127),(R (R Z6977 u70 70) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4247 u20 20),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1465,(R Z5267 u20 20),Z1465,Z1465⟩,⟨(R Z2503 u108 108),(R Z6398 u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3264,Z7155,Z3264,Z3264⟩⟩,⟨⟨Z704,(R Z4745 u76 76),Z704,Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5700,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2695 u120 120),(R Z6567 u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3498,(R Z7494 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R Z7641 u118 118),(R u1 Z91 1)⟩,⟨(R u82 Z998 82),(R (R Z4931 u20 20) u76 76),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u100 Z2074 100),(R (R Z6062 u70 70) u98 98),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u63 Z3030 63),(R Z6827 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4048,(R Z7830 u118 118),(R u79 Z340 79)⟩,⟨(R u26 Z1298 26),Z5101,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2345,Z6292,Z2345,Z2345⟩,⟨Z3195,(R (R (R Z7029 u70 70) u108 108) u118 118),Z3195,Z3195⟩⟩,⟨⟨Z569,Z4356,Z569,Z569⟩,⟨Z1503,Z5432,Z1503,Z1503⟩,⟨(R u113 Z2527 113),Z6448,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3300 127),(R (R Z7310 u88 88) u98 98),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4771 u20 20),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1799 100),Z5824,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u56 Z2764 56),Z6643,(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3546,(R (R Z7512 u88 88) u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z146,Z3816,(R Z7685 u118 118),Z146⟩,⟨(R u86 Z1051 86),(R Z4987 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u106 Z2168 106),(R (R Z6096 u70 70) u118 118),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3073,(R (R Z6876 u108 108) u118 118),Z3073,Z3073⟩⟩,⟨⟨Z378,(R Z4116 u76 76),Z378,Z378⟩,⟨Z1366,Z5179,Z1366,Z1366⟩,⟨(R u102 Z2382 102),(R Z6344 u118 118),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3226,(R (R Z7085 u88 88) u98 98),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z621 15),Z4496,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u86 Z1541 86),Z5462,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2569 113),(R Z6494 u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3357,(R Z7351 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z755 79),Z4811,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1894 u38 38),Z5871,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u56 Z2866 56),Z6708,(R u56 Z2866 56),(R u56 Z2866 56)⟩,⟨Z3596,(R Z7535 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3863,(R Z7716 u118 118),(R u1 Z199 1)⟩,⟨Z1167,(R Z5031 u76 76),Z1167,Z1167⟩,⟨Z2204,Z6136,Z2204,Z2204⟩,⟨Z3110,(R (R Z6946 u70 70) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z434 65),(R Z4193 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,(R Z5241 u20 20),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6373 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),Z7109,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z671,Z4688,Z671,Z671⟩,⟨Z1629,Z5587,Z1629,Z1629⟩,⟨(R u113 Z2633 113),(R Z6540 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,(R (R Z7409 u88 88) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z792 79),Z4857,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),Z5981,(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨(R u49 Z2921 49),(R Z6746 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3644,(R (R Z7562 u88 88) u118 118),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,Z7567,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4881,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1990,(R Z5991 u98 98),Z1990,Z1990⟩,⟨(R u113 Z2943 113),(R Z6777 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R (R Z7725 u108 108) u118 118),(R u65 Z232 65)⟩,⟨(R Z1180 u88 88),(R Z5043 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2236 u108 108),Z6156,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3120 u108 108),(R (R (R Z6954 u70 70) u88 88) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4205 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,(R Z5250 u20 20),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6387 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),Z7117,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z688,Z4720,Z688,Z688⟩,⟨(R Z1653 u88 88),Z5606,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2647,(R (R Z6551 u98 98) u108 108),Z2647,Z2647⟩,⟨Z3452,(R Z7424 u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3726,(R (R Z7625 u108 108) u118 118),(R u1 Z36 1)⟩,⟨Z950,(R Z4913 u76 76),Z950,Z950⟩,⟨(R u56 Z2038 56),(R Z6039 u70 70),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u106 Z2997 106),(R Z6816 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z305 15),Z3980,(R (R Z7764 u98 98) u118 118),(R u15 Z305 15)⟩,⟨Z1280,(R Z5069 u20 20),Z1280,Z1280⟩,⟨Z2302,Z6260,Z2302,Z2302⟩,⟨(R u127 Z3163 127),(R Z6983 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4317,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1478,(R Z5291 u20 20),Z1478,Z1478⟩,⟨(R u49 Z2511 49),Z6406,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 (R u56 Z3269 56) 63),(R Z7164 u108 108),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨Z720,(R Z4751 u20 20),Z720,Z720⟩,⟨(R (R Z1736 u36 36) u42 42),Z5728,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2707 49),Z6592,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3517,(R Z7501 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R Z7655 u108 108),(R u65 Z115 65)⟩,⟨Z1006,(R Z4953 u76 76),Z1006,Z1006⟩,⟨(R Z2107 u42 42),(R Z6071 u70 70),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3045 127),Z6833,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z354,(R Z4064 u76 76),(R Z7847 u108 108),Z354⟩,⟨(R u26 (R Z1310 u18 18) 26),Z5126,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2358,Z6302,Z2358,Z2358⟩,⟨Z3200,(R (R Z7036 u70 70) u118 118),Z3200,Z3200⟩⟩,⟨⟨Z580,Z4368,Z580,Z580⟩,⟨(R u26 Z1512 26),Z5442,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2534 113),Z6460,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,(R Z7317 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z743 79),(R Z4779 u20 20),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1850 100),Z5831,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u63 (R u56 Z2814 56) 63),Z6672,(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,⟨Z3566,(R Z7519 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3829,(R Z7693 u98 98),(R (R Z165 u20 20) u36 36)⟩,⟨(R u86 Z1059 86),(R Z4997 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6112,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨Z3091,(R (R Z6887 u70 70) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4123 u20 20),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1382,(R Z5209 u20 20),Z1382,Z1382⟩,⟨(R u106 Z2387 106),(R Z6353 u88 88),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3233 63),(R Z7091 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4532,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5486,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2596 49),Z6512,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3376,(R (R Z7390 u108 108) u118 118),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z761 15),Z4834,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1905 102),Z5942,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u56 Z2874 56),(R Z6719 u70 70),(R u56 Z2874 56),(R u56 Z2874 56)⟩,⟨Z3617,(R (R Z7547 u88 88) u108 108),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,Z7579,(R u1 Z18 1)⟩,⟨(R u86 (R u82 Z909 82) 86),Z4892,(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨Z2002,Z6003,Z2002,Z2002⟩,⟨(R u113 Z2953 113),(R Z6791 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3878,Z7729,(R u65 Z239 65)⟩,⟨(R u56 Z1202 56),(R Z5049 u76 76),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2241,Z6234,Z2241,Z2241⟩,⟨Z3124,(R (R Z6958 u70 70) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z455,(R Z4224 u20 20),Z455,Z455⟩,⟨Z1438,(R Z5256 u20 20),Z1438,Z1438⟩,⟨Z2467,(R Z6391 u88 88),Z2467,Z2467⟩,⟨(R u127 Z3257 127),(R Z7123 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z692,(R Z4733 u76 76),Z692,Z692⟩,⟨(R Z1657 u88 88),Z5643,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u100 Z2681 100),(R Z6558 u98 98),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3458,Z7471,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R Z7632 u118 118),(R u1 Z42 1)⟩,⟨Z961,(R Z4919 u76 76),Z961,Z961⟩,⟨(R u102 (R u100 Z2057 100) 102),(R Z6050 u70 70),(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u106 Z3008 106),Z6820,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z315 15),Z4004,(R Z7788 u108 108),(R u15 Z315 15)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5090,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2326,Z6278,Z2326,Z2326⟩,⟨Z3175,(R (R Z6990 u70 70) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z550 79),Z4325,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1494,(R Z5303 u20 20),Z1494,Z1494⟩,⟨(R u49 Z2517 49),Z6416,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 (R u56 Z3273 56) 63),Z7171,(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4757,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1787 u36 36),Z5739,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2738 113),Z6618,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3525,(R Z7505 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,Z7670,(R u65 Z126 65)⟩,⟨Z1016,(R Z4960 u76 76),Z1016,Z1016⟩,⟨(R u106 Z2113 106),(R Z6087 u70 70),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3056 127),Z6838,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z364,(R Z4076 u76 76),Z364,Z364⟩,⟨Z1341,Z5137,Z1341,Z1341⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6312 u98 98),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3209,(R Z7068 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z587,Z4448,Z587,Z587⟩,⟨(R u86 Z1528 86),Z5450,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2541,Z6472,Z2541,Z2541⟩,⟨Z3326,Z7331,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z747 79),Z4800,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),Z5853,(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,⟨(R u127 Z2847 127),(R (R Z6684 u108 108) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3575,(R (R Z7524 u88 88) u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3847,Z7701,(R u100 Z177 100)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z5004 u76 76),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2189,Z6122,Z2189,Z2189⟩,⟨Z3095,(R (R Z6896 u70 70) u108 108),Z3095,Z3095⟩⟩,⟨⟨Z406,Z4144,Z406,Z406⟩,⟨Z1392,(R Z5216 u20 20),Z1392,Z1392⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6358 u88 88),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3238 63),Z7095,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4552,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5497,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2609 49),(R Z6528 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3393,(R Z7398 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z765 15),Z4845,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1912,Z5960,Z1912,Z1912⟩,⟨(R u56 Z2880 56),(R (R Z6729 u70 70) u118 118),(R u56 Z2880 56),(R u56 Z2880 56)⟩,⟨Z3632,(R (R Z7552 u88 88) u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3699,(R Z7586 u118 118),(R u65 Z23 65)⟩,⟨Z935,Z4899,Z935,Z935⟩,⟨Z2015,Z6020,Z2015,Z2015⟩,⟨Z2961,(R (R Z6796 u88 88) u98 98),Z2961,Z2961⟩⟩,⟨⟨(R Z268 u22 22),Z3882,(R (R Z7739 u98 98) u118 118),(R Z268 u22 22)⟩,⟨(R u26 Z1238 26),(R Z5056 u76 76),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2261,Z6242,Z2261,Z2261⟩,⟨(R u63 Z3136 63),(R Z6971 u70 70),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4239 u20 20),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5263 u20 20),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2479,(R (R Z6395 u88 88) u118 118),Z2479,Z2479⟩,⟨(R u127 Z3261 127),(R (R Z7135 u98 98) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z696,(R Z4739 u76 76),Z696,Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5661,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2688,(R (R Z6563 u98 98) u118 118),Z2688,Z2688⟩,⟨Z3464,(R Z7489 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3756,(R Z7638 u108 108),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z966 u81 81),(R (R Z4925 u20 20) u76 76),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 (R u100 Z2067 100) 102),(R Z6055 u70 70),(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨(R u63 Z3023 63),(R Z6824 u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4032,(R (R Z7810 u108 108) u118 118),(R u79 Z331 79)⟩,⟨(R u26 Z1292 26),Z5097,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2342,(R Z6286 u118 118),Z2342,Z2342⟩,⟨Z3188,(R (R Z7020 u70 70) u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z557 79),Z4348,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1499,(R Z5309 u20 20),Z1499,Z1499⟩,⟨(R u49 Z2524 49),Z6440,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3294 127),(R Z7307 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4766,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1796 100),Z5749,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2745 113),Z6632,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3540,(R Z7509 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R Z7679 u108 108),(R u65 Z130 65)⟩,⟨(R Z1046 u22 22),(R Z4965 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2122,(R Z6092 u70 70),Z2122,Z2122⟩,⟨(R u127 Z3063 127),(R Z6864 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z372,(R Z4104 u76 76),Z372,Z372⟩,⟨Z1362,Z5167,Z1362,Z1362⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6336,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3222,(R Z7082 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z591,Z4472,Z591,Z591⟩,⟨(R u86 Z1535 86),Z5458,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2546 49),(R Z6486 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,(R Z7341 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z751 79),Z4807,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u108 108),Z5862,(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R u100 (R Z1870 u98 98) 100) u108 108)⟩,⟨(R Z2855 u120 120),(R Z6703 u118 118),(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3591,(R (R (R Z7529 u88 88) u98 98) u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3859,Z7708,(R Z188 u76 76)⟩,⟨Z1142,(R Z5010 u76 76),Z1142,Z1142⟩,⟨Z2197,(R Z6130 u98 98),Z2197,Z2197⟩,⟨Z3101,(R (R Z6918 u70 70) u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z423 1),Z4176,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u26 Z1397 26),(R Z5221 u20 20),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2401,(R (R Z6364 u88 88) u98 98),Z2401,Z2401⟩,⟨(R u63 Z3242 63),Z7106,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4648,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1606,Z5504,Z1606,Z1606⟩,⟨(R u113 Z2623 113),(R Z6535 u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3412,(R Z7404 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z786 79),Z4853,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),(R Z5976 u88 88),(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,⟨Z2912,(R Z6738 u98 98),Z2912,Z2912⟩,⟨Z3639,(R (R (R Z7559 u88 88) u108 108) u118 118),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R Z7603 u118 118),(R u65 Z28 65)⟩,⟨(R Z941 u20 20),(R Z4906 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2027,Z6028,Z2027,Z2027⟩,⟨(R u26 Z2978 26),(R (R Z6804 u88 88) u118 118),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3886,(R (R Z7757 u98 98) u118 118),(R (R Z272 u22 22) u38 38)⟩,⟨Z1261,(R Z5062 u20 20),Z1261,Z1261⟩,⟨(R (R Z2268 u36 36) u42 42),Z6250,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3152 127),(R Z6978 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4248 u20 20),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1468,(R Z5286 u20 20),Z1468,Z1468⟩,⟨Z2504,(R Z6399 u88 88),Z2504,Z2504⟩,⟨(R u63 Z3265 63),(R Z7156 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z709,(R Z4746 u76 76),Z709,Z709⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5704,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,(R Z6568 u98 98),Z2700,Z2700⟩,⟨Z3500,(R (R Z7496 u88 88) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,Z7642,(R u1 Z92 1)⟩,⟨(R u82 Z999 82),(R (R Z4932 u20 20) u76 76),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2083,(R (R Z6063 u70 70) u98 98),Z2083,Z2083⟩,⟨(R u63 Z3031 63),Z6828,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4052 u76 76),Z7831,(R u79 Z343 79)⟩,⟨(R u26 Z1300 26),Z5115,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2347,(R Z6294 u88 88),Z2347,Z2347⟩,⟨Z3196,(R Z7031 u70 70),Z3196,Z3196⟩⟩,⟨⟨Z574,Z4361,Z574,Z574⟩,⟨Z1504,Z5435,Z1504,Z1504⟩,⟨(R u113 Z2528 113),Z6450,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3316 u120 120),(R Z7311 u88 88),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4772 u20 20),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1800 100),Z5826,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6644,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3551,(R Z7513 u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z152,Z3817,Z7686,Z152⟩,⟨(R u86 Z1052 86),(R Z4989 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u106 Z2169 106),(R Z6099 u70 70),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3079,(R Z6879 u118 118),Z3079,Z3079⟩⟩,⟨⟨Z379,(R Z4117 u76 76),Z379,Z379⟩,⟨Z1369,Z5185,Z1369,Z1369⟩,⟨(R u102 Z2383 102),Z6348,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3227 u118 118),(R Z7086 u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z622 15),Z4500,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1542,Z5463,Z1542,Z1542⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6496 u98 98),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3359,(R (R Z7360 u98 98) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z757 79),Z4812,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1896 u38 38),Z5874,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u56 Z2870 56),(R Z6711 u118 118),(R u56 Z2870 56),(R u56 Z2870 56)⟩,⟨Z3613,(R Z7536 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3864,Z7720,(R u1 Z200 1)⟩,⟨Z1168,(R Z5032 u76 76),Z1168,Z1168⟩,⟨Z2212,Z6140,Z2212,Z2212⟩,⟨Z3112,(R (R Z6947 u70 70) u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z437 65),(R Z4195 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1404,(R Z5243 u20 20),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6380 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),Z7111,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z676,Z4692,Z676,Z676⟩,⟨Z1630,Z5596,Z1630,Z1630⟩,⟨(R u113 Z2634 113),(R Z6543 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3432,(R Z7410 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z793 79),Z4858,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u102 (R (R Z1975 u70 70) u98 98) 102) u118 118),Z5982,(R (R u102 (R (R Z1975 u70 70) u98 98) 102) u118 118),(R (R u102 (R (R Z1975 u70 70) u98 98) 102) u118 118)⟩,⟨(R u49 Z2926 49),Z6747,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3647,(R Z7563 u88 88),Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34932 ok34932)
