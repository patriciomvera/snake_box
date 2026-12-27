import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s29871 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 57349) (lf 57349)) (node (lf 10846928735012546469894) (lf 918820090991149084) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1728595) (lf 1004411581708681284) (lf 1728595) (lf 1728595)) (node (lf 136905641320629) (lf 1098971775352111146) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 83572078723204) (lf 112163272884264) (lf 83572078723204) (lf 83572078723204)) (node (lf 133603213615283) (lf 981886979388424232) (lf 133603213615283) (lf 133603213615283)) (node (lf 121510733439179) (lf 801715506368626696) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227619420) (lf 13154058308) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12013723795) (lf 1080983770423492698) (lf 12013723795) (lf 12013723795)) (node (lf 1532061) (lf 9298086853637220974644) (lf 1532061) (lf 1532061)) (node (lf 8929278100447367282850) (lf 1044912086343680012) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359007)) (node (node (lf 6107144219) (lf 819738698689347608) (lf 6107144219) (lf 6107144219)) (node (lf 128106595147913) (lf 122609640030271) (lf 128106595147913) (lf 128106595147913)) (node (lf 15772246187) (lf 134150351650836) (lf 15772246187) (lf 15772246187)) (lf 3408215))) (node (node (node (lf 1597579) (lf 113262784528400) (lf 1597579) (lf 1597579)) (node (lf 3825541129) (lf 9150395794262824747036) (lf 3825541129) (lf 3825541129)) (node (lf 16443482309) (lf 122609103208522) (lf 16443482309) (lf 16443482309)) (node (lf 7986667575) (lf 9002893911361545863218) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624369291) (lf 963865988708352046) (lf 13624369291) (lf 13624369291)) (node (lf 7852171285) (lf 1080977167783411752) (lf 7852171285) (lf 7852171285)) (node (lf 6241869853) (lf 120955406614536) (lf 6241869853) (lf 6241869853)) (node (lf 2056439) (lf 127556637229126) (lf 2056439) (lf 2056439))) (node (node (lf 10268876947) (lf 1080947480969019408) (lf 10268876947) (lf 10268876947)) (node (lf 1614019) (lf 9150503894947532996662) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 111060070252556) (lf 7986815079) (lf 7986815079)) (lf 3522857)) (node (node (lf 10477894764999764770828) (lf 7527082313574408159256) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 129206509478091) (lf 122604942196748) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449960495) (lf 9002812839971183280166) (lf 7449960495) (lf 7449960495)) (lf 3473761))) (node (node (node (lf 13221568645) (lf 918823944382414872) (lf 13221568645) (lf 13221568645)) (node (lf 1053944578863022218) (lf 9150512887853136592924) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 47834326425623) (lf 127550328864831) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306077753) (lf 13153894456) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 918820095354028164) (lf 1116991674574110772) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135801968320663) (lf 8855247898978539700270) (lf 135801968320663) (lf 135801968320663)) (node (lf 1135028616763637916) (lf 666609716570521612) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3260675) (lf 15570141288) (lf 3260675) (lf 3260675))) (node (node (lf 5838921751) (lf 819754091852234768) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 9150548940839411433544) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 8560280119092047478796) (lf 66527500738601) (lf 66527500738601)) (lf 3391803)) (node (node (lf 270363) (lf 7896044216647034552344) (lf 270363) (lf 270363)) (node (lf 59929625469003) (lf 1004400584578973734) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657395039200723048) (lf 1044926379995103270) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3408241))) (node (node (node (lf 11208417415) (lf 819744752848519196) (lf 11208417415) (lf 11208417415)) (node (lf 16040452239) (lf 927840484519739432) (lf 16040452239) (lf 16040452239)) (node (lf 66526426882073) (lf 666607515399782408) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255332443) (lf 7248478264) (lf 8255332443) (lf 8255332443))) (node (node (lf 10035172900632860393480) (lf 918844288233209928) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11511308765289750364200) (lf 7527172400960118521908) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 13060808272824844976194) (lf 9002776796880513089548) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3195157)) (node (node (lf 48929945329673) (lf 1117004865827602448) (lf 48929945329673) (lf 48929945329673)) (node (lf 8486466154191170060422) (lf 8855419052257054507084) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 7305712375291212873748) (lf 136904835899593) (lf 136904835899593)) (lf 3342663)) (node (node (lf 2214830097) (lf 8855364980474223640600) (lf 2214830097) (lf 2214830097)) (node (lf 120960038027404) (lf 1004410480989077554) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577880243) (lf 8560172049193664806954) (lf 16577880243) (lf 16577880243)) (lf 3506553)))) (node (node (node (node (lf 9518817189505810874372) (lf 107212584452112) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 127005875364007) (lf 1080949679992406044) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698602707) (lf 122608700555332) (lf 14698602707) (lf 14698602707)) (node (lf 16980582645) (lf 891810587452309554) (lf 16980582645) (lf 16980582645))) (node (node (lf 109961364447366) (lf 119857706909736) (lf 109961364447366) (lf 109961364447366)) (node (lf 8929061900174174208146) (lf 927851479636181032) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 121510733373595) (lf 74772696727560) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599029) (lf 134153572876356) (lf 16980599029) (lf 16980599029))) (node (node (lf 14161436819) (lf 1135043458626453624) (lf 14161436819) (lf 14161436819)) (node (lf 2072757) (lf 9298122882434240004148) (lf 2072757) (lf 2072757)) (node (lf 860261) (lf 7453367388276404027404) (lf 860261) (lf 860261)) (lf 3490079)) (node (node (lf 10537361547) (lf 927825091356852248) (lf 10537361547) (lf 10537361547)) (node (lf 1044945627757707400) (lf 1004400582565707784) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742797) (lf 990873289130475540) (lf 7315742797) (lf 7315742797)) (lf 3178841))) (node (node (node (lf 872488965) (lf 136352529055760) (lf 872488965) (lf 872488965)) (node (lf 10920940896786378440712) (lf 7527172387765978988572) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 134155184259268) (lf 14966997074) (lf 134155184259268) (lf 134155184259268)) (node (lf 16712130775) (lf 11946098738) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944059559947) (lf 1116999921649516590) (lf 15944059559947) (lf 15944059559947)) (node (lf 134702322573461) (lf 1117010363385823272) (lf 134702322573461) (lf 134702322573461)) (node (lf 6241755165) (lf 990866690986934280) (lf 6241755165) (lf 6241755165)) (node (lf 2023647) (lf 120959835799626) (lf 2023647) (lf 2023647))) (node (node (lf 10537345173) (lf 810733698323546128) (lf 10537345173) (lf 10537345173)) (node (lf 1613893) (lf 8855337977568157040698) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 909804097791148044) (lf 16040927463) (lf 16040927463)) (lf 3408175)) (node (node (lf 10478164980977407000588) (lf 8855247886883911794712) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 129206375243915) (lf 122604942458892) (lf 129206375243915) (lf 129206375243915)) (node (lf 16175194319) (lf 945847186716295206) (lf 16175194319) (lf 16175194319)) (lf 3162467))) (node (node (node (lf 882786900221427845) (lf 963877532842246168) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 7315218445) (lf 9150566931048665137180) (lf 7315218445) (lf 7315218445)) (node (lf 135804116164807) (lf 1099000919389798492) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950943288) (lf 13288128568) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1140973575) (lf 1135014320561684532) (lf 1140973575) (lf 1140973575)) (node (lf 135252212498582) (lf 7379517383576880857140) (lf 135252212498582) (lf 135252212498582)) (node (lf 8657805401) (lf 91268860657676) (lf 8657805401) (lf 8657805401)) (node (lf 3350935) (lf 115455969394770) (lf 3350935) (lf 3350935))) (node (node (lf 14429659287) (lf 927840484519739408) (lf 14429659287) (lf 14429659287)) (node (lf 98530627489893313900199942) (lf 9298140907827865796680) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500509225) (lf 6272640663966070390804) (lf 66527500509225) (lf 66527500509225)) (lf 3522875)) (node (node (lf 221207) (lf 7896107267041817853976) (lf 221207) (lf 221207)) (node (lf 51132458639373) (lf 1004413778718703654) (lf 51132458639373) (lf 51132458639373)) (node (lf 1990771) (lf 97867943788586) (lf 1990771) (lf 1990771)) (lf 3506545))) (node (node (node (lf 22541666164741) (lf 918841536836894748) (lf 22541666164741) (lf 22541666164741)) (node (lf 1071952929991475342) (lf 1116991671687872552) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 66526426767385) (lf 8559955857719852957704) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980599003) (lf 127550597431352) (lf 16980599003) (lf 16980599003))) (node (node (lf 1224996691971784712) (lf 963882483530252364) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11585104751532957909034) (lf 9150485879449511854132) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876163) (lf 97865930522636) (lf 1876163) (lf 1876163)) (lf 3375385)) (node (node (lf 84628054144109948558278664) (lf 1135043453861691408) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 57729259987013) (lf 9298239989218691383372) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461640) (lf 8560090972305744085012) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391821)) (node (node (lf 270353) (lf 8855401009271242670104) (lf 270353) (lf 270353)) (node (lf 61028197556295) (lf 122607492595762) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224480056519836713138) (lf 9002902914162754109482) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 95668450738192) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 7527055294175667142684) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698569875) (lf 1004413780866187334) (lf 14698569875) (lf 14698569875)) (node (lf 16712114357) (lf 97862440910898) (lf 16712114357) (lf 16712114357))) (node (node (lf 5033517067) (lf 136352529055784) (lf 5033517067) (lf 5033517067)) (node (lf 31339638579221) (lf 1117002666804314152) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029675210) (lf 7305793433487435923464) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056891) (lf 1044942872669519940) (lf 1056891) (lf 1056891))) (node (node (lf 83417800140907063963435012) (lf 810731499300257808) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 516155) (lf 9150666023434607001652) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 8117450174931155845132) (lf 7852564549) (lf 7852564549)) (lf 3227941)) (node (node (lf 14698111123) (lf 1116976278524985368) (lf 14698111123) (lf 14698111123)) (node (lf 1663051) (lf 14966390792) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 93469628776486) (lf 7584194637) (lf 7584194637)) (lf 3359067))) (node (node (node (lf 1409392645) (lf 783715955561054232) (lf 1409392645) (lf 1409392645)) (node (lf 7181131819) (lf 9150485866255372320796) (lf 7181131819) (lf 7181131819)) (node (lf 1098999269451923604) (lf 884799) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577781975) (lf 9002956961756329164850) (lf 16577781975) (lf 16577781975))) (node (node (lf 5167521805) (lf 918841538447507508) (lf 5167521805) (lf 5167521805)) (node (lf 31339772796967) (lf 1135026961187029032) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353243) (lf 990866692060708872) (lf 16980353243) (lf 16980353243)) (node (lf 8658067569) (lf 111057922883658) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537312389) (lf 109955994943504) (lf 10537312389) (lf 10537312389)) (node (lf 11953940559313576148996) (lf 8855355999663247949896) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911047) (lf 127552744914956) (lf 16040911047) (lf 16040911047)) (lf 3375413)) (node (node (lf 10537361549) (lf 7527091320773662916632) (lf 10537361549) (lf 10537361549)) (node (lf 8043708269824413548682) (lf 1004410478975811604) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911023) (lf 1098969576328593446) (lf 16040911023) (lf 16040911023)) (lf 3178857))) (node (node (node (lf 4764852231) (lf 1116999920173121560) (lf 4764852231) (lf 4764852231)) (node (lf 11142112669538808283150) (lf 810743593928343592) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1108007568553951382) (lf 6272523563778688778248) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905708437736) (lf 14093533240) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 5301723143) (lf 1116999922186387510) (lf 5301723143) (lf 5301723143)) (node (lf 66524279136309) (lf 9297978767246163886132) (lf 66524279136309) (lf 66524279136309)) (node (lf 1585337443753328672) (lf 765688906225369100) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3293449) (lf 134148204101720) (lf 3293449) (lf 3293449))) (node (node (lf 14429642887) (lf 1116991671687872528) (lf 14429642887) (lf 14429642887)) (node (lf 113812943986823) (lf 7896134317226884448332) (lf 113812943986823) (lf 113812943986823)) (node (lf 108807751456828358694338600) (lf 765693304271880212) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195205)) (node (node (lf 1269911) (lf 9298059816646293913624) (lf 1269911) (lf 1269911)) (node (lf 12249124504285601153036) (lf 1004423674323501094) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7986896947) (lf 11408965674) (lf 7986896947) (lf 7986896947)) (lf 3309941))) (node (node (node (lf 40134926082057) (lf 1116999920441557020) (lf 40134926082057) (lf 40134926082057)) (node (lf 32439284441139) (lf 927841584031383592) (lf 32439284441139) (lf 32439284441139)) (node (lf 67626206978131) (lf 747672310840082440) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846250203) (lf 891820484265033796) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422724115) (lf 1135019269370642508) (lf 3422724115) (lf 3422724115)) (node (lf 12550824091) (lf 8043699249423435006004) (lf 12550824091) (lf 12550824091)) (node (lf 1892547) (lf 9002812825677532119052) (lf 1892547) (lf 1892547)) (lf 3490073)) (node (node (lf 84122774184073) (lf 7526974227183351070744) (lf 84122774184073) (lf 84122774184073)) (node (lf 57729259986953) (lf 9150566962934502342742) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 81371108671508) (lf 1925227) (lf 1925227)) (lf 3490127)) (node (node (lf 434217) (lf 9150566928849641881624) (lf 434217) (lf 434217)) (node (lf 1504262753983447054) (lf 122608700391480) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 68727329300533) (lf 120957688315946) (lf 68727329300533) (lf 68727329300533)) (lf 3473789)))) (node (node (node (node (lf 1335431) (lf 107214597963792) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 7600869292068403839004) (lf 7046766631) (lf 7046766631)) (node (lf 14832787605) (lf 1004423676470984774) (lf 14832787605) (lf 14832787605)) (node (lf 9298276040563618513076) (lf 107764085456946) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13624254603) (lf 878300895061114926) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412501) (lf 981896874993221672) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956382669815962) (lf 882780301003620360) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007679) (lf 1044942872938086468) (lf 1007679) (lf 1007679))) (node (node (lf 10182836931262867980292) (lf 918817891967762448) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 565315) (lf 8855337975369133785142) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 108861046964236) (lf 15638241477) (lf 15638241477)) (lf 3162407)) (node (node (lf 8043618171440365453450) (lf 7600842268271616311320) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 99740291179273090748661770) (lf 1099000913752653832) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211051) (lf 97867675353126) (lf 7584211051) (lf 7584211051)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 819744752580083736) (lf 4630683653) (lf 4630683653)) (node (lf 129205167022219) (lf 8043699236229295472668) (lf 129205167022219) (lf 129205167022219)) (node (lf 65426915254355) (lf 1004423677276291154) (lf 65426915254355) (lf 65426915254355)) (node (lf 2039929) (lf 990889781804892210) (lf 2039929) (lf 2039929))) (node (node (lf 85771370446980) (lf 963877534721294388) (lf 85771370446980) (lf 85771370446980)) (node (lf 93696104730989123407757334) (lf 7379508373079091216430) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353229) (lf 666609714423037964) (lf 16980353229) (lf 16980353229)) (node (lf 1056881) (lf 884824) (lf 1056881) (lf 1056881))) (node (node (lf 1237015) (lf 131948911853584) (lf 1237015) (lf 1237015)) (node (lf 13490495621) (lf 9150512912042392404040) (lf 13490495621) (lf 13490495621)) (node (lf 15503777959) (lf 9002956940865608237068) (lf 15503777959) (lf 15503777959)) (lf 3522871)) (node (node (lf 121506572181645) (lf 9150404799263056248856) (lf 121506572181645) (lf 121506572181645)) (node (lf 1679437) (lf 122605479329812) (lf 1679437) (lf 1679437)) (node (lf 62129856946281) (lf 11140792358) (lf 62129856946281) (lf 62129856946281)) (lf 3342697))) (node (node (node (lf 11208302727) (lf 783715955829489692) (lf 11208302727) (lf 11208302727)) (node (lf 11745452175) (lf 819754091852234792) (lf 11745452175) (lf 11745452175)) (node (lf 8120901719) (lf 630578720528236552) (lf 8120901719) (lf 8120901719)) (node (lf 16712106216) (lf 884792) (lf 16712106216) (lf 16712106216))) (node (node (lf 11745222791) (lf 963877535123947578) (lf 11745222791) (lf 11745222791)) (node (lf 31339638497305) (lf 8043618184630142189620) (lf 31339638497305) (lf 31339638497305)) (node (lf 942181) (lf 7748398199865981878284) (lf 942181) (lf 942181)) (lf 3440913)) (node (node (lf 48929945346069) (lf 1117002666804314128) (lf 48929945346069) (lf 48929945346069)) (node (lf 118211393151111) (lf 8043744298613848326220) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789404873) (lf 765693306419363860) (lf 132506789404873) (lf 132506789404873)) (lf 3342661)) (node (node (lf 1826967) (lf 8855355973274968883224) (lf 1826967) (lf 1826967)) (node (lf 121509793800333) (lf 1004411579963850794) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846332147) (lf 93465736577066) (lf 16846332147) (lf 16846332147)) (lf 3375481))) (node (node (node (lf 79791760605869320014209030) (lf 100066497314856) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11289920813158069854226) (lf 1116992771199516712) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 67626206978075) (lf 765686709349597192) (lf 67626206978075) (lf 67626206978075)) (node (lf 2072701) (lf 909834882774548548) (lf 2072701) (lf 2072701))) (node (node (lf 10134659219) (lf 981902379597906006) (lf 10134659219) (lf 10134659219)) (node (lf 16845856923) (lf 7896134304032744914996) (lf 16845856923) (lf 16845856923)) (node (lf 1925283) (lf 9395699724) (lf 1925283) (lf 1925283)) (lf 3440925)) (node (node (lf 10268885128) (lf 9150287705672744402968) (lf 10268885128) (lf 10268885128)) (node (lf 57730333745161) (lf 9298276025712291807322) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 891794097328144404) (lf 16040943819) (lf 16040943819)) (lf 3277139)) (node (node (lf 1368103) (lf 9298275989428408090648) (lf 1368103) (lf 1368103)) (node (lf 999912930287337614) (lf 122609640030264) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936101522781798452) (lf 945849387484594218) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 155653) (lf 155653)) (node (lf 10847144907794660253702) (lf 927827290380107804) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 63228026183699) (lf 1004413780731969604) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980549875) (lf 990885383758381098) (lf 16980549875) (lf 16980549875))) (node (node (lf 900803497552822404) (lf 113260637044776) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 6863008549520194945170) (lf 1080966172666970152) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003542139091) (lf 801715507710803976) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025499227553884) (lf 120959433146436) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14161207443) (lf 1117012567442522202) (lf 14161207443) (lf 14161207443)) (node (lf 2072763) (lf 8043744285419708792884) (lf 2072763) (lf 2072763)) (node (lf 7315726437) (lf 76973062160396) (lf 7315726437) (lf 7315726437)) (lf 3408159)) (node (node (lf 6107389979) (lf 837753097467265048) (lf 6107389979) (lf 6107389979)) (node (lf 128106595131529) (lf 14965997631) (lf 128106595131529) (lf 128106595131529)) (node (lf 1126030764498567338) (lf 990873288056700948) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3424599))) (node (node (node (lf 1335443) (lf 117660831105040) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 9297969746852769595420) (lf 7046897705) (lf 7046897705)) (node (lf 14832672917) (lf 1004423676739420234) (lf 14832672917) (lf 14832672917)) (node (lf 113038991888536552793096246) (lf 7453376416366379712562) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 13624500363) (lf 963877534318641198) (lf 13624500363) (lf 13624500363)) (node (lf 11363716797751741530132) (lf 1117005965339246632) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 68725718605901) (lf 127552476479496) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056431) (lf 1044943972181147718) (lf 2056431) (lf 2056431))) (node (node (lf 10537312403) (lf 1116976278524854288) (lf 10537312403) (lf 10537312403)) (node (lf 1630403) (lf 9150548930943806783542) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 7748542315054057996300) (lf 7047274567) (lf 7047274567)) (lf 3162411)) (node (node (lf 85837127537679366701088780) (lf 7600869289869380583448) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 113813212455051) (lf 1004411577950584844) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449731119) (lf 882796790993584166) (lf 7449731119) (lf 7449731119)) (lf 3490145))) (node (node (node (lf 10000375941) (lf 918841536568459288) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 8043744272225569259548) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12618104419557713788950) (lf 14966161496) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66528305946681) (lf 107758045659192) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 112160656171140) (lf 1116999922052169780) (lf 112160656171140) (lf 112160656171140)) (node (lf 100617260679318) (lf 9150395804158429397038) (lf 100617260679318) (lf 100617260679318)) (node (lf 1827035) (lf 666609717912698892) (lf 1827035) (lf 1827035)) (node (lf 3285391) (lf 134155988795496) (lf 3285391) (lf 3285391))) (node (node (lf 10268893331) (lf 837768490630152208) (lf 10268893331) (lf 10268893331)) (node (lf 47834058006599) (lf 9298122893429356281928) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 990868891083964428) (lf 66528037642313) (lf 66528037642313)) (lf 3440955)) (node (node (lf 270359) (lf 8855274908481676066840) (lf 270359) (lf 270359)) (node (lf 51132458688525) (lf 122606687027238) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657395039200706664) (lf 91266713583654) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3441009))) (node (node (node (lf 13355901063) (lf 878301993364799516) (lf 13355901063) (lf 13355901063)) (node (lf 96218744414351) (lf 963869282075574312) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120901705) (lf 7231790284410349322248) (lf 8120901705) (lf 8120901705)) (node (lf 8255135803) (lf 134148203937848) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035172900632860393480) (lf 1117002669690388552) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11511308765289750364184) (lf 7896107282434980642868) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1892581) (lf 801717703244398604) (lf 1892581) (lf 1892581)) (lf 3277077)) (node (node (lf 48932092846101) (lf 981902372551442448) (lf 48932092846101) (lf 48932092846101)) (node (lf 8486466157489704943750) (lf 9150566957436944203852) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803273) (lf 97866467393556) (lf 136905372803273) (lf 136905372803273)) (lf 3424585)) (node (node (lf 270365) (lf 9150512885654113337368) (lf 270365) (lf 270365)) (node (lf 990904631520952460) (lf 1004411580500721714) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846315731) (lf 882798992701292586) (lf 16846315731) (lf 16846315731)) (lf 3539321)))) (node (node (node (node (lf 1106053) (lf 107212852920336) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 1116978477548240924) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16309215443) (lf 1004423676336767044) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028021) (lf 909824986230226994) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 109961364447364) (lf 131952334995496) (lf 109961364447364) (lf 109961364447364)) (node (lf 8929061901273685835922) (lf 963880277192015912) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139035) (lf 990866690986672136) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599005) (lf 8560235113882099269700) (lf 16980599005) (lf 16980599005))) (node (node (lf 1220629) (lf 702645106632753168) (lf 1220629) (lf 1220629)) (node (lf 2072733) (lf 8855419039062914973748) (lf 2072733) (lf 2072733)) (node (lf 7852630117) (lf 107761535320076) (lf 7852630117) (lf 7852630117)) (lf 3522847)) (node (node (lf 12550643867) (lf 963853888912687128) (lf 12550643867) (lf 12550643867)) (node (lf 1044945627757707400) (lf 122604673761288) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584194661) (lf 1044916484659019796) (lf 7584194661) (lf 7584194661)) (lf 3211609))) (node (node (node (lf 1409359877) (lf 138551552344080) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 7896107269240841109532) (lf 1400875) (lf 1400875)) (node (lf 120960373522580) (lf 1826904) (lf 120960373522580) (lf 120960373522580)) (node (lf 16712130743) (lf 120958225186866) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957195) (lf 1135002774548742190) (lf 1140957195) (lf 1140957195)) (node (lf 16443154581) (lf 1135024762163740712) (lf 16443154581) (lf 16443154581)) (node (lf 8389369885) (lf 1044909887320686600) (lf 8389369885) (lf 8389369885)) (node (lf 1958111) (lf 13556875338) (lf 1958111) (lf 1958111))) (node (node (lf 99516071190661) (lf 918820090991050768) (lf 99516071190661) (lf 99516071190661)) (node (lf 11953940561512800755778) (lf 8043699252721969889338) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16577798375) (lf 115458116829196) (lf 16577798375) (lf 16577798375)) (lf 3506479)) (node (node (lf 10478164982626875768844) (lf 9297969744653746339864) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 129207314800843) (lf 1004423672578670604) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 91265371144230) (lf 16040943823) (lf 16040943823)) (lf 3195235))) (node (node (node (lf 1105927) (lf 981891931351760920) (lf 1105927) (lf 1105927)) (node (lf 892941) (lf 9298140883638609985564) (lf 892941) (lf 892941)) (node (lf 135804116066455) (lf 134155384815724) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950812216) (lf 108858899480632) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3154255887) (lf 837769597188259894) (lf 3154255887) (lf 3154255887)) (node (lf 1107986125593821334) (lf 7527091336166825705524) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241853473) (lf 747674511205515276) (lf 6241853473) (lf 6241853473)) (node (lf 3178761) (lf 1044956066809086040) (lf 3178761) (lf 3178761))) (node (node (lf 12282159251) (lf 963869282075574288) (lf 12282159251) (lf 12282159251)) (node (lf 98531217821732469624815622) (lf 9150666034429723279432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487820872) (lf 91269397528596) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3350935)) (node (node (lf 221199) (lf 8043681219631762702360) (lf 221199) (lf 221199)) (node (lf 59928551661581) (lf 14966636582) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679251) (lf 801734198066298922) (lf 7852679251) (lf 7852679251)) (lf 3539313))) (node (node (node (lf 22541666230281) (lf 927848736091652124) (lf 22541666230281) (lf 22541666230281)) (node (lf 1974447) (lf 1135006070465789992) (lf 1974447) (lf 1974447)) (node (lf 12691900403601495359512) (lf 666607518889443336) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16980598971) (lf 134148204101688) (lf 16980598971) (lf 16980598971))) (node (node (lf 1224996691971768328) (lf 981896882039767116) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11585104751532957909018) (lf 9298059832039456702516) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876131) (lf 7748434228663000907788) (lf 1876131) (lf 1876131)) (lf 3408153)) (node (node (lf 84628054252200188107210772) (lf 702645107438092312) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 40136939708425) (lf 9298276018015710412876) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 801722104780570644) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359055)) (node (node (lf 1368227) (lf 9150548914451132366872) (lf 1368227) (lf 1368227)) (node (lf 43435743043599) (lf 1004423675128807474) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007157) (lf 111062083518506) (lf 2007157) (lf 2007157)) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 98966985670672) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 6862999529118679597084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929206034056095482002) (lf 14966898758) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549861) (lf 97863783088178) (lf 16980549861) (lf 16980549861))) (node (node (lf 9597722763) (lf 138549404860456) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864371) (lf 1135017065582231592) (lf 64325255864371) (lf 64325255864371)) (node (lf 8191345281055680184474) (lf 107761266884616) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056879) (lf 107759388000324) (lf 1056879) (lf 1056879))) (node (node (lf 10182728842672787832836) (lf 819738698689216528) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 516151) (lf 9298239976024551850036) (lf 516151) (lf 516151)) (node (lf 958565) (lf 8560172032700990390284) (lf 958565) (lf 958565)) (lf 3260709)) (node (node (lf 12550627467) (lf 1134990677302902808) (lf 12550627467) (lf 12550627467)) (node (lf 50033081294923) (lf 1004418174752014344) (lf 50033081294923) (lf 50033081294923)) (node (lf 8389501005) (lf 8560054953404329705510) (lf 8389501005) (lf 8389501005)) (lf 3391835))) (node (node (node (lf 106501) (lf 878297595049787416) (lf 106501) (lf 106501)) (node (lf 10994736881380318601226) (lf 9298059818845317169180) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 134155184144532) (lf 1826924) (lf 134155184144532) (lf 134155184144532)) (node (lf 16577781943) (lf 990889780731117618) (lf 16577781943) (lf 16577781943))) (node (node (lf 5167620109) (lf 927840490224205876) (lf 5167620109) (lf 5167620109)) (node (lf 65424633258007) (lf 1117024657037197352) (lf 65424633258007) (lf 65424633258007)) (node (lf 14832853149) (lf 1044909887589253128) (lf 14832853149) (lf 14832853149)) (node (lf 1056893) (lf 990902975944425546) (lf 1056893) (lf 1056893))) (node (node (lf 12147990677) (lf 112155286634512) (lf 12147990677) (lf 12147990677)) (node (lf 11953940561512599404548) (lf 9150503904843137646664) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911015) (lf 9396125708) (lf 16040911015) (lf 16040911015)) (lf 3359031)) (node (node (lf 121506572230797) (lf 7896026202248525037592) (lf 121506572230797) (lf 121506572230797)) (node (lf 8634004080183119200394) (lf 1004411578487455764) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040714415) (lf 107763280150566) (lf 16040714415) (lf 16040714415)) (lf 3211625))) (node (node (node (lf 4765048839) (lf 1135014318682636312) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 900815587817930792) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108007568553853078) (lf 630578718380752904) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905708437736) (lf 720952) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 5301985295) (lf 1135014320695902262) (lf 5301985295) (lf 5301985295)) (node (lf 31339772715033) (lf 7379535397975390371892) (lf 31339772715033) (lf 31339772715033)) (node (lf 193522637176864) (lf 7231889365801174908940) (lf 193522637176864) (lf 193522637176864)) (node (lf 3326217) (lf 1044956067077619804) (lf 3326217) (lf 3326217))) (node (node (lf 14429905047) (lf 1135006070465789968) (lf 14429905047) (lf 14429905047)) (node (lf 127008023060679) (lf 8043708269816829296716) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487591464) (lf 7305676346494193844244) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3227973)) (node (node (lf 1269903) (lf 7600977376260437671960) (lf 1269903) (lf 1269903)) (node (lf 12249124504285601103884) (lf 122606687453222) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8255332435) (lf 945849385739550762) (lf 8255332435) (lf 8255332435)) (lf 3342709))) (node (node (node (lf 79791760533807327459983364) (lf 1135014318951071772) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30240126951443) (lf 963870381587218472) (lf 30240126951443) (lf 30240126951443)) (node (lf 51133398278171) (lf 747672312182259720) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846250171) (lf 891820485607211076) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570207763) (lf 1080977173353726030) (lf 5570207763) (lf 5570207763)) (node (lf 16845856947) (lf 8855355988668131672116) (lf 16845856947) (lf 16845856947)) (node (lf 1892515) (lf 882782497342423052) (lf 1892515) (lf 1892515)) (lf 3326235)) (node (node (lf 84122707067016) (lf 7895909108658213191704) (lf 84122707067016) (lf 84122707067016)) (node (lf 57730333745221) (lf 9298140915524447191126) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742795) (lf 107762072190996) (lf 7315742795) (lf 7315742795)) (lf 3539279)) (node (node (lf 335877) (lf 9298140881439586730008) (lf 335877) (lf 335877)) (node (lf 113813078204559) (lf 122608834625592) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936103172250681444) (lf 127554758180906) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3506557)))) (node (node (node (node (lf 1597575) (lf 107214866432016) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 7896017197248293535772) (lf 31338833174537) (lf 31338833174537)) (node (lf 16443400389) (lf 122608834936902) (lf 16443400389) (lf 16443400389)) (node (lf 2023543) (lf 7748515314347014651954) (lf 2023543) (lf 2023543))) (node (node (lf 11476787339) (lf 819750800632234030) (lf 11476787339) (lf 11476787339)) (node (lf 3825639445) (lf 1080976068271767592) (lf 3825639445) (lf 3825639445)) (node (lf 1810525) (lf 108860778528776) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 9003056050843736145988) (lf 974959) (lf 974959))) (node (node (lf 10182836931263069331460) (lf 927825091356721168) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 581699) (lf 9298059833138968330294) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 7748524300655548481548) (lf 16443547845) (lf 16443547845)) (lf 3211559)) (node (node (lf 1286173) (lf 8855220865286147522584) (lf 1286173) (lf 1286173)) (node (lf 99740291233316286277107722) (lf 1004384090159480844) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211047) (lf 7748434242956652068902) (lf 7584211047) (lf 7584211047)) (lf 3375457))) (node (node (node (lf 565253) (lf 878301993096364056) (lf 565253) (lf 565253)) (node (lf 837765199679471754) (lf 8855355975473992138780) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48934106587159) (lf 122609640243282) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440393817) (lf 1044932977333436466) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 918820095354028164) (lf 981891933230809140) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730988573316399126) (lf 7527082325669036064814) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832738461) (lf 7305577262904345001996) (lf 14832738461) (lf 14832738461)) (node (lf 3162371) (lf 16375513176) (lf 3162371) (lf 3162371))) (node (node (lf 3691192343) (lf 136347495235600) (lf 3691192343) (lf 3691192343)) (node (lf 15369609413) (lf 9298086864632337252424) (lf 15369609413) (lf 15369609413)) (node (lf 1908841) (lf 990868890010189836) (lf 1908841) (lf 1908841)) (lf 3178809)) (node (node (lf 14832345237) (lf 9297978751853001097240) (lf 14832345237) (lf 14832345237)) (node (lf 51132458688581) (lf 1004423673115541524) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132323242088) (lf 127554489745446) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3244397))) (node (node (node (lf 13355786375) (lf 878297595318222876) (lf 13355786375) (lf 13355786375)) (node (lf 16040452267) (lf 837768490630152232) (lf 16040452267) (lf 16040452267)) (node (lf 5973401625) (lf 630578721870413832) (lf 5973401625) (lf 5973401625)) (node (lf 2056315) (lf 16375513144) (lf 2056315) (lf 2056315))) (node (node (lf 13892706439) (lf 1080971125435793466) (lf 13892706439) (lf 13892706439)) (node (lf 66524279119913) (lf 8855274923874838855732) (lf 66524279119913) (lf 66524279119913)) (node (lf 876647) (lf 765688908372852748) (lf 876647) (lf 876647)) (lf 3457297)) (node (node (lf 48929945346057) (lf 1135017065582231568) (lf 48929945346057) (lf 48929945346057)) (node (lf 8486466157489772093634) (lf 8855401037858544992332) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835915977) (lf 765693307761541140) (lf 136904835915977) (lf 136904835915977)) (lf 3162439)) (node (node (lf 1826959) (lf 9150503878454858579992) (lf 1826959) (lf 1826959)) (node (lf 120960038027460) (lf 122606955724842) (lf 120960038027460) (lf 120960038027460)) (node (lf 16443662547) (lf 1098971775351849002) (lf 16443662547) (lf 16443662547)) (lf 3424633))) (node (node (node (lf 79791760605869320014209028) (lf 102265520603176) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 102816619602099) (lf 1135007169977434152) (lf 102816619602099) (lf 102816619602099)) (node (lf 12765561280206010400794) (lf 765686710691774472) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 68727329366109) (lf 8117477227315245695044) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10403094675) (lf 1117010366271782998) (lf 10403094675) (lf 10403094675)) (node (lf 138001260109995) (lf 8043708256622689763380) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 945832893065134092) (lf 1990851) (lf 1990851)) (lf 3473693)) (node (node (lf 10268868744) (lf 9297861658262689251352) (lf 10268868744) (lf 10268868744)) (node (lf 12101532535098123534344) (lf 9298276037806919712880) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040943787) (lf 9932832788) (lf 16040943787) (lf 16040943787)) (lf 3293523)) (node (node (lf 30239724216359) (lf 783712100156768284) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998050958) (lf 14965997624) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936103172250566708) (lf 9002956957358282653738) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3408255))))) (node (node (node (node (node (lf 548869) (lf 95668450910254) (lf 548869) (lf 548869)) (node (lf 10847144912192706764806) (lf 963856087935942684) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12470512451469747699730) (lf 14966882372) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662517) (lf 1044928579286925354) (lf 16443662517) (lf 16443662517))) (node (node (lf 109960357789828) (lf 117658683621416) (lf 109960357789828) (lf 109960357789828)) (node (lf 8929061901273753084066) (lf 1116994970222805032) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121510733439131) (lf 882780298319167496) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025498824900700) (lf 127556503011396) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 12013756563) (lf 1135026965952036954) (lf 12013756563) (lf 12013756563)) (node (lf 16980074653) (lf 8855401024664405458996) (lf 16980074653) (lf 16980074653)) (node (lf 7852597349) (lf 1098955282677432332) (lf 7852597349) (lf 7852597349)) (lf 3440927)) (node (node (lf 85232590957988797898440714) (lf 900803493189976088) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 127556839325892) (lf 1004384089891045384) (lf 127556839325892) (lf 127556839325892)) (node (lf 68727060930667) (lf 81371108933652) (lf 68727060930667) (lf 68727060930667)) (lf 3473751))) (node (node (node (lf 1597587) (lf 119859854393360) (lf 1597587) (lf 1597587)) (node (lf 7046766601) (lf 7527091322972686172188) (lf 7046766601) (lf 7046766601)) (node (lf 16443482261) (lf 122609103372362) (lf 16443482261) (lf 16443482261)) (node (lf 16712130803) (lf 7748524321546269409330) (lf 16712130803) (lf 16712130803))) (node (node (lf 7453250302387237781643) (lf 981880387217866798) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170901) (lf 981902372551442472) (lf 12148170901) (lf 12148170901)) (node (lf 68725718605853) (lf 9127690248) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 990900776921169990) (lf 2056415) (lf 2056415))) (node (node (lf 12147925139) (lf 1134990677302771728) (lf 12147925139) (lf 12147925139)) (node (lf 1663171) (lf 9150566945342316298294) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 909804096448970764) (lf 7047274535) (lf 7047274535)) (lf 3457325)) (node (node (lf 10478164982626875818004) (lf 7896017195049270280216) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 129207314784459) (lf 14966423564) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194347) (lf 909818389160460326) (lf 16175194347) (lf 16175194347)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 927848735823216664) (lf 13221601413) (lf 13221601413)) (node (lf 352269) (lf 9150548916650155622428) (lf 352269) (lf 352269)) (node (lf 12618104419557713690646) (lf 134155384815704) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 66527500640313) (lf 990899676335603768) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1171471) (lf 1135006073083625524) (lf 1171471) (lf 1171471)) (node (lf 135252212596902) (lf 8855337970971087274030) (lf 135252212596902) (lf 135252212596902)) (node (lf 1827031) (lf 6272640659568023879692) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 16375513196) (lf 3293443) (lf 3293443))) (node (node (lf 10268893319) (lf 900818886352863248) (lf 10268893319) (lf 10268893319)) (node (lf 47834057990151) (lf 8855419050058031251528) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642281) (lf 9003001976861882023948) (lf 66528037642281) (lf 66528037642281)) (lf 3473723)) (node (node (lf 270351) (lf 7527172385566955733016) (lf 270351) (lf 270351)) (node (lf 59928551710733) (lf 1004410480183771174) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194345) (lf 1044926380263669798) (lf 16175194345) (lf 16175194345)) (lf 3457393))) (node (node (node (lf 13356032135) (lf 918823944650850332) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971431) (lf 981883680853491752) (lf 131403384971431) (lf 131403384971431)) (node (lf 5973286937) (lf 81372987424776) (lf 5973286937) (lf 5973286937)) (node (lf 16980599027) (lf 1044956066809086008) (lf 16980599027) (lf 16980599027))) (node (node (lf 1224988445433233416) (lf 1135017070347386952) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1531963) (lf 8043681235024925491252) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 7231925394598193938444) (lf 1925349) (lf 1925349)) (lf 3293461)) (node (node (lf 48932092846089) (lf 1117010363385823248) (lf 48932092846089) (lf 48932092846089)) (node (lf 1646665) (lf 9298140910026889052236) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063176) (lf 7748434233061047418900) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162443)) (node (node (lf 2214797329) (lf 9298086838244058185752) (lf 2214797329) (lf 2214797329)) (node (lf 120960037978252) (lf 14966734898) (lf 120960037978252) (lf 120960037978252)) (node (lf 16846315699) (lf 108863060230186) (lf 16846315699) (lf 16846315699)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 10939072528) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652258) (lf 1134992876326158364) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14430134419) (lf 122608700719172) (lf 14430134419) (lf 14430134419)) (node (lf 16712114405) (lf 11945836594) (lf 16712114405) (lf 16712114405))) (node (node (lf 1138699) (lf 131954482479144) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 981894675969933352) (lf 1482805) (lf 1482805)) (node (lf 138003407855771) (lf 74774038904840) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980549853) (lf 945863681135755332) (lf 16980549853) (lf 16980549853))) (node (node (lf 29139004465171) (lf 83565568262160) (lf 29139004465171) (lf 29139004465171)) (node (lf 16980025501) (lf 9150566944242804670516) (lf 16980025501) (lf 16980025501)) (node (lf 7315693637) (lf 7748515293456293724172) (lf 7315693637) (lf 7315693637)) (lf 3178789)) (node (node (lf 14698127515) (lf 981868287690604568) (lf 14698127515) (lf 14698127515)) (node (lf 127556839325832) (lf 1004410478170505224) (lf 127556839325832) (lf 127556839325832)) (node (lf 68727060930637) (lf 765703199876530214) (lf 68727060930637) (lf 68727060930637)) (lf 3277145))) (node (node (node (lf 73733) (lf 878287699444989976) (lf 73733) (lf 73733)) (node (lf 3959808043) (lf 8043681221830785957916) (lf 3959808043) (lf 3959808043)) (node (lf 134155184259220) (lf 14967079004) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577880279) (lf 134152364916786) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946296333) (lf 819754099167117364) (lf 1946296333) (lf 1946296333)) (node (lf 134152566751380) (lf 1080983764853276712) (lf 134152566751380) (lf 134152566751380)) (node (lf 68725718491165) (lf 74774039166984) (lf 68725718491165) (lf 68725718491165)) (node (lf 137455464202462) (lf 945866979670638666) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 10268876933) (lf 98959536488464) (lf 10268876933) (lf 10268876933)) (node (lf 11953832472922519257092) (lf 9150548933142830039098) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638257863) (lf 9395961868) (lf 15638257863) (lf 15638257863)) (lf 3162419)) (node (node (lf 86322065875085) (lf 6863008534118911098904) (lf 86322065875085) (lf 86322065875085)) (node (lf 129206509461643) (lf 1004393986301149204) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943791) (lf 990883183661088806) (lf 16040943791) (lf 16040943791)) (lf 3260771))) (node (node (node (lf 2617319431) (lf 1080947480969371672) (lf 2617319431) (lf 2617319431)) (node (lf 164933992267788) (lf 9150666010240467468316) (lf 164933992267788) (lf 164933992267788)) (node (lf 1108007568553951430) (lf 5460866824533992112136) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643749955258445145505848) (lf 13556596792) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5301739535) (lf 918841538581725238) (lf 5301739535) (lf 5301739535)) (node (lf 31339772813353) (lf 7896026217641687826484) (lf 31339772813353) (lf 31339772813353)) (node (lf 193522637176920) (lf 9002758782482003574796) (lf 193522637176920) (lf 193522637176920)) (node (lf 3211529) (lf 120953527566424) (lf 3211529) (lf 3211529))) (node (node (lf 14429642899) (lf 981883680853491728) (lf 14429642899) (lf 14429642899)) (node (lf 118211393167559) (lf 9298239987019668127816) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751488355205487820840) (lf 747678909252026388) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3547567)) (node (node (lf 188431) (lf 8855337958876459368472) (lf 188431) (lf 188431)) (node (lf 59929625468941) (lf 1004418176765280294) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679219) (lf 882798990016839722) (lf 7852679219) (lf 7852679219)) (lf 3178869))) (node (node (node (lf 40133852274697) (lf 963877533110681628) (lf 40133852274697) (lf 40133852274697)) (node (lf 1966254) (lf 900819985864507432) (lf 1966254) (lf 1966254)) (node (lf 1794139) (lf 6272640657369000624136) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 7453376426261984362564) (lf 16846315739) (lf 16846315739))) (node (node (lf 1204243) (lf 1080976073842098252) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957843482) (lf 7600977391653600460852) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925351) (lf 801717705391882252) (lf 1925351) (lf 1925351)) (lf 3424537)) (node (node (lf 84628054252200188107210760) (lf 6641530511643681980440) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 57730333745223) (lf 9150548944137946316878) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117024664621465800) (lf 9932570644) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3440975)) (node (node (lf 1400995) (lf 9298122867041077215256) (lf 1400995) (lf 1400995)) (node (lf 1504245711217672206) (lf 122607492759602) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 68727329415221) (lf 115460130095146) (lf 68727329415221) (lf 68727329415221)) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 107214463729680) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 7379508363183486566428) (lf 3825541159) (lf 3825541159)) (node (lf 14832787653) (lf 1004418178912763974) (lf 14832787653) (lf 14832787653)) (node (lf 16980549813) (lf 1098976173398360114) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403029131) (lf 138551552344104) (lf 10403029131) (lf 10403029131)) (node (lf 3557187605) (lf 927853678659469352) (lf 3557187605) (lf 3557187605)) (node (lf 9224371956933029675162) (lf 882780299661443080) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007735) (lf 990899677409542212) (lf 1007735) (lf 1007735))) (node (node (lf 10182836931263069331474) (lf 837753097467133968) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 516143) (lf 9298276004821570879540) (lf 516143) (lf 516143)) (node (lf 827461) (lf 882782500026875916) (lf 827461) (lf 827461)) (lf 3309861)) (node (node (lf 14698111115) (lf 6641611576436974796824) (lf 14698111115) (lf 14698111115)) (node (lf 58829979639883) (lf 122604674023432) (lf 58829979639883) (lf 58829979639883)) (node (lf 110016824881924623630630988) (lf 765703203366191142) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3473755))) (node (node (node (lf 4630618117) (lf 810737553325326360) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649227) (lf 7600977378459460927516) (lf 102816082649227) (lf 102816082649227)) (node (lf 1761367) (lf 16376389748) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 97863783350322) (lf 16577650871) (lf 16577650871))) (node (node (lf 112710479093899) (lf 927848737702264884) (lf 112710479093899) (lf 112710479093899)) (node (lf 93696104730989123407855654) (lf 1135039055815114792) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103053766861) (lf 6272559594774731063308) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658034801) (lf 14764703832) (lf 8658034801) (lf 8658034801))) (node (node (lf 12147925125) (lf 117653515862032) (lf 12147925125) (lf 12147925125)) (node (lf 13758963909) (lf 9298077857433082495048) (lf 13758963909) (lf 13758963909)) (node (lf 16577781959) (lf 134149814779916) (lf 16577781959) (lf 16577781959)) (lf 3424567)) (node (node (lf 14832345243) (lf 8043600154838469885976) (lf 14832345243) (lf 14832345243)) (node (lf 8634058123378647646346) (lf 1004413777510744084) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8855513644349823500462) (lf 882796792335859750) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3260777))) (node (node (node (lf 9597689991) (lf 89620666974236) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 1080959575597105192) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798001593970114710) (lf 7231754255613330292744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712122612) (lf 14764703800) (lf 16712122612) (lf 16712122612))) (node (node (lf 11745222795) (lf 918841538850160698) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136297) (lf 7527109350565335220276) (lf 66524279136297) (lf 66524279136297)) (node (lf 193522637144096) (lf 7305676342096147333132) (lf 193522637144096) (lf 193522637144096)) (node (lf 3375377) (lf 1098999263142969436) (lf 3375377) (lf 3375377))) (node (node (lf 7896026202252887867526) (lf 918834384642424848) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 118210990497927) (lf 9150512914241415659596) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751488355205353373736) (lf 93468420816916) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3260741)) (node (node (lf 1826971) (lf 7896125281440327368728) (lf 1826971) (lf 1826971)) (node (lf 112713566560397) (lf 1099000915765919782) (lf 112713566560397) (lf 112713566560397)) (node (lf 7718199347) (lf 93464394399786) (lf 7718199347) (lf 7718199347)) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 95668450738216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 32439284424723) (lf 981884780365135912) (lf 32439284424723) (lf 32439284424723)) (node (lf 67626206978123) (lf 765686707202113544) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846119099) (lf 111063828348996) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570256915) (lf 1117005970372755534) (lf 5570256915) (lf 5570256915)) (node (lf 12550758555) (lf 9150503893848021368884) (lf 12550758555) (lf 12550758555)) (node (lf 1990891) (lf 891789696731381772) (lf 1990891) (lf 1990891)) (lf 3375389)) (node (node (lf 84122707067016) (lf 8043483061248158040088) (lf 84122707067016) (lf 84122707067016)) (node (lf 48933166948361) (lf 9150666042126304673878) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742763) (lf 882786896731209748) (lf 7315742763) (lf 7315742763)) (lf 3162451)) (node (node (lf 827433) (lf 9150666008041444212760) (lf 827433) (lf 827433)) (node (lf 131405532717199) (lf 122609103093816) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724936103172250681396) (lf 11409391658) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3539325)))) (node (node (node (node (lf 1204363) (lf 109964249595920) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 8043591149838238384156) (lf 57728185999399) (lf 57728185999399)) (node (lf 14161584277) (lf 1099000917913403462) (lf 14161584277) (lf 14161584277)) (node (lf 8121147479) (lf 882803389405626418) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624270987) (lf 837765199141748782) (lf 13624270987) (lf 13624270987)) (node (lf 7852204085) (lf 1117004865827602472) (lf 7852204085) (lf 7852204085)) (node (lf 6241869901) (lf 891787498916200456) (lf 6241869901) (lf 6241869901)) (node (lf 909375) (lf 909835983628353606) (lf 909375) (lf 909375))) (node (node (lf 86321931657363) (lf 963853888912556048) (lf 86321931657363) (lf 86321931657363)) (node (lf 614467) (lf 7600977392753112088630) (lf 614467) (lf 614467)) (node (lf 134155989721284) (lf 891789699281633292) (lf 134155989721284) (lf 134155989721284)) (lf 3309863)) (node (node (lf 51129505521685) (lf 6715425574329711493144) (lf 51129505521685) (lf 51129505521685)) (node (lf 99740291233317385788735498) (lf 1004393985764278284) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 801731999043043366) (lf 7584211023) (lf 7584211023)) (lf 3408225))) (node (node (node (lf 9463472261) (lf 878304192119652376) (lf 9463472261) (lf 9463472261)) (node (lf 1053944579064422562) (lf 9150503880653881835548) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 65426915254343) (lf 1099000918718709842) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440295513) (lf 1098976173398786098) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 112159649513604) (lf 1080962877555081268) (lf 112159649513604) (lf 112159649513604)) (node (lf 100617327796375) (lf 7600869301964008489006) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353181) (lf 81373255860236) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 127558113624156) (lf 3187075) (lf 3187075))) (node (node (lf 5838675991) (lf 138546786926608) (lf 5838675991) (lf 5838675991)) (node (lf 13758931077) (lf 8043744296414825070664) (lf 13758931077) (lf 13758931077)) (node (lf 66527500754985) (lf 1044912086343942156) (lf 66527500754985) (lf 66527500754985)) (lf 3326265)) (node (node (lf 14832345229) (lf 7527109335172172431384) (lf 14832345229) (lf 14832345229)) (node (lf 59928551710789) (lf 122605479493652) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657386792662171752) (lf 11140956198) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3285391))) (node (node (node (lf 11208351879) (lf 810737553593761820) (lf 11208351879) (lf 11208351879)) (node (lf 11745419407) (lf 900818886352863272) (lf 11745419407) (lf 11745419407)) (node (lf 66526426882121) (lf 6124985639985762959368) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389615707) (lf 115455969345592) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892968591) (lf 1116999922454822970) (lf 13892968591) (lf 13892968591)) (node (lf 66524279119897) (lf 9150422829054728552500) (lf 66524279119897) (lf 66524279119897)) (node (lf 942183) (lf 8117333081340843999244) (lf 942183) (lf 942183)) (lf 3490065)) (node (node (lf 48930482233365) (lf 963882476215304208) (lf 48930482233365) (lf 48930482233365)) (node (lf 7896134315035445444742) (lf 9150548943038434689100) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803301) (lf 801722101290909716) (lf 136905372803301) (lf 136905372803301)) (lf 3211591)) (node (node (lf 122056126677134) (lf 9298077831044803428376) (lf 122056126677134) (lf 122056126677134)) (node (lf 990904631520952460) (lf 122606955888682) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662515) (lf 107763548586026) (lf 16443662515) (lf 16443662515)) (lf 3449251))) (node (node (node (lf 110511187370119) (lf 109962102112296) (lf 110511187370119) (lf 110511187370119)) (node (lf 100617462112403) (lf 900822184887795752) (lf 100617462112403) (lf 100617462112403)) (node (lf 12765696388745191374874) (lf 801715504221143048) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 114852675792889672658419804) (lf 909834884116725828) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12013707411) (lf 1117010368419266646) (lf 12013707411) (lf 12013707411)) (node (lf 1126002723126591642) (lf 8855364995867386429492) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990819) (lf 76971719983116) (lf 1990819) (lf 1990819)) (lf 3490077)) (node (node (lf 1269787) (lf 783709901133512728) (lf 1269787) (lf 1269787)) (node (lf 128106595147973) (lf 122604673818632) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846250187) (lf 127553281785876) (lf 16846250187) (lf 16846250187)) (lf 3342675)) (node (node (lf 30239321546759) (lf 810733698323644444) (lf 30239321546759) (lf 30239321546759)) (node (lf 1071978770998018190) (lf 14966161464) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104933028083) (lf 1044928579018358826) (lf 139104933028083) (lf 139104933028083)) (lf 3441023))))) (node (node (node (node (node (lf 155655) (lf 83567380201488) (lf 155655) (lf 155655)) (node (lf 100617059360903) (lf 981870486713860124) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512453668770955282) (lf 1004418178778546244) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104933028069) (lf 882803388063350834) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 900803497552822404) (lf 117660831105064) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8929043885775664726162) (lf 918844280247222312) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003542139083) (lf 9127264264) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245789) (lf 13154222148) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14161240211) (lf 1135039060579942512) (lf 14161240211) (lf 14161240211)) (node (lf 1482909) (lf 9150548929844295155764) (lf 1482909) (lf 1482909)) (node (lf 7047258181) (lf 7305793435686459179020) (lf 7047258181) (lf 7047258181)) (lf 3473695)) (node (node (lf 10537361555) (lf 918817891967893528) (lf 10537361555) (lf 10537361555)) (node (lf 110514207752328) (lf 1004393985495842824) (lf 110514207752328) (lf 110514207752328)) (node (lf 7584194667) (lf 1098959680724205588) (lf 7584194667) (lf 7584194667)) (lf 3490135))) (node (node (node (lf 7158066364012550996100) (lf 131954482479120) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 7527109337371195686940) (lf 57728185999369) (lf 57728185999369)) (node (lf 16443285653) (lf 1099000918181838922) (lf 16443285653) (lf 16443285653)) (node (lf 16712130791) (lf 9002902918560800620594) (lf 16712130791) (lf 16712130791))) (node (node (lf 1155085) (lf 1116988376039227438) (lf 1155085) (lf 1155085)) (node (lf 16443154611) (lf 1080981565829988392) (lf 16443154611) (lf 16443154611)) (node (lf 8389369933) (lf 134149546344456) (lf 8389369933) (lf 8389369933)) (node (lf 2023663) (lf 13556711498) (lf 2023663) (lf 2023663))) (node (node (lf 86321931657349) (lf 85764591550480) (lf 86321931657349) (lf 86321931657349)) (node (lf 1728707) (lf 9150666024534118629430) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 8117477196528920117260) (lf 6912794663) (lf 6912794663)) (lf 3359023)) (node (node (lf 10478164982626875817996) (lf 8043591147639215128600) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 120410282221707) (lf 1004418175020449804) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194343) (lf 11140530214) (lf 16175194343) (lf 16175194343)) (lf 3539297))) (node (node (node (lf 13221666949) (lf 963859940656201752) (lf 13221666949) (lf 13221666949)) (node (lf 892971) (lf 9298122869240100470812) (lf 892971) (lf 892971)) (node (lf 12618104419007622332438) (lf 122610311331932) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 113643749955258445950943320) (lf 107759387836472) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1140973579) (lf 1135006070465912884) (lf 1140973579) (lf 1140973579)) (node (lf 135252212596886) (lf 9298059828740921819182) (lf 135252212596886) (lf 135252212596886)) (node (lf 1827023) (lf 747674507715854348) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 1044950569250914386) (lf 3326211) (lf 3326211))) (node (node (lf 12282175639) (lf 918833285130780688) (lf 12282175639) (lf 12282175639)) (node (lf 98531217821735768226848834) (lf 9150566955237920948296) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129453998121) (lf 1044912086612508684) (lf 62129453998121) (lf 62129453998121)) (lf 3506491)) (node (node (lf 516129) (lf 7600959361861928157208) (lf 516129) (lf 516129)) (node (lf 59929625468997) (lf 1004411579695415334) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175186152) (lf 801734195918815274) (lf 16175186152) (lf 16175186152)) (lf 3482023))) (node (node (node (lf 1122313) (lf 918820090991370268) (lf 1122313) (lf 1122313)) (node (lf 131403384971407) (lf 1080962874132037672) (lf 131403384971407) (lf 131403384971407)) (node (lf 8120901657) (lf 8117233999950018412552) (lf 8120901657) (lf 8120901657)) (node (lf 16980599019) (lf 120953527566392) (lf 16980599019) (lf 16980599019))) (node (node (lf 1224996691971784716) (lf 927853686511222860) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11584834533905444192282) (lf 8855337974269622157364) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1990885) (lf 7305712370893166362636) (lf 1990885) (lf 1990885)) (lf 3326229)) (node (node (lf 84626873552489231146975240) (lf 1117024657037197328) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 48933166964805) (lf 9150666036628746534988) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117024664621465828) (lf 801722103438393364) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3342667)) (node (node (lf 270361) (lf 8043744270026546003992) (lf 270361) (lf 270361)) (node (lf 1695823) (lf 1004418177570586674) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 891806191956049962) (lf 16309182643) (lf 16309182643)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 13086556176) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 6641611578635998052380) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16309248211) (lf 1099000917779185732) (lf 16309248211) (lf 16309248211)) (node (lf 136905641205941) (lf 945853783786061874) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5033271307) (lf 136350381572136) (lf 5033271307) (lf 5033271307)) (node (lf 3825639475) (lf 1080973869248479272) (lf 3825639475) (lf 3825639475)) (node (lf 138003407790235) (lf 1098953083654176776) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105000128732) (lf 990899676335767620) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 29139004497941) (lf 783709901133381648) (lf 29139004497941) (lf 29139004497941)) (node (lf 138550948823196) (lf 9298140896832749518900) (lf 138550948823196) (lf 138550948823196)) (node (lf 893029) (lf 882782498684698636) (lf 893029) (lf 893029)) (lf 3195173)) (node (node (lf 12550627475) (lf 1080947480969150488) (lf 12550627475) (lf 12550627475)) (node (lf 127556839309448) (lf 1004411577682149384) (lf 127556839309448) (lf 127556839309448)) (node (lf 8389533805) (lf 7231889380094826070054) (lf 8389533805) (lf 8389533805)) (lf 3342681))) (node (node (node (lf 4630585349) (lf 89620398538776) (lf 4630585349) (lf 4630585349)) (node (lf 3959775243) (lf 8855337961075482624028) (lf 3959775243) (lf 3959775243)) (node (lf 134154513055892) (lf 15571083368) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577880247) (lf 945853785531105330) (lf 16577880247) (lf 16577880247))) (node (node (lf 42333143965709) (lf 837768497676632116) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 1117012562409111592) (lf 1499191) (lf 1499191)) (node (lf 14832853197) (lf 1098953083654438920) (lf 14832853197) (lf 14832853197)) (node (lf 8658067577) (lf 1044946171204403274) (lf 8658067577) (lf 8658067577))) (node (node (lf 12147957909) (lf 100059182333968) (lf 12147957909) (lf 12147957909)) (node (lf 97926681079912863791333380) (lf 7896125307828606435400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 120955675049996) (lf 15638257831) (lf 15638257831)) (lf 3309875)) (node (node (lf 10537361557) (lf 7379517368183718068248) (lf 10537361557) (lf 10537361557)) (node (lf 129207314768011) (lf 1004400583371014164) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911055) (lf 91266713321510) (lf 16040911055) (lf 16040911055)) (lf 3309923))) (node (node (node (lf 4764803079) (lf 1116982327987077144) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 9298275991627431346204) (lf 1433647) (lf 1433647)) (node (lf 999917328870719638) (lf 6124949611188743929864) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775554793) (lf 111057922768952) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5301723147) (lf 963877534855512118) (lf 5301723147) (lf 5301723147)) (node (lf 31339772813337) (lf 8855256909476329340980) (lf 31339772813337) (lf 31339772813337)) (node (lf 193520221224992) (lf 6567806579146423091212) (lf 193520221224992) (lf 193520221224992)) (node (lf 3260681) (lf 127550597431384) (lf 3260681) (lf 3260681))) (node (node (lf 12282159239) (lf 1080962874132037648) (lf 12282159239) (lf 12282159239)) (node (lf 127007486189767) (lf 9298276015816687157320) (lf 127007486189767) (lf 127007486189767)) (node (lf 108807456308923179341512744) (lf 6567806583544469602324) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178821)) (node (node (lf 10551816850932691550222) (lf 9150485864056349065240) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 12249124496039062568972) (lf 122606687289382) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7986896979) (lf 891806189405798442) (lf 7986896979) (lf 7986896979)) (lf 3277173))) (node (node (node (lf 40134926016521) (lf 1080971123422527516) (lf 40134926016521) (lf 40134926016521)) (node (lf 1466419) (lf 918834384642424872) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 91268592222216) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 108864805060676) (lf 16846315707) (lf 16846315707))) (node (node (lf 1543675923) (lf 1117004870861127756) (lf 1543675923) (lf 1543675923)) (node (lf 12550824107) (lf 7896125296833490157620) (lf 12550824107) (lf 12550824107)) (node (lf 1990887) (lf 8117369110137863028748) (lf 1990887) (lf 1990887)) (lf 3473689)) (node (node (lf 84628054252200188107194376) (lf 6715317487938654404632) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 48933166964745) (lf 8855419057754612645974) (lf 48933166964745) (lf 48933166964745)) (node (lf 1117024664621449416) (lf 81369766494228) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3457359)) (node (node (lf 1466531) (lf 8855419023669752184856) (lf 1466531) (lf 1466531)) (node (lf 1504262753983479822) (lf 1099000916571226162) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 68727597867061) (lf 11409227818) (lf 68727597867061) (lf 68727597867061)) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 100066497314832) (lf 1204359) (lf 1204359)) (node (lf 2751782921) (lf 7527082315773431414812) (lf 2751782921) (lf 2751782921)) (node (lf 16443482323) (lf 122608834773062) (lf 16443482323) (lf 16443482323)) (node (lf 16443547829) (lf 7305793456577180106802) (lf 16443547829) (lf 16443547829))) (node (node (lf 11476770955) (lf 810743601377476654) (lf 11476770955) (lf 11476770955)) (node (lf 7852171315) (lf 963882476215304232) (lf 7852171315) (lf 7852171315)) (node (lf 9224371956933029609626) (lf 8117450172732132589576) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 9003002007648207601732) (lf 1007727) (lf 1007727))) (node (node (lf 10182836929063844724740) (lf 900803493189845008) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1597507) (lf 7896107283534492270646) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 7453376395475658784780) (lf 16443580645) (lf 16443580645)) (lf 3326245)) (node (node (lf 14698373275) (lf 7527055291976643887128) (lf 14698373275) (lf 14698373275)) (node (lf 50033081278475) (lf 1004423672310235144) (lf 50033081278475) (lf 50033081278475)) (node (lf 1957999) (lf 801731996895559718) (lf 1957999) (lf 1957999)) (lf 3490139))) (node (node (node (lf 172037) (lf 878300893584719896) (lf 172037) (lf 172037)) (node (lf 129204361715851) (lf 7896125283639350624284) (lf 129204361715851) (lf 129204361715851)) (node (lf 48934106587207) (lf 122609640079442) (lf 48934106587207) (lf 48934106587207)) (node (lf 9150697582724241866934) (lf 1098976173398622258) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 112710479093893) (lf 963869287243235380) (lf 112710479093893) (lf 112710479093893)) (node (lf 93696104730989123407855638) (lf 1135043453861691432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733389981) (lf 6567707499954620760076) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056889) (lf 15570108504) (lf 1056889) (lf 1056889))) (node (node (lf 6641530511650192507012) (lf 119852807553040) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15369576645) (lf 8855365006862502707272) (lf 15369576645) (lf 15369576645)) (node (lf 16577781927) (lf 945832894810177548) (lf 16577781927) (lf 16577781927)) (lf 3506487)) (node (node (lf 10537312397) (lf 8855256894083166552088) (lf 10537312397) (lf 10537312397)) (node (lf 8634058124478159274122) (lf 14966489108) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 882796793678037030) (lf 1974385) (lf 1974385)) (lf 3309929))) (node (node (node (lf 10134560903) (lf 107212853018652) (lf 10134560903) (lf 10134560903)) (node (lf 11745452199) (lf 1116988373152940072) (lf 11745452199) (lf 11745452199)) (node (lf 5973401673) (lf 76974940848136) (lf 5973401673) (lf 5973401673)) (node (lf 16712122600) (lf 15570108472) (lf 16712122600) (lf 16712122600))) (node (node (lf 13892706443) (lf 927848738104918074) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136281) (lf 7600896326860307644468) (lf 66524279136281) (lf 66524279136281)) (node (lf 843877) (lf 93467883945996) (lf 843877) (lf 843877)) (node (lf 3408145) (lf 1099005860212736104) (lf 3408145) (lf 3408145))) (node (node (lf 1253401) (lf 1080973869248479248) (lf 1253401) (lf 1253401)) (node (lf 127008023109831) (lf 9298086866831360507980) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 7748398204264028389396) (lf 136905372803303) (lf 136905372803303)) (lf 3293509)) (node (node (lf 1237135) (lf 8043699234030272217112) (lf 1237135) (lf 1237135)) (node (lf 121509793849485) (lf 122606955462698) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577896691) (lf 1044928579018096682) (lf 16577896691) (lf 16577896691)) (lf 3277175))) (node (node (node (lf 79791760605869319544422404) (lf 98966985670696) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 63225878470707) (lf 1080963973643681832) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133398212635) (lf 93467615510536) (lf 51133398212635) (lf 51133398212635)) (node (lf 9298289549712696230074) (lf 7748542345840383574084) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570453523) (lf 1135020368882270286) (lf 5570453523) (lf 5570453523)) (node (lf 16845856939) (lf 9298077846437966217268) (lf 16845856939) (lf 16845856939)) (node (lf 1925315) (lf 909804095509299212) (lf 1925315) (lf 1925315)) (lf 3391773)) (node (node (lf 10268885140) (lf 8855139800492854706200) (lf 10268885140) (lf 10268885140)) (node (lf 57729259970569) (lf 9298276023513268551766) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 882786898073387028) (lf 7181262891) (lf 7181262891)) (lf 3195219)) (node (node (lf 1315106070263562244) (lf 9298239960631389061144) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1071978770998051014) (lf 1826872) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724918087124272316468) (lf 134151828045866) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3359103)))) (node (node (node (node (lf 1335435) (lf 112163272884240) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 8855247889082935050268) (lf 57727112241161) (lf 57727112241161)) (node (lf 16443400341) (lf 14966931530) (lf 16443400341) (lf 16443400341)) (node (lf 8121147447) (lf 882803390747803698) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476885643) (lf 918841538044854318) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864341) (lf 1135019264605519912) (lf 64325255864341) (lf 64325255864341)) (node (lf 8389369947) (lf 9127526408) (lf 8389369947) (lf 8389369947)) (node (lf 14093889000144529899582) (lf 13288276038) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 99516071190675) (lf 981868287690473488) (lf 99516071190675) (lf 99516071190675)) (node (lf 680003) (lf 8855355989767643299894) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 9002902897670079692812) (lf 1892455) (lf 1892455)) (lf 3326247)) (node (node (lf 51129237020685) (lf 7379508360984463310872) (lf 51129237020685) (lf 51129237020685)) (node (lf 120410416455883) (lf 1004400582834143244) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584210991) (lf 801732000385220646) (lf 7584210991) (lf 7584210991)) (lf 3440993))) (node (node (node (lf 10000343173) (lf 900809545872900120) (lf 10000343173) (lf 10000343173)) (node (lf 1053937981793255562) (lf 9298077833243826683932) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 48934106488855) (lf 122610311200856) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306077785) (lf 909834881834975288) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 112160656171146) (lf 1080971125033140276) (lf 112160656171146) (lf 112160656171146)) (node (lf 135801968418983) (lf 8043591159733843034158) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053652125) (lf 7748299120674179547148) (lf 139103053652125) (lf 139103053652125)) (node (lf 3219847) (lf 14764834908) (lf 3219847) (lf 3219847))) (node (node (lf 3691175955) (lf 810743593928343568) (lf 3691175955) (lf 3691175955)) (node (lf 8412634141899923931268) (lf 8855401035659521736776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642341) (lf 76973062422540) (lf 66528037642341) (lf 66528037642341)) (lf 3359035)) (node (node (lf 990878240020267148) (lf 7600896311467144855576) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 42336231399437) (lf 1099000914557960212) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200723052) (lf 134151559610406) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3375473))) (node (node (node (lf 13355835527) (lf 878300893853155356) (lf 13355835527) (lf 13355835527)) (node (lf 16040452263) (lf 918833285130780712) (lf 16040452263) (lf 16040452263)) (node (lf 48934106505241) (lf 6272559592575707807752) (lf 48934106505241) (lf 48934106505241)) (node (lf 8389615675) (lf 127550328864824) (lf 8389615675) (lf 8389615675))) (node (node (lf 927837190347636870) (lf 1135014320964337722) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 66524279021593) (lf 9297996781644673400884) (lf 66524279021593) (lf 66524279021593)) (node (lf 942187) (lf 8560054939110678544396) (lf 942187) (lf 942187)) (lf 3522833)) (node (node (lf 31337759285257) (lf 981896874993221648) (lf 31337759285257) (lf 31337759285257)) (node (lf 8486430125394151096454) (lf 9298122895628379537484) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388489) (lf 7231925398996240449556) (lf 132506789388489) (lf 132506789388489)) (lf 3260743)) (node (node (lf 2214830105) (lf 7896134288639582126104) (lf 2214830105) (lf 2214830105)) (node (lf 112713499443340) (lf 122607492333618) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577880275) (lf 882798991359115306) (lf 16577880275) (lf 16577880275)) (lf 3473785))) (node (node (node (lf 110511187370117) (lf 109964249595944) (lf 110511187370117) (lf 110511187370117)) (node (lf 133602945179827) (lf 963872580610506792) (lf 133602945179827) (lf 133602945179827)) (node (lf 12765696388745191309338) (lf 7305712368694143107080) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 14020102025499227619436) (lf 115461874925636) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14161191059) (lf 1135024766928781398) (lf 14161191059) (lf 14161191059)) (node (lf 1532085) (lf 9150512901047276126260) (lf 1532085) (lf 1532085)) (node (lf 1597603) (lf 990868890009927692) (lf 1597603) (lf 1597603)) (lf 3522845)) (node (node (lf 3959660571) (lf 810731499300388888) (lf 3959660571) (lf 3959660571)) (node (lf 110514274869385) (lf 122608700391487) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250155) (lf 9932996628) (lf 16846250155) (lf 16846250155)) (lf 3359063)) (node (node (lf 56628540153895) (lf 900805692213231644) (lf 56628540153895) (lf 56628540153895)) (node (lf 8781650092016033906830) (lf 134155384815672) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114419) (lf 93465736839210) (lf 16712114419) (lf 16712114419)) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p29871 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eb4270470b8f561382384c7a909c11c1e3d784e0839f1c240e747058e0e073a380c70b039d1bce38281ce8d8f1c040e741858de60612004c6c700111b1636280088d831b0400446bb8d76002237bc1e309a61e743f686f702fe06943f5865f0d021e6c3fc873f05320baa7fac3e507690b9e18882e685d70c4417542ed86220bb21cdc31d0735101e18f84069e0f130c7834fa583d63e927cac4c51f293ece0f68fb29fa307a47bd43b1864a0ec27b8c5e71ee13d2e1928f4a9e330c6478c4f3f86223cfa7acc3251eb13cce18d8f329e730c8479c4f0f86423c3a7a4c4c31e910ffe26383fe847707b411d423f83da08fa11ec1ed04790cfe190833e8923130c24843b7864a0eda1fcc4c707f10fde26383f687fb131c1fe421183d60842106c1eb0419084e0f58212848307b41204edf81363b7a141c1ef05050a1e0f7828688270c9c209420b83d6082a1b0c32306c11156262845488a713142294451898a1142145c1ef05150a160f78284851307bc144424383da090a1b1c32306c50d7e191835e86b70c8c1ad435d86460d721d9c32507650ed619283b4889b1314226444f898a113a24cc4c30931125626184948927130c24944978986125a7d7c3231fa13e7e0f68f9e89ff13fc7d74f17898a3c5a79bc1ef1e6d3fce01f8fa7026d3fc628b86189fdf05ac7f6c79f0ddb1f743764feb825205d2107c539041d1c0e38181ce9fd300e41984fe79f120cc27f2c0f31f6d3f8e28b85671fc313bc30c4fdf808e04da3c3c7a50f0d1cd63ee87349fbb01740ee4fd99fb217da7edc5f706623f663ab87d09faf03c47db4fd58dca1f427e9c05900ca0e2a7e8c0650a720d8a06cc0d901aa009a198c31906613f3e278801b1eb53f363158fcb828e0b1a7e4c17f03493f1e0f187a7034a1bfe3a686fe834702b47aa81a28b4f14bc2b545a58b4e16942804fc5828e0b0a7e1c79f0fb71f743ed4fc18a5e159a7dfc0591f7b00fc0404fbb84ae08f27dcc6a10d1d3ede18c8039022e3e241984fb5864e0c842174fb3864a16042804fb18086022a7d7c4f1003608427d6c1d902e53eae009801b01013ea67d18fa49f4f005c0404fa580b208427d1c5370a661ab2368c7990da11ece0f5852f04191c9e3d987269f43032c12a4f9f8b02028c1204ea38d5e17bc3404e718a0e1542694c5b10b5a1402693cd271d220dc47384d2786ee0dac7514cc1998205940b08cb8998333f40af8cc09a23349c6948d11077a350a694cd271a520eec68a4f9d86ee141c1984d298782349e6948d27078e34227cdcc751aa205846ea4f998d42195a5b4cb61093e2da27cbc6b10d013e560a484509f270f0c1df8e949f2307440ba43338a1a0cca3abc7990ead3e3e0e881788dcb1e643724f8d8b8a1ab27c5c2df0bed3e263ac86e78e961b9a7c3c4ed09de19da7c2c4e509ce19da772c5391dc93e0e24f898c9f03167c18a80cb04a53dfe3f587ed0f813df62cf858f0b7d3dee35c84d29ef3030c3564f778646131c26283628e5b1f943964f758442085c6d14f739ee63a1c2888ec49ee7142c2868e889ee3042420942b786260ada7b7c6cd0ea13db6017832e841f07ac032825f041d3dae74083c71d693da674083cb1a590ec604c83b09ecf1fe43934f658f3a3d8e3f686f69ec305240bc4f5f8d7216741f88f5d8b8219963d9876a8187199c3328500817f02fc00680c29eb707ac1074f5981320eca772c1eb1dc93d466908e871ea239d2690cd21077e0ef46994d219d560f2c6904f578a2e18242b34f558396039a7a9c18108fd3d461e283bd1a153d3e2cf85c09e9b167c0fd825487f7131c06e83fa9e9702641da4f498cda103c24a4f479e8e3a1c1e48d329e8f0f1c1e68d0a9e8b34bc75f83cb1d051e8e3d287a29e87010c07c80269e83051c0bc4f3f8cc6060c1754f3d8ce63cee2d286ac9e73011c19f4f378bce04241434f358a1207da799c52700a60d2a798c70f0d9b1f9c3664f2f880210a2796c66b0d593cae3bf87f90dd10cae18c832a8bf319ec2fc4f29849633f2793c03d01793c9618c83329e4702e40d681dc8fab1d4c3ddc7d50f753c861238dd49e3f010c0db80b89e3b18d40a982c68ecb1d943f2874e9e3705c40ee4f198a2200e41994f178c6a054c228411982323c5638986e38f7a1b8a789c1cf0f261fb43814f118c9e1ab2787c045067d3c3609e861d02da1934785c6f10f4a1f82784c64d0e661fe43ec4f078cd21252045c09701710226045800b01113c16192858101460eca781c09704ae08fa07dc13701f303ec07c81dc9e03112c31b43fb8b660fea77fc4c70b660ffa77ec063004d3b760f782a91db93bee0a381728e3f131c1fd46c98d921c7a77cc25704d91ece3fc87be8eb71f943b246bd8d7a1d6a391c7e50e451de60a481dc8e7b1b2439e46c38d861de235fc6bf0f651d7635f875c8e371f9c38d4ef78d6a192a38cc7e50e310016002800308093bd60f3806b1de7134c778c0eb1ddf1e8436dc7c70db53bb60a68151004d3bae0a7814b004d3ba60a28143004d3b9e06580e89dcb01941084ee389860e7c1fd4ee18e7e1fe43f44edf83d6098c11d4edd81fa17741434e4f93b6116c5ae4e3f9dba393c1e58e3e9dbb0f141df8e46993b0da41bb837319393b6e02e806103b90cb618c832c9db33b6469f83c91d993b661e583c71a75) (ReplayFast.packedGroup 6 0x1dfc3cd84d4a13b061c0c48026a1370fc41b685c0a133077415e82688e0b1b6c38250978f7e16fa84ac54700de4012849c12902ed05be26a8fed02dd1d963b28330a113167c065879b0f423d9c36d87c51f02422407350918c5a1ab2847c5a307dd42362f086aca117168c1295089849216fa843c551210b1afc38750838f461352840c409092a1a84228507f8196167c3e5507d8196039a83dc4ab0d66134a83cc17f0cbe0bb23bcc4c50ef141de093811d004d41d611682eca0e70cd41c750718f061112837c12902f541b60c6837aa0d740542df506983d201b4232906789aa3fb40b65065816e04c40df4fa18d723e847e85063815a408a830c7170eb1417e036846501d6416e77784d4a047032c11680e71f02336e7b386d499af3bac1644b1581a60fc2586c4ab0f1d2bd633a84988f1f078c0568fd10f1e2ba63d081cb0db6039a56ec45706862b0e3108141088929a62ce90229443010c05d49519ec61c0a461c6830feb1bfc3fa40ef962a0c2c07748c18496335a3b1c1830cc60bb2128ccdb049637fa077c8c1118603bc58a82510936288457a84a1161a19a4814905b0ec62ba4534895100de078c181826b15ba2b0c056817f019608b407586d51ece1cfc816d02d04a50946510895103c603bc58a8a69060609ac56e8ac3015a05fc065822d034e1bd437d8f670db6094410b80e095eb2c541858af5162a03bc51081e309520c0c1358add12a22b0c059817f019641760d38ffd01cd416e24d90598c061a3a82bc335070d41560c1847ea0a712ec817504f866a0f7a824c14705912c5658a80ef14d2413c1808add0cbe09ac4a88ac303d208b48228af5097641246e88223044208546f98c771b224146297904aa09f2c54510904112a141361cf83daa09701647ad504984763e7c05a83e0a08f0e7c24950458d66129c2c990439f42134a820c1e90d6612ac269879d0f423d8c36d80ad1eab3d540d3503f8a5e3d6a81dc13d02d940e60c68496a05716741f750278a720d82810c181094a2c4632e847e95ff1d2c3f940ef95fe0c2c077437b873e125a077ca2114d22c4457f902106062b740f9817f0d72078c4a880ad0f1e126c2508b0d0cd203bc574854700de03ac1bd903881df2c4456e817f12a202b43c784a1161a0c441b280ef20551e3e0f1902681df078c35c80cd0b3a039c36a86d70db61dac3638f630f420fc40d084d502b203bc21f846b022e1b9c3c75031825206fa57fca691622408458a903b06022b742c7865f0fd62b0c57f8ae90a8e16f43e487bf0dba1cfc4a881e900de03a407581cb048a0bb257fc6b112a2404c24f8b0d066a40c457f903d873e0fea818c1e9019a16742df87c90dba1dc407483f100ce0d041c350138d6240c47e847eb8cbe1fac2cf822d0f7e3d9c39f901304a540ee5888b150d62288425581e309a6163c818503995fe1b742ce87c90b8140de1cf9035832e19d424b45c39dd205e22dec5c30d2616f2819c1e309a5408657a8b110d7240cc58a902106162882810c1e30952408426950338d72163425390311fa22542818c79d0f421ef43e286830d2e16fa817c33507c940b634b82ec960f08b412947638b4a0cd41ed85c7074a1564280437b8d720e7c24b849103a61024583845709aa1e7c3d087630f8a0dec2e083410b2e0ffa815caff073e0fec13650298c261a3a813cfd1204b3d940d35023819a0fba810c79d1ec60c0c56e80b3203f05fc0d3501d8132030280dc1a71eca134a80cc59d06860fc280bcf630dd5405680584d4a027072c17650118e0e0212807c59d0b814036269900b8f461f22804c76b0da9401e2978fa4a00b03a4801c6df0b8140060d38fff81d63ff636d86fa9ff71b0c3aa4ff98cba11f27fbcf7f0d053eee0eb81789f5313447d0c6831f3b1ef43ce4f939fa23df677780e89de707a40588ef28e0f015402b81dc8d8b1b143834ef19de23f427b6c1cf0f591f2e07385bf0dbf1b7c3e54f478b520ff27a2c03d01723cee00a80809e4714447ed4f0d816a009a781c5a90b8d200e1a684529003033407447ff895613423fec7c50b7d1fee08485e70511068e0f081a28ff3010c79147f783d63ea23f6c4611e191fae3588f7c8bf3142c2fc47e79e8e3d123f2c3c51f251f760178f9c8ccf199c79d47c783d63eea3d2c3151f410cce18c83328f330c647b6479783da3c0a129c31504a50e7618e839c868f0c6c1a3434b86360d2a15cc3130571095618a825484a30c541284399863a0e6215dc31305750ad618982b485d30c44174432f86320cba3a6c0390659101618f840486930c6c1a447018e9a1c023a4c74d0e911ce63a687388e431d3439046df8e9a1b7a0e7c7a5039d1bf63d286fc8ee31e943b8474b8f4a1e5a36ec7a50db91bc63d286f0830b1d2c0c240098e96002238bc74b0e2d1b4e3a586d28d8b1e64362477b8f321dea3e2c7c70f891dbe3e3876e8e4b1f1c39247838fba1e0a3b1c7dd0ec51ef63f687ea8f271fb43c947698fda1da23a0c7ed0e811ea63fc87a88d8f1fe436347918ff21e423bfc7f90efd1dae3fc876a8e7f1fe439f47338ff21cca311c7bd0c451f3e3de87ce8f1b1ef43c6478b8fce1e2a384c7e50e111aee3f286ba8eeb1f943ba469f8ffe1a7a3ebc8030d3d1ebe3fd869e8f5b200434f47ab8ffa1a7a3d4c7f70d3d188e3eb862289c3)) (q (ReplayFast.packedGroup 6 0x3fc20951f9864e3dc28fbc2a103ed2e765d18faf173947d602d835c8d0b1acc342502780ca409a4bdcfc30c9525d64bd8974a3e7431c2a751f186e6141c8f7c645043a15424b2c46712c947b628291968ef71b943bd811708c210128f5c053040547a612b8f5a8737023c1e1839a98f7091463d51e78a5a0d7a8f2c65123c71a9c2e351e18cd212428efc5f30b1a152a8eec5810769476e1778288a3b3149488251318dce045a62ac63522611c6e019802d18a91b167fd8f2483ff1c6c38741fd83fa07fc36251d781ee175420351d582c201da7a5c3d71e95474e0af83771f6d4746007801d0179473e00a80bca39b3fec20251cb801e007406051c9888a0d041fe51c78c8217da1cdc46f0735471600e828aa387148c2a751c183ee418419751bf836e03028dec74f066146ee113802f0eb21d4436986bf00ee0b5c73851b98da601da8d1c23d234608ea8dbc04f00ed46d601b815f04423cc28d9c03b214b42940fb51b1809e057c03b51af8b02028c12145f9a2fa17e2842d0850a9d15de8d6810713a90e662bb8398a35b10d422c8e4ea107420c39b51ab86961014361875ea10f14248438f34a35312744f8496592ca116c491518f81e20a548c751a7806e0a6c0af918ea34b158c32851a389da005410951a1802a02ea8cfc221233b059403b4f4b89023d2a8cdc05b06c1466604885770735465e31f85f69fab04242f3828a867f0e0c020833e9f173f5408b472f8b9a03c48cb82790e5e1cb437287cd1f16045a8cbc2d305aa465608b8fd50bed464e1ba8330a323025c11d518f822e3c5479a518d806e045c78a81f6a3170da42918e70a31300ec8a351878a5a0d828c2c5d501ee10128c1c163022d46064d3849f135545fe2fb917d8f9e1c4a8bdc5cd0bed45e67779152a2ef04bc0bb517580b2082a8a5c46122954236188865f0f5117962f2908ca2e7197c34151719ada0a8472d516f8c06184c694508f81a6423a8b6c14902e945ae0e580e8a2d31e8c3a584d3038211fa870c49f0cba1acc0f190e120f543ce0f480cd21e613528b3c0cd0f0a1dfc3b7879b07e21a4c8a9516586e639c28b1c02d0442144c14e8f3180ee3cc40fb5161809a00bc03b8f6f06593bf60ee81031df9457e29d8388a2bb065c33a8494a2b7182432a50e38d66438a8acc17f22af197c17551558d66127c26950a783d2429a8a9c1e909a9454631081410571453e1169078a29b12ac0d3514b827a187422147af8e821eba8a4c9930b1e263a8a3c515066145167ce8684a2871f1437d4f43812e07b47a15141991a05846b8513f88c6119c22c844d139144f60f181810942409681284d0a12f078c84b4eb385ae3aca89dc2d70276187c15c512ba25639a43218ed6a25718fc3228e6aa24f449c89547878c3a44943f087a30f0e13540e18442a2733e7c0f68499013e064412084f7004d403e2a2900ea26f44dc89c8459168e127c5a75139945612ac5a1513788c6115c5b8849f16ed449e2329126a26b115c4c551338b1e1a12898c15308a9419e0f3906692f7127c4bd512f8cba410a896c1e702d944ae8948b4108ce2722894c45908b6273a893c46308ae27aa892c61d0c953ace09d911c9cf734443f28e7b07963aca083c4671c9d040e083810303b93ac67588d3f077e3a4a525c4a709521274525512388121132890d121094e12ac4b8512193ba12a44bd4ed99db23a3a88fcfcb028e0a940bb511d8d6e079c2339066a163036c2d490b0a23706341d28496a23312ec05b833d07c9445e7868feaa22b1ae42c7865d093e1a0a85fc23f0b5642fa889c5b301ba0ff286fc14121bd44460c190cd8e7e0bb282ac66320a91ca63318728a12f05fc33184a105da43340d347fd866a12e482644ad895a163435881e320f61ff4821456f8f52425a2b6c56d09c615ba7aac1e10dba1bf47aa510d815e4432887c0cd221b0784856510b9dde039a851c6b903d2428a090c121025a009a382c70501cd05660f480e90daa1b6c36387a102b21352884c03d0171441e20484509fff3ffc0d050f9a1f206441415105809a081287ccf3721f20a12881c57f0481440632e8682a1ff0a7c14c82b6a1fb43340d250fb8956129c51e50f98bca125287bc03f010543d60a582c2a1e70fbc878c76f0f41061e161862f0511048e0c38123037d43be1388f3ea1db09c417550eb8f9216fa874c0fd0505439e0a98452a1cb052422950e389a243867ce8680a0871acc82150dda1ba102435084949f030c9c19284928e5308b47c0872905d93c3625d81d1028a050c81890651e19437e31082b6a1bb10242498451074e3bb286dc79b09a543661d38195092d426e2ce86d50dba1dac3e4909aa1af005c09b50d5a02e0682869c6b103c2163c838c0ad0f951db6838876c8ee71c043b950d1892e074c38f50cf8fea069a866c6fd0e8d1ca63a08728918705fc32f88c3034d404e2c790128ffb1e8434b87fca197010c05c46f789561bda864c4091e2d431e35f8750a18b00fc3838026a1871c1c04050c19f3a134285fc5810e3d42f629a836086f719a41bd50bb866a0f7285ccee5071942de09490b5828e05da859c7830f3d42c61a883fca15f328c10c8c6ea15b039c36d87a120f542ae777907c8f271e4c3ce50a983ca01ac07450a7819a039a852d0610661428e2ce80cd0f9542861c883faa13f) (ReplayFast.packedGroup 6 0x2f0c0bc865702ca2e7432289cf07ba177460e8faf07160cd44ed84212352491260ec1d90d522f1c1648f77002e0a1a60ac4c5098e3f6a5cec29d07111b8611281f68d9b1b343704773806e045a3a9c75309931eec2ca43898a4a148c3b98c15178614ec7c58223176e00a45ce8c1d09ae137482d8389184e132421383dd1e621f343e987750e2e07dc001840708de108c922505b80760dcc85247739f162edc29285231786307432284d709ba107c20e83dd071200ec3b94f8b8a4a148c5e18c1d0c8a1aa429d865703b2131426184c70216058c0bb88511f1603cc0788c151ee23f6e5f18faf17813e2e0ec810b02ee148c2928c1d1786058c354853b0cae191426289eb08ae273c26189f109ae13742638fb707120cd48d69213093a132492283b108422e741ee80311f16465a60ac4c5098e2f347d78c149edb00f40434f3189ae13748e34b87898a131c5c78faf170d2f0e26284c717e63ebc5e14b9d898a131c5ce4f2f843208945c34ef1812e08fa727c04d1e61312e22c84671349312621b8b709873130c2638099076d309e26184c707aa0ec2612c36d06d23022611c1e91de1306e24e8b788b0b16142a54c118a4a148c60e4c0da18e39c2601c37322ca431c1974beb8b9617da014c02924522f725b6c4c5098e14942918b6c97bb092c1228bdc97a703f409b4bd1a18e0cc25bfc3770f312ce6292804d043e080a014c029176e092c0198425084630bc6068509048a2ce43ac871716fe2ff461786a91896194c320829d01dd2eee1bb91ba976b0c4c30f87a896ff0764354828d1e6a088c10c822517ae2f0c5c582a500b2095c163820a967348b460f477386e63f6a201c6bb08061c221e1c3df098100a605381d5184a00a45dd8bb5037e10cc1e18bbf185e1aa45dc86510c7e1dcc59c8b25066a2f2259cc37906da2e149178bb2964b12845184773898a130c5b88b6308ae0cd45a34029984a2f440148c1f164a0f0c61786a90ca230ac20e84c5167211bc5bf8773066a393c0948bc9894228f25bfc37906da2e4c9178c14967313142618b6316e20cd422b8772964b30946178a4197a62fac6224773898a130c5a38b41225212840948a308993131426385250a462f247d78c1088ef1dcc1f74475819a07a41cdd05b01d10e2626284c70a4a148c18ecbc51f5e3002047c341071100a65e88c25185e131435484c70ca20e6c6018c0f181218fc014808f178a11d4237831d180e0d941b68c19180213bc1ad4475978a076426286a90986240c2148f7117c20b2c59282b117e10c76292863f0a0a0c742378c07183229042e4870b0d7e09ce10c8550811f303c604863f0a0a0c7426284c3098e3ebc6008523011e11bc60383271ee230645f08a410b921c243e682970bed023e0ec84c50d52130c48184291ee2306427782c71f4900a66178c0f181218fc047831d16fe1aa432884c50986131c5c6802906f209cc5e28faf18020e2c59c8b4716820fac1f484cb099211dc23a843f087a3db2139cc0906f2303c31f8505098a130c292821f009a15443d887b50e321aec3e791d908520c9c7b88c1917c2172413985f687371aa4612865117a230bc60d839b17a7190431f8bfa87372f4c1cd4c1d898a131c5e78faf182d306e6178c1b0a4a148c1ee4c1b985e3114354865107362fae3228bfe97ab01640434bd38a0e1374292852307ba00d426284c7242a1d543e785f30cf62db65e98faf18350f7626284c717aa3ebc60e439b879200d42838319014e130c5f58c27188a48543a7875b07361c2452083dd16c5290626284c7072a2db4250845b148204a490f4c19898a130c8fd439b898a130c26f85c9073647ec61e4beb806a141c90a87550f9e2fac2144c0b81fa0a225f5c507098a130c1938f7101fe104c2e485f30bee19ec14b8bec97a3309461784c50986308c624850523562f446058c1918720c9c7b88beb187e17341b9863f052e3f6a60ccc23184a30bc62491ab1e5e2f466178c490a0a1aa420e8c390ca230fc31f8bd106f20db45cb922f18312f4692284c5098e491c21b8c191f5e48bc5e88b97009a087c2a887b70da2116c03b5247898a130c2638b7116822db419a839316b946ae9228001000600d40148c0b172e10749178c39187e30642e5843706da46aa922c4c5098e14942918bd11f5e3062612cc252487092c5de51d788de475a920c5dd01fa0aa41444c25883e109c12580a707c6131435484c3184a311c6218c3b181a0efc2378b5908b2195c5b14fa7801e3e9a91fc6470f571f6c3d5523d87ae0ec2083c157098a041a91dc46716d91b0636186c0a4733f0c32647ed85be1fb291bc03d011548d602d8f76a45f1314263922ea467285c2508af0a463486c214522f80b60dfc1ae522d877e3c92915c4f5082544c68988758a453130c2639227814616041db52258bba0a22911c0150171484e261921f0726484a90fc4c7243d488606780d10d75487e22c89e2a43b04cc4ba51818986460290dc4c5098647e290cc6a50d1d485e25089d6a42b0f24792521388b227c2908c21722c125d64ba84a1095627ca845c0d32115483e26284c316b2127c5af520d8d4a482e30a868ea413078c8ff84d2a40f1314261849f0956290a902cf8902251e2e3c58750a40706e405f52018d723f448ffd00b0b811ebe33187af21dd47f61c28086a3f7))) (q (q (ReplayFast.packedGroup 6 0x2dd293ac0610421476e15391daa4a702549295273837a0f6a938c301221149be2c78591166949b625a868ea4d72d9c22c8b5aa4d3116c59f5267832e0bf2932c0651eb5498e7b7807aa4c3163c2c88a9e92f717bc4bd84d4993b32ac64e8c94a4bf065c0c6830ea4bb0bc4144525b895e1024214513d88ce44f292cc4170899495e35785ef0c95495635b81e708ce1352911c00b2445494e0d880b8a48b010c9224083801a020a928c74f0d7a0d2a927c2f5048149360de84329fdf3fbc26a524b81fa0a1a924c1bd017d491e3208ed0a48b06dc09b801d017148e60818412a46b48e426a522d8702016c8f352219f8613527acc3d71eb1487e3d085bb8f8a16ea132c2650b69485604b80bc81070054041521382020a1a8feca9b0b262ad28fdc5cd1e4547ce02d835ea3e33e7c1ef51e9a3e60cba8ecc015047d300e2838c02a3a7141c8e9472f853e1cba0b7c1e702dd1e1e22c8786a0bf079482f51c78a0a471a8e6c0392459416e283905aa25f127c897518f806e463a8d3c227234d46d614d91b4a2671ac4899514d83c64532424c1e310912d062508b408dc31424370410d88b204328d4c037235146ee01a922ca36314948f8506589764192814c4b920513d3618a8f4ca35b1454195471b80761c6a88dc4b7223541ee0f1907a86f712d41bd506d896e41b23eec3190fb92dfe2838b7ea31701141ea901ca27f14448c9512989020ed2873c63521cd4386294852b0d59436e29791e8867f146419f4f0f8a323c3a763c4b31d8d429630f82b69d97134c87883f09d8f102484f4eaf9d5e3b2c2378ec6a13f063424a4fdd80c60d7279ac53106bd3c4e02f81dc87db03341f64c9199223c4c79a83711d093c4e7898c9299233f747898c909fbb3cd47374f7181e2046279ac37706d63a82789cca306d2326a623cfa3042205147ee4c3f8bca0a22424c4a109a1211e42388490a01176e22c85da91f7116c47d42a384e20a8a613c5ab0a012eae2c786b10b7d2e9e066859d07e12e5e050848907692e0e04b824097031a8c3474b7d8c2219625a0c1811391290e0f181a4945707a48aa49c983c6069a2edc6b72249173e2618a2d09562d22086c6b703ce427c8a5405198560144210810d0b9e2eac1258c468b9f30541b6810d00a2075424d85cf086e176c21381bf0d33198426284c3095212845ac4661898a130c51b849d1485176e21b849b098a075433085db084e06fa330c437098a130c19a84a11679176e19a8a2a8b9f0434028841b174e092c61d410d80a2106c60a8421185604342e78c288ba7127c4ee45cf884230b461384c5098610dc60f846f16b20f04619410d984e30b40868c2908de307a086c36d098a130c6148437066a2cf2028c53b00a22edc20f8c1506820e140868c148a9710dc2ea80f7239911063ba8404872f10dc8c2434585de2f6a086c6a90a76195c6128c2b098a2fdc3228b41086e30a2028cc050a0e305461283410a7600e419887590dce1c5c0288441070a152c90d839701e60d140868f3504462fe21cbc50700720cc43a886bf021630541a08fb7072e07c48c54397a436076435483968a9730540288c05184a141c2a58fb7052a2f922a5c0ed020e0e52220c051180a141c60a8c2508820d1c5f4444180a2301460a8c250a0e486c61b80f31f6e0a6c5fd439782ee44fa1cac0f301e22f9a1a3c0f121490d1608d811301da041c14d8bf882bb11f434c86c6820f131426180738bb6104a028cbcb00e630541a084c5098614ec0ab80510bb6104c007805923f90146615845b068a301460a810b184a141c01c83310ea21afc0ae874f0d7a0e241a3834b00a210ac18d84c5098614ec233854b0b3a1ae4269879b0f3a1dac3de83ef072a2cf45a08611020e2b8c25d810f14550e561a08384820f17ac262839507261c2433081070c123e5c5af4345821602a624d842a80e7301460a8c250a0e00e419887590e2e042c03980a9093610ac26284c3064e3dc41a28b9517d20a54370434582c605845c540a980e602a420b8c3f02c22e5a054c073021607640ba8c15068214ec1c58c05184a141c01c83310ea21afc3a787750d7a30ac0b08b9301e6079c1a083890d5244fc0b0845b0a962e4c5be8347080a167435c85cf0ba61ea486d4073821607640ba8c15068214ec1c58c05184a141c01c83310eb21b4c373874f098a1aa426184c71392272c4e391ad21c201cc0798c370cae44a2039c3450636044c91086bb03c606041cb8b8117062e5461b8073088202a43824b81887e10dc5c08f1308f5438608581d902ea130c4e584c5139200e419887590dce17ac20b85db082630fc07691290226182487089d0a35b042c26284c30936128421581130bb603b420951ab8bba186208cc037023207da8d4c29b03ed465e01e9164a3071c242b88c38a27b1adc89e516580b20202852c2951f6d3f6e00e800f01713e2e30486509eef0cd405e4f31805646c260ac4c5098e2f2c7d78c12863b1314263831c98230894284829b234e001c8da4b9d812e3c7a5b6c0f32305147e01e8084871314942918c150a3e14942918c11170e48d41c48bb717862e741ee924105de2db41238bd887131494291838905362f0a60ec413085d304629285231822305660a8bc3051e0e22608cc1106f2019c1c4828d0a46149428f81d9098a1aa426184c70a76) (ReplayFast.packedGroup 6 0x1b8601686e0a51719b496652658c6a4a2a88dc53924c9100e338911a863f0c7c2014efd86463bf23bdc0f30ef543767c090dca4f34cec94045338a6649e29a6c12f08654bf697e934ca6db2d142508a2e9793088c10a8dc096cf2f245b34da79cae08646d3536b9cb233e41e58e40a6d31adc268416983ce05a25e4c46713b123ee5e48b62909f4da447d884ea6d3119c22c8846a6c314a428c8568a03b23049b082451a65351e1eb901c99a7092c1238cd298f731ec6a35367843234c2750cea11cde0db47424ea186e60d9c75043c99d020f24696536580b63cd29b1c34d21cd45f68be85faa68f01649ab51c18a2a00ec8e04dffa68a4d1a128c2511bfd4d864608df4a01b1ae480685bea5374a6c4c8845913154a6e233929aa43f1ae490f84d284cb14cc132535f848e375a460c24711814d769ae8221042a31ca9aecc8d042e36ba6eccd03048a37628fdccab043231c2628c24b18a137fe6ff82451a7d0e6631f91fa812302441cc4db18442085c6d8535b952e116c4c35359905e116c4424ed78a123b5a9abc5331eb54d56299825f1eb54d4e2e58f22a6a336bc1238d8ca53b078c94e534f9912085c6d5534d9522116454552fd88c64bf29a5d34b18df0884637534b9b4e085c64350afa4c642ba637c21518dd4d267208c8706ee395a995d32b16654d1e548846713094d16231846513214aa62a4854716cd498e11282171b7538169548c7698a3091c6284c7b848a381262dcc7b18b5094612382508f331e640179262a68700e479153418a1e07da99fc24718e94cf61238dcca6771ae48ff5339849639a2835c6b90b2241aa99bd2810a8647fa99ac1810942290a999d13b2017402c2de53318d7241aa997c60b0ca94cb61cf83f8a657119c4e2532986460c841c5532786460c841c352cf821210ba2dac5310b694afe95f92ce92f71adc4bd5221894e134a2edc6b708b248842ed47d783a2075c0528ee88e930c4430f82d104e21f5c39c8749203742940e482ea9cfb12c43474e7b831a40c2688c1e920351f966888e7b0fca0f341e48e7ca03702bc254901a840b014c10247ff8d5e119c3ff532588c2042c0b553239cce10946b853218dce1ee298fce570c7e396a98ece5326373aec3208eb6a6331ef433e40e381c6134a91ac6b70c3a116491a52838d663b2a834c6b700da41a40e69282983b12bc60e4ea79d023ae41de8ea692cb055c4b2531781fe10a2985c7fb248210aa946cc9f2616394a82cc6a320b1430625590c091c7238c232884ea1f7079c9464c1ba1f62dac87d8c1aa4ef49dc233845913d14c562988362a62717741435311881a11421b8cc9f1d3e0dc475b4ae595d6127c572530f993e3a041b58e9ea61b327c74083771d6d4c2e0af8d7aa613439c89353078a620d6a982c13d02762c5a960d2c725812e063098b80a607025404981dca603011405c52ff8af608fa86fc27121bd4bf622b8aa8a5f7027c0ee4b75a5f62dd422b8b4aa5f7118c22c8b3ea5f30a747684605864e0c842144281850218128d0c00b23414bde1bb8c58a5eb12bc24852f3894e127c57846958bde1adc34a52f1864e457448252a189564a848a652ef8af608f2976c58f0b222bda975c45913654b3625992cca5d307ec8a84b1586862c5426a52e78a5215a258ad0f116290fc606983f0a5cb0b1c162814f1eb54b8e2058450a5c3074478352df88360e2a96ec33508654b6e1a6844ca5b3103c1cf8490a5af010c09b52d583d607bc16246958d2a1342969d08d0cbe1fa434052d18a52159a7f6d15902fe43f2613c5af184d05a67f68168a59f4b1c28052cd881e427a965ce611c860f2c67e46058d461a9c20586050bd14b26228844d02a20d7a963c327064611322f3c1ef064e179c28052c584fe0b1a961c5e7085d4b067768452a57f102c7ca52bd8816113295dc6b3094e133234ac79f0f3a1f6c3de864b0d2a3a8a94ed29d099d453e04d823e8feb3adc74083691d3d0fc60a083f08e8319740c086810fea0692381d14f02fe1d0438152b98cbe0ba295bc4bb07c9023e033808ea18343048b941a9816606a21f8c3430c420fc295ac735056d4ace72b8e4906d23902958c0f302314abe25381e70d09405e0c684b7092d059e80b8166a55b0bbc11e52ab8d6e1352954cdf306ee3772165c15305954a9e0ef86af0956119c342d0c10d094a967b29294a28b12ac8a2907aa5471a9c32847af86261eba7e3cfc709a54a867b284d0a53f1adc559529d9eca272294dc45b15513cae17f828b05591db6181830905110fc63b683f082db3cac0b65299816612a494a52978276429294ac1e3203d349e35b8d26a1ab043c86a52938c3a1112693c1e71a4d4a0635c84d4a2771ae426650d583be43540b55083a5021ba2693d13b08ce420a64ecd27193906a608781a8a523148c8434e3f80763c9267bc6170a3916d61a685b499e738fc6818cf3077a33da947c49b07b54a3623386b71e1705b4785864aa517054c1645289853a0a3c7165287807607da942c7db0c8d4a0e0f4846309aa038e77780e2a3d7149c8f54f099e124542940c73305714976082925ca4ff12ec818527da4be125a0d5c2ef055906a60d481c1035544ce20b8f169f3b12ac83d8f9d226549ee255907b1eca06aa37bc6b30ded49e693280650b663cd2738ce71218e0caa93bc9f508b6)) (q (ReplayFast.packedGroup 6 0x50fe64890af10fd3aa61de8ea890d3008400980b910d150f6012832100260c9c21584290c2204daa1dc65b09213516056910e99df33bc6a250d3864a0c9c8f048818b3a4cc2434cadd06420c941f187e51102239c43480cd04d623b42ce90d311e20c240f888b0a87303342ce90d2a86f1e8436d90a6a86b04cc30c533788c64cdaa19c323064e50c60a4844ea85f18a496351678c12181256ec5b3285d0d0e1a18add08ae459aa17c323064a03741ff542d8b520fdaa15c18d1f01336e8538cdb21153bfe06e8efea85348943fd81051e0d4d5631582c7058a07640a793550d5938e60bf81e30d6e1164424879f0f361e743ed873f1ec63cfc0d28291053244926c4cd891c720a6476a54278b1a4032a12c00f001a06d40cc542392fe119452e542188c6119c4cf502582fe12a40599024a83f078c7e3c4a11f8d410e25581e320853426019803b1a11466e29a862923354d962d49364a1bb12bc86e541d88ce04ec16b912ca83718ac8ad5419a81e263aa0bc60f0a391dde1fd8776a82b042478b4e4d877a3932a09c4b51e0d504614d91b2a62318a498846078d4e195a1d6c0d7075917f62fe86070a01491e9238ecea81f2acc16e8a66a81b282c233896aa817261c2338a9ca81306dc96b540789021302a02c467131d4a4e283852523d10eb61d6871ea36714548d9416d88c204f40b69292a80716a498a54018c52195a9ffc62908a143c60668457203243c47a753fd83c6128426953fb8a5e4fc29fcc22117214fde2c884a920194fd63c881cb08f94fce0f492aaa7e3051c93a4fe79fce0452165c635059530361bb8c0d16fd4f7673593dd1a09477e0b291b68ebb01343ae4d15884a357a3bbcd151f5d1d7610d919c8e1715f424383b48be715749c745858146160411f434b886e148c18d863f0b961ddc003834b0ebe1af43ae87cf0f621c2c2c285f28eef172c291850b086e18fc20287770eea1afc3e691dea7df18ac82453ed817240728d7c23b01ae46ba173c17f0f361e7439f8f63252a092417353eb8c121a3a9f4c4ef09ce15aa848c4c521214f9e2f2828aa7cb10cc894842ea32b172c0799194882306442088492a7c709747ad53a585e20a2a075c03f2749039607281c501d51c06189813b0e011e4e24e839308ff134c3c9847e9ebf03347af50c7a18e1f728ecc21b043e193278ac20d041613b48ec40d381a63c529f0c0a721454f7e8058fd0a7bb09246ed52fb8476026c97d53db8c56195a9ecc46509a947fe35c91ff1e9d4f5e35c90891e9d418e0f09062a6f74dec69a53d5a7aa03bc16f8a5ea7ab0b6416e8a9c9087210c420802684f303dc13c537b9d120f2c76253218d4e4d1c16452978b22164c5bd525789da13942b350a589e213a42b3501b89e613ac2b34de383da4dea68acf171dc9334e873911b24c91d2613e82c28e671464296837d0ad51cc66698de3048a34522a7c5250a9d1a1626284c706fa4f1a203cc1908510ad635986848547172c203413f85a209c432f86af0bde1ccc3f4867f027e1d0c12382e8827f17bc32f86af04e20b4439987e90cfe1a0430f87d90c92140c39882a324ae00dc39a82b5252e429410c8525027e1d242dc84ab08c6044c990854e8e671ccc39f901aa7a7446c06e939ea7a312ac0f190e2a79f18a422653cd8c1a17fc28053cb8b621ab2812c1e320494f261538f1ca78f14b41ad50d9896a4362776c1951dd94eae01e93aaa19f433c34053c588360f6a9e1d3b70a020eac24b53c18a5a466a9dfc62910053bb60c88026875f102495e9123089e1a8431881d11dda14041d78498a5eb0e9497a53bd8b524b9a9ddc44f089a075c35383fca773074c24c4af5832e2bd287ec22d21f94ede33686710a014ed6295862d0a014ece12b911aa763016c1bf8086a75f01041bf9374a75b026405e53ab8132009a9d4c09301321c7a9d3c22323514e9607f8026a20b18a47ca42798baa09e25ddc525009a1d3c5dd8719220942ce94090b3088946be97791af0e3d4e8e31586ac8fdb079403587eca3bb028c8ee539f80ca4e7a9d0c55d0aae140276dcedb042533be14b8ceea73f14e41af539d80e201bc48844538c62114a881c2f722054e6e27684e50ad54e662f28284a1fb05fc87e90788bbf178c2ef86ac88ab18b435685e308a94e5e2978210a72b17642eb86aca727078405681a6a5b319b496c507183c241c29c8c5630b8d2fee5fd81dc8f4b168c0fd87a4a71f189c3128500a71b0d04889538b8b3a16fa9c4c6290ca14e1e2b18656a52704f423092929e9f1ae48a94f4d869a444a393c5450d6a032c7a787271e994e1635a91530f3e1e843ed87c50c8e1a6c2e053839c220a5c731407b8c52114a03cc07b000201e29c0c59f019642529bfc5350d5906267c881be824f049c08e80d903ba062483b537d8a86299a9bdc1eb04d10d767cf826880e710cc039842a80bf017c1ae4f158b3e16fc3938254823708b408d4111806e07dc78a8110a6f3021402a805b07f94dde1ad836100be1c7a9bac05b01094dce35185c6818715642af80c2a66f1ad499b53718aba155c061411ba116423c3b8872a80a3014461741158236000c08a536f8a5a0e042b452098d72482299dc1cb07dd4b8e2a385bca32700ac8c942658af60992966c62d25c54b1631792c4a52f0b5c94b52bd8c5a4af289fc02f227d) (ReplayFast.packedGroup 6 0x17bc9ee82db110d20de25f8fcf1f8910ee22d884a810f000c14684fb004a0c94193843b010e0a1c1448af5102a23f4a0d83c2902b13ec146802505120bbc1918837084a205444c824519ea0a6c65d48999b9e0a6c6a94815886e2054193829b197e09146ab483789f60a34012828905de0c9c41b8899086e34e41228dfa91330c8c68f82451bd120de1918837053a33d41228dce906f10dc14e8815864e33ec1228dd2810f000c1918327010e2054212815d053a20da0aec323064e38c421b8e26810f000c21d8899084a021c0ae829d19c505764368321064a02cc0ae4087810e33c244ccfb50d1a23fc2f5886d051a126c0f186b3113212bc47c865d0302021c86748998d1a236a21dc43b00060a3424d84fb09d213dc27881bb096612f47da85eb1132205447f884711f21acc85a865d119e1a043f4873f21de0c0446c489989f600941808288902b0c8c1938815053620de70484371c1d10ee001828d09f613a40ab845d1f6a17ac346861908b610ea40ac323064e359421b8d6088bb00940098c908877000c146849b09f60094192832708760a1c144941b15ea23fc47c830110da043c0ef84418d661d0221dc003064210ec7038e210536345221dc003087621b40dd84bb096623a447c81e7097a23fc2208ce3053632da220c3cb225d10ee0ab828d004a004c0cd810f026e357416c8886810f092c043415d87be23a2043ce131c7a0a6c2128d6a8007126c41b8cd90376057421d82a5000633c41258e3c800720dc66c81bb0936057421d808709ee13c409784e909f6211c23382a506423394232851119d6172c2fb8f230f9a000c220408799b220dc0dd849b02ba10ec09782a5021650bc043845d10e2119c416445da85e0c8c1938c55102a370400d84f105fe0c2425f821308ba190c6d0821523652056a1783211c0e388432182ff06121176428890911ba077c7f640878642021c1b38e18810f0d94191812f00360c840098e1706ea021c63f443b804a004c09b94331171057627d8025064a0c9c22e82a510be0a2457a88bb11320604085881503c222d40d286f502ba1b1c21d8ce691330c5425f889899cf0c8c19380ad1a3505763c88437087e057222ec45d1a4a0c8c67584371c12389c01d864326a511766928323064a0c9c22e83671c4638946738e270a2a172c7ec91ba9a4b0c8419183271c3610dc70b4cd99f6a20de27d802509d21a342128e2f0c323494143828905de3364a1788b9086e0c8c6fc8cf51976058c85a88369bf30c8c122824b1bcd33661938df919b2091c69b4df9864e09141258df89c5f0a9c692c3211a4a3396672824b1c3d34966758d251c5e39e665b824b1ad538be07983670a2a3edc0b18dc199c6092c7094d2586420c8c1928e231c2e35846738e09007614548e68f8916d933ae1938ceb049638ba362c03b0a2a0eec36291d6992306ec09b487f897e008427b823f10fe0c8419282511e4e49cc8844c418ff205da56ec515250d27266ef82471d2524068bf928691ef18ac16248f3825e10ba473d4371e9d235e28a91ba916b033446b88b515ba226245fceb1117e39e41e28d0e91b70c9419384c115ea0c3a46bc0cb102922fe1de88be91871acc95048bf8796349243fc32106464c3c43f489f86420c941ef488d842e370243fcc9f264e394c110887e90e71a34215486f853a46ca434c2971e45209e2cf859d113e2b7447348258d421952102c5270409039e0f480e6903b158c1c2481983d2202688584d289ff07a480644bf95ba13fc4048819104e09ac40e8869117e20943e484be90d7151407744bf917e22d42ce802109ee004c5d584bf1191209624d882490d307c4009802109ee21a425fc305097e090405e901c90d32024446849b2026225240ec81d104f09ac184880909360c1c56e886b104e21ca414c6b5019a16742a29004904f21bc2ce8bab0f9220963d18fd0903b217c0f88856903313fc40c881c904304f422d9066903b09ac40480ad0336008400980b903c2126c56e8325064e207447980cd01ce1b5c7b19393203e060446d8af51201207640480ad03c2126c56e881d104223dc46f80cd02fe4172410c0ad03c21ac42c788c32872235a40ec327064a2bd440dc19b07870c8419283c29033066c010801309ee0c0c12093ec90173ff45a04809901209ac41348099012202c0f1849b0d72134c3ce8f630f7a206440d8327064a2bd441281810936272488a80b3105612e440f48198d72126c94a80b3103e203c25c882a901f163c8b94809901e0c1c43444ff89fe09ac56e8821104e207440c880f105220241908327085604bc434c1f1102920a635c859d02ae079c7d593290a7617043e487a309aa116ca1788229033429441488271032151440748199052209c35a881d15ba20842ce832106460c9c21493290bd6019c434882318aa50cc40c8eb3101121a6192832708b218747578c41247e50ec412481d903a006c274832109e2004c19180850ad2324227fc869061613faa1ac4fb09d20c84193842b286a10a227fc26b09f613a401084f706420c9c1808307048213fc30c8431036e04a4009802500360084190832507c61f9442188f111da4f542c78dd889ff13ec1808025060e0a24274801309ee50ac33b801b064213c4191935509fe09aca2080850ad250faa20c321064e10ac0948fab264d)))) (q (q (q (ReplayFast.packedGroup 6 0x50487f44f7832e229435984a103c61e9c2694197832e13da3b7c39f21a11d4e2d682688e8b18a4392d0e502923d840bb803f26e91a562338694849b060c33182ed049a1c943a247439276116449a47418072144439746f99352163c4d546f78372026451044db89b61d4a139c5250a1209ca198c039240a0cc2360c0410109149e98784fb8a4e13ec1b38c9a8c0b000c33786732741149e64984fb86de0dd473744f783de07b433a82fc89e3078c25480af01c513a62558682897f1444198447b9e42398223bc1e920fd0fc62d183f088bb01ac220d33f191910ee31582c88787032c4a89392864f07a49f980b121550c960eb83fe8647079c7f74321894238e2175cc5118b5090e0f493d6819f0b6416f80ee804b07a47be40218b462c5200dc7710e960e4c99d8b1080274c643ce400390fe00941908013064e000c00d9433085210ac01082ab026d0086001801b285e0c2ca1a401b8786090c010800309f613a4190832708b2006c43884290856042c09780ef0c32434c48193350df21cd425f88a909f600944488fcf019e23440a3876d0585033e16692e88037090c010800309f600941908325064e033c00d885710be12fc42d8fcf27de218c14382cd03f636b46cb8da51b521b146d140cf8786115c0018321064e033c1758429085617ac08583c511ca033c0018327064210a42f5842b02160f14250818114863d8c3ce82eb064610ec40e890688773f4441543c58942078c22042eb8006459a067c24300060f1417580cf0d661824978830e878b000c30240cf85d6182406742eb80360082067c3c30042000c1908325064e10ac08580cf15ea3e0424883c5248205f432d84ab1f9a232446f88d304e20504310889505d60b3495a8742819f078c1e1800306420c94482927b014e0f8c06788ea878b042c2f58325064e2bd47c08491248205f432d8fcd14861bd437e873f0fe61a0446488df21da234a1e1c2430042000c1908325064e21b4214842b0bd6042c09788b903c60f0c30488ff09561acc3a088f915ea23649208fed1f9a09c446743c3848621b401081e3064e000c190842b025e042c21484fb09d223f430c86b721a623e40c08fc6848700840018321064e04a4215402180060c8419384290786116c010943d0c1250ac429843b093e1acc32e85eb097e20cc1808681048620f21e1c003064e0c8421485eb09f613a427b84f1108e119c47e943d0c1250ac47f88f9093e1acc32e84bf11460c0434088d904871fa411691108043116422d88508007090c0018021002602e2121c1bd000503460e88176810f1e2c1964003810e033c001401b86420c9c4434003913e021c001826f0936009400d80210026116422d845711de210c4708fcd119a188406886090cb214ec2b188ed104e480440f40d186420c8c068881d11d9034647886b304de3f3446683130936209c06888eb0982197409487a91f6a1fa42f5858f0cf9034624d8321064a0c9c57a88d504e24b4c45885eb11e5033e1908323064e03440678243078a0f0c68640d186460c9c0688899077e34dc21b8d1c878710dc683424386420c8c19283271075033e1e583bd019d03461908323064e3a3421b8e72819f0c8c19283271a2e10dc6914087848650bca19808701a2009400d802100260f0c067884287870f0c23384bb10590f0e25d887081a30c8c9638325064e113c0e886a10932066c06883c2862f167490f40d1a866009400d80210026034425c884281a350bc25c80cf88ce23ba043c0030486149c19192c70d4e0c94193844f03ae0ffc0e886a10932021c1898139286650bc24d831706421b040ef8467120623d41c98d09019e1e543b7845c819f06047a9847b0d2e03dc8c284770efa033c06880088d830c5c190832510a2212c42286b703c606041c993fd1a121e6c3c886c708f6033c06880f70d824612293c323258e1a9c1928327089e075c1ff81d10d42126404383130c3650cca17849b0dee20b4428884b108a1adc25e839310a619748b487ad0b46149a37bc46706464b1c3538325064e113c0eb83ff03a21a8424c942f10e2240c47a881507261e6c3b5845da11e20da121c00309f613a4121845d11fa1bdc43681bb1f6a0c1c30c46f791fe1abc192832710362bd425788d911d205fc688882288bb000c12188ff093613ec27484f709e222d442381e71176117445c8fb50bd61bdc43684bb096623a447c8593225d1bde0f386b309360c94193810f0e8223e457a86f711b122ee25f88a306420c9c17f83070c222364436842f021643f245ac24306420c9c45a8887117122d61378fcd119e0c94193827111b22bd418083c28487008427b868d097e0c2418188b904860a5c14793dc91330c8c19283271d5a10dc74e48878c2223ca41dce77086e39b241bc4bf115120560f384bd22aa2422293c4bf1065021e1918327286650bc62a883b08ce2342001c321064e000c1468087285e50cc22e85270d1a10ba293c4fb09d20c841938619085d05763158654810f000c14684fb09d2021c31c815d1f6a1a3430c415d80061094043801b09e212fc40a821309f60a34012828706420c8c192832702ba190c6cb8e0719c6382c7048e0f00a6149c1b388d7086e49420aec4fb051a00941438e1502ba0b444674815851a004c0dd8025026e109427d883705121db440a82ef11fe) (ReplayFast.packedGroup 6 0x113a165c3d7249100460fe8010832f02b4856401191aa224c165819710ee1c0c0cb887709f221e4406802303de007c0f581ed0022066c05680b905fe21ec1168ccf198a0ac466848d5832e0c2443b42cb905e065c43b82cb0e070c1c42a42cb901a079416580230196065c43b831505fe1c0c43d48d39a0a0a5c67148d185423572456c66924d922263148654832f008c0f781ed03fa203406588ad045a21ec0cb8303060222244498855030212940f080ad20b9233e818812901a1233635c85c09197019c0bd48c98196226a462ce0d052a35b2461c409089d23067b193929017202c83e48bd908a05d245dc0631e2522e62b0855b0a0122d635c9032916702bc7aa48b18c1220b2457c4a71ef522b66e488ab851e3742454c84f037d229e43a81be863f0c7c8de48a581b6009a451c49f15192286204910709624b8244fd11b07f64e7a44ec18103c611fa44dc1e91f2518b622690e70c5a0a1a302c55d0c0a22140cc4899a2ba3d6457a401b8946167400d48978d621634880455583c64fda2a9c4a7284d135e2aa84d70aa517f601591d48a6314c49bf4003800617f22f9c0030be503ae00180ea912b000c9e6489180064eaa443c0032785221600193b6875f000c1d7488380064ed243fc0031dd921d6001909c90e3000c9b8486d80064e3a093c003024d218e0018cd68187000c061486180064e822e1c0030b851f5e00187d690bf000c613485d800645ba42dc003222d216600190768243000c090485780063d0a429c0031a5121460018f0c909f000c86245a580061692425c0031ef1211e0018eea908b000c77440278006009a280c0030a01210e251859d0b1a1ac432e801b0fe619f241ec1f11077312c07745e38bc6120c209481780063c442bf93cc902718a4279c6110ca907f6279883d0046007c0f6801105fe0c1c27c80b903fa07ec40b88cb10c208b4056821519a107f600f801109e60c1c05c81eb03da07f4402c24704963312279c83d0046093c0f7801f03d607b40088fc504da210c0fd880509e60c0405c81f1102621740568cc5048e332a402c02303f600640f581ed00220b9411681f1100a363441d82d5010a158c077484383e222b2402c02303d607b40fd81f1100a364c1118d8c907b00640088081107707ac0f6935d048e20ec10b822126a120ee0f581ed18ea085463641fd83da07f40f581ed107336541228cca906f20dc41c82d9115920de16982cd1069206e0f1881a9067078c461483183ce4f6210dc21b177520b63348e7c87e3115c1f8482b820a4e92413c509274d1d260a58748904712bc96c481f812e440a1d6c5ab07590366001824f0046036240ecc1d0865038e0f480e290371acc86048158d664aba010c45700411ffe35991448f0f1adc3c341df83be1ffa408c24718f1203e2868594900b008c11688ae8e53060c39442cb83de07ac09d813d10f20b2c4424795816216443e544778d7211da3c5c4a11ea513f60f781eb11ed13e60f781eb1f8913ce0f888ae89d707bc0f582cb09fa13ac27c84f31f8a23dc4274739829201ea27bc6090cb109d635c859d2006429a011c4f7101a13dc01181f511060334135888b0d72167413a830b003e07b400880b910aa230483842759116220c44982750b1e4f8227bc02304d613da37fcebf048e37c233fd367199113de33f84f68d070cd41c2467f803e07b4008867f06164fb233fc02303ea007c0f68011203a029c05c830703e2204c46288b30b1e428a27bc01f03da004480e80b9060e07c445e42779b5e0864734427583da4072117ccc7042e314a0fec2151bb107d606e85b31bc507ce24d902e834f12ec09992dc82cf158c781402390ea07cc4188023113604ec0d384f7113a07ac16981f503e2225c18483071156216430886ff1b62042c255816683eb008c0fa889a804707cc41881ef03d60b2c450813d09ee227401181ed002223dc16288a70c3611840fe88ab06160c2442c8137112e05fc08782dd21aa09146a841fd83e620c44538461027a1abc0f98831034e204443a81e500d60b7c78541f383de07ac0f98fc5113507ce0d384f7113a007c0f5801103fa1a0c44b8309060e22ac42c822f22b2204405c80ad10ea07cc1588611199908be27b889d0d06225c183885902fe0c2445587470dfa08bc40842318d62163c33f422f815a45320fec87503eb229c16a81f389ee227440281ef003e07ac0f68011102207c444b830710b202e40568cc719a2338c118822f04ee09d40fa81f303f9069e39c81a7060e21620d3c1a711560c2439cc8970d0707c443a41a7833607bc00c801f03d600440d38683106223dc44d8875102202e404082d3015a01ac62946ff83de07ac47b82ad1136225c1678271021e3572341c6790bd61a0a375c6b1101d1a0e27b819b061e07bc34141a78bd607bc45385ef112e069c4188683825e0ab20d3c4ab10ea077c45386af09ee22740f781eb05be069c341889b05962284156813d26491a0e27b889d114e1abc0ef81a70dfe50720d3c65f02fe1ba4375873f1ec61ef483c81a704921a0a0b3c1df02ce3f2237fc06b102113de17f8897060622ac1808859032e229439c85eb0bde229c37f84f68e730c0c45586b3060221640f18197114a19742528181219e02b440846ff8e721bfc0f781eb11ee195444d861b0c520bfc4508897266a)) (q (ReplayFast.packedGroup 6 0x10a4215819d07721af43a7800518120cac364c50d1885001635e874f0ebe1b0c35481d903f20b2476e8341033a0ee4364869917c22f9c195832d09b20012364c7610d920ac435dc21504091a968fc8edd08511986029819d066a4a3c9148bd7048e2ff22e7c52d06c5014e5fb86a903b22d1c16480530d762d5c2e786610caa18445b1466180a62d5c2e786bb02161aa40ec8b470592126c2629127025e2d8c9f486a5080d173e56e8b4700a61aec58b86a903b2067424d84c50b9e456c893812d025205e43308427010a0f9400a90ca8b9f130c2e781291396127c4e84b578d76014c35481d9168e0b2456e84c3178e08545b286550c222d5c76e8be3051e456c5724b65898a4bf25abc6a903b20b2432a8611083e109c5b24b178d52076416484c502ae449c32a915b0c22107c2138edd162e2d8c5ab8215178d2c5e26284c315ca0b3c22d8b168d77014c0ec81770d76058c0b2808917091aee02986a9098a07640bb912722b61954308918106370a6c5db4053968e2b7460b8bcf1722310c5dc829b006e0854029831b098a130c28793410e1a1c5438c86e5040a0ac45f491f9186e03cc08c81170d76066c0cf88ef011a44245d44b9182162d1c5e78add182e1aa40ec82c9033a0ee410a8b69188a0a7428988ff0d4a30225b1c41f084e3b745b14b7f8d5213ca5b9c1db03b207545fd8b69884e3b745b04b659dba2d5e35481d9059206741dc8b6318022d5c5f14b63898a0d9c5e28be1180e0ac4147843715992d860ce83b918122d5c5f44b598a2a0a6c47f4b578a2a0a3c47f48ef83b607640ea88ee968f14bc56e8b5716b22d1c6094b598936076426286a9098601647d282c7010a47e4020803f08552d5e59585a70d521954308915b15ba06740ed81d903aa130c2e78ae520ca2d640bb8bd518262d5c5fd829b17712d660ce81d520ca2cac2d38b5902522f52595c51716552d6656e8c13168e067424d86a90caa456c21385cf036e0f925abcb4703b205e45fb8b9102ca4fe44c24b47962a30aa595c49b09ce14642034b258a5e15a258ac36f17212bd626284c3098e005400b8af1a4560eda56ec4c5098e4f1a54fc08d004d291e61284c5098e3024600837923ea2e32521cb25168d288624f8a0693bf00e47f349d7886e3cca4afc49b080e17240ce83b9188a1e1c60445cf8b9e128424f8a3292a309a413646a58d4a126c347819d066a257c5de841d1876310c21b89d712a1257e0ce83350d4a126c347895f177e311420e8951187a10dc4ebc49f098a130c59e8465240e04a44f3495f8cf630ac4a8c19d066a1314261895f16e612844788a4712a227b24afc19d066a130c22b8b4908b612844e88a3312a304a45db490988c611645a14907833a126c34283da920b119c2fb4903898a130c5f691f9187523fe71f906115b923f624d842c91f3150c2a38a0a91e72e245bf8be091e3116c2328b4291df2fec5ca815f177123ae56e851520c238fa472c1f91e5d086e617805104362dfa2dfc59d0d7229a433285be8f9703342ce858f0f951e1e2888fd91c7d1a665f3843717c50f361108076833b0f3424d86a50986067447788eb0d3223c447c88e50f0e1a3c2f5860911e62d8a3c3c3cd11de23e447284a10f0d23e647788eb09364832478d21712e111be20f8c2108de30da477c8ef079a130c18587aa91df0c1c18581f111dd23861358a108647013460a419d833a0c8a355c03d239e02120cec49b03aa04a4818819d09361aac0ec84c5098605d48e88073067e171a3d5ca9f093e2a621d8c01501090c8e19183b08f0f07c4500432389860f34250819b11e2126c352920b11ca07c454c419d879a130c0ce810b0646066c475869909422d843c380ad12bd1e1e0f186a90986456c5b1845925021e747b181a102fe0c0c595432386460ec2330c49b2431174e6048be9186e1b146104323879a130c26385d306462d4c24f830b16ad174e1e684c306162da2191c5d3033a042c1e684c30b3a1ae4185920f08e204cc22d81e711de0c8c99882d924c1174e094819c864704f419144718ba6275a1d8c3cd0d5223ac330915b147a1164615419d879a126c35281d5033a06fc47088eb076228ec2ce86b90d1e130c1e68a390d3223ac2f586150c12239451e84590c3a23d43c385db224a11c40e387aa91eb0b6c50048f383ce0b742ed43b1833a0ec40cf8ba491d70f3426188e991e228fc24f8a38876306749218b9a833b2edc24d819d11d6486c47983b109860f3424d819d11d6483c5b4845b11d207640bb89dc91e723bc26183cd11e223cc24f8307147123ce1838a3e91e312842558b6491df0f3426188eda5e62bda475c6a50d1e041c18591ca87630a545f4419d833a130c26383b1183d067661483cd098611bc5b0819d16ca23a62c78c32833b130c1e684c516b2126c352868f0bd618543048af116c60c2c51c819d0bb60b6c54c48e5879a130c91948e1879a130c2638b53094228d2203c4070865237e26284c308de312246ec04d009e305246dc00b239d236690d8be0879b0f3461983c1183d0f3626184c7076230cc1e68ba491af12e43048fb891ab180432a44e98d62163c274487b8d663e5c3f987a30999183e01e90c28c03183c300850090f321e44f1845913bd21e622d923a901b12e42bb470381ae036c090462d81fa502227cc62d029a) (ReplayFast.packedGroup 6 0x7e41648c2f043214248d4829b231a1c5407686e5020e0e542ee8038805700146178509033a0ee424d802b03e6088c0b9810b0536463c21888ff11b105ce0f9802b093613142618bb7040a0a74147817317dd08160028c2f03e6088c01586a90ca614240ce83b9098623fc607864101de04bc0998979094227c20f9c02b000a30bc284819d07722fc45ff8e3f0eaa1f3c0f98bdf052e173452085f683e7126c9184173a3f210a2046c2a50c5900ae5fb800500562edc617850904460a6c413918f231a1c4c07987cf186a19042fd867b120500ae0ce8335005648bc00286a90ca630bc2628a41011a03bc0978052811b00143548653083a042c0148c2f14820234078c29d186902360ce81db03b207545f98ba117f22fec1ea88df17e900ae00286a90ca600ac6178b8b17320a7432080ef011a04bc7d6408d800a13143548657224e2e52027c2991fad00ae0028c2f01e2089c0ce808d066a0d940158bb707120764354802d0a1205cc02781f9009a0b2403b91630da6303c3dc91ef16d1013e18e8051009e458c6074173800a30bc0788227011a0d941c4819d0772086c3ee8c0d22c21d64320817281e30674046833506ca001461783b917e21f74017822524221d640788bc282e70f74078c6d3236d0236002802b185e2edc046850900e6019c0ed81d9098a075426181791482449c4f88bfb188a127c14e917d0dc102360398067000a30bc0ec84c50d5201440fc821f02f20b248938b7280e70014354865680570014354802b0cae05ca015c10b00e6023490d8005185e06741b2833500562fc45ef8507068d00ae0ce833506ca042c039808d243600ac0338005185e0ee40f986cf0da61b8c3ac88f301e20a4408b41f3844e00ac03b8f31064505ce0858073011a486c0ec806702e600ac0028c2f03b613140ea912717d22fec0788291022e474c3728c090fa2106c62285cd238d02360ec806702e600140ce83b9098a1aa447e8bf90436301c19a8657224e30da039c10b000a1aa4046865700e502360028c2f0216100447e8051043e06741dc8365066a02348b08bf0811b001461780f3234d01ce0ec806702e61314029d1271855012e396827880731dcc0768395054e0a1a002c19d0772076426286a9098e014c1b283350cc2001401c80731f5e48b40f982c900960234102841f068a0e5c01d91ad0e9e1cb41e68b9317120b945c343cd844246745b9439798120c745c6821502ca00b403b43458d961b4c3968759235a0c745f08c0705cb0ac41478278846704cc865420580e607cc24d819d00a60cd42148af5120d023624d84c509861a92039c039000a19840ce8053066a0d941dc849b03b2131435484c3182e3004039804b011a47e42148edd059200ec8d680590eb22e3c369919e811b00140ce8053066a300433083650772076435482c7040901ce002866100e602341478be2811b01cc1468005033a014c19a8c01068a00e41b28b2b0772126c0ec84c50d52130c0f791f908523b7492085dd05920b948d6852f0e9e140439182ef0ae22f6404681790c5a09145d1408d8a5e00fc7ad8027049e02341194073800a0674029833518020d1401c866106ca2cac1dc849b03b2131435484c300e62f8c0f791f908523b7492085dd05920b948d691c10a5e1d3c11085010e463d6c5c790db0ae2093c01f8bd9153e08ca039c005033a014c19a8c010cc20d941dc81d90d5209bc1638072868b00e40028661033a014c19a836507720764354801701fa07cc1638c01040b2f8c1478073a38208541108bc7200e2e3a01cc0050cc20674029833506ca0ee424d84c5098601cc21580ed002e486c0f98c0117662f8c1488039182d07ce26284c70b9d0016330819d00a60cd424d81d9098a1aa4261800524360b1c0f9817700e6005c102834517622f840b18291072e0ac49cb8bc4868b0814262819d00a60cd424d84c303e601cc0768005243619841b283b9068a2ebc14d8038868b19841478344872f13144ce8b7f25d626e201cc163007244c43a64345840a13140ce8053066a126c26181f300e603b40ec86a9000a486c163866106ca0ee428a91c1042a08841968bad200e2e12196c1631f6d0816262819d00a60cd424d84c303e601cc00b80ed001e07640bb8005243619841b283b918122fa45dc829100720cb43ac86e7022e020447741f383e606740298335251d07ce0028c1909ea30e40ce81f300a500160ce8053066a0d941dc8005181246b43a7875b040a48a45ed82471885081624d8429085606741dc85d3184211bc92091990689001659580530936067419a842b08521984002820503d614bc0ec86a9072e0b1c2ee850101fa0d041c381eb033a0cd424d8059007e009c1d483da872f014c24d819d066a10ac2148661000a08141b28edd200e06741dc8397180e2f9c5c9828f044247021cbc3cd17c22e341cb8165009e088401691b90ef90f360ce83b9007646b43a787590eea1b4c1cb8b8902ca013c1e64205833a0cd41b283b903b21aa41648bcd178a3b748d6854b1781001624d819d066a10a4215834106ca0ee40ec86a903f20b2476e80051e661aec4eb8699180e0ac410a82050e3a1d5c195850d18751aee24d819d066a10ac21486a903b207e41648edd06ca0ee46048be905621b24195874f0e321aea364c19d066a1b2460440058936))) (q (q (ReplayFast.packedGroup 6 0x3eca383c88325810eae1d5867127720ffa380cfb307bd1b9e20492f48dc7060435884a522022bfc7fc46cb85de1fea364c011098a010c42c80ba8d8b05240bb46bb8a2a38fa356c0d904d11aa6030805d022d1a9602b869980aa0c8a1a3c515068d1a162888fe881f700fc07d466781ba3d1a330c09f022d194631586528c5b03342ce90948c1f49bc5988593169917de2898295006e45ec39787d30e2e46a2002c0051175179600290c28bbf00143074531800a14c22e9c0051151173e00288168ae300149cc40fb800a03ea2a5c0051881142e00292fa8a0b00149f344f3800a4f2a22ac00508a9131e0028c3e824f001409344c5800a4c0a261c0050bbd11be0029394880f001476d4405800a40421f5c00527450fa60028f1a87bb001462343cd800a43821dfc0051f190ef60028f2c872f00142f24395800a3bf21c9c00510ad040e002810287130014427434b800a42621a2c0050e0d0c8e00287f8863b0014333431b800a3e8a18bc0050fed0b96002884a83e7001478841dd800a3cf207cc00501f1076600286ac822f00140ee4107800a177c91c40e390da1952054c03d010101ce00288bb06bd013e002857b102d00c652588e88057190c79140298bba476a002cc2b005201cc21b8c29005201cc01883670056001461684170832486c61a8be5176e17340278461268500a60148c2f182a00c41b98031005608648d940298052131c9168c1280e702a40398c1f24520b945ee8ba4815300ac26286a9098e2be427984c5098e00ac57c81d922ee041a039c03106ce001461684c509860fac1f4807303e6038c08b8577101a12ec18d86b3015241ec3cd87a70e7e0c744f589e70cba0c5c0ec84c50d520b1c137827b22b2270218ec1e303b2131435484c308ce2dc40c0870116460b1c137827b22b22cb218dcb7708ce27b218bcbb51365045e08b80e38052019c0158005185a13140778aef0d6e252c25d80e3015a286a0f9c03106ce0fac039803106ce00ac0028c2d098a1aa45bf8ae315de12ec25c8a1b161219549c385eb1f3a2c1208bc1d922ed01ce018802b03b2131426183bf077a0e4c59e8b0300e62dc408b917713cd045e26284c300562c0c00286a903ce184432891a50a760c5c5b74073898a130c0148067000a1adc07189628063301418d8073186a30cc615850b006207cc614403180e6301461a85cb000a30b41ec8ba5005248bc609843708462edc0798031022e101218dcc05005248bc03984c50d520cfc6178651185630d46098c33063630a41b6863f0a0a10dc1a58b5c863707cc602420585fe08f20cec4ef09ce15a20b9c45915c5041e26284c710f102a64b98467148901ce0548c0480530014616802900e608145c6407380522e545fb8005185a0ca40398b990c8605cc20c810680e700ec0148bf7172a06740158005185a105c5c991470eb21b9c5b68072840b10840148b95033a0c6c5cc417380522e640ce8b930b9605ca0cec3650052076426286a902f22e54893819d0cad00a65fb8029185605941028c3517ee23748b1402998560014616841717ee0884016802b040a00a421091b30056301c18e8bb10d9e1b8c5b6431d8eba477c18e42e5800a30b426184c7247906761b282e482e72e3401d819c820f17ac083831b171a00ec5c2842f080205cc2e6804f08ce067218dc513005600146168423082a2e145c980370b9603cc08b8405086e2e3c5c38685185e0e2431f88e5210d045e07985cb00561df43ba86e70f9a241408b4107800a30b40ec84c50d520d940838b8d084605d4893865105cb2b7458a8b8e820f0ca41b3810685230604a0f427989ce159a113c3d91e1d087622d8ae284371164077420586ca0de41b78c2f15ba304a0f9c005082a30b20edc02d042e393a027c511009d07561c79126833b00ac5c68f23173105ce26284c3171247e45c9410786ca041c6178add171e0dd460040f1805a03c48a3410786ca0dcc52340f19ede014a054c005084230b2039c4251709014e016804d042e01da015c02b17ed014648e8459124500e600590d680570c6c0788029800a1094616400583b213143548005005600e4039802900a207e4164805317ee0b3c16c82dd1646116c5b94053807200a4213800500a230bc0ce83b900a62fc4284821911fd014e35481d9000a00a402881f9059200e40398c2f043a2dcc32282ab01dd00a6039802b02ae067424d84c500a62fdc0148429066a449c14e8c448053001401c805317ee0a3c146810b005200ac0ab921b01fe50245cf405397ee01cc0028c2f148203bc284802b02ae0e2424d81d9098a014c203895f09de1724962912706ca02a48f78bcb1fa60842054c005185e14240ce83b90f6e1ed43ab87cf0656471c607405380e600ac0ab819d098a0cd4029403980562edc5fb8163185500ae002819d03b6076426281d50d5200e4083810b00560cd432b8177224e2fea015c039000a30bc01580510432041c8c78bdf0216130c26291f90151041e01c86a903b20014015805103f20b246178509071206741dc8bb70052109c20f8edd17422fc45fc8bdf063238fc36285d50e9e460c5fa40398d520764002802b00a207e41648c2f04320e240ce83b900722edc03984271dba2d84322810701de0a3c5f0803b1805041e01584c30c2a04bc90e40398d520764002802b00a2) (ReplayFast.packedGroup 6 0x26b44dd845910352cce42f83fc913b2a1c59985451661225e51d85451479101e828840686630dd419846a5802a1a92373c4a1113914d629a8f008947128c44b45ab8ce21b9a1d5c5ab07551b26364848e8def0f5c37b4c3587024f020a6c14d26210f0e0f083c298671ad48074c2f819e503a616c3fb2235306e4ba82df1835179e78e82090bcd30ae0068f3a91fb0ee447e4c299ed23ae2613ce4d1cb1275600889d4984b0ab47ea842e813f026c04f83e8984310bc21984b30825307e5d29170891312241ef43b787be0edc60ec4af07c92f3e4758e80876300341d848e3905a12c420f849090c74b54431483f91c6119c231883e97532ea44ed48d58aae17cc46a44538292114a5c9c4f50afe2eb40ec49d58b4a2e4a2f1c5e30865004e359801309a527164e2845708ca27524e2cbcf1389306639c8149245a05e21add39f0a5a49941ad4a9f953e076260bc043237d30563548f5a9827157c280434f869e221a607c66903b122368fd822511192dbea0185c682571a845b7411f8256047c0134c09854a302a603c72f24ba3f12602c5dd0b49300e30385c698033dd46424bff9cbe08946444bfb844208546384b8197022fea5fec31b04192fee82c85a48c6f13b427a863703b92fe6298800497ef4d942e34193832628cc2508b48940f12742548a0697eb4ea41b14431891a10c25f9d3a917152fc63598fa897df2aac22d899291bf0d1446f4bed9ec24bf2597c38d2611115659784591665114e22a84530a012fa602093b0971b05345c6406380c605241b1410381f2040c2174be7a0e6502a5f1c03b0a4a2f8a5f2c2470496337a5f1c21911752f861238df297bf0a9c8d54489876e12241f24bcb97960db43e84b8b9716170a5eec3d51e1d2f6e19a857697b3091c6e84bd79bba2f561238e86979f116c5974bcd908a009c07c81769797092c68c43e19e72108c1f04bc797662f1611082ea978708846564bc1844232925dfc0ef08ce26825deccf91777092c72c43f194c6296452883f114c12ee64c2845b15152ede17781f305592ed6535899305ba2ada5d9cdd90496091c6684bb19e5239825d7c1490c6d178e2f1842e975b14ac31b4ba993ba26f409f89b0974b0a6c14e8d809747131478f4ba182c6059462f4b9f93ce3f2a516c1d702ed27ae51689ea9737027c9274b99a1ce401a5cac93b00da2a4247fc0ad11fd101e7a08f8f080d2e4e2c1850097230f342b44b8f813e09025c6c40d089d19be339866f11712e2e021817a97131ad43264b878a2e11bc30c44078a5e101a3bac77503b11b8e2c786e2970b163c8974b7f853a47025bbc6a70ca92dcea0a8f1c96e314b42294add83b2077456e4b6f8b06220a5b6ceb9194a0dd4743490786ea3902245c9070a150be617c848b28492cf62bf8b3c96d304043da46758cea499a5b2c08b012e0c0411d4b63807a494c2ef4b61962e0faa5abc4c501812d1e49782cf1219055600a8154967b0bdc11e4b2d87461c7a34ac1e70d29112e53e8a9311fe27fa1f9c44b07e6045a595c0ad143d001600283609647002c92986a884171aa4105468b8d16076258bc6a105e60b1a4b1c9631ae12c566568e9306ee3b3a57fd1cb25ad2bd68128a8295c70c6c10844f99e6e13e256ec66f0a012a7e84886310a01292e2558a1689e3072c278497b8c3e0b444bd4a479a7619146a04a4591de31ac0b18cac948344ac9234a2d998231340b18c5893e312e41f149eb9982314a1afc53106bd279e319862f0a0125961278023046a0bd4422811680a3259402849c190fe125a4b9c0451eed16c612780230b6216b444a92a28afb15f40ec416982d220c24b1c2951c25257e30082ac82ab00740aa490785ea045a225c0630895037e04d80de920b00d445d49039a7a4bdc68748ff82fe20ca47ecf051ea123ce04a80b891df05940af8d8491d331e40af8d5891cb4ea47d748758c823802423c21110ea211c08b45fd8d42194a0d9c1b3022d0cc60b0919306621d6400386d30bf9226604b85811f3e22641db48df82aa045a46ec2a12365236607e87b4918b142486391c29177141c8f448a9898a02f243cc875022d216607e80268acb060432e90ce850b4894142814b0ac9215e4228176909f5084077456588760b2429585649097144c01b91f6902f172c8bf480d910611323fcc629259105ce0b980ee81432254071409d814202741f4474d8c3e1d323facebb052e38a23e9c773151611944c5477388ae116c4c2448f8ee6123c19f83d90fa612bc00b801509761fd40cc47f7849632f23fac2f520391f4e1a287728fa334b43e6c24b1d711ed61cb82868c0b41249f7852b0ad5006600b8019002a155c30247a78f4e34741228de68f4f091c1258cd48e471714973454b8afa0eda247c3830ee6010428c87230ad64e6c9f4805700aa005419f83cd0112152c1f083b70cd2101492982f907c2123c33b4723870602243b9805702ee0e0c0448773002a0cfc28c84270252195488483e10e4640723bac885020d05ce23181728ee70e0c3604761918a0a6c1478d628ebf0a5414d8e108ebb332410a8cf8832712ac24f8a2c831f064c0c780268d9314641c193bd00824de2225c44b217902ee0218171098a1b2405d81ad06891d6e75087f48e9b07ec16a8f088e5f051c08b472d823e04ac06c47238b0207b4295886d27d2)) (q (ReplayFast.packedGroup 6 0x14bc9738ca9177229745478b7124ca4f3c5b48609083e2a4c6b2c58f12c52b761048e53075a08244308c8706f2395a430cca910c22b740f88d629953145c3918bfd83e62f66730824b048e33f440f8dd490c3218456ec0110aae17142e788f797b23962430c51725ce07cc29d865b08ca17ac6b24209875a2b741048da510c221c68578f9927b609ac5fe4861875a2b7410487f91b4a004428b855703e2267c4a28ac900d63014654888510e22b923fcc7f9215e181c7cc83eb1dca0dc23fccda50022145c2ab8dad0bb214040278bc303e24e74408420995ba1fe410493db10c22b22104c7f9075a2b7400885170c9e07c4564820904390a1628b92e7033a15a46d189cd03e614bc2c788f713a219ac14247f995ba1fe422fc86127b6195c314845e90c34f6c32b862913651fe61d68add0022145c3278da91ac6155c6d685d910c215f49a5889f0a4e341420d87f91b63115c23289a49b5b193c1df4d639ac6368a6d4c1f115b936965fd8221044632ac28b8b249b47145c2b4852f26b9358e23286090df12b761d685eb15ba00446b1893114ba26140f482cf14da4f6c28b8da30aae301443888a391462a4a602c51703e630149aa48a38cb6221445190e29b47145c29d85eb25ce06742b48a8f03e614bc32d88f71aba0a143358a929ac72b746b18d409a6f01b453386b91a6d358e56e83ad1b46181c7cc8da50cae0fac31489811316358c48681e90d6613543cf878315860d041b84d939b262eaa6d2c6091a4b4f6c32b8b470c520a6c6924da3875a004456e8d399a7224340f485170a7617fc30489930d6613543d086db0f8a36844c785570b4a173c128826b014e41f44be4da18b1e16f269cc517002217fc69c85a525cd34e60088d390aae173c1289245148a0a6c1238d589a7307cc32d86090bfe0b3c6d08ab5127a1ae469c4da18a2e15a4297853b0bd64f446ae8a77141223dc18082849a0f18ac28b92e7033a15a40ec852f1a0d365e3048a6a9b2b1e7499887bd1b271a5c1184d65931e35746b1c609132535762c782311efe16f2683c8f705e60a1256ec3ad2846004456e8bb9130a18a4167865714da145c1044add93720044a118465121a18244c98457131605342ff81e90c9e145c683855710c2169456e922513063c7432f8981208a09c44c385ab131a127c7154d078ad2263c296901322463e0a104c5ff029a334c78e92650412214c9128add0ad126e623284572802262a1d6c9b91ca60eb44dc8d071aaf37fc7318e611bfe092c67e92451ade0a840778a5d12fe41a44964d53a73a327a6a0c92d12fe01b464f49b9875a26e46a080cf1aa624444cf806f193d354e06782db195e273c03789229a830eb44dc8d4101de24b452e897f0d6e34e26a0c3ad137232bc5ca890d13224fcc3ce8f631a262ed4347830b0cd225ac4c68d3d815a2d02689c5ef1d752e5616e8b94995f0a746574c9b99362a4262ccc2f0b1e4be24dcd1271bfe213c68980cf059a0b6c4dc93091e3a054c78b926527a64b34365853324ba0d2a1d6c3ad1ca60eb4412868f1a7a35046a98945133e2bac0358c589aa74e746478c8b191a19ec23289aa9a8307c469ecd3b11122ee269dc46508ae22244c54d239112087263cc46508ae22244d24c59991e322c33d8c8c875b348c41286590d1e0eb469d8bc304422fec123824b18f2316412b90db00162d9269dc92d14d629744bf86b31a7301b469bd05f049632b21d6c8250d1e348c0f8865925f20a6c008882516ee19541f586250c52347c43083ad1a5326141678a6c875b2d1c692898b13020d0c4c483ad1af63c7c3e84d25859e01b453d8a730d6604f40b44d2396ee209469194230caa0fac3148ac908bf117c22b89a488bf117c1698acc9a472ddc412865507d618a44d98bb9226a117c1678a7293670b6416689af08ae26ca68fcd1f059e452268fca770b1e29ea68dc9b70b1e26ea564cac9133e0b4c52e4d17820a0a2268ad26123f9344e8938dff109e334c62ac0cf05b63152686c7b51e6e03f42164d099bfe341e0f8884e9a0b217c1fb4cf1885e12042194ceb9f3e0fea638c81d18e1121e1f283df090e152a673cd1304963a62672cd85052a38d2671c03d232e1ab2081c1031039337e1c1842e99b334c41258ec099af13b47d2875299ab246422d895c99a309a4667c5b32629305e8ee83fa836b06d408b44858866121421740c18182305c9264ccd807a30ac05e4b578d120f320aac0c102aa2d5a665c1b1022d331630881a68eef1ddc88d44e389c63f82660c0ef187a03bc52c82d712fd32fe89186a11d8d32ee9ea8986987b0b7c61e4c9b94ba0b744c24c9188b61ffc4b54c859222116c4a54c7f9352116c582421d843a267a638c42f08664f94240922a98bf4c4c082c1050202045a62dc0ef18b629742a28ae698b715249be489d913a4aa454d8543153912162428412876b15f41da4c55859a26e2626c0cf059e29e2625c6df2715312660f85dd0ec115f62bc857c988f214c9904c4588b6298a621c3eb15c531064c5898321be260261fc0fd259d30f616a899c987712a451948fda22623f261cd11b07091c0627684e509ea1c02319c633209530de27684e50ad12936961881c935b18cc31a89e707420d8a13cc4ef04f117a643685e88f0f17343c348f991f229342a48a0890370b5416f896f1366) (q (ReplayFast.packedGroup 6 0x269c14289a087570b4c22d8acc85cf0fac41b862511720b3416c89b705ce0c2c4b7891307561e3a173c2cd07d60b644db853b1376163c48981e927be44bc24d84a7136a26c4142c3a524f906d6010821d050a18240f882e713520a1401089ab075a181c7cc93db215e50046218c85133a07e44d2805d00c23f4c0f48b0d22a2106c4b68737036a427c3d19155134d0eb60f882e70df20a1401085610ab64d741d682b904e50eb637c89ab106a17fc050804f176609b46428b2310a607a4621912f110a269a173c2850c12116c0f882e7215e5004136894b04ae1172173c45b050a07c401085610ab60b9c15c827303fa0eb4050804f088201ac4a743ad83fa4d742ad85610b1e0284027844100d6254a173c64f18fe22dc58480a1009e163c2be8441176605846b88425084e06dc1ed8afe85731584275926519a63c745b98f170bce48942d6866f03e50a160f88021104a2ddc32c853b0ac2158c32a83eb0c3618a463f8285106a26744d2886d02820b9c48883ad057207e49a543ad8e6e1e8c7e883ab89361a3a173c9ab0df2244458693df12da127c25389a708062682142c6550c52314c64242739dca49d403d421da70e158c315816ba17242ba039c427071d00860b5849b00e608746ff802101de29744bf86b703ce13443d086db050a25fc52e8dff0ada316c1398caa804301cc10e8dff004205ac24d82e7195e2e544c8890d0d6e454c3d086db1a262ed4185896b015a4a740e580e685cf01cc10e80211aad087603981f1109e394c6a986f082d30884655402180e605ac24d821d1bfe00840778a5d12fe079c729936902d21e8436d8285925a09ac0368ee714a10086039821d1bfe0a140108e5282d337fc0b442859bfe1bc4729421d80e605ac10e86f103e2213c43893e90d1a3fc210ec07302d6394c893883f082e090c857856d27364fa47f885170b8a1a1c54f4073843a0a1403983ac82a312e452f4073850a01cc32c853b16ee209410e815102d6126c69d829b08be20bc0ec83eb0c3618a44c0898b02820b9c2f9890d03d20d0c26789890f3e1e6c3ce87830e7e3d8c2228443068210041d5898d21de4cd4299c98309f70c044b542e79302263c89d93331a3e0c0c185898312d609c4173445f80e6054410e82851a7632bc5bb882500da0fac5a3428580e608740f88c791aa501ce10e815102d6126c039828508be508c4bf81e709f624b403684cf04d61e8452886db1dcd13ee4bf8d371259117e0a8821d00e60a140b5849b08be13ec9ed8657130218a44c5890d03d2133c3cf878315860d042108c9c89f71a34692445f93720a1622f87f880e708741428073075b508c6a04073850a08740a88073002234e2039c5170c9e05ac008846508ae262c20b93ff279e07440eb852d00e615a444a85a907590a1628b864f043a05440b587f9002207c46b185571b5a1764280857d084213ec44f934a843b054414293db0c56087432a4285959234a416682d9135d087610e815102d617ac28b828510fa29744c282cf03ce29b46838557180a1a1c45142858bd608740a8816b093636941428011133e2b2460281e70cb61a1c8718aea843b054410e882516ee19541f58629159226cc5dc421d82a205ac10e828517722614167913314d90a160a8828502d50876564913304390a1600885170bd6126c16682d9135e245c1428557180a196c343888513a2272c35986810fe61e8c515427380da24b20a8c1511ca5080e731938307d60a841cb828701fa35ba0a8c151040634ec0a8816b10c210849a4420382a2080c4128b7703e236c4104c62903b1080e0a8816b10c242bc0f882731b6105461048bb90c5219541048bb90c52456c549814d14ba21f40b585ff082e109478b93cf27fe0a1c0eb81510a66080c6b28a8e8a671834296872323ce02841d6c57d0e3d082610481f11a4508260b58209215e07c410e8273882e090a104c64f16d207c44cf894500d60efc5b88c8c82d705ac1d682090f6e09cc68488711a820eb40b5820904e61edc6848871004305a4135853313220b444c08cd3131624349f987a10db607a435b897d20fa008412280ad131225ac18091af1bdd14ce5ca8c9e877b0bbc12841698bd605a4077897f18b6299c35b81e710624cdc3cf869b250905a62f58169151617ac16e8c2f189a18d493290e716e63c740f38533244a4a043ce87a10f7a1f146c983bd176905a60b48a8b9322263c2a19385121905a616e8c2f1552079c35c813d25021e743d087bd0f8a364c5da830b1416043c5ca816890e342bc6d2826b22360dc23dbc16b04e61bc664d80cf139e0b6c4cf427382d6342472942439e2e3b94226844f0a6e49d2104c16b27d20eb47f8851716ae15aa0b5cadd041232a40b58e530407195c3148871177105ae6548add041218e41d68d8d19122ffc72f8985151e079c03a8dab14ba3e64303865707d618a45368a8b260a45446218737002e1bc4989875f02d501d60168273009a14943d887b70e321b44101824300e936366548add1b1a50045dc4d8d99522b740f89401043932a656e8209075a193c6548b690aae00446c68bb914ba22540a681dd244a29f478e8a6d04e238326c6c1f1133e2514629c06b190d2da628b85690a5e2da46d183cd042f2dc41258247042e08bc40f8d8c96e31104125881f18a52da628b85690a5a) (ReplayFast.packedGroup 6 0x3992029c9911416079c839940b09523dec7b281a8809f056c0278991156e163c64681611ae239ac02980ff052e13d495e8e130b6a023412d8bb281a7012c15b929b04f2034c15c92651f82056c28b8151176a163c14e8ec485730ae44c882d113010ae616e8c4c856f03bc233897e81a7008402580d281ff39ac15082971ae2492c70940d381a603fc15acb571ead03fe069830b01fe502c0ad82038b2239620add405156503fe25c83350d1e10a496e80ff281204dc5d9800d2205054678e8b730ed9034e13c8fe3009e2acc55b858f1cd60a5c1508e131ae203f414482ef011a2eca027c467131e264c2f7804e80a72acc55b858f1cd60a5c1508e1311b235c2027c58f1cd5012e010804b0c0e4e44027804b01a6014c533897f0cb2195c3138d970b1e079c43b85eb056a2054255849f14be27f453284031129014e02586590c12014c027804b0cb217ac06993db1a3e0adc4c78993168e3d3c0f48d9480a7013c025865901a6008430480531cc1013e02580d3009e25fc22d940114c5013e02780210096181c9c8404f81a6012c32c8609009e183432c86090bd64f6ca0086571a3e4d640ad8bef1316186c436898f13021ac40a0831319220c044c1865f04e21fac2b7823112fa16743f787e913121cd439f80dd05760ba40fc822b0ea5014e8398d14809f012c32c85eb0c0e034c9ed940117de013c4c789811316163c64883010ae2260c1388e12809f012c32c940101a62fbc9ed845b154e163c7348c8d02c235c476e841f084e384c72e8e47230a3fec3ee404b81a6008429d85610ac6156c0278053040621dc4bf8a6703ce0544327804b05ca165c93c404b8ac605444bf856314ce29ac2c78cad02be291443b855b0c720ef415783ab05c2107c15c873b00963b221deca591dba38d41588dc3272e1ecc93a825704ba0054191825082a3209453386b9077a0c2c4fe868f0606296c8128150877b20945bb83eb14ce25fc31c836514d6163c7688cad148a144c01681f70e261f3c7688513236645ec7498e3508463432101c053009e008406982030c120084069804f00a6080c2f585630a76117c3278563056e4b541d5829b051e0ae21d5c64f25aa15842b186a326aa1774429826c8573156c0f985cf0cde0ae41238d592482372a15cca45248238d215bcd1f148a0a3c76e8e3484e738d4920808d0779080e2b1882516ee0fac10183030ae20a3c14e8e368407347c97c4053809e00842b180d3191200b402982030c72398c28981f70e261f3c13986790bf509ce5338a6b0b1e3982029c05304072f6473081f30496091c67e8dd5012e053612d92fe80a720945bb8202809f014c010855b0ac61584069804f10ee25fc533845b02ca298c31480a1029a19548ad84f5057229ac1398a59050e163c64182b118e5013e02980210ac614ec069804f061618244128b770caa0fac314815b11ae0adc4c7404f80a600842b185610a76034c1d585eb009e117e4c789930b1e35743ff865f0a65013e2ad856302ca116c22f82b9009e2a9a22fcd1f148a3b741478c82809f05949ac8bef0b1e291414788951906013c04682ea875720945bb865507d618a49ac8bef10da056c4c78da10f921f043d187bd20f644544b5898d0602100c4c18987094e1baa0adc2cf08b629ca029c0210ac6034c1b2815b00a625fc533860914d6163c64691b302c2391c2138d7080a7056c30480210ac6034c1d5898f02b6156c29d863906ca264c2c78c8d08be10d415c82731b5e014c367878d08d5117e2c785eb13163574648865f0602260a1d5c15b0c12116c0ad80210ab6158c06983ab11162a9c2ff8895029a0ae40278287176650247cd824712c50eae0ad80210ab6034c0da8893112a013c47b41b58b1e39620adc0210ac614ec069882516ee19541f5862902b625fc4c781b513260c2c46b82b792d6261c25488b50b22402a0dacda10f861f2439a87a3188241ec27d415b8caa18a40698c450042195406986290ac614ec0ad830b11ae4d6c22d8aa7140a164425485bd228606a20adcb77104a0fac0da815b0042195406986290c36158c29d8bef08b62a9c5398da10f861f2439a87a3056e41ec1388a05060229fa142c2971cb5034e01080d307563e641428bfe8757034c01083ab17f6158c1368257088b2f0c11088108757158c9a783ab0f66095c23d43ab82ba2ff410ec25f04d906d66478297054231f446c8c6081a7008410e81b50042034c7cc8285a7b6195c31390af1dca2b8c106838b002a095c4b98bc481a70a1430481f1036a00842b0855b050a193c06983ab135220dc29d89ab0df24d749cb927504e601746428b0d27be25b424d84a70142332c4d0857d21750eae16983ab159e09cc3048ad10b1e4d72069c1f1050a00842b084fd057231fc22286b90bfe18244d586f926ba07e422f81f310be214c4d180d31329117e27e855b0ac2196c44289a7093e3e846424445850a18240da816302ca07c40108285057231fc27e8561088a1a8c9aa85dd1172214c2bd82eb24ba0234173821518b9111615c84fd0ab615840f988850142013c17580a7190a116c6118b03093e2c22173c6a9207d0a1629d81b5004220945bb865507d61894314883711720b9c63f83ab050a0c2c4b681e311ae26842c884a9075b402c7bd428598fe14ec4d586f9190a4f7c24d849f094e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8455b858f20e6502c4578553191a1e7434b81610f7a35c427481518266282a029c0ff02b64a6c9a28dff0042014c4c881510c86069430a81b52816164476241b58c2a0a3419a84b9034e496c4b5898d094246cc74b41a59322190c0ad929b1326163c76289932036495c28b8567110614b422691230802263418386e312d5054602980ff02b64a6c9a28dff004205440d282032815069630a828d066a12e40d3925b12d606944c6415181fe014c0ad81b51325014e29d80ff02b64a6c9a28dff0042119c0f3805302ca058c0a882b72816164463585bd02661f2450587a309523dea15bc615051a0cd425c81a724b6282c55784a12366325a0a8c28d156e163c6358133141612ac65891b308463262029c46701fe406c92b815b25364d146ff802100a6054430a828d066a12e40d3925b14162abc0d2c4a123663912029d01b24ae2adc2c7805282bf4e2c3328ba682a3502c2c88053851a32340b08d712366391c28c805281ff00845be802102a203fc3b983210042054407f82b682a3263c308845b02bd03fe010830902a214ec07f802124c232940d2816527be261c253899282a303fc01081510756264c5868cc512d50eae0b2837d87720d9419a828d2382324a07fc02101fe1dcc15b83219026262a15bc46510262ee20d2c939121a24cc2c881e708b616f449a87c90c521e8c99788af127903fe01081a501fe0adc0588cf905cb0c1c05f40ff866a03fa15bd35b0c5239649978d14834b0544010415f91122a9a0a8c90d08b6204c49a40ff87720d94010828d00e74704720404f84d6012e66987b28043013c01081a501fe012c1c681511119012e07f81a500e6013c0258021121a26441c7826b12fa0c9c19a898681ff0694039804f0042057c07f82b717f60b6c1358911207e1adc85889a3044211d215bc1a51ca503fe0af81a500e6013c025802112fe03fc4bf82b90d6e243429d826b19a6262c30e93f30f3e1f6c14e864681ff1714730824b048e33f46ea924501fd0696027804b034a057c13582b705b630f4669883a856f4a6c15b8cd305710b865ed8386857707c419842739cae089464341a580e6013c0258021034a09cc9a581f1107a24444d08e5901a602c412389a31ba2336c12b899484e706949a58e59066a091c1c393b31ba1069694d890d01a6262472c824b048e336c135897c82bf01cc02580ef03e226420a8c26b223501ce039928d248a1f4207fcd6f012e0a843af8e63072e1b2c7f8897310e501ce027804b00e6033c94d82b7057203c61358cd281a7004485885a9069a0ff45c6838701ae0ce40134073990e05846b68e59248a092c67c404f809601cc077804f01a626a42a2802101e2330407f8151107605a20a8d36321ce268c1a08f5f122103fe07789a90d6a03fc5fd8fc10a2e2f0c37c859106162684456896d134e078c250818110921e747b181a5021612e496e40ff84f2495c66080ef1076190c66992651e2e179c28b8ec502a21be2078c04b00e603bc02780d31352151472b8e53009601cc069804f004220ec48880f102be0cd425c80ff0866184c0efcfc12695057e48889a9134216440588d03061602fa07fd34b04861034a048ef9176503c607789a90a8a1be44d5935d27be090c24f8409134d034e025807301de013c067808d88ce394a039c1f1009d014e20e837d1019013e0258021009e0234a0c805300e6034c18589fd12fe0d948d980ef0d6e0c0c346868914b640949ea8335192a3a3c749815f0942092c1238d7514ca343c6ef841f11c61ff444c40d3861627f44bf8365236603bc35b830314b640949ea84b9066a3a3c250882d14c901ce4bf9419176a03bc03989fd0b1e079c1b2830114b6197c8d98bf1094e4f5419a8e9280e7163c0f386b70956077c9538bf10f42190434b85ba80a7012c04682b9009e0084039899101a60c2c02980ff053603c207fccd30c6a499478e8b73244a19ac12f81d881e325ac4c8898b01e20c0c346828f1306359c1909429131903c63018613084e03fc14780f081ff03f43b640f186ca320470e80f11b3a3f041c7405386160a6c147829d060638dc0298d8681a72ed42c785ef1da20a6c14782731b0901ce046828f0042012c027807301a60b741858a0b021e03fc181868d248250a46c181a989422aba07fca0b1ace00e420f842506061a247198e350942092c1238aaf19da372c021913881a70c2c35c829d05ba282c1818a85204a4f5425c833508521fec1478e3680e72ed42c78c59195a23bc7f18072811b013c729405398162f4c13c8339071d013e025802125360adc02782b926c6439c864815b0682014c4c88989121a19147af404f80964a6c010804f26c6439c864834102b61ae40298989131a24342ce81e9019a3b2c24f84a113260c2c4b540538d72079c2338aa3155e24ec2ce80cd1d96127c2508ab70616282a027c04f01a6012c010815b00a60c2c046896b20e6502c254878f12190236025815b01a60adc01084671416043c839940b0b2212a499140538096056c02780d3056e4a6c01080531322264c4c0813f13060c044b584ad17cd014e2338ab70b1e39a464681611ae2109420f84271cce090c72384a71b5e1494606404f81a6012c15b929b0042056c35c804f0616014c233898112d6187c1818983225620b42c8898d281612843d784b90b72) (ReplayFast.packedGroup 6 0x2fc04583a913a9069602986590ac6195431487d30c4a2ddc41283eb0aba155c0108bc71f66069415681ab0516007403441a587c201e47a889c480f30f841ef406984d608ea029c05300f201a40ea81a5043a008410786150c224f248939277071e10845ed83350b220c1c8908ebe843b01e402990af1dca008410786110c2a01e4154838b224e090c5c6840905fe0c1c10e42a98c22106c12183bc83ab083c01082a9081a3c7403c8611084e0752206c07900a6083c85780211dca1844213841f0716103a170c2571e29083e03c8053041e42ba10ec48d002a0664354420f80f2196403480530042030418482ff060e10340d282ad043a0af413e84e9098a0b841c791272612334c86493d3041e06641a542e1898a07ac022802700ca2cba10ec21d1faa0b84121842f1036449c5ed8979095a27e2206c021060e014c034807901820a9426c8f1d224e2f14206838e89b30c1c17f830901823b945e2840d0716449c1218409164612361088f8715c50b862c7848c80f30084029806909b201e428b85670a5a14ac7e0827924ae15b4153935d058a087418482ff0b220f3433b912305c113ae1568fdb051501e6029806900f231ba246cd1b05aa27e210ec21d08ce0b4c593421d93ea0b544db40798042014c03484d909d6008410e830700423f0403c82ad24ae1e5c28c827906120bfc05f84fd04da0afc13e825d0696076440e8f85091a090a03cc1b700420a947e085190ada13f478f8f1d013201e2275c0c11789136626c806900a6008430884ea89fb488c9cb44fb96ee20941839223188513ae4128b7718de2c8c6214087810e11aa274cbc700a51366010805300d22f1c0608483a6ba08be10a82210496313a0efc611004101a6034827300a5045619a82e480d301a4010822f022a077c22fd25708830bfc5c143998a2e159a0efc097029a207c5db81f31706464415684f504b213ea08ac053073204549ae81df0a2e4b442b3852b042e07620efc053022a4d741cc827903be01a401082ad05fe10bc612810924ca49dc40e85910aed045610e802100d20e647e08517055a09e492b856d03be08bc08a8433085e110424182f30ced110601082ad187e10cc21781bd017e20741c3844903b10e660ef806900421844156882516ee0bfc21783eb1fa9077e029851903be014c9a5822f0a32014c0fe8069004214bc2b483990c220ab44128b770b060e5c45c4399860e462a101c8b901ff15ec2bf81f280d303fc02990af073201a401080c104062ecc22081b7081a4cf41ba838f139e27342a2935e873303fc104cb7d004103fe0108053045e06dc07f8209054a15b478f9223013201e478e830da72e4d2a15bc1b7017d03fe1178b9d073208bc0db8043056e008415582a50c7201a4029828d0882049407f845f0772136499e8375061913667358e130f0e391a22fc9070c1e396207fc5610ab603fc275439980420aac41282a500a614649a5852f09d215a2117c021045e014a186c9cd0b1e274215bc02105562ddc4128053061a4cbc1f58629045e010c46b8154845f2ecc0608071845e4d72034c053004201c4857806909b2080a034c05300e2080c010846516fa42bc233828d05560a940608115252e0e6422f824700d1030612b82ff167a468c9778edf03b20b042454071804201c4060925705fe0ada060c02100a601c406044fb87d61176082828a8183056c12589eb048e3e6c30881ab2322095c9a540718182014c038851703bd01c602980c100420454233820924ae01c427d82ff09fa2e0c22e44fd88ce082403889690b1e259a1cccb670b1e2daa104c51903bd0306010861101820e645bb8825022a116c233846500a6008403882091686163c59f44fb976608bc17f87c681830e6408a8053004204940998135054a030407f8133026a022c17f91f0845f092c11740ff8ac22ddc4128bb303fa03fc20c8d470b0613f207fc0ff07b503062338071026a156c2b0845b09d6030427d44fd8bd222e227dc2ff0caa3e7c3148cf316b6163c5af40c1812e0302275cb77104a2ecc0fe80c10132160c050439996ee2094029802109d6156c1f5839889d714645c844e9a6aa156c0298021073304cc19a934b0f6608448d08257176501a663a8dd71b9a376c6e3806907311366125824713d63e6c04b825709a30bfc11d445f883a0cd4207c243224d103620e918b04861ddc1dec38d224d06960b2816303490eae12b804a874b012c121825708322ecc190c09907b50ade0ad824b048e27ac5c18f9a840739a41128c8c834b088c634415b948a450208ac309004101c6646807100d2045207fc33508520e1c1f28099004e0d541a880ff15e2103c45c41518bf613642fa41159cd60a347238f230b9a0a9470940ff89ea0e942c084131766351c2144079870e4d2c6168fae80a7008407f8dff02b6014c0a8899100f21854839940b0b2244aa03cc0ff02a22644029815b268a37fc010828d1326163c839940b094e44ac2f58f9d12d604cc0d2864527be32cc6c580790d9a04520d2d12b1cd232347338d710a7e10841988e4682a3014c07f815b253637fc0108467056e2adc0d2858f20e6502c101815114890ade94d8dff20e6502c101830d1415080e2c884a90aaa02cc45a859d0b3e1e745518a570ed20d3477f81b587220f420d2c1e708ce014c07f815b1bfe)) (q (ReplayFast.packedGroup 6 0x7da08acecf195a370c37080f183fe2ce2069c5eb270901ce02587d1009e01cc078856c80e7013c2b683650096008414680d304a201cc08a8bfb02b7094414682ff1f3e22fc8e08e930496343a08ad2cb1c864d3c8e040d38042012c02780d30ada0d94146845f060e02fc1dc8445022901a62d9806881a7495c220847a809f034c0ad8209009d056e02780110042158c2ab855d11aa171427a8611104a0fac107413585ae29ba027c04b0042013c060813504a1054e5ff822302d104d609a8021009e09ac183922326ae171a09ac021009e09ac1839223207d04ae75c82471bdd04568e089c8809f012c02787d080d30374134404f80d2012c0108307244602fc08a804523160f6447980b9009e22349b98f03092e0d7c1b889ff1d6a1284546404f860e00442e2939b27d214649d48501079a2f645fd82ff06123e1c0278493083a4a3208ac021009601a408a83071ca62fec91180a70612171c2d48f35193a04964ff89311526443c5444115860e394c5fd80a70b8a0bfc18481150a4e112a08ad3e9244614b41b091e70ad649949d48517219613aa078c115004101a60108069022a034e02587d081870cd405f4069809600847298bfb0fa20c1c1b280bf07720a348e08e8080a70b4c590404b809606940108069253642bc02980c1178d014e029804b00d20694893929b215e0e3c4b98015071a500c472406980960694061806901a6090c0788bc71bfe4d1419a841d024a502a078c25719a60b82069c1a5009642bc010812b026601a406180531e06034c6ff833701e104ae02590af034a01a46ff833528164d140618125824a24340588cbd19b22ef46088c56824b27ac125815a81e3004413585c70b4a0a0497740d397660bac0b28309009d030e02581a500d2030c121841d00a6069402580690186090c078802108360ab417f8fd48187008485781151bfd01a601080690486012c0298011081633dc2d2804b0b8e014a034c04b034a42bc1c78dfe809f24344b589931a8a2622025c1a50042012c94d8069177a013c5e2807384ae436c00a84d080d301a428b80530022171423781a50096449c2ac8501004201cc06180d3022a0e1a069c01100ca3ebc88d80dd07f615f44d682c1199602fa061cee5272e0e1c00a897280e70694025804fa6964a6a025c04f0096014c2e280690a2e06940088dff273604d42d3935d042e2a7a027c053009e012c034851700a600442e2846f0ab22ef406980210c2a069480e822b1f660c1c135904f00e63d44399842708420ce41d7848302a600c40b2816318cd01ce9a5940a809701a428b81a5009637fc2d3934a8097014c13580690a2e014c00885c508de156428080d306ca008418380bf066a0e1c09281ab00960bfc8c8404b87ae105c24d85ab19a6012c05385170022030c2c1812b0ce6114409c81a700e6056c1238f9a83570f6c21584490af9069e9ae83d7042e160a061c615051a4d2c061890d131225ac8878992824b02fc21283212195030e0b281632366318a039c981121a25f44c1896b04fa2632034c073034a014c09280691bfe4e6c893826b1de2012c0ea4069824a014c0108069060e09ac7d881ab232101a602981a500e6049403485590abe17140088021034e140454f84c3072e030c3368243055a042c09981d5040a02fa0d3c053034a01cc09280690b8a004401084f5034e030c339867104d6012c669830709d602fc08581d5040b0df40b2899112d6264c4c68643078907569ae8221042a091c63640698ab2157c2e28011004208141cb850103aa025c5c9827b00d108161568133043a415c05f41d58042069c3398115044e0e1a0d3c1d50b0504960398125026b06946ff9127178e0eac241412580a60084092901d04d60812092c1250afe4072092c4f500a601cc0d28021077e049431a826b203a160409a81ab055a471411d413580a6413c03980d3077e18d42ac81a504d6083480e822b00420c1c2af8011026a120ca058f510e66108c1d78fb90062054c0b28ca082a724344be89890162336a092c4f525362eb409282ad057e120a092c051253604cc5e28581209e15dc7a880b1084610747dc8491183634ba039cbbd00a617140d28021024a01cc6ff9127034e0764119828b24ca439c0a98f1706b64f4c44f93a91e960c8c219428b85160ab41798c24851704cc911830c846737fc28c85a70465069e89380110d42220c31a85191bfe00840d381dd85fe30920d3c13324462b8c9a54073824a2ef402985c50022008414683650abe1564280839709860ab40998f1f017e02641dc8335070e1ddc10e8073153d04965de80530b8a069401084ed2736069c0ee81d9022a0e1c113812501e23092092c1a52736014c01085c5177a069c0ee81d9022a0e1c276822706aa0d94008828d024a04cc09a8027017e0e941dc8073846601ca13ec31303060f0a119c21726b9089e10e82ad184a09f42f1421d82663c7c9118bf4834f4e6c27a84e509da171401086a103aa275404b8973070e4ecc0d38449046610ba0d3d39b012e25cc27a802125362e4c6008749184e15dc40e81a72195075604c897309ea139427681d5059610ca0d2c0210c22014c32c85630caa18945bb882507d6008400888d50aba155c0d2820f83aa0ab4107858305de3f5461282270859083e1658bdd0865075609981351e3e) (ReplayFast.packedGroup 6 0xbec03c4115822a2804056893282b7056c19941bb894e004a0d3d3d51976268416d89da834b1adc23a4173865e136c45d415382a63154660415b8faa203a0aac4ab1441054e15c8cc081e324c405689fe81330b544d840798afe19da039ca8f0b1e2a4a031c31b1829013e99c8d00809b0a147064021804241bc03c826d009a013c32c86090042013402786071f763e3c7a08f9907ba09a40aa817a809f02640108179028a3d847a0817b00f23eec027810b002209b40398309060643a40788251176605cc0d2882d00c6282c559815b155d03c6008802102f205147dd804d009e02fc0a981a501e21fd407740f188f6290412380f0834b1a2442e8ae304d101ce03c804f034a01e404c80211ec20134027807304a22ecc0a986451a2a31ea039c07904da004401080730b662fca039c02102f6013c0268f61017e054c039830f05564c72039c04f0042029c02682ff263a05e40a28f6102f6138c2138363071601ca0a9d07325f9026601081ed01323eec0bd804f00f23d047b0817902720514136815302aa0c0c67541a594162acc49d8b0d156d054e0a98a0b156629e449d8aa303c602b45868313019a2adc382830302fe2a120a9c1530fa10556097812d12ca0c3a0a9c1ed021604bc096812112ca028c187815308b206920a9c66911c5026604b8b8a80f30134601802102f205147b08079009a013c5b7838d17da1f4203cc011004201e42d48bf280f300840bd8fbb02aa013403c906f0cae189c32c90cb013218340a94079804205ec094807880e73d840bc8bed1fba327403940798042488c053804d009e3d845b7838d17da0dc4039ca9112622a2435b9179214d013603c8073009a00847dd801104da3d040bc8145272e1d4c1348b770a5222520d2caa7140a056c55240c383da173a03cc07900e60134010817b0a763eec0278f8f02aa09b412d80c3000a069428c81a7060206ec7cf83e30fca149c54341a78a4e0ff44988a89151e27fc0568274834b067461b81ed0ad221b4279865505ee1a2420f82ab1f3e0692061c02100e605e4026826d04ae07b4061817a80f33d840104073804205ec0278fbb009a01e480e80211ec2029c010817b009e3eec02680790b8a00442ab855d0ac63e3c5c58005036e02649d480bf02a61954213807282a71a8431289d480f31714008855d0ac6054c0aa80ff0afe160403c83e111120fac7a8871f150e2a5c537893306862a520aac1ed0086025c422832280c711641688a72809b013403192d10a3200840bc81451ec215b41368ccf070d018e02680211e8205e40a2939700c63eec4a84063809a018c12d826c81f32cf40ec4063809a00840bd8179028a3eec1c98f4104f23d845d680f9009e076417b85050fa22ef40978155251205ca026c0211f7617147c78f6104d6018c00283fd1e824fa45d6804f25fa05ec07c804d04a211ec05381b71e3e02fc04c807325fa04bc3da8427034e06ae5488a6d05a229720d3c7f507e101ce1ed85270d160492031c04d0b8a00840bc855902f64074008814502424ea40398063070d0136010804d27d23d047b0826b175a2cf41df404d8abe156400885c50042013c7c78f411ec209ac5c9804d167a161477892ad0a020bfc1808303098611bc24c904f09822ef43e8874302e6069c54e82d114dd069e058803119dd05ce10d8a6282a7155c2f985cf0ca9013e02780211f1e3d040a98f9907ba42ba002c52d0009056e35c829082a700840bc81451e820c32027c15b009e00847b0817b02e6054a0adc04f0ada00840bd8f6104d6101c0ad8173825e07c40b9416b88320f92027c02102f20514027816b0c0e3e6462190ae82d700840bc81451e824e5c027856303fa09b40bd81790187156c2b0814503ae028409085ad00e308dc134404f809e00847a0816a809f00840bc81451e824e5c0bd81d7009e09b4061851925a209a41c9848300e1030e0108179028a3d049cb804f0185069633b830f0376124a061cf611e8205e40a2939702f609b40fe81d70242030c1c34155856a3f8a061c52d06c6333c1fd80a304d1013e0bc81451ec205ec13585590b8a4d740278363070e01cc117807080e706dc061404f83fa05e40eb871f0b0a2fcc5e3404d972608f2025c5b31dfe03741ae402180e600845be804b0fa2013428c8073009e06944128b9100e606945bb8825009a011401083070caa0fac314833502a906960ef807282b72fec9a7404d80420134060804b04a2008402680730c2213ea026c04b004201340d2888d02b6240c1258b14834b012c02780730c72013401086590c16069498681a6834b22346448e5f1cc236ac72185251a2a0ee4606404d8042012c0278e53009a2fec0ad8b6d051a1c6c287934104961c546878757034a3c92026c0210096013c729828d17f6013465681ab19290136010804f0096394c0d38365186e2fec146802d16da091c9a081d51bbe1c346da8ef117061c64026824f05de08041588e1c83ab0a345fd81ab834a23aa0d3cbfb051a069c6568c95034a47020d3c1a71d2636d42878247009a377c8da80971e3e35d20d3cbfb051a14548e083b9034a370c0ed82b711dd06961dc83091a2905a64f382c8822b02cc058892681e321d46fe407380e6012c01080f1018204aa078c04f04da093c010804b02a60a3408a850f193e36e475b802d01e2))) (q (q (ReplayFast.packedGroup 6 0x1ce1b4893103d22a4c1408073014e1364216915509a637fc546849b1cf5136632f8a91151e1e743de82310bde0c1c52e436992622a3c5498b0d09b101ce5498a8f00e61fac52940739526197c5478073113a16342538fa1126101ce49881e9151e2a4c03983c5225e2a2481e8a8c86370da43d342f1851e0a6c6b48d5f06d2358210bc94515ce285456990631571076e0568a2e80c71cec31582f103b6018c8ad830e83b7051c7e686a303b642d2031d3ef07d60c6c12f904b042e018a178c14727de3f341788b17022e0c6c02e41db96c2076a39dc14722ed1cde1b994108e6b211443c472d97522682293c20917990ad615a932a8777149c75583bb1d7d1c6e27a88d527d1099e889858504cd0f561ea93ac86af0d5c197471984ae2cf424580628e1b02b450440078a260a84003448f87fa123a37cd1b106e62f42371c0210ac60222370c3cd0cad1b7e152925c890312048ee421f86ee087c94946d18a8a2a4a367c28109a508161028d7e8d9b49543cf87db08ce1adc693861f23b23aca365d2ef01f115465d5858f0d623fda291c52306da1542360c3d9249118c61539224800f00dc425918d000e1c522f3c7130f9e1c5401b82a10b961dec5f5401f803e18c2245c1d3091516b606e85e680bb01749f140df80ba037a038c5ad00e101d610f807482e7140c0b940db90be036a0adc3c702b5035e83280d68d5f078c25480b3254a3dea34ac1cb1a211a2e09486c48d0f019c0bc4677845a425a2dcc3070b7119d607486df1199183630685610cb119c62568ec48cdf00b401b8c648cdb142428a8e848cd745e407346659e92221a330c0590109192e3ab918888bf129c61d405fa04e01a402f845e8c8f3d140104471829e0b0a1b8c471094e0dc218bc647216a00440bb817b0c0e19647cc807f108a09b432b83170c4e01c444a46478022191c0bb817b00fe21142ad90b524ea158413685ff0c61191e0bd8a2d0ab6158485a9007002201f403f8bcd0caa1894318826c8ad301fc2b44633802200f40ff92148b8712743d543f980220e242e1426787ee099c1fc448b83a2122a318c50110a601c21cdc0cb0d6e118c037839a8b9f3e643038c42846b075c2e7400d803a003411a86ac8c170e049ba45fb9e3e17d604983e88be7016428f411d823a3f6a0b0c16106ea277a2f4c03d24a6101217bc2f723a20a222f3c45f1dfd178e6c782471b6d173e01f81768b7707840568ffe8b730bfc0cc4127807e049c04044e383a6062c271412782e2049a2dacf3722ba43e22d7c6111049169e2a293848037006c875457f8d724054619457b80ce00822b2c4a91a85157e35c929e8aa74b5416285dd0a010ea688183a88a97275c67d453f96ee4b42299ccb5048e330a298c2d922590f261e48ed88a533a1c73a83c11d05149e1e38ea88a333dac75c44fd89fa12ac2508aab08122ac227eca05141a10240aa44fb9dde039227cc089004113ce4ac80ad14610d7e007801701090d5e1ab835e89e33b141258d3480f30e5c03c81d889d722b42a5868e89d3092c6de44e5858618cc7e544e3971e09a21b0c53106c106a60d48a0a89b73f0c5c444d991f227fc5188545145d13266758226895b091c6fb44a585d61cc41bb844889333f1482485e1180d112e24c84a7089512665258af685530aa407743a7895e0e9c1f144978cea0c3a246c7a704a20d9c398436b85d61cc41b587a68907235c8ad447b89820a4222fd02704d201a49834451908a04840bb444da3ea47cc3188f94889712a45114241a2ba3e7c1208671092111265f28c7a888b2f84760435d86ba23ea220c24719c110ce12c896486730ce4077442d8d66135220bd0e709f1104e69a82a11979103e22d8b0884c7098c077440d89e23442205c07d1179101e22c895c84270c6c10943f18d5e19f21f0c8ed25e6127458743dd894e12a4506426388b2252a04fc09f0241037e13180de87af075c396817684e709cc1108223194501de43686570ab60282003c6d1000e01da1d2c36907490f1635887ca87870b7434a435f845e4afa1a9c35f26350356318835280e3035403842678af6099a0f7c1ef10b10ef60f58846875f078482e43ab894a15921d2c22511890ae62cc859b0e110ac62d982b905610d461d28a4f093e292215cc35105710ea60a681d8874b12ac2508b788727305c0344387816224a2133c267229d0df6277862f25c90dc624e89f286c74c7498f835f8c861914761435d89521274524435b80d6419a1a9c35308990cce1999232867311645774333893a12a450e432f8e3e0fe42d7836086470164360432194161164502430d895224a217dc0d710be1c7a17bd25d037d0b8661f8a4c85af06bc1a242cb8a4a141c73842b981ae0ff215ac46308ca276a158c02701ae2cb2148c4290522104a155c88321c90aa622c8b0485234c5c219428b956e12ac50542858d6e192a140c6b70d661ae45bd40d781ae229213ec1050a0909ee0eb8b32848715142de4233831a124a117c6a10d4e2a7a113d1131dca01a210ec0691dca3bfa10dd0071dca0e1210bc1af1f21083e49d892f05a224b20cbc1e9032d08364f390488413026c3304205848e3552100c4c90e2107fe05b80b51089077e26290ca83b703f42634135953a04d44c3415b8cf6056a06dc71f1a0a036c1b041d580da07a47be883080f3) (ReplayFast.packedGroup 6 0xf5616a9234877b1c0c516439b853a19049484393813a04821c6c14724250e1e85a8a2d18bd063e03e807f031d0df61c380aa844f0e4c12b822686b7004422841a5976215ec6448e61002200f41238dd5012e48dc5ce81a480c34fec03081d121b600842ef8bb2869f177c0104315835e045a17ac7dd0e890bce0a4908085d31db429982451ab50b0e2fc884a8547170c54c84a7156109560ec82f3098d094e14084d4845301141ea41fb9fb6022c35641f9a77a0fda0f2c1e90ce9075e10a8d991b66352c3a08dbe830b201441c416d830a32e40b68d51012e07b42bd8c61007a44240d2d253068a17945168734830b092c6b8416d848e35c20b3d1090041054e1778b83012e13d411d8d168283173401d8868827b193c2be850080cb14e403283bc827708546dc40f5860e09ac07a9051004103d6371826b02a60c2c2e28b870022499407a90f506fa0b0c0e880210d9230ac1c48c2081eb0c043db84c681d73d2407585610ab6221a075c38f071a0cdc1a740e182fe08b481640ab83ae25c4075813b146e11840b3892b140201ac0a081e520761ba43bf914b08021bb43cf86ef0db605b41a0813d0c3a18e443381a526d23d1c333849b018a074c50880e1062a02ac37986b721f603d43f684730b960a8c29e854114721df43618f07030a138451f85a12119075e0b381d701d618e40fc853b03f63c0c0d241fb940207e429d806704e507e60b3826b142203ac35b81d7140204ec51b874d144a07e40338f4083f3059c07586b704d62844500813b146e075c3a68a250282187432687e30e421f6439f8f670fc21b7449580cb03d20384114824503e207e41298a171f8a1a5c17f826f05d2289a0ebc13b146e11640754167827628dc075845901d618e450088971476050409d8a370c3a2e243f087a30fea24aa0a0c167028228920b3c0eb05aa28020a0c0eb028225c450082db0e76285a0a0c7ef01d504ee495813b01d61f941cd8a288277050449580eb0c72280434e897108ce01ac0d2834d1e9a3d1c50881d70276289431a880282770b7c30f941d027607ec841414182821a744b84141947624ac07586391402225c0ac40eb947a050451280eb12e224ac05f816708b628dc314888908ca195c2ff86111452285c10182cf1765059e0b38a3b01d625c40a08a2502761ae450082d306b505060758a3d0c5605040108c2b1e8a0ea4128414181d625c40f38167147628f422d8465146e28a48738f1721924d8ca0d8341080228e451a8a3f006219742ce915525064fd43cd40eb82ce28ec49581e90d7228f443280eb0fba28dc12a8a35019a16740318021144a019c03f807d06260504310880111361b5424d876b0d8e1ea4534865b08f20e444e08a3884ab03ac51e816710ca09b406e85b300c6008403f807d179a09543508ae3001a132212ac6570caa145c1c0846f166503ae51e8a01125607a40b38a3b0d7228a49c0862d142228d488982f50c5203aa0b3ca3d125607a42988a35140215ec2d1897104d6018c5088a25019607ec0b38a290e8a28dc77384570daa1b6c7b387a104aa1a4c26a45a3947a14c451a81670af624ac0f48a2908ca168c26a842d0d2628fc1358a1101963b9c36a83031ece2c1c51345a38af624ac3d086db0ff203a2298c57b125607a451e88010daa3d9c50087a5144a14c403189708a6328f449581e910021b547b38a010f4a289431586d90dda03341358a110b46095484581f9045a49941648a27146e04e417f845b0a62285a3d2c92b0f4a23823fcc0cb11c11fd622c8f4e8fdf0b7c50047e594521f945148a3b0a8618e42b68e568fcb24ac1cd8a3b0fca23d450b439b83d209ac500839b14211f961848a3f0d6e24ac23191530f421f142a18da08d3b28040a4817703e21a723eec149277e3064a00469d825e285a2fac03f248a3c7c92985f487e72824501892703d2220217ac3fb00be028c1d48f9f05ea0fca26ec63f006e0a8442590870e2613743e791ec8d330d0477f44fb8f361e8439f86db22d60bb2075c01102923d847ca817700b60ec407544c389f64fca148c42909860a42335c6b70cd511a662b836f1a31020e04186cb0d3243da1a8c97508d20d42100c50f109619ec100445588aa115c2318b5c876b076444283b48baf00f47b68529a4a60d121ddc3bb0a510b061608116839317642eb83be82df1eac263801d047604120acc1e90d6e01ac23382df24f244740b7869d039a07240ac47d581de116450d4289809609b2080c5dd054e0c0c1448101248205dc2ee82a706060a24007925d0fa7179401047cb8d9200823e3c517172108ee12c823a8f6f3e9c01047b3857e14dc10880170a091ebe7778f4e8b4b00442d247ab84b64bba3cbc17100411e1e34481d88d97015c87b45ab828e21e2117c5ab045d179e9d48f268a03145c23785008a17144c2f34233881208ca11ec3cb1b65026611e86cb0a1613b427a8147175d014e02982df0131014e02989da8ef74bb4579859316251dde3228bb28817002c00a840a831304a40c443ab83c20eaa3b9c6250ca91dbe2c7900c8edb092c2994297852e1d7e6c082951c590a5e14b88d08b5316a43b747498e92369a1e5ccc9079636f23a4c215044636ea3a1c2150446371226cc25f268d06964958a3d034a28d21b4c05b0a3d080e0f6820280e70da4039830114f9)) (q (ReplayFast.packedGroup 6 0x1fc228801d03ea2a8423a85bb08b2042c3628aa6864324e40f48a9b01a602bc19041758616081c4c780e1151e118c2ec8a9b1272157c8a987a10db61e747b181e914121c3469e866b0986429c55681cb00ce2a841bd81a103a2042c0ba45f988c229da2ecc0e1151e118c2af830b06062bd450445cb817e34ba103c207061230ba103c08d01c10056771849f1559002e0058015040e218a16fc46705bd0f5e0f88aea85bf069416f8a92803f167435c90f28007008403f85f9004201f403f80630022401c0018b770b95000e2ad802100c6004400183d719ae1802001c563062e15842ad802100c6401c0088615003a01c400f931300061764145830e8c2b008403e807f06b517e6010806300fa146400886070b971ab400e84508a33401c2e7431782520c5a220c4411d890b5e12780230a4e09a2158c2b122e900e601f808105ae00e2220c24b08810f7643f82f28793088c07040b9825205c401f84c501710df62878ed6869f0c5401c43278c524b6a190c4d315d234420bec37d02fa065a14bc297053a1d7a098c86d0cad034e069830b02610bde127802310ba1e1a098c4a702610b3e16e80e08263034c1dc849b05464a2c1838a6b026204a418082f70ec10a1616793db14f504c624d80d307720a8c0c6834f031a06fc09887d281a70f7424d84a9140e19a4069896b27d650340f3828514124a043cf87db27d6038434785eb0c2a27f416e8ef70d3641aa142d3eb01c22154347920b170217ac3c389fd0c360b74142925481a7126c50384a9124e172c070866901a61a3c19089ff08c609ac19389fa86430ee42e585f90812106c19080bf0791034e24d8a070952172c33480d313fe17e420483210d1e106c28c40d38952282424d8a07124e172c070866908c623e4069868e8bf321548f08669092a07440bcc17902ee01f41c945cb8cd24faa2e1c3350b5312bc82645a58d661a5488645a38ac6300a2aed0ef1dc2128a2abc64501c1102e008840a89cb0d8c07040ff81fe091c1258cdc830f061c824411f823e0b22255c11d16c600820acc54502b1087e1118736805f00bc10f423b8c4e1b8200cc5630031026e04d823a857f04045ef42778e8609da093c011024d0ac60a384e480ef183403b409f83da027a0fac1f5056109563da82bf04a907ae0f584ef09560842263c223210a209a255c4f50bba2e7a17ed28911a50a2e008818f00fe10cc17e4197815a251a0bec0b306f903860be80e105162adc505893b032e41ec0e588c10f3911ee9d4816688f302b453481a9a012429a070c303150a0384559817d141606a43578a9c887f4a647b288b4835305f45058a8501c22acc23d81a91276418c52b847901c22acc0be8a0b20c6295c05684b908f606a4334902902fe0c440f1888f019a429c38286d50db61a3c3b587a110ba2e9c7a78787087e08bc554447b82fa282c0708ab30f1e24ea23cd03d15450cde33484b12415038649d8337153a05f450584a911661cac3a3826b14ae032c070847a866f24ec0be8a0b015a11e455190a70daa03341818a850a720cda23cc93b04d6295c2558aaf0cd211e2255c17d141602b40f1880a88f70c0c5424479896a16a20bec17d153a0c041858a85156e197c49d822d83d241120d7c391217505f623d8ab312760c2c1358301060e07a455b8a57150a03bc116817d014e02dc5b2907d0daa1cfc45592b882fb11ec559830b06022a141358a57097624ec0f48ab702fa06bc0df417d8cbe05f40c69075155e11e43a3447b88f60c2c55b447b8b1e11ec52b893b03d212ac2ab84c724fd155e0f4858f111e029c0ff83c51546037408b84c7831a44bc55744ab9276404c24f8aaf031a41943e9447b8fd60c0454244298d66488219bc26b14ad06be09881af111e0ad6428909280db263c49c806d151d035619b89dd01aa276448c8b0d01560c1c15a440783c612ac2c7876f0d2e410a19bc309056906be0d787d285ef302c17b40d581aa0ad64d081f1130d035648c80d506120c1c17f89dd015623fc4de40d581aa271440982b481ab101c010833713a60e04a1685630aee4eec48c8307015602b405f898704d6334c184805301aa501c67f44079e06274c19bc919019a0c1c055826b015a065c4cb8cdb13ba08b418189bc81ab210424d83712192102406a915d080e1cb419b86170851101e1b884c722410d165c085c68687106c7284203880e258208ec0b510ae06b408e83f883f3141c37c411f9f8a18bc60540ff9a86091470140c38bfe080a050c5591825006680e808900c61574391835f01421ed400c86c90aae0044061853101c622248cd85810e0207e47a8876115c22bb4577894706862b2a050c0110e360224031801906be18447954019811205c48bb80190ee60284044803f010a4dd40b8807b068a0ec41af86c9025203fc4168303033103fe92f847a803300fc0428089068a15742ab864f023e13d407f857d13aa04a400c411f8aae00442e285008143047c2ae8557002202842d0c5812039047e36483de809b4a240264033807600cc685409d813a047a2a0c1710d9514f628d85dd0b4914e67b3873f01c114ce2f480208a6307647cc80c30ca914a60058528898f221476342859f860a1223cc7a322a911ce32f90ec88c305fc876432f877a1f5c38f832f259a217a22dc81710950fde0bd80d10809) (q (ReplayFast.packedGroup 6 0x27e9bc823507f9026628b856b0a560efc9cd848707663d4422a87d0801b026400680110a2e030c01087970d1201f40bc8603079a027c4ea83988187145c0978fe30392186204cc55b0ac6193c136800304b614c2006c17b00fa003404c80630a31026600685630ab628b400880c3112a1d4c136400d82f60e0c1b2800d0ab21714008850108de034451681570a2e09ac85a82e70ef218dc15f8099175a0c743ba8ff1051a08345eb91b30a2a08540b68fe5068e383a106c20d0bc614547f283471b3500360bd807f070601f451680110a2e3f0403692d102ee2f34428826d03f609a400691f084671adc3248fc309a508366a682471a91081e2ce8f5d2055080e1b285e880c3018416341f5989620020dac3910b7d05a67dc8654827f115c8a9413b8d66129c40441278cd2482a088c6910d2e1702074c1b507f5028e02d8360810f0b740d2406d80da00f419f9215017e02f435591d111b622a4136830b1856049c0a4800304f20c1c7f88c2080f703b4088406d867e01b47a887e7010e01ec00ec01d1f4e005c007835a810f0e0461a8c370ada0ec40449129220901ee0368011067e3d443f3807b033a30dc2b683b101122e5c385873907121f1c638407b867e01b43f38f510022021c27a82790c4a2e5c0518c2b0e1644a41d993bb2226414403d81d907ea237a051c33f014601b2043c33f00da3d440439007047a03a42b0855b1f664072074c06d067e30a43f38f5124ae028c615912907664eec94d821526d5028e7a8801100fe01f401380a32039021e19f806d21ce021c82888fd2039021e19f806d1ea2004404385610ab64fbc45c862b185615e41da4087a4ae0cfc036823d185200449b5821501c24a6c321820d0a2e4dea03dc5610c560574162843b0bba09ea036c0e90276145c043808100ae0164036843b0022495c0b4406d81d2021c0408055185604ec28b860b0022019c29d807b04f2495c5998707046615dc036407b81d2021c040805500ae3e9c09d860b0a7618442ff807b050e0d3c3b040878276021c09f83990a56145c7e09048827f04ec043851704f203a43058011027e04ec28b801101d2182c0439257055617ac033853b03ea08cc036926b0406091416a86b50c3e19243ef87c5186607a4103424582ea2d52036c06d0349081e5a883d516a9021e0ab813b0a2e03a43058011067e019c29d86390c2217fc03d813f040e021c119ca9b126605d454a42078bfe1824308864f0a2e004419f8fcd028e0b24623852f00b2414412e8c43112a16ac339888509824c2a043c1f5059a39040d28e4900760d9c04384371ca2107c79b876083eb081c4aa413f877a2cca09dc13f03ea04bc0fa813f051a03a4305833f0a7602047df805700aa0a9415b831508e204ec055808100ae30ac7d3806705fe17941448199118608ca09dc1a502762f3a119c0d526b6335410382d3015a33e2103cb1f02ea2c720fac0e903ca04fc305833f055a04140fa90b521ce09fc24285e483eb0bfc1568f2b0a0a139c29f41e583a628b42f2413f81d2182c29d807b183e17d401c813f013e407203dc01100ce2bcc4a3807b02ea2bb488983bd07fa2aec2cb80cb03c905d6066859d03c901ee35c8a5f00ce0354040815900ae0164077807b08762bbc56582d3104104fe03e805900ae005c074860b033a15b4044873916ee10ec9bc8287009a2bcc4a38ae115de43c457640e981d201fc09f803f145a03440ba8ba503ea297c570806d08ae1de457741f581d201fc2b68175104a2ddc01f819d001e0fac795417581d201fc2b687c70b5e0044074807f186e145c973936f08a62c94302813f033a00fc00782870ec2297c5778ae108ae01b2074c0d5007a00fc5de80e902c61fdc6bf413f807a2ef2074c03d0fa101b603680e9007a34b410a8db90496091486d8df481d30044040813b21b614bc8038def00ba16ac05f8d2d04923ae2036c059027500560ba8ab5002a410449c4015802a0c1c5044015941200540708a6700da0b74168898f216e29da036c175156a299c00a80e10bde24e40f4806d131e119c1e1849f155a25ec2ed8a7721922a9a036c175156a299c504801501c204a485a830114ee04fc541401582ea2ad4359893903d2005454d8d1501a610a4820879d14121ef48b983011505005600a81cb00d9005600a806d81d22a8449c8175156a410450486b303ea2a3c036847508ca115c4c7868b154d07d625d8175156a24e40f48011066a414c1ed80a70722429c36a86db0ed61e841f6915506822ab43418403251622e2074c93902ea2ad48208a0909760044074833503e903a625d8175156a24e40f48a8f00da03a436d87a122aa10b45568457154e0e7c119406d8022019c42d806c802b05d449c8ab5018a032c0668a55154216cc00a8939019a2a840658a550b6603141038ee31559081e0ba8ab50d6624e40f484d30f361e440668aa1019629548508b1083eb0f6c1d0807682eb0c2c0ba860906062a0c50481f50612299c10384a1115a2ab2103c9390e1a28240f492951eaa3d8c3a3879d02ba134c53b869108c107d60fa8939153602c4069830b0b9507d60ba86091272126c25c84bd09622a6c5048aad03020c241818d111166299c54186910e8e05742fc4175840e263c0ba830b1412157c070893900220c841818a8302fe0084136806700fa) (ReplayFast.packedGroup 6 0x2c698901d0e323324292867f1a6616dc003851506520c645f1854f077234843f385890f623e7c240870905de34ac2ea8ce8802f17ac0148413002e4072014c02918ae001c01987150eae44fc6964033800e14541948033044207da014ccf91a5a001c14e8059005234c202cc059197a00fc6968643053a001c00780190c1603bc68c82a506ce050467440599a5a190c003800f043e34c400c80e10eba09ac82840298446416a011c3731a59003e1368cf90052003c65e8d2d000e008c68c83672822088c0f64029800e34b40118d1906ce003c65e91890eb21c5c69a884b0eba095c80e400f9a5a001c0118d1906ce003c0148d3510de33e2014c00f004600a400581508053093c0118d190052001c1948058801f093c0118d190052001c194800f0442315c02cc03f00b2021400583848443088467c400f8042001c69680231a320d9c69a91890eb21cf41278029001e0ca401f8059010a33e410d8643053a0abc17140299a5a33243ae800706ce00a2011c02119f234b4003805b004634c4111821f0c8a32f40fcc03f010a038404086070b9e05c4001825905ad008e67c824f0046001c296922d00da0e041fd85b307720e842808d35053a23ac3ae856d0112018c8034151800e0ca43ad8d190066003c62b91b70da61d648c44029a3d6192c38e400f9a5a33e40b28c5702c632f40078d3502ae001c194803300163efc69881f91991003e0ab800719f2058c0b28cbd18ae0a747df875d23660d9404440079a5a069c65e82c51a5a069c65e800f1a6a046468580290c7218fc69886c90e66315c2348006805334cc0d38cbd001e34d408c884b082634b438987cf0a1634ac68581510cf61054697400f834e32f401481a7197a0a546748d0b08420404007901c80530a9c0148d0a854f04641538d2d058b058c67c42a7a31a14240f6c00b1a6100a6079841b1a55005e69a80170b92173467482ef1811005e69a81a71a5a144467c80170c860a7448040178e321d72007c1ed00520bbc153800f002e03f4453830e856f04a401c427f896e30740c6827f037d0ac60c6906521b90aae85a8f2a851321440bb404d851a307c02680fd04a90a1e595894e84f7254c24f894c808f09ec7e68011008e082c205817b145a01041c18bcd0cb2146c008813104da14640384047850e011c020817a850f0a1c9b0827f0d8a03440bd8a2d000a123a143c659084e0fda02bc057010909ee13d827f8652069a13dc27b0bba05dc308838c84f705dc0bd8a2d0cb22ddc0a48c35091d09a6289837c84c30ca47b9850d0a0e002c760425b8b220eb2122c46d02aa1284506423d8a86151c070420b884e082a11ccb9b2039082e3e58658806300c419a8192834f046406084270f96196427241198182069c08c41fd881e26aa0e4cec3044a329a0d3c7cb04e6011c3a48059010a3efc09481fd03a6017412e820b09de14dc0d3911f1816107421384230cb20cd48ae81c883fb1f2c13980470e9201640428fbf025207f41f4887f084e108c32c833503930d8c1ae82388233046406081c90d921d2412b8445044623da11ccebd044639520e4c1c9018104660608021008204643648748846b1c643a442199be608646c8420d9be637dc31f8dee83e737cc1128c7683931f2c13941b3978239620d3c749056245920a6c5c70a7a479209ec14d0b8d04668ba8059216a0202060c0c11d0a04641118e4082333a1c0d38bd51bba046414681531c320a3c720411980422f546ee8b9d1ae648dc0cd8097007a030433681ed0a52046401340c197aa3774743824b1a162e7409e8e190182390431c800b1d1217dc6b9413d97aa377400580c10e323a1c1258d0b02ba39046d982151d120a7431c851305de054c7ea82a51cfe116c6b940c180163a2409e8e811c822f546ee829d0c86085407780c11b6504f6070800b027a3a220d3c24b1a15066661c85f2827b39043218e80823303b408c4135865e0ef485f91af04720d5a030c061058903d64b1829b051e35aa06dc01101ba149c03440c3807e021402c83b106be04a40088303018612c4334826d0d1e107c42e82410d59030e1af840507620662050c5810ea5026633490d880a71094102400d9cb223dc125809719f1002e029800b001a145c968856724ae3f0401087cb04da14b4615806d22260edc323803d09c61792029c5c50f96014c0068099004230ac06d80f5221211bc00880a10b42030a06dc0110b8a11bc04c80a1001a1f2c0108053018616045b18bb2818730ac1ed83df0152015c02a81b32211014e06187cb027a3d44006800b01b62ef4029813481b7030c3e5813d1ea2026401083810016003487380db034e15dc0d241a79856069c13584d0827b00442e2846f013202842c080dba03a030e010800d1999002e005800d0dc5027e5d088e8801709b400684f9013e193c00580db018601b401040db801a02a401040c3866a156c1ef824f0046193c28b813d0afa097c2a9409f8a2e00849b7800d222601b43648fa71856193c5b1848707ca0f7c0f9857d24b2098424488de813313e4006c099001a14ca04cc51701320034296856b013e05ec3278011112a17fc20f857d220a036c9e3409f8a5a182c00c85688133008400685170d921c8c1d8809f013200640f9848700d9026600685170e46027c1d886c900224e6c2b682ab0131))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac4ad41bd8812230c9d7842e802300441584029802200a2098c0110261038e00880e282f300440bc41b780220f720d6c01109550476008811c813b004404e419f80220e4a0c7c011031d03ae00880ea8333004411741738022257a0b7c0110a4d035e00880d682cb00443324077802201da0b0c0111381056e00882fa82ab00440ff415180222f320a6c0110ba505060088890827b004442e413580220e52090c0110241043600890dc804f004401340ed9b0a34fc0cf8ecc817709140aa8ab081731954057c00b0cad020e498904113fd01ee06281cd239101665a782df13a1003e041895703b601645738957001e2d140418a2f16821bec36d90a7166e1bd43c8873f26da01ec5a683031652198c84b867708c23cfc82a822b158a2c6413783911e3a16b203dc05915ce003c5a28083145e2d0437e87f30dea1e4405c80af26da01ec32e90211d460e445a5804707b5016605c8957001e2d140418a2f030201ec184812f169a016436286b307562dd42f58047269902e60078b45010628bc0c089cd0172029c89e8b4b01760c24409926900b102ee05c85d7001e2d140418a2f014e2d047b1879d139a078c9b6807b15ce49140878c6702da059426740b992ae003c041936d00f6076c69740af9662003c041936d145e01ec4ab80af0b95020e0078b4501062cc44ab830103d22ca4331830b208a2d32041c08306162d32041c011056a020c1838ae6810727340078b45093e255c03d8089002a01ac16c8c8a80f7003c5a2807b169a1974359849b12ae07a40418b3101761e4c23f8b3707220fec56280cb017102ee0f481cb017302c409d4083897628bc4ab807b20822d3203dc957097a28bc25c8b31015e017605f8006801f003c02e8b4d0d66255c0f48b310852129c2d2879d145e1ef41808b290c1e45ca007c07b0a66003a03dc95700ba2d348208a2f014e09fa02ec95706160cdc57381db00ba07440078ba3189249743b0405d89623c1c2048b3f0802255c18581db0cd222c43478b4b16ea107c08684c31196273202cca2f10662d32029c03f0d4a02e4040404d8a2a0aec0b0404180220a22019c2ef02dd00a601f852680471124128836d0f4d006639883730891005e014801902ae005c01180331d82111472b8b9d0a1e35f414d8021012e004401e8529246e009c0cd807a806700440208097173a00ca020c01711ee008400586710bd204ac2b1864301c1005e00b80298052008200bc04100161714029804d0a5e017400b901d0ce223dc08c815727e2332c91180bf04220ee41578ba3040a3c643ac873d001619c4095864305c5014e00b901d004200f401492530bf6005c47b8041001619c480e81190652008409586430bd2158c1b280290b8a098460f820503ae0cb4077839701da0aaa00bc0110042005c01e8029173a025c42b4041804608d42224033804200f442b402996c6005a011c26b0052008c80e4031817606b42ef402f8082020a011c031006600a4011853b048e016405f83b9005e37c409e813500a504f60f98199043104d60608b5911ed00be01180290062016405f83b91fb6488c12380c1002216dc24d83db112231dc01783a51b22446c6f24059818206dc0de82050dfe0f1c35d87590e2e209c47b4031806600a401185090652046412381a71aaa00c40cd80592562106c6f64059865214ec0d38023048e355428d82951b92053415f40318a7610841149373008a016400880bf068a108437f91e30062106c19a812b18060d447ca913680b300444e09039244500ce0148023006608a412383290232008c2db81a70d820542019c0330052008c2db80c1007601641238671026a49241dc8b7f1ba1016602c8029004614ec2e384d9048e086202cc0330052008c29d85b700b20504337815b018204f412381f282b7050401185b7065208a408c824702a335546fb8df11bd615cc1e082008283069c011853b0b6e00ec0a0822503e60724650857502b5050601d80230b6e04f612381359bee37c41e3867b02e501660198029004614ec2db805924060ee41ec80c1235a1d4435f824703e6083426b4059806600a4011853b048e081433886c103e623740604033805200cc11482030d820ca40d380230a1216dc10284ad06520464150884b0e221eec02c867b0586137c1238595078237aa02ccca106f23ad2019c53b0eb60d941b48032808304a42a084c5221100ce011853b048e3812014c53b0052025c09e40298046092c00340238a76478c72c82230cae155c75c40198042005e00b801900460d949cd83b104d608fc80e4023800e00cc5dd80170d92030413590510032001c0148643053a03840118215079500ce00b86c9018209ac8288007034a00a414e8c29004500a600b800b09e1008e8e0821509d1005e13580110b6e001c00b83650046030408c81a700820c8c80e8cd9177613a42c285250a1200a402d8be90066153432084f10836146c09a844c8067001c5dd87b90e2e092c019402999b214240038bbb005214940038bbb0b6e15343dc8717179600ce8d48d7e8053336400386450f99008e00b83290eb60d945fb4017804609ac003901d19b22eec2c287191a4213a40d38525002d008e2db8007203a33645dd82350e3213a42928905034e005e2db85090496131c6bf4007802e34d4003800b1a62008c00b8d35001e) (ReplayFast.packedGroup 6 0x50c18782891432287450986b90b3a060c331831113fa04e43e487ad0b8230cc30d853b1f1603ba09cc0cd03d21b740e790a9100204e4343896c82870c041818289143a2e14511414192220bcc4a5412d86720bcc5df4109850e0a245a08202820700a401040f380520222054c7eb1285025e7e2904902023ee202dc549042d00de014835300522e9432c836500b600dc1e48e911d9e46cc1238bc90e3237f201bc05b00520d941bf8ebb1d6e3a7c6bd803703e5016e32c805b079200a202dcd7d005219641b2805b06520464070405b82c62e9432c80ef055a025c1e4805a812f058c5d280ef23121d6439e82e3055e077202dc03704d2339c74d8e99007a14a48ca82471d1637840848097004d00a672c805b015203cc014832904da040c1c0806d0016444c1ef8cf1244e2eca081c24b1a0102a601e80a9242a075c04540a9807a494c294803d005203cc19480a903ca09b485a80030ef2031413c806d0016040a040c21b216a465a02dc53b007203cc1948749070a4ecc47b403981e60d94014816d049646cc123828d052a001c70681531ba100a6096824b00a60d94014803901e646243a786bd007e020402d8fbf0652069433f8cc700da05ac0fb403981e646cc1468038825b0d9407991890e9e1af4014803f034a3efc0408daf00b6392c01c89d7051a39748d9827700da00a461580f30652106478f83e4805301f40b88ba304da00a45d941218d6a05d43228474818b0e1410d8cd0815f0c047cf407b8232005202cc21f12a6239c5804057924a163c14e402f804a163c0074025805e072400786b912b602bc23a80251676256c0658ac70b6607a400792810f3e1e0c02c8057168602e430d807a80af18a402b40af805e2744549805911e2204c1eb4057815e2222017c95b001e03140908067005e232444d8ac7019a2cec02b83010991015e4ad812100ce003c0178c23015a28ca017c0590936050422f8b35025a048401e8057005e05da0a0c49b0242016484988cf023a011c0a1814502820eec59a41218312048424d80c520de05ec0c9812f0b6a3ec424b41898242126c02c818908be2cd4096c04707c904864ad81e9001e3dec3d086db0f3a3d8c837817b1466042c0d140c580c601665a78121018a242402c8f1708122d2411e90b7146504865a78b1b05822c6c5a7895b001e07a454986cd0a8a1c9c4e8820d158e2424090806710522cec2d980dd07fa256c00781e9041a24240a48b1b0c3e0da49ba93af025a06f45a4823d14664adc11341bd837a10242f5842b093608ca090c14912b6003c7f58a33047a2d2446183411dca04847af8b3a824301a41ac814922da082409040c592b6003c5a781e9018a1b4410640c592b6003c5a78a9305b6056457589d1018a0b0c1838a32818b0c1c4ad81e9001e28cc0c9845f015a2cd409786c51686242408880e706820314066932d16750b0e4ad878f001d0b0616a8a92847b003c0f6895a842f08f400a4017802e085a007c017001d0a1e00b8286808f005c02340c3802e030a036c01700d9005600b801484a7005c12942bf802e0fca15dc0170ef501ce00b8072856b005c36742b1802e157a155c0171a290aa600b82a88503005c14042a7802e316a0cec01703390a9600b8c3684f3005c13c4265802e0992150c01724ed09b600b826c853b005c4904289802e287a13fc01715b509ae00b89c284c3005c5604255802e266a127c01715f9091600b89e0847f005c4fa4235802e253a117c0171351089600b89e88447005c4db4221802e25da10fc0171625086600b89ee8427005c4264211802e2bca102c01713ed080e00b8b0a809b081402641f78a9633d200cc01904a1037e06f86a90582084a0abc0b7035903ce07980c08053096401440f38042396408c81a701e6066c006c24b001a044e884800681e70694089824b000e05b43648e5701e6396c10184dc81e7092c003816d006e1b2472b850301e607dc47b828d02a61d82089c16d0d92395c281863906c6146c15f8e0d0ec23dc2079c11301e60d0a089c6c91cae1c5438786e50d7e044c291815717d23922022c0452429021604290b509f1021627c80850c6a1c92042c017010a18ac32b800b02b902161088f41007e0ec404284050cc2218c23885e10dbd08462b681a70652449c75b8eb9113a3da47b586f71d4d08368ff92810d36136a102c19b017d06a60d48ba68223116430e90b3039a039a037c7a10f8a1b6c037854725c60394088824909f5061e0a38186813f027c7cd411d816e0472100c633246d07fe35387b283d7139c0f541f384460e6a06bc1d301ad039e3d780e683db12843c741db84be0952095c0bf025505f647580c0804b00947a7412b82fa001a061c0c30111041e24f90128107020c549403b8b460c5a00ec00b003900ae20b82e0803b076c36480c10076307c00b806d077223ac10a826d025607b4083801d0056055c0b185c901123e9c6a58381173220720f6cdbf04ae19c200ec017183e1b24060806d077223ac0ed821504da04ac35d87550f1a00ec08381ed005610d400e412b9b72095c09541ed8c8611aa0edc01700da00345dd8cf92212075e01e81ac803b1724194801700da007440e410783ae17ac5bb801700da0d9419483b1011230dc2f48a2d085e1d140838ee3076d075e1b281cb802e15b20e4c9d11526)) (q (ReplayFast.packedGroup 6 0x246c020839f016a02a205cc7c10f7a01ac0e08917053a132c22b891d017203542c68ebf0966128c48f40b98f7e1cfc3e4874b060e005c008891f1ff2100478b891308e601be180891480d7245c14e806b08ae247402c87c90f464554457891f00220352035c42d0f421f1402cc679122e0a7402b92e3121900e67cc800b1049009618f87650739007e25d8ebe802f007c0cd8025080e005c4a9830f0f1e126c22584a1161e40dc81a8b01072211e200bc017007201640358947073e22b425a93c523c101ae18180591286009400f819b061a10fa02cc039003e00943c784a9116203bc24d80ad002e066c0108067098601640ca811280b30dec0964039802e0c0c01286b9003e078c0cd8039015a1e3c19984a115b205fc8318abf01ba016436b86db1ec61e840d08f4f0216120c077846708b2269c58180d10ef10166056857b01c900e64a1894d02fe198c9fe86e70f360e4439f907507f624fa00bc025003e005c01c859d00d6253449684a1241214ec02c406b815a1e3c13a84a10a76299402cc4f710d500e64a481ed15f5005e1818025003e078c00b80a7015a02cc0cb89491286041c25a859d007203bc49f9337023606bc4a24017802e25241368039803e00942ce8555128e041c07788ad03c624b42bf805904c5005e33480250d72007c0f1878f093612a434788b10bd603bc00b87a121121b6c8538aed157a016457c8a6108b2169a00bc01f004a1e3c25488b101de19a424d868f00160c0c0f1819b1e9e118c01c801700d611e413a81a9072219141a091e100524b7a035cad720c62af201cc0ef0fea008401c8aed15f2016617b8613033100e603380ef214609d4414812100720a9a012c01f03c6066c11a8287004a093c820806b214e087c13086d70db60c0c7b187a104fe042480f86690936016417b868e80d708d4065819b050e078c820907d043e1b54181853904fd009600f819b050e08d40f1826d0b66008403380252082039410f86d70db60c0c6078f630f4209fc80f80598cd2078c25488b1042240a40cc80ef05524aaa012c02100ce007c0cd8287046a078c10181810942400200fc01f004a08d4144830b0602087c13f865f045a0844136903d004a0a24185821f0406005411a830104fe197c11682110d66016400f818300de09b2020d06d0d4612dc0c69047073e419420880b8804b010401289290616254a012c04100d60c2c0128a6a8153050c0df4025808201ac180830b15be1ae402c801f04da0094054903d031a2bdc05880d71356056477a80ef0936183403b84ed02c9035e00f826d0602035a054c059008201ac185830115be09b435c801f161e060c331806f15ee0aec1f080b1049a3bd4779847f045626ac0338391043a04a477d406f82ae02a2012c02500de115c23184f916120bd4077406b8082007c5118303142601ac50e8729141e04ac2d9847a82570164035804114460c0c5098a1d0e52283c4fe812b0cc6060c35c801f01530fec08c839107460e84194847f09363fd2037c06f250101ae0208a23025619a400f839f115a12d49e284908083016400f86790b1e44bc03590130936010450e830f206e112a020c06b202619e400f8301015204a413680d700820f8206bc0dd031a1cbc26440b981ae04d41ff40a980d6404c24d867909f2008415b8b63037e497c82983e080d701642c7912f003e24a44a683010152250c49f865f0b6603748228ee3128d016600f81e703d2244411a892906160c044a980a91286163c49f80dd125a016437587f10f8a090c97180ef0076251202cc953093609ec2538e7b128e0554665401f803e08d44a489290d721674185830112a6250c5d583110cbe1f243df87c10aa21ea43d1873f0f7a126c13d861b0462063402c92810382079c8ab8911028209bc7e58621128101662f5861b0c761954077401f83d2016400f828914321ae42ce80cd0f2a02ac035849b096a1dbc511406b80d60a242ce81e90d7203343ca80ab0172041c511830f0b1e06d481a41078c1222b205cc2890b3a03bc99b8a15017215fc4fe40b981de1f54233896d217605240bc406b851216740f486b9019a1e5405580a7214e09d41e281a901ce426c29d8a230682285404c910926020e2a00fc30b06020634083801f1602404c253849b15da41940d68a61031a419481881bf134617940a1806b1f3e0baa00fc1070d720634180830b03d2167406687950272029c00f8af705762b548098bab266230c432f849b0f8a1a7c096861b0171007e06686b9031a0c2c25b9031037e050c1c8801f0b7e081c29d858f135607f4233940101dd050e249841d07c504e6083830b03d2428c8538275078a4bb436a86dd0a761dac3e48a690722405c5358f99186603ba083c18d06020c2c0f4827f049e087c32f80cd208a084483281ad0616087c180827f0cbe07a48228211096e06343599031045e0754829800e80b307a40a181390616016413f824f0406087c32f8183019a1acc8aa849f225e1e6c40c82492199016602c8b01020e2bea02cc59d028a1f2402c8bab161d051635c81e90f461b743b884d509a6429c4008ba714d2126c1f080a706de0e4485d8ae480b303342ce86b903d21d1c3e48bab271617044638adf0b16161c18881830cc61d8c79f87ad04921744290805903521c14270863d087a0acc311413983d2) (ReplayFast.packedGroup 6 0x7e00f924502521e5c0ef401f826604bc323401b8036062c04a81668037008400d830105fe3d1493885e90a5202fc91b8093022e0fa4397877904da007c0058025866a031200fc017052e00dc13c838c80370c0401092230c8e48dc28f800304d900260048001003e006c053802503d200b44cc84772046163c4df830513c900b600980d50976006c0538009000203342ce90a3214e06a413a80e70daa0db43b583ef07220f6c19a830b005d009600980d5003e12ec00d80a7016a002400080250a76002c13a898902320ca41ed84eb13ca163c5b181b2804b007c00d80a70012000401682751d82163c012402d8026035425d801f0036029c004802d1312151c08c8545138e0ca44f183db002241cc2d892271f4e338a016c0090026035400080cd0b3a429c0d480e70daa0db43b583ef07220f6c19483350232261200fc01301aa446400d80b504da444c06e83fb00ca02bc034401b8026035425d830102460f9419481a7060e005c60f86310ec10026009801b04320024110800103d2007c10286b3093e45543cd879d0e7e1ef432e8301060e1a0413580170bd617bc0c1915721de08fc1378293044618ac0308650803f004c00d8219006a002600080ad030212840048245019a0eba004c3e7000202b4250818103d2084c820820506062d041d78f55200209ac37a80c7019200b43a386631e7e1d8c3c8878b012211f43b380f70011006e00980d50036007c7ed8041104616a41cf833b067a056a020c01301aa006c00f8221014e12bc0008245221e08140938303002e491445694290ec1007e053800103d2063420180b7016a0c2c10280410d66091485386db0f4213540868225054204fc03b800e8037004c06a84af07ca0ca403d40138026006c102801f095200d61858220803f004c00d82050616004c11080130002006c10281e901620c0c135817f0af6400200dc001002607a40588429094e164c09d879d019603343b4825501d20912009c001016209b4000801f0026006c00085912146009618589e48037164400983b9003600941a68eff07220c2c1dc8001006a3f4465f8370806b00043ce87a10ed21b6c3e283cf01ca16f4194806722bd00962d9800707f6236c7b693a9045202f465280c1008635fc0268eb88037004c00d8025061627b2012c001003f129c809401b8b22004c0cd80010772007c00d87810f0a1da436d87c501ca16f4033853b07f60e3c1c88329079d007e2d981e9000e0fec88988db1eda4ea411480bd0682461c8138ca50182010c0888ec1215e36f42838d7f06ee0cc403a401b8b66000400983b906ca006c24d84a7093a0c2c4f9818d271a00040f4811113f2001c2f380ea8037164485181e90d723f4412d8ef3103213fc3ce81cd018e0324016869b0b3616643b483d307a2141c01283910d32111a009c001077202c402e40018002242c00980d5017e02cc00340138002242c009891f03020a740f186b909424ff4203879b0f3a249439f8f6309720c0c48a8663203e0bb4053822b01fd004e000890b053a004c203892480270cdc00989250962006c14e80011216078c4588923006a246c2ce9337122e0cd400f858b01320ee40289413085609040c892d7026e00fc3988c51178e1e62028c013124a000414e890b03c622c4491803512361024028857f121900d600989250962006c3fe84f8803f004c49284b1003602644588923002e000401a891b0ffa0dec4119037003e245c0e98d172196118c672403580262494258801b116219a4000890b03c60a744408051114240a40cc401f80262494258801b00020dec1cf801f03223f7c4f8401f80262494258801b1162248c000890b0ffa245c23180ec80370004485829d01aa02fc05985910ac9004e000890b080e0a72000c0010023063425980210bbe3e9c615814c800301ac33c8057123e127c008829d002617ac00d9389000214ec999401b923e004c2f5801100b219740ae891306260a7435c891d0c42006c00f84bb066a0a4200fc0130bd60044183801702ba244c14e80d50aba01ba00dc5970add00060088059060e005c48f80130be217b424f863906ca201c14e843508d61e243c686bd05721d5400f801b07ce0c9c1a68417015212fc3428001006a0d2468e8ea5037235e2054c5eb0152105420c8e1f053235da054cd89083a3a5200fc365077212ec19a832b1d29006e48d891f053a1ae400d80d48027127c00f849f0cba004c0e0829d0d7219f43f9874b1ff210043d184cd22d20e440e387e90022016406a884312360c9c48e84390f52167c1fd890e8023016414e86b9060e005c491830b124a17bc00880d50b1a129c054891f0cba210c0dd83f1123607043f987a30e9645a42668ff907220144200834d25b6113c353832481530c2c492801101aa129c14e858d060e005c49185ef251612cc76a8ff101523b4a008c30b124a248c02c829d0d7212ec008891d00a2187405c891f031a170c48d80570b3a22045d581c3038e1f0c3df87a90f06196c2218401092902e6491801100a20c1c00b830b124a17bc14e865d093e21ea008c307002e248c25d830b124a17bc008891f093e015c7668ed500163b4c3228e6681531514486405980b201ae185892480b301643e487710f4601ac0e28917053a1ae405c92bb099a035424d849f123e0634008891d2032))) (q (q (ReplayFast.packedGroup 5 0x3f140a38187023e04047ed800e804f0c1c04380168047008400587cb070201b40118027005600d2013c02700fa067c2fa83de804f3fcc0ab90528047002c5bb803900da15843e5802307be055c01e808b0b06038a011c00b00da1f2c011803510260b82011c02300fa0272011c56100163efc7de805501c602841364019823e43a2007c44105d20a7c5d94005800a09b2006c7770891001601085e9000a003400c863903963362006c00f00360034034802306120c1c0214023801a23dc00780050c72072c37881ab010a008c01780731d81008e00d84b9012d003600780050c72072c00d8259004e008c72b8e5900e60c2c0068020804f0c24183804c80471bc424c81aa801f003c00285450c72072c00d80230bd209dc027802f05b60c2400b4023800a18e40e58272803318e402d40058046001400f8051008a009c3988019008e2224128848d06ea30d41754047808a001400f8023004e006439880510ca61294224919b0635009e0118051008a009c00580390cae00843ad86290145009e02880270ca6189431380230a3a3ecc02292a327124ddc3ad40278046001400f802100da00fc3808b9b0809008e002820b00a100160108051000a011c0444005804e005c010800500160144022826d01120ec41af85e900c60bd498980490752017c0114049a3360bc4959402780a21844002c05100b20c1c17f8309051a015c022801b006a018403293ef24ca10ec315814b011200140a7806b00920dac01387ab010a0e9c03c406b803602fc1dc934b02f901960ee805880c300d4028805905fe015c00d81d103a610ec0ce845c80b3307c00b405780a201142fe93890ca61944312803510562fe43ad40518036072c3a480e0808b0114028830b005e0c1c00b8301004202241af82b700c60a0c07a4051808a0134184830300421824044835f0186018c1418034809b006c0178083009a02241d8835f221209dc00e82a5047200fc1fc404d810600bc0d94045809a011424d830b148619a4905801703e20382026c01b005e072c13b80e0808b072c4ac800f00360c2c27980e124c6308a021c0f10249006600580188037010c9d9801a8087010c00dc01b2039010e12b8267167a122c13280df01f10106123828f0536353a00dc01b0082007c0408020808317cc010401b809a02fc02088db23a2010c28d801b05ca0c2c318801701ea01140f580470c3101160228043232e004c123809e809b008419a85f28087109c020c26d0e32007c00d825f04ba00d40ff81d9020a076c28282bd069606c42628041260210c42dc404185f2494a01ac2ad052e005a016c017019e0b3a009c01301a9) (ReplayFast.packedGroup 4 0x34c00283650012000400a801b0b1e09b401380e100464f6c00885b1054629d41808335150215c41388e3b1c3e0b2c6cf402788ce009a009c00f001a127c0058927002224da006c0130016249c007800500020c1c00b8021078603cc00680e127b62d1a009c00f20260052007c009001628340008307002e008415b801d01e60a14016400b8012003c005893c801f101c00a400980120c2c08a805c80130c2425c800901c20004016808c801318240b44001800200244b5800b8042019c0058005015a078407290410db61e84007828104a60ad49fe819b0026006c003801f003a1d22009c49b01c22ac422c846709fa2aac4c9943106aa01fc0db400f80160014056801b033618e401193db001e09b403e807f000600e4303823b01160964219867f02a209f418781f900e205ca007c0ad03363d14003400b80160014056819b00420c0c184800f006a00dc3fd8cde801f0c2400b801f007e0bf401990e9001e2f4a006c0230059002e002801b001600840148067015a00ac33f868902021a343048303061200343d58f9f01361e1c23790bb0026025c03e807f04da05bc29a801501c20ac40b0804b0242291c20684a116a5004e00b819b01f6004c087828f196d00360058251001a0382015c0210336006c01e826d027a07ea007c0170036)) (q (ReplayFast.packedGroup 3 0x140018335060e0b9408a800680070014081801d0012002c000807f00fa09b45168365051a0c240a882ab000603848d98e930c8a3a62005c00500120d9414683b923820302001c003282e08dc0984001800200260f8801b0012002c00b82ff001a002403683df1f3e2ecc10a8184801b00243e5801b001709dc125867e801317a45b18009001602fc0188301006e474431883070ec2005a005c26d007a0474045807d0012014c47981e5216a1de40124009803e0072000c015001e1ac4005800103ce0014004800d01a6004c00880ab01760cd42c785c3057e280ca0681f502be008c0474011860e005c007800d093e) (q (ReplayFast.packedGroup 2 0x5406d8fc514e20484107400d82e201f42fa803f01fa076c00c81ef006605e406c818f0149002e0018017000a040c14d828f174a00041c3817701ea39e41008040800f001400486390046001c000807d03f209b2003c0050046196427b80390006000401d826d061e0e1c1454003800604bc00040038012) (ReplayFast.packedGroup 1 0x210006001403381030012001c005803f000201f40b8826d001a006c00b80e105a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29871 : (runProg 6 (evenMask 217) (s29871,get4 s29871 0) p29871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h40 h48 h72 h82 h84 h86 h88 h94 h96 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s29871 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z938 u17 17),(R Z5064 u84 84),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z2083,Z6536,Z2083,Z2083⟩,⟨Z2995,(R Z7482 u108 108),Z2995,Z2995⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R Z4220 u84 84),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1268,(R Z5253 u84 84),Z1268,Z1268⟩,⟨Z2326,(R Z6813 u108 108),Z2326,Z2326⟩,⟨(R Z3200 u30 30),(R (R (R Z7749 u40 40) u104 104) u108 108),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z446 65),Z4700,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5565,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2540 113),(R Z6979 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3460⟩,⟨⟨(R u15 Z622 15),(R Z4924 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1854,Z5930,Z1854,Z1854⟩,⟨(R u113 Z2745 113),(R (R Z7157 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4020 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u18 Z984 18),Z5113,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u106 Z2179 106),(R Z6612 u108 108),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3037 63),Z7596,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4346,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u18 Z1308 18),(R Z5289 u84 84),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u48 Z2352 48),(R (R Z6865 u40 40) u104 104),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3253 127),(R (R Z7779 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4748 u72 72),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5623,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2596 49),(R (R Z7009 u40 40) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3515⟩,⟨⟨(R Z692 u30 30),Z4970,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1900,(R Z6056 u92 92),Z1900,Z1900⟩,⟨(R u63 Z2821 63),Z7331,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4086,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1074 u86 86),Z5170,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2204,(R Z6677 u108 108),Z2204,Z2204⟩,⟨Z3086,(R (R (R Z7645 u40 40) u92 92) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R Z298 u86 86),Z4414,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1387,Z5428,Z1387,Z1387⟩,⟨(R Z2398 u112 112),(R Z6896 u108 108),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3323,(R (R (R Z7830 u40 40) u104 104) u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z531 15),(R Z4813 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1765,Z5777,Z1765,Z1765⟩,⟨Z2662,Z7031,Z2662,Z2662⟩,Z3591⟩,⟨⟨(R u15 Z726 15),Z4996,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1932,Z6244,Z1932,Z1932⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7389 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4138,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1165 88),(R Z5227 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2252,(R Z6736 u92 92),Z2252,Z2252⟩,⟨(R u63 Z3136 63),(R (R (R Z7680 u92 92) u108 108) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4556,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1416 u32 32),Z5542,(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6945,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3413⟩,⟨⟨Z580,(R Z4874 u72 72),Z580,Z580⟩,⟨Z1815,Z5808,Z1815,Z1815⟩,⟨Z2687,Z7098,Z2687,Z2687⟩,Z3651⟩,⟨⟨(R u15 Z760 15),Z5033,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6412,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u113 Z2953 113),Z7450,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z3976 u72 72),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z961,(R Z5070 u84 84),Z961,Z961⟩,⟨(R u106 Z2110 106),(R Z6552 u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3003 106),(R Z7569 u92 92),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R Z4234 u84 84),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1286,(R Z5269 u84 84),Z1286,Z1286⟩,⟨Z2330,(R (R Z6824 u92 92) u108 108),Z2330,Z2330⟩,⟨(R u94 Z3210 94),(R (R Z7753 u40 40) u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u65 Z452 65),Z4732,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z5576,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6993,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3465⟩,⟨⟨(R u79 Z646 79),(R Z4929 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1867 u104 104),Z5980,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u22 Z2763 22),(R Z7168 u118 118),(R u22 Z2763 22),(R u22 Z2763 22)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4044 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z995 u24 24),Z5148,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z6632 u40 40) u104 104),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3050 127),(R (R (R Z7613 u40 40) u104 104) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z249,Z4364,Z249,Z249⟩,⟨Z1324,(R Z5301 u84 84),Z1324,Z1324⟩,⟨(R u48 Z2363 48),(R Z6874 u108 108),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3258 127),(R (R Z7799 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4754 u72 72),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1712,Z5669,Z1712,Z1712⟩,⟨(R u113 Z2621 113),(R Z7014 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3538⟩,⟨⟨(R Z696 u30 30),Z4976,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1907,(R Z6084 u108 108),Z1907,Z1907⟩,⟨(R u127 Z2840 127),(R Z7337 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3765⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4100,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u22 Z1086 22),Z5185,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2229,Z6700,Z2229,Z2229⟩,⟨Z3093,(R (R (R Z7653 u40 40) u92 92) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z305 15),Z4420,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5511,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u48 Z2466 48),(R (R Z6925 u40 40) u104 104),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3328,(R (R Z7835 u108 108) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z545 79),(R Z4818 u72 72),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1787,Z5782,Z1787,Z1787⟩,⟨Z2667,Z7053,Z2667,Z2667⟩,Z3596⟩,⟨⟨(R u15 Z731 15),Z5015,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1942,Z6264,Z1942,Z1942⟩,⟨Z2912,(R (R Z7416 u40 40) u104 104),Z2912,Z2912⟩,Z3831⟩⟩,⟨⟨⟨Z155,Z4156,Z155,Z155⟩,⟨(R Z1181 u95 95),(R Z5233 u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2262,Z6745,Z2262,Z2262⟩,⟨(R u127 Z3153 127),(R (R Z7685 u92 92) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4600,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1469 u30 30),Z5549,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2528 113),(R (R Z6964 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3432⟩,⟨⟨Z587,(R Z4903 u72 72),Z587,Z587⟩,⟨Z1821,Z5815,Z1821,Z1821⟩,⟨(R Z2696 u84 84),Z7104,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3672⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5044,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1989,(R Z6432 u108 108),Z1989,Z1989⟩,⟨Z2961,Z7460,Z2961,Z2961⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3990 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),Z5093,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2116 106),Z6572,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3007 106),(R (R Z7573 u92 92) u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4248 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1291,(R Z5275 u84 84),Z1291,Z1291⟩,⟨Z2342,Z6839,Z2342,Z2342⟩,⟨(R u63 Z3232 63),(R Z7760 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z480,(R Z4737 u72 72),Z480,Z480⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5584,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),Z6997,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3491⟩,⟨⟨(R u79 Z657 79),(R Z4935 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1871,(R (R Z6004 u40 40) u104 104),Z1871,Z1871⟩,⟨(R u22 Z2769 22),(R (R Z7300 u40 40) u104 104),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4062,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1032 22),Z5155,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u106 Z2187 106),(R (R (R Z6645 u40 40) u104 104) u118 118),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3061 127),Z7622,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u22 Z263 22),Z4388,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1343,(R Z5306 u84 84),Z1343,Z1343⟩,⟨(R u106 Z2380 106),(R Z6879 u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3266 63),(R (R Z7810 u108 108) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4774 u72 72) u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1736 u42 42),Z5758,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2632 113),(R (R Z7019 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3563⟩,⟨⟨(R u94 Z705 94),Z4982,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1919,Z6132,Z1919,Z1919⟩,⟨(R u127 Z2850 127),(R Z7342 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4116,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1150 u24 24),(R Z5208 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2238 u108 108),Z6716,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3118 u108 108) u128 128),(R (R (R Z7667 u40 40) u92 92) u104 104),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z318 15),Z4464,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1398,Z5520,Z1398,Z1398⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6934 u92 92),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3357,(R (R Z7848 u108 108) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z556 79),(R Z4824 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1798,Z5790,Z1798,Z1798⟩,⟨Z2671,(R Z7070 u92 92),Z2671,Z2671⟩,Z3633⟩,⟨⟨(R u79 Z747 79),Z5020,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1948 u40 40),Z6280,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2927 49),(R (R (R Z7427 u40 40) u92 92) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3848⟩⟩,⟨⟨⟨Z161,Z4184,Z161,Z161⟩,⟨Z1236,(R Z5239 u84 84),Z1236,Z1236⟩,⟨Z2301,(R Z6774 u108 108),Z2301,Z2301⟩,⟨(R u127 Z3164 127),(R Z7736 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4620,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1479 94),Z5554,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2532 113),Z6970,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3437⟩,⟨⟨Z593,Z4912,Z593,Z593⟩,⟨Z1828,Z5855,Z1828,Z1828⟩,⟨Z2700,(R (R Z7116 u92 92) u118 118),Z2700,Z2700⟩,Z3686⟩,⟨⟨(R u22 (R u18 Z875 18) 22),Z5049,(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z6456 u92 92),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2983,(R (R Z7470 u40 40) u104 104),Z2983,Z2983⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4000 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 Z974 18),Z5107,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u106 Z2169 106),Z6588,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3013,(R (R Z7590 u40 40) u104 104),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z227 65),Z4316,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1298,(R Z5280 u84 84),Z1298,Z1298⟩,⟨Z2347,(R Z6846 u118 118),Z2347,Z2347⟩,⟨(R u63 Z3240 63),(R Z7766 u118 118),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4742 u72 72),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5614,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),(R (R Z7002 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3498⟩,⟨⟨Z669,Z4958,Z669,Z669⟩,⟨Z1894,Z6028,Z1894,Z1894⟩,⟨(R u63 Z2808 63),(R (R Z7325 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4070,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1069,Z5160,Z1069,Z1069⟩,⟨Z2192,Z6660,Z2192,Z2192⟩,⟨Z3071,(R Z7628 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4400,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1366,Z5421,Z1366,Z1366⟩,⟨(R u106 Z2391 106),(R Z6889 u92 92),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R (R (R Z7825 u40 40) u104 104) u108 108) u118 118),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z512,(R (R Z4781 u72 72) u84 84),Z512,Z512⟩,⟨(R u106 Z1753 106),Z5766,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2636 113),Z7026,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3579⟩,⟨⟨Z715,Z4989,Z715,Z715⟩,⟨Z1924,(R Z6152 u108 108),Z1924,Z1924⟩,⟨Z2860,(R (R (R Z7378 u40 40) u104 104) u108 108),Z2860,Z2860⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4130,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1158 88),(R Z5222 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u48 Z2248 48),(R Z6726 u108 108),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u128 128),(R (R (R (R Z7671 u40 40) u92 92) u104 104) u118 118),(R (R (R Z3123 u92 92) u108 108) u128 128),(R (R (R Z3123 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z343 79),Z4492,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1408,Z5527,Z1408,Z1408⟩,⟨(R u49 Z2511 49),Z6940,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3394⟩,⟨⟨Z569,(R Z4866 u72 72),Z569,Z569⟩,⟨Z1809,Z5802,Z1809,Z1809⟩,⟨Z2679,(R Z7077 u108 108),Z2679,Z2679⟩,Z3641⟩,⟨⟨(R u79 Z753 79),Z5026,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1968,Z6316,Z1968,Z1968⟩,⟨(R u113 Z2943 113),(R (R Z7432 u92 92) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3858⟩⟩,⟨⟨⟨Z166,(R Z4202 u84 84),Z166,Z166⟩,⟨(R Z1259 u17 17),(R Z5245 u84 84),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2305,(R Z6788 u108 108),Z2305,Z2305⟩,⟨Z3177,(R Z7743 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z434 65),Z4676,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1483 94),Z5560,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2536 113),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3454⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4919,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1838,Z5868,Z1838,Z1838⟩,⟨(R u113 Z2738 113),(R Z7143 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3703⟩,⟨⟨Z917,Z5056,Z917,Z917⟩,⟨(R Z2025 u104 104),(R Z6472 u92 92),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2990 u42 42),(R Z7477 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z940 u17 17),(R Z5065 u84 84),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2102,Z6540,Z2102,Z2102⟩,⟨(R u106 Z2997 106),(R Z7484 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z189 u72 72),(R Z4222 u84 84),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1282,(R Z5255 u84 84),Z1282,Z1282⟩,⟨Z2327,(R Z6816 u118 118),Z2327,Z2327⟩,⟨(R Z3201 u30 30),(R (R Z7750 u40 40) u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z447 65),Z4704,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5572,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u49 Z2542 49),(R (R Z6980 u92 92) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3462⟩,⟨⟨(R u15 Z634 15),(R Z4925 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1860,(R Z5934 u108 108),Z1860,Z1860⟩,⟨(R Z2750 u118 118),(R Z7163 u108 108),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4028 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z985 18),Z5114,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u106 Z2180 106),Z6616,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3042,Z7597,Z3042,Z3042⟩⟩,⟨⟨(R u65 Z239 65),Z4348,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1311 u30 30),(R Z5290 u84 84),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2356,(R (R Z6866 u40 40) u104 104),Z2356,Z2356⟩,⟨(R u127 Z3254 127),(R Z7788 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4749 u72 72),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5641,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),Z7010,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3517⟩,⟨⟨Z693,Z4971,Z693,Z693⟩,⟨Z1901,Z6068,Z1901,Z1901⟩,⟨(R u63 Z2826 63),(R Z7333 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4088,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1075,Z5178,Z1075,Z1075⟩,⟨(R Z2212 u47 47),(R (R Z6684 u108 108) u118 118),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3087,(R (R Z7647 u92 92) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z4416,(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5429,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6899 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3324,(R (R Z7831 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z539 79),(R Z4814 u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1770,Z5778,Z1770,Z1770⟩,⟨Z2664,(R Z7032 u118 118),Z2664,Z2664⟩,Z3593⟩,⟨⟨(R u15 Z727 15),Z4999,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1933,(R Z6248 u92 92),Z1933,Z1933⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7390 u108 108) u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4140,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,(R Z5229 u84 84),Z1167,Z1167⟩,⟨(R u48 Z2259 48),Z6738,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u63 Z3140 63),(R (R Z7681 u92 92) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4582,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1417 u32 32),Z5545,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u113 Z2525 113),(R Z6959 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3417⟩,⟨⟨Z581,(R Z4889 u72 72),Z581,Z581⟩,⟨Z1817,Z5809,Z1817,Z1817⟩,⟨Z2690,(R (R Z7100 u40 40) u104 104),Z2690,Z2690⟩,Z3654⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5034,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1975 u118 118),Z6416,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u113 Z2955 113),(R Z7451 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3980 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R Z5071 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z2112 106),Z6556,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3004,(R Z7570 u92 92),Z3004,Z3004⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R Z4242 u84 84),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1287,(R Z5271 u84 84),Z1287,Z1287⟩,⟨Z2331,(R Z6825 u92 92),Z2331,Z2331⟩,⟨(R u94 Z3213 94),Z7756,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z459,(R Z4733 u72 72),Z459,Z459⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5578,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u49 Z2546 49),(R (R Z6994 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3467⟩,⟨⟨(R u79 Z647 79),(R Z4931 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1868 u108 108),(R Z5984 u92 92),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u22 Z2766 22),(R Z7170 u118 118),(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4048 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,Z5151,Z1023,Z1023⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R (R Z6636 u40 40) u104 104) u108 108),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3051 127),(R (R Z7614 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u22 Z250 22),Z4366,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u94 Z1333 94),(R Z5302 u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u48 Z2364 48),(R Z6875 u108 108),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3260 127),(R (R (R Z7801 u40 40) u104 104) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z499,(R Z4759 u72 72),Z499,Z499⟩,⟨(R Z1733 u42 42),Z5675,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2622 113),(R (R Z7016 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3542⟩,⟨⟨(R Z697 u30 30),Z4978,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1911,Z6088,Z1911,Z1911⟩,⟨(R u127 Z2846 127),(R (R Z7338 u92 92) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3767⟩⟩,⟨⟨⟨Z88,Z4104,Z88,Z88⟩,⟨(R u22 (R u18 Z1095 18) 22),Z5186,(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨Z2235,(R Z6712 u118 118),Z2235,Z2235⟩,⟨Z3094,(R (R Z7658 u92 92) u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z308 15),Z4422,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1393 u95 95),Z5512,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u48 Z2467 48),(R Z6930 u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3351,(R Z7843 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z550 79),(R Z4820 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1789,Z5786,Z1789,Z1789⟩,⟨Z2668,(R (R Z7061 u40 40) u104 104),Z2668,Z2668⟩,Z3613⟩,⟨⟨(R u15 Z732 15),Z5016,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1943,(R (R Z6268 u40 40) u104 104),Z1943,Z1943⟩,⟨(R u49 Z2920 49),(R Z7418 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3832⟩⟩,⟨⟨⟨Z158,Z4160,Z158,Z158⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z5234 u84 84),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R Z2266 u42 42),(R Z6746 u118 118),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u127 Z3154 127),(R (R Z7687 u92 92) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4604,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1470 u30 30),Z5550,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2529 113),Z6965,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3433⟩,⟨⟨Z588,(R Z4904 u84 84),Z588,Z588⟩,⟨Z1822,Z5816,Z1822,Z1822⟩,⟨(R Z2697 u84 84),(R Z7105 u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3680⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5045,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1990,Z6436,Z1990,Z1990⟩,⟨Z2965,(R (R Z7461 u40 40) u104 104),Z2965,Z2965⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3994 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,Z5103,Z969,Z969⟩,⟨Z2135,(R (R Z6576 u40 40) u104 104),Z2135,Z2135⟩,⟨(R u106 Z3008 106),(R (R Z7576 u92 92) u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4250 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1292,(R Z5276 u84 84),Z1292,Z1292⟩,⟨Z2343,(R (R Z6841 u40 40) u104 104),Z2343,Z2343⟩,⟨(R u63 Z3234 63),(R (R Z7761 u108 108) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4738 u72 72),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5585,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6998,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3493⟩,⟨⟨(R u79 Z658 79),(R Z4936 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1873,Z6008,Z1873,Z1873⟩,⟨(R u22 Z2773 22),Z7304,(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3735⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4064,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1049 u17 17),Z5156,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R (R Z6648 u40 40) u104 104) u118 118),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3062 127),(R Z7623 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u22 Z267 22),Z4390,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1357,(R Z5310 u84 84),Z1357,Z1357⟩,⟨(R u106 Z2381 106),(R Z6881 u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7813 u118 118),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4775 u72 72) u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1737 u42 42),Z5759,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2633 113),(R (R (R Z7020 u40 40) u104 104) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3572⟩,⟨⟨Z706,Z4985,Z706,Z706⟩,⟨Z1920,Z6136,Z1920,Z1920⟩,⟨(R u127 Z2852 127),(R (R Z7355 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4120,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),(R Z5212 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2240 u108 108),(R Z6719 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3119 u92 92) u128 128),(R (R (R (R Z7668 u40 40) u92 92) u104 104) u108 108),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u15 Z320 15),Z4468,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1402,Z5522,Z1402,Z1402⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6936,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3359,(R Z7849 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z557 79),(R Z4825 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1799,Z5791,Z1799,Z1799⟩,⟨Z2672,Z7073,Z2672,Z2672⟩,Z3635⟩,⟨⟨(R u79 Z748 79),Z5021,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1950 u40 40),(R Z6288 u118 118),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2929 49),(R Z7428 u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3849⟩⟩,⟨⟨⟨Z163,Z4188,Z163,Z163⟩,⟨Z1238,(R Z5241 u84 84),Z1238,Z1238⟩,⟨Z2302,(R Z6777 u118 118),Z2302,Z2302⟩,⟨(R u127 Z3165 127),(R Z7739 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4640,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1480 94),Z5556,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2533 113),(R Z6972 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3449⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4915,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1832,Z5856,Z1832,Z1832⟩,⟨(R u49 Z2706 49),(R (R Z7130 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3688⟩,⟨⟨(R u22 (R u18 Z876 18) 22),Z5050,(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨Z2016,(R Z6460 u92 92),Z2016,Z2016⟩,⟨(R Z2986 u42 42),(R (R Z7471 u40 40) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4004 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z978,Z5109,Z978,Z978⟩,⟨(R u106 Z2170 106),(R Z6596 u118 118),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3018,Z7591,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z232 65),Z4318,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1302 18),(R Z5282 u84 84),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2348,(R (R Z6849 u40 40) u104 104),Z2348,Z2348⟩,⟨(R u63 Z3241 63),Z7767,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4743 u72 72),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5616,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),Z7003,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3500⟩,⟨⟨Z671,Z4963,Z671,Z671⟩,⟨Z1896,Z6032,Z1896,Z1896⟩,⟨(R u63 Z2811 63),Z7326,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3758⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4072,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1070 u86 86),Z5162,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2193,(R Z6668 u118 118),Z2193,Z2193⟩,⟨Z3074,(R Z7630 u118 118),Z3074,Z3074⟩⟩,⟨⟨(R Z295 u72 72),Z4404,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1367,Z5422,Z1367,Z1367⟩,⟨(R u106 Z2392 106),Z6892,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3317,(R (R (R Z7826 u40 40) u104 104) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4782 u72 72) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u106 Z1755 106),Z5767,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2647,(R Z7027 u108 108),Z2647,Z2647⟩,Z3581⟩,⟨⟨(R u94 Z716 94),Z4990,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1929,Z6156,Z1929,Z1929⟩,⟨(R Z2880 u40 40),(R (R Z7380 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4132,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1159 88),(R Z5223 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u48 Z2249 48),(R Z6729 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3124,(R (R (R Z7672 u40 40) u92 92) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z344 79),Z4504,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1409,Z5529,Z1409,Z1409⟩,⟨(R u49 Z2514 49),(R Z6941 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3395⟩,⟨⟨Z574,(R Z4867 u72 72),Z574,Z574⟩,⟨Z1812,Z5804,Z1812,Z1812⟩,⟨Z2681,(R Z7080 u118 118),Z2681,Z2681⟩,Z3642⟩,⟨⟨(R u79 Z755 79),Z5027,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6332 u108 108),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2946 113),(R Z7433 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3860⟩⟩,⟨⟨⟨Z167,(R Z4206 u84 84),Z167,Z167⟩,⟨Z1262,(R Z5246 u84 84),Z1262,Z1262⟩,⟨(R Z2317 u47 47),(R Z6791 u118 118),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3194,Z7744,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z437 65),Z4686,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1491,Z5561,Z1491,Z1491⟩,⟨(R u113 Z2537 113),(R Z6976 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3455⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4920,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R Z1843 u40 40),Z5872,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2739 113),(R (R (R Z7153 u40 40) u104 104) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3704⟩,⟨⟨Z922,(R Z5058 u84 84),Z922,Z922⟩,⟨(R Z2027 u104 104),(R (R Z6476 u92 92) u108 108),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2991 u42 42),Z7478,(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3915,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z941 u17 17),(R Z5067 u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z2107 u42 42),(R (R Z6544 u40 40) u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3001 106),(R Z7486 u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4230 u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1283,(R Z5256 u84 84),Z1283,Z1283⟩,⟨Z2328,(R Z6819 u92 92),Z2328,Z2328⟩,⟨(R Z3203 u30 30),(R (R Z7751 u40 40) u104 104),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u65 Z449 65),Z4708,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1536 94),Z5574,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2543 49),(R Z6981 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3463⟩,⟨⟨Z643,(R Z4927 u84 84),Z643,Z643⟩,⟨(R (R Z1865 u104 104) u108 108),Z5960,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2755,(R (R Z7165 u108 108) u118 118),Z2755,Z2755⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4032 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u18 Z986 18),Z5118,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u106 Z2181 106),(R Z6624 u118 118),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3045 127),Z7599,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z244,Z4350,Z244,Z244⟩,⟨(R u94 Z1320 94),(R Z5298 u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2358,(R (R (R Z6867 u40 40) u104 104) u118 118),Z2358,Z2358⟩,⟨(R u127 Z3255 127),(R Z7792 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4750 u72 72),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5645,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),(R Z7011 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3531⟩,⟨⟨(R Z694 u30 30),Z4973,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1905,(R (R Z6076 u40 40) u104 104),Z1905,Z1905⟩,⟨(R u127 Z2834 127),(R Z7335 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4092,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 (R u18 Z1082 18) 22),Z5181,(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨(R Z2214 u47 47),(R Z6688 u108 108),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3091,(R Z7648 u92 92),Z3091,Z3091⟩⟩,⟨⟨Z300,Z4418,Z300,Z300⟩,⟨(R (R Z1389 u92 92) u95 95),Z5470,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6917,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3325,(R (R (R Z7832 u40 40) u104 104) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z543 79),(R Z4816 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1783,Z5780,Z1783,Z1783⟩,⟨Z2665,Z7033,Z2665,Z2665⟩,Z3594⟩,⟨⟨(R u15 Z728 15),Z5012,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1934,Z6256,Z1934,Z1934⟩,⟨(R u88 Z2892 88),(R Z7395 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4154,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1168,(R Z5230 u84 84),Z1168,Z1168⟩,⟨(R u48 Z2260 48),(R (R Z6741 u40 40) u104 104),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3151 127),(R Z7682 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4588,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1447,Z5546,Z1447,Z1447⟩,⟨(R u113 Z2526 113),Z6961,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3418⟩,⟨⟨Z585,(R Z4892 u72 72),Z585,Z585⟩,⟨Z1818,Z5810,Z1818,Z1818⟩,⟨Z2694,Z7101,Z2694,Z2694⟩,Z3661⟩,⟨⟨(R u15 Z763 15),Z5035,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z6424 u40 40) u104 104),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u113 Z2956 113),(R (R Z7454 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3982 u72 72) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z965 u84 84),(R Z5072 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2113 106),(R Z6564 u118 118),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3005 106),(R (R (R Z7571 u40 40) u92 92) u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z194,(R Z4244 u84 84),Z194,Z194⟩,⟨Z1288,(R Z5272 u84 84),Z1288,Z1288⟩,⟨Z2340,(R (R Z6827 u92 92) u118 118),Z2340,Z2340⟩,⟨(R u94 Z3222 94),(R Z7757 u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z465,(R (R Z4734 u72 72) u84 84),Z465,Z465⟩,⟨(R u94 Z1545 94),Z5579,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2547 49),Z6995,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3488⟩,⟨⟨(R u79 Z648 79),(R Z4932 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5992,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2767,(R Z7295 u92 92),Z2767,Z2767⟩,Z3729⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4052,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u22 Z1025 22),Z5152,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z6640 u40 40) u104 104),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3056 127),(R (R Z7617 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u22 Z261 22),Z4370,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5304 u84 84),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2368,(R (R Z6876 u108 108) u118 118),Z2368,Z2368⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z7806 u118 118),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4770 u72 72) u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1734 u42 42),Z5696,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2623 113),(R (R (R Z7017 u40 40) u104 104) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3553⟩,⟨⟨Z702,Z4979,Z702,Z702⟩,⟨Z1913,Z6108,Z1913,Z1913⟩,⟨(R u127 Z2847 127),(R Z7339 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4111,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),Z5190,(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R Z2236 u108 108),Z6713,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3096,(R (R (R Z7660 u40 40) u92 92) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z309 15),Z4436,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1396,Z5515,Z1396,Z1396⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),Z6931,(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨Z3352,(R (R Z7844 u108 108) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z551 79),(R Z4821 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1796,Z5787,Z1796,Z1796⟩,⟨Z2669,(R Z7066 u118 118),Z2669,Z2669⟩,Z3620⟩,⟨⟨(R u15 Z735 15),Z5018,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1944,Z6272,Z1944,Z1944⟩,⟨(R u49 Z2921 49),(R Z7424 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3842⟩⟩,⟨⟨⟨Z159,Z4168,Z159,Z159⟩,⟨(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R Z5237 u84 84),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88)⟩,⟨Z2295,Z6764,Z2295,Z2295⟩,⟨(R u127 Z3162 127),Z7733,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z406,Z4612,Z406,Z406⟩,⟨(R Z1471 u30 30),Z5551,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2530 113),(R Z6966 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3434⟩,⟨⟨Z590,Z4907,Z590,Z590⟩,⟨Z1826,Z5826,Z1826,Z1826⟩,⟨(R Z2698 u84 84),(R (R (R Z7111 u40 40) u92 92) u104 104),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3683⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5046,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z6444 u118 118),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨Z2972,(R (R Z7468 u40 40) u104 104),Z2972,Z2972⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3996 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z972 18),Z5105,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u106 Z2167 106),Z6580,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3010 106),(R Z7577 u92 92),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4252 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u18 Z1296 18),(R Z5277 u84 84),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2344,(R Z6843 u108 108),Z2344,Z2344⟩,⟨(R u63 Z3237 63),(R Z7764 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4739 u72 72),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5586,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6999 u118 118),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3495⟩,⟨⟨(R u79 Z659 79),Z4952,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1885,(R Z6012 u108 108),Z1885,Z1885⟩,⟨Z2774,(R Z7305 u118 118),Z2774,Z2774⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4066,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1063,Z5157,Z1063,Z1063⟩,⟨Z2189,(R (R Z6652 u40 40) u104 104),Z2189,Z2189⟩,⟨(R u127 Z3063 127),(R (R Z7625 u108 108) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z282,Z4392,Z282,Z282⟩,⟨Z1363,(R Z5311 u84 84),Z1363,Z1363⟩,⟨Z2382,Z6886,Z2382,Z2382⟩,⟨(R u63 Z3269 63),(R (R (R Z7823 u40 40) u104 104) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4778 u72 72) u84 84),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u106 Z1749 106),Z5760,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2634 113),(R (R Z7021 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3575⟩,⟨⟨(R u94 Z707 94),Z4986,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1922,Z6140,Z1922,Z1922⟩,⟨Z2855,(R Z7357 u108 108),Z2855,Z2855⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4122 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1154 u24 24),(R Z5219 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2241,Z6721,Z2241,Z2241⟩,⟨(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R (R Z7669 u40 40) u92 92) u104 104),(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R (R Z3120 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z340 79),Z4480,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1403,Z5523,Z1403,Z1403⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),Z6937,(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨Z3392,(R Z7851 u118 118),Z3392,Z3392⟩⟩,⟨⟨Z562,(R Z4829 u72 72),Z562,Z562⟩,⟨Z1800,Z5794,Z1800,Z1800⟩,⟨Z2673,(R (R Z7075 u40 40) u104 104),Z2673,Z2673⟩,Z3637⟩,⟨⟨(R u79 Z750 79),Z5023,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1957,Z6292,Z1957,Z1957⟩,⟨(R u49 Z2932 49),(R (R Z7429 u92 92) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3854⟩⟩,⟨⟨⟨Z164,(R Z4194 u84 84),Z164,Z164⟩,⟨Z1247,(R Z5242 u84 84),Z1247,Z1247⟩,⟨Z2303,(R Z6781 u92 92),Z2303,Z2303⟩,⟨(R u127 Z3166 127),(R (R Z7741 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4644,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 Z1481 94),Z5557,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2534 113),(R Z6973 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3451⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4916,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1833,Z5860,Z1833,Z1833⟩,⟨(R u49 Z2707 49),(R Z7132 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3697⟩,⟨⟨(R u22 (R u18 Z877 18) 22),Z5054,(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨Z2019,(R Z6464 u92 92),Z2019,Z2019⟩,⟨(R Z2988 u42 42),(R (R (R Z7472 u40 40) u104 104) u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4012 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z979,Z5110,Z979,Z979⟩,⟨(R u106 Z2171 106),Z6600,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3024 63),(R Z7592 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4322,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u18 Z1303 18),(R Z5283 u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u48 Z2350 48),(R Z6851 u108 108),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u63 Z3245 63),(R Z7774 u118 118),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z486,(R Z4745 u72 72),Z486,Z486⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5617,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z7007 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3505⟩,⟨⟨Z684,Z4966,Z684,Z684⟩,⟨Z1897,Z6040,Z1897,Z1897⟩,⟨(R u63 Z2814 63),(R Z7327 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4076,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1071 u86 86),Z5163,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2197,Z6672,Z2197,Z2197⟩,⟨Z3079,(R Z7632 u118 118),Z3079,Z3079⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z4410,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1381,Z5423,Z1381,Z1381⟩,⟨(R u106 Z2393 106),(R (R Z6894 u40 40) u104 104),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3318,(R (R Z7827 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4783 u72 72) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u106 Z1756 106),Z5774,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2656,(R Z7028 u108 108),Z2656,Z2656⟩,Z3587⟩,⟨⟨(R u94 Z717 94),Z4993,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1930,(R Z6164 u118 118),Z1930,Z1930⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7381 u40 40) u104 104) u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4134,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1161 88),(R Z5225 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2250,Z6732,Z2250,Z2250⟩,⟨(R u63 Z3127 63),(R (R Z7676 u92 92) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4508,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1410,Z5530,Z1410,Z1410⟩,⟨(R u49 Z2515 49),Z6942,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3397⟩,⟨⟨Z578,(R Z4870 u72 72),Z578,Z578⟩,⟨Z1813,Z5805,Z1813,Z1813⟩,⟨Z2684,(R Z7095 u92 92),Z2684,Z2684⟩,Z3644⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z5028,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R Z1972 u104 104),(R Z6344 u118 118),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2947 113),(R (R Z7446 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3861⟩⟩,⟨⟨⟨Z176,(R Z4214 u84 84),Z176,Z176⟩,⟨Z1264,(R Z5248 u84 84),Z1264,Z1264⟩,⟨(R Z2318 u47 47),(R Z6806 u92 92),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3198,(R Z7746 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z440 65),Z4688,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1499 u95 95),Z5563,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2538 113),(R (R Z6977 u92 92) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3456⟩,⟨⟨Z618,(R Z4922 u84 84),Z618,Z618⟩,⟨Z1847,Z5874,Z1847,Z1847⟩,⟨(R u113 Z2743 113),(R (R Z7155 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3706⟩,⟨⟨Z925,(R Z5059 u84 84),Z925,Z925⟩,⟨(R Z2028 u104 104),(R (R Z6488 u92 92) u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2992,(R Z7480 u108 108),Z2992,Z2992⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3975 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z960,(R Z5068 u84 84),Z960,Z960⟩,⟨(R Z2108 u42 42),Z6548,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3002,(R Z7568 u92 92),Z3002,Z3002⟩⟩,⟨⟨(R Z191 u84 84),(R Z4232 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1285,(R Z5268 u84 84),Z1285,Z1285⟩,⟨Z2329,(R (R (R Z6822 u40 40) u92 92) u104 104),Z2329,Z2329⟩,⟨Z3209,(R (R (R Z7752 u40 40) u104 104) u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z450 65),Z4728,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 (R u94 Z1538 94) 96),Z5575,(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨(R u49 Z2544 49),Z6992,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3464⟩,⟨⟨(R u79 Z645 79),(R Z4928 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5968,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u22 Z2757 22),(R Z7166 u108 108),(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4040 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z990,Z5129,Z990,Z990⟩,⟨(R u106 Z2182 106),Z6628,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3049 127),Z7604,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z247,Z4362,Z247,Z247⟩,⟨(R u94 Z1321 94),(R Z5300 u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u48 Z2362 48),(R (R Z6868 u40 40) u104 104),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3257 127),(R (R (R Z7798 u40 40) u104 104) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z496,(R (R Z4751 u72 72) u84 84),Z496,Z496⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5650,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),Z7012,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3536⟩,⟨⟨(R Z695 u30 30),Z4974,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1906,Z6080,Z1906,Z1906⟩,⟨(R u127 Z2837 127),(R (R (R Z7336 u40 40) u92 92) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4098,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),Z5182,(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R Z2215 u47 47),(R Z6696 u118 118),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3092,(R (R Z7650 u92 92) u118 118),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z302 15),Z4419,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5472,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6920 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3327,(R Z7834 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z544 79),(R Z4817 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1786,Z5781,Z1786,Z1786⟩,⟨Z2666,(R Z7034 u118 118),Z2666,Z2666⟩,Z3595⟩,⟨⟨(R u15 Z729 15),Z5013,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1941,Z6260,Z1941,Z1941⟩,⟨(R (R (R Z2906 u104 104) u118 118) u128 128),(R Z7411 u92 92),(R (R (R Z2906 u104 104) u118 118) u128 128),(R (R (R Z2906 u104 104) u118 118) u128 128)⟩,Z3830⟩⟩,⟨⟨⟨Z141,Z4155,Z141,Z141⟩,⟨Z1171,(R Z5232 u84 84),Z1171,Z1171⟩,⟨(R u48 Z2261 48),Z6744,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3152 127),(R (R Z7683 u92 92) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4592,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1468 u30 30),Z5548,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2527 113),Z6962,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3420⟩,⟨⟨Z586,(R Z4901 u72 72),Z586,Z586⟩,⟨Z1820,Z5814,Z1820,Z1820⟩,⟨(R Z2695 u84 84),(R Z7102 u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3670⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5042,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1977,Z6428,Z1977,Z1977⟩,⟨(R u113 Z2958 113),(R Z7459 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3984 u72 72) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),Z5088,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2115 106),Z6568,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3006,(R Z7572 u92 92),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z201 1),(R Z4246 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u18 Z1290 18),(R Z5274 u84 84),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2341,(R Z6828 u92 92),Z2341,Z2341⟩,⟨(R (R Z3224 u118 118) u128 128),(R Z7759 u108 108),(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨Z471,(R Z4736 u72 72),Z471,Z471⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5580,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6996 u108 108),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3489⟩,⟨⟨(R u79 Z656 79),(R Z4934 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5996,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u22 Z2768 22),Z7297,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4054 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1031 22),Z5154,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z6644 u40 40) u104 104),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3057 127),(R Z7621 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z262,Z4374,Z262,Z262⟩,⟨Z1341,(R Z5305 u84 84),Z1341,Z1341⟩,⟨(R u106 Z2379 106),(R Z6877 u108 108),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3265 63),(R Z7809 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4771 u72 72) u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1735,Z5755,Z1735,Z1735⟩,⟨(R u113 Z2624 113),(R (R Z7018 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3560⟩,⟨⟨(R u94 Z703 94),Z4981,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1917,Z6120,Z1917,Z1917⟩,⟨(R u127 Z2849 127),(R (R Z7341 u92 92) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4114,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1129,Z5192,Z1129,Z1129⟩,⟨(R Z2237 u108 108),Z6715,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3099,(R (R Z7665 u92 92) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z315 15),Z4448,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1397,Z5518,Z1397,Z1397⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),Z6933,(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨Z3355,(R (R Z7846 u108 108) u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z555 79),(R Z4823 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1797,Z5788,Z1797,Z1797⟩,⟨Z2670,Z7069,Z2670,Z2670⟩,Z3632⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5019,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1947 u40 40),(R Z6276 u108 108),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u49 Z2926 49),(R Z7425 u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3847⟩⟩,⟨⟨⟨Z160,Z4180,Z160,Z160⟩,⟨Z1235,(R Z5238 u84 84),Z1235,Z1235⟩,⟨Z2300,(R (R Z6772 u40 40) u104 104),Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R (R Z7734 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4616,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 Z1478 94),Z5553,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2531 113),Z6967,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3436⟩,⟨⟨Z591,Z4908,Z591,Z591⟩,⟨Z1827,Z5854,Z1827,Z1827⟩,⟨(R Z2699 u84 84),(R (R Z7113 u92 92) u108 108),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3684⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5048,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2001 u40 40) u47 47),Z6448,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2978,(R (R (R Z7469 u40 40) u104 104) u108 108),Z2978,Z2978⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3998 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z973 18),Z5106,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u106 Z2168 106),(R Z6584 u108 108),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3011 106),Z7588,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z226 65),Z4314,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u18 Z1297 18),(R Z5279 u84 84),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2345,Z6844,Z2345,Z2345⟩,⟨(R u63 Z3238 63),Z7765,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4741 u72 72),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1659,Z5611,Z1659,Z1659⟩,⟨(R u113 Z2569 113),Z7001,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3496⟩,⟨⟨(R u79 Z660 79),Z4957,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1886,Z6016,Z1886,Z1886⟩,⟨Z2806,(R Z7320 u92 92),Z2806,Z2806⟩,Z3739⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4068,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1065,Z5159,Z1065,Z1065⟩,⟨Z2191,(R Z6656 u108 108),Z2191,Z2191⟩,⟨Z3068,(R Z7626 u108 108),Z3068,Z3068⟩⟩,⟨⟨Z291,Z4398,Z291,Z291⟩,⟨Z1364,(R Z5312 u84 84),Z1364,Z1364⟩,⟨Z2383,Z6888,Z2383,Z2383⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R (R Z7824 u40 40) u104 104) u108 108),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z506,(R (R Z4779 u72 72) u84 84),Z506,Z506⟩,⟨(R u106 Z1752 106),Z5765,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2635 113),(R Z7025 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3578⟩,⟨⟨(R u94 Z714 94),Z4988,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1923,(R (R Z6144 u40 40) u104 104),Z1923,Z1923⟩,⟨Z2859,(R Z7360 u118 118),Z2859,Z2859⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4124 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1156 88),(R Z5220 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u48 Z2247 48),(R (R Z6724 u40 40) u104 104),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R (R Z7670 u40 40) u92 92) u104 104),(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R (R Z3122 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z341 79),Z4484,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1404,Z5524,Z1404,Z1404⟩,⟨(R u49 Z2509 49),(R (R Z6939 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3393,(R Z7852 u118 118),Z3393,Z3393⟩⟩,⟨⟨Z565,(R Z4865 u72 72),Z565,Z565⟩,⟨Z1808,Z5795,Z1808,Z1808⟩,⟨Z2678,Z7076,Z2678,Z2678⟩,Z3639⟩,⟨⟨(R u79 Z751 79),Z5024,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1959,(R Z6304 u92 92),Z1959,Z1959⟩,⟨(R u113 Z2940 113),(R Z7431 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3855⟩⟩,⟨⟨⟨Z165,(R Z4198 u84 84),Z165,Z165⟩,⟨Z1248,(R Z5244 u84 84),Z1248,Z1248⟩,⟨Z2304,(R (R Z6786 u40 40) u104 104),Z2304,Z2304⟩,⟨Z3175,Z7742,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z426 1),Z4648,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1482 94),Z5558,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2535 113),(R Z6974 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3452⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4918,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1834,Z5862,Z1834,Z1834⟩,⟨(R u49 Z2719 49),(R Z7135 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3699⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z5055,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R Z2024 u104 104),(R (R (R Z6468 u40 40) u92 92) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2989 u42 42),(R (R Z7473 u40 40) u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4016 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z980,Z5112,Z980,Z980⟩,⟨(R u106 Z2172 106),(R (R Z6604 u40 40) u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3025 63),(R Z7595 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4336,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1304,(R Z5284 u84 84),Z1304,Z1304⟩,⟨(R u48 Z2351 48),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R (R Z7777 u40 40) u104 104) u108 108),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z488,(R Z4746 u72 72),Z488,Z488⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5622,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,Z7008,Z2594,Z2594⟩,Z3506⟩,⟨⟨Z689,Z4969,Z689,Z689⟩,⟨Z1899,Z6052,Z1899,Z1899⟩,⟨(R u63 Z2815 63),(R Z7330 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4082,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u86 86),Z5164,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2198,(R Z6676 u108 108),Z2198,Z2198⟩,⟨Z3085,(R Z7644 u92 92),Z3085,Z3085⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z4412,(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨Z1382,Z5426,Z1382,Z1382⟩,⟨Z2394,Z6895,Z2394,Z2394⟩,⟨Z3320,(R (R (R Z7828 u40 40) u104 104) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z524 15),(R Z4799 u72 72),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1761,Z5776,Z1761,Z1761⟩,⟨Z2658,(R (R Z7029 u108 108) u118 118),Z2658,Z2658⟩,Z3589⟩,⟨⟨(R Z719 u80 80),Z4994,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1931,Z6168,Z1931,Z1931⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7382 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4136,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1162 88),(R Z5226 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2251,Z6733,Z2251,Z2251⟩,⟨(R u63 Z3128 63),(R (R Z7679 u92 92) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z349 u72 72),Z4512,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1414,Z5531,Z1414,Z1414⟩,⟨(R u49 Z2518 49),Z6943,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3399⟩,⟨⟨Z579,(R Z4871 u72 72),Z579,Z579⟩,⟨Z1814,Z5806,Z1814,Z1814⟩,⟨Z2685,Z7097,Z2685,Z2685⟩,Z3647⟩,⟨⟨(R u15 Z759 15),Z5030,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6404 u92 92),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u113 Z2952 113),(R Z7448 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3862⟩⟩,⟨⟨⟨Z182,(R Z4216 u84 84),Z182,Z182⟩,⟨Z1265,(R Z5252 u84 84),Z1265,Z1265⟩,⟨(R Z2319 u47 47),Z6809,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3199 u30 30),(R (R Z7748 u40 40) u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z441 65),Z4692,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z5564,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u113 Z2539 113),(R Z6978 u92 92),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3458⟩,⟨⟨(R u15 Z621 15),(R Z4923 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1848,Z5914,Z1848,Z1848⟩,⟨(R u113 Z2744 113),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3716⟩,⟨⟨Z926,(R Z5063 u84 84),Z926,Z926⟩,⟨Z2029,(R Z6492 u92 92),Z2029,Z2029⟩,⟨(R u106 Z2994 106),(R (R Z7481 u108 108) u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29871 ok29871)
