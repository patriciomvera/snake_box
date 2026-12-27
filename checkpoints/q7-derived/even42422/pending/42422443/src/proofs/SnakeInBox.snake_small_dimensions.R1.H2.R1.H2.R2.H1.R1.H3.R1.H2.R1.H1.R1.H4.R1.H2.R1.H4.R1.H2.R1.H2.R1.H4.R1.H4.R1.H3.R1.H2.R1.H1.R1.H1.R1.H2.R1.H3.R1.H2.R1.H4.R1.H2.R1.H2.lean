import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s40374 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 8117369107938839773192) (lf 57349)) (node (lf 2214830097) (lf 1117015865977405536) (lf 1098999263142838320) (lf 2214830097)) (node (lf 15369674949) (lf 8265105207707556298792) (lf 15369674949) (lf 15369674949)) (node (lf 15503777959) (lf 1062930883168428052) (lf 15503777959) (lf 15503777959))) (node (node (lf 92918464454791) (lf 3490145) (lf 8117396131735627300876) (lf 92918464454791)) (node (lf 57728186064937) (lf 9150449830861283524624) (lf 57728186064937) (lf 57728186064937)) (node (lf 1695889) (lf 1008922871206674484) (lf 1695889) (lf 1695889)) (node (lf 7718199347) (lf 860285396771553322) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035244966473436872712) (lf 107212852920344) (lf 8707773011286746021908) (lf 10035244966473436872712)) (node (lf 7583834161) (lf 864791188308672536) (lf 7583834161) (lf 7583834161)) (node (lf 1098999269653250196) (lf 9150548947436481200212) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056379) (lf 1062954527768805432) (lf 2056379) (lf 2056379))) (node (node (lf 1946378251) (lf 1080971124630487086) (lf 801731996492890150) (lf 1946378251)) (node (lf 35737953542169) (lf 9150422815860589019164) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832803997) (lf 860280996711710732) (lf 14832803997) (lf 14832803997)) (node (lf 3162371) (lf 122610311299164) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3506497) (lf 7231790286609372577804) (lf 1335435)) (node (lf 303139) (lf 1116971880478343184) (lf 945853785262669874) (lf 303139)) (node (lf 1630405) (lf 7822239238048180518958) (lf 1630405) (lf 1630405)) (node (lf 16846266603) (lf 107758515421220) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476787339) (lf 3482023) (lf 8707854071681992327180) (lf 11476787339)) (node (lf 129205167055019) (lf 9150593946049359642640) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020456222074355730) (lf 8855301946572114755638) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434528969722038816768052) (lf 1099000916034355242) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161191059) (lf 119859854393368) (lf 882798990016725028) (lf 14161191059)) (node (lf 1089971177395601554) (lf 1116998268757737496) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120885333) (lf 860264503768612872) (lf 8120885333) (lf 8120885333)) (node (lf 2105581) (lf 107759119622212) (lf 2105581) (lf 2105581))) (node (node (lf 10477894764999764770828) (lf 864793393975787578) (lf 8117369126630537445418) (lf 10477894764999764770828)) (node (lf 136351858475176) (lf 8265123215508996046876) (lf 136351858475176) (lf 136351858475176)) (node (lf 843877) (lf 1004413776973873164) (lf 843877) (lf 843877)) (node (lf 3408145) (lf 6272523563778688778248) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9463472261) (lf 3375437) (lf 945832893064970252) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 8043537100045640073232) (lf 1062950674377801784) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 8043735274921919152174) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131957302051044) (lf 14966128676) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 86321394720901) (lf 3473791) (lf 747678905225494548) (lf 86321394720901)) (node (lf 7315169293) (lf 92362466721816) (lf 7315169293) (lf 7315169293)) (node (lf 5704933397) (lf 7822347334334842257472) (lf 5704933397) (lf 5704933397)) (node (lf 16712130803) (lf 6980100144) (lf 16712130803) (lf 16712130803))) (node (node (lf 83418980840614172431630340) (lf 954870333855924252) (lf 828760191729549348) (lf 83418980840614172431630340)) (node (lf 11363716797751741415444) (lf 1080983764853276696) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 104575551798932480008470554) (lf 860285394489851912) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105595) (lf 108864469794886) (lf 2105595) (lf 2105595))) (node (node (lf 121506840682637) (lf 1008913531800387648) (lf 1062947375842476080) (lf 121506840682637)) (node (lf 1581243) (lf 963862685005807656) (lf 1581243) (lf 1581243)) (node (lf 1892515) (lf 860278798225293332) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 8117233999950018412552) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3211609) (lf 8707628891700623392780) (lf 11208302727)) (node (lf 31338833174565) (lf 1008885487811067920) (lf 8707809069770579001418) (lf 31338833174565)) (node (lf 1495254456089477132) (lf 1116992771199516724) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 1974385) (lf 1004411579695415334) (lf 1974385) (lf 1974385))) (node (node (lf 9731956871) (lf 927831143100301328) (lf 81370840170516) (lf 9731956871)) (node (lf 1071961176664260774) (lf 954858784151683096) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 7896161339924160348238) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121032761) (lf 1004423675128807474) (lf 8121032761) (lf 8121032761))) (node (node (lf 14429642899) (lf 1080971124227833896) (lf 1098986069003108388) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 7084333436405832597532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869909) (lf 1004423672310235144) (lf 6241869909) (lf 6241869909)) (node (lf 2105473) (lf 1062972121162809418) (lf 2105473) (lf 2105473))) (node (node (lf 1319067) (lf 1080980471888609364) (lf 1098986069003108400) (lf 1319067)) (node (lf 11806492703664705503264) (lf 7822284270745919422504) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7852564549) (lf 1004410478975811604) (lf 7852564549) (lf 7852564549)) (node (lf 3391789) (lf 6789149491433807593480) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 155655) (lf 3506487) (lf 9002839845076273135624) (lf 155655)) (node (lf 4362346521) (lf 756683904919994384) (lf 8707691962986127622194) (lf 4362346521)) (node (lf 1630279) (lf 8855419032465845207080) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 105014500835364) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9731907717) (lf 3195235) (lf 7305793435686459179020) (lf 9731907717)) (node (lf 101166412513416) (lf 9150512881256066826256) (lf 101166412513416) (lf 101166412513416)) (node (lf 1974417) (lf 1008923970718318644) (lf 1974417) (lf 1974417)) (node (lf 16443662515) (lf 1004410480452206634) (lf 16443662515) (lf 16443662515))) (node (node (lf 88520417976457) (lf 95668450738200) (lf 9003001981259928535060) (lf 88520417976457)) (node (lf 62126769446929) (lf 1080963973643681816) (lf 62126769446929) (lf 62126769446929)) (node (lf 5839052823) (lf 9150666041026793046100) (lf 5839052823) (lf 5839052823)) (node (lf 16846250171) (lf 891820484734795844) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361555) (lf 107215269134388) (lf 990883183661023270) (lf 10537361555)) (node (lf 66524279119897) (lf 9150449837458353291292) (lf 66524279119897) (lf 66524279119897)) (node (lf 778331) (lf 860285394758287372) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 1098999268176199772) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 8117234002149041668108) (lf 7158066364012550996100)) (node (lf 1368227) (lf 7084252365015470014480) (lf 9003001997752602951730) (lf 1368227)) (node (lf 13289160840) (lf 7822257252446690033710) (lf 13289160840) (lf 13289160840)) (node (lf 16040943787) (lf 122608834625572) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3195253) (lf 9003074034455920082956) (lf 13624500363)) (node (lf 1053937981793255562) (lf 85765396856856) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 133605361361107) (lf 8855392018564662329398) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641320661) (lf 122607894986800) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14161240211) (lf 131954482479128) (lf 1062942977795899428) (lf 14161240211)) (node (lf 31339638579221) (lf 1080977167783411736) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120885273) (lf 666607518017028104) (lf 8120885273) (lf 8120885273)) (node (lf 2007261) (lf 1062972120760156228) (lf 2007261) (lf 2007261))) (node (node (lf 10478164980977407000588) (lf 981886984287633466) (lf 8707746001783609655338) (lf 10478164980977407000588)) (node (lf 11584834533905444192282) (lf 9150666010240467468316) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 843811) (lf 1004423672578670604) (lf 843811) (lf 843811)) (node (lf 3522833) (lf 7305541231908302716936) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3408207) (lf 1098955282677268492) (lf 13221601413)) (node (lf 127005338443943) (lf 783705503489703952) (lf 7748542345840383574084) (lf 127005338443943)) (node (lf 6241738821) (lf 8043744282121173909550) (lf 6241738821) (lf 6241738821)) (node (lf 7584210991) (lf 134153237332004) (lf 7584210991) (lf 7584210991))) (node (node (lf 85771571798154) (lf 878287698908119056) (lf 7231889370199221420052) (lf 85771571798154)) (node (lf 1351139265060569100) (lf 927833887449874456) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 64327135158341) (lf 8043735284817523802176) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880279) (lf 134153237332016) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670533) (lf 1008913529384468508) (lf 945853783786012708) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 1117024657037197336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 882780300131205128) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105535) (lf 1062958370959122502) (lf 2105535) (lf 2105535))) (node (node (lf 14832345237) (lf 954876383787122766) (lf 909828284765110320) (lf 14832345237)) (node (lf 532543) (lf 1116985074618105896) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 765693306889125908) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 74770012209160) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 882782497342357516) (lf 11208417415)) (node (lf 26940786663433) (lf 7822239221555506102288) (lf 9003074072938827055186) (lf 26940786663433)) (node (lf 12322920488879339913230) (lf 927847081589604404) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13577380161132323242088) (lf 1004418176765280294) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706443) (lf 963859940119330832) (lf 7305712375291212873748) (lf 13892706443)) (node (lf 3288719401) (lf 1080959575597105176) (lf 3288719401) (lf 3288719401)) (node (lf 134704470319301) (lf 9150539936938691559502) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153058410315284664) (lf 1062947375842844722) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 963870385950048390) (lf 837765199141748782) (lf 990902974870536228) (lf 963870385950048390)) (node (lf 1515577) (lf 9150368772665060474908) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 1062954524547579912) (lf 6510321693) (lf 6510321693)) (node (lf 8657969249) (lf 990907373118521426) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826977) (lf 981902379597906006) (lf 1062958370958917680) (lf 1826977)) (node (lf 1153027620231119008) (lf 8855301938875533361192) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906676933) (lf 909808494965243924) (lf 15906676933) (lf 15906676933)) (node (lf 3408175) (lf 6567806576947399835656) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 8707773004689676255240) (lf 1204357)) (node (lf 6510092321) (lf 837748699420622864) (lf 8117459203021131530290) (lf 6510092321)) (node (lf 12027736550504384708614) (lf 9150666016837537234984) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196222757368004648) (lf 12818186276) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1138699) (lf 3178857) (lf 8707745985290935238668) (lf 1138699)) (node (lf 101166412513416) (lf 8855391997673941401616) (lf 101166412513416) (lf 101166412513416)) (node (lf 50033618231379) (lf 1117012562409111604) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 1004413778987139114) (lf 16846315699) (lf 16846315699))) (node (node (lf 720655664502898824) (lf 107214597963800) (lf 828753594659684388) (lf 720655664502898824)) (node (lf 32439284424723) (lf 1008908577555300376) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116164759) (lf 8855446079352376918102) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056437) (lf 1004413780731969604) (lf 2056437) (lf 2056437))) (node (node (lf 12550627475) (lf 131952334995508) (lf 9002812839971183280166) (lf 12550627475)) (node (lf 66524279021593) (lf 9150512887853136592924) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827035) (lf 882810539720867852) (lf 1827035) (lf 1827035)) (node (lf 3482023) (lf 129757338239080) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 747674506507878412) (lf 2483101701)) (node (lf 29139809902597) (lf 8855139796094808195088) (lf 8117450199120411656248) (lf 29139809902597)) (node (lf 5302214667) (lf 7822284274044454305838) (lf 5302214667) (lf 5302214667)) (node (lf 9224444023324234301610) (lf 115461539381284) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140957195) (lf 3252619) (lf 801722100888141844) (lf 1140957195)) (node (lf 3288686605) (lf 927827290380009496) (lf 3288686605) (lf 3288686605)) (node (lf 8043744303020015894674) (lf 9150666024534118629430) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641205973) (lf 108858027065392) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 29139004465171) (lf 878294296783290396) (lf 107756703318052) (lf 29139004465171)) (node (lf 64324987412501) (lf 1008922871206674456) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120967193) (lf 122604673597448) (lf 8120967193) (lf 8120967193)) (node (lf 1056887) (lf 909835982755938374) (lf 1056887) (lf 1056887))) (node (node (lf 121506572230805) (lf 1116999922454822970) (lf 9003074050948594499626) (lf 121506572230805)) (node (lf 12550824091) (lf 8264925063722461151272) (lf 12550824091) (lf 12550824091)) (node (lf 1892581) (lf 1062954524816015372) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 630578721601978376) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1006706695) (lf 3539279) (lf 765688905688498188) (lf 1006706695)) (node (lf 127005875364007) (lf 7822203192758487072784) (lf 8707809066472044118084) (lf 127005875364007)) (node (lf 6241738765) (lf 8855446057362144362542) (lf 6241738765) (lf 6241738765)) (node (lf 16175194319) (lf 122606686961702) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140973579) (lf 878297594512916496) (lf 9002776801278559600660) (lf 1140973579)) (node (lf 91277957943850287122169870) (lf 1008898681950502936) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7852499029) (lf 8265105220901695832128) (lf 7852499029) (lf 7852499029)) (node (lf 16577650871) (lf 882810542271004722) (lf 16577650871) (lf 16577650871))) (node (node (lf 116558232961156) (lf 783718705078321192) (lf 891813885987192868) (lf 116558232961156)) (node (lf 135802102669491) (lf 7084306414808068325404) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191345281055680184474) (lf 1004411577682149384) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056383) (lf 945866985240674378) (lf 2056383) (lf 2056383))) (node (node (lf 270359) (lf 1080977171206242382) (lf 1062950674377408560) (lf 270359)) (node (lf 1581247) (lf 8855256902879259574312) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 122605479002132) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 891787497707962376) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1122313) (lf 3539291) (lf 990868890009862156) (lf 1122313)) (node (lf 57727112241161) (lf 7822257235954015617040) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714439) (lf 1080969471201902644) (lf 16040714439) (lf 16040714439)) (node (lf 13577380161132188991536) (lf 91266445205542) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 7600842263877932630150) (lf 1008895936393117712) (lf 7453367392674450538516) (lf 7600842263877932630150)) (node (lf 35737416622121) (lf 105557411659800) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330671253) (lf 8265123242996786741326) (lf 121510330671253) (lf 121510330671253)) (node (lf 140754200461496) (lf 1004410481391730744) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 31337759285257) (lf 954858789453594670) (lf 120953259130916) (lf 31337759285257)) (node (lf 66524279136309) (lf 1008892084880834588) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305051) (lf 1099000913752653832) (lf 15101305051) (lf 15101305051)) (node (lf 2105585) (lf 122609640210514) (lf 2105585) (lf 2105585))) (node (node (lf 1826971) (lf 1117010366271782998) (lf 1062960569982206000) (lf 1826971)) (node (lf 614467) (lf 8265069178910537269288) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 1004418175557320724) (lf 7449944167) (lf 7449944167)) (node (lf 3309873) (lf 909801896485978120) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 6272559594774731063308) (lf 1204359)) (node (lf 12953329809) (lf 963849490866044944) (lf 8117477217419641045042) (lf 12953329809)) (node (lf 15503909063) (lf 963865983540690990) (lf 15503909063) (lf 15503909063)) (node (lf 7315742795) (lf 97862910623780) (lf 7315742795) (lf 7315742795))) (node (node (lf 9597722763) (lf 3342697) (lf 8117477196528920117260) (lf 9597722763)) (node (lf 3959775243) (lf 9150548910053085855760) (lf 3959775243) (lf 3959775243)) (node (lf 102158438020456222141603906) (lf 7822257256844736544822) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528306159701) (lf 122606955855914) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5570453523) (lf 116559171977240) (lf 1098969576328445988) (lf 5570453523)) (node (lf 102816619585683) (lf 954868679756480536) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553951382) (lf 9150593986731289870426) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17248985325) (lf 990899682979577924) (lf 17248985325) (lf 17248985325))) (node (node (lf 14698373275) (lf 954863187500105782) (lf 882798990016774186) (lf 14698373275)) (node (lf 136902151184553) (lf 8855392004271011168284) (lf 136902151184553) (lf 136902151184553)) (node (lf 8657838173) (lf 891789698409218060) (lf 8657838173) (lf 8657838173)) (node (lf 3260681) (lf 1099008066416705644) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 828739301008506892) (lf 4630618117)) (node (lf 30239321546759) (lf 7084306408210998558736) (lf 8117477220718175928376) (lf 30239321546759)) (node (lf 99740291233317385788735498) (lf 7822347324439237607470) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584194661) (lf 120952655151140) (lf 7584194661) (lf 7584194661))) (node (node (lf 139277) (lf 3416479) (lf 990873288056274964) (lf 139277)) (node (lf 7315218445) (lf 1008892084880637976) (lf 7315218445) (lf 7315218445)) (node (lf 1744981) (lf 8855392020763685584954) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 122609640030256) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004465157) (lf 837759151358033948) (lf 120952453464100) (lf 29139004465157)) (node (lf 64324987297813) (lf 1008923970718318616) (lf 64324987297813) (lf 64324987297813)) (node (lf 1794139) (lf 1004396184519131144) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 1004418178912763974) (lf 1007727) (lf 1007727))) (node (node (lf 88521223348365) (lf 963877535526600768) (lf 909824986230177840) (lf 88521223348365)) (node (lf 16845856923) (lf 837761893560385576) (lf 16845856923) (lf 16845856923)) (node (lf 1876131) (lf 1099000914021089292) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 6272559592575707807752) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764852231) (lf 3293523) (lf 7305676342096147333132) (lf 4764852231)) (node (lf 8486322021408760414342) (lf 9150368766067990708240) (lf 1062957271447568452) (lf 8486322021408760414342)) (node (lf 7315431437) (lf 954863182198259764) (lf 7315431437) (lf 7315431437)) (node (lf 16040911055) (lf 1004403883113906214) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301723147) (lf 837759150552727568) (lf 891794094777827348) (lf 5301723147)) (node (lf 131403384971431) (lf 819750793317302296) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852433429) (lf 9150566950839874437184) (lf 7852433429) (lf 7852433429)) (node (lf 70926621122665) (lf 1004411580500721714) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3691192343) (lf 963862690173468712) (lf 909834881834975268) (lf 3691192343)) (node (lf 100617327796375) (lf 8043537106642709839900) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 945830694914506760) (lf 1810525) (lf 1810525)) (node (lf 1958111) (lf 111057654505546) (lf 1958111) (lf 1958111))) (node (node (lf 221199) (lf 963886881576763476) (lf 945863679390810160) (lf 221199)) (node (lf 1581121) (lf 8264979106917989695528) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 860288693830090772) (lf 7047258149) (lf 7047258149)) (node (lf 3227943) (lf 74773770305544) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740061023700435124228) (lf 3375457) (lf 8117369110137863028748) (lf 9740061023700435124228)) (node (lf 31338833158153) (lf 7822284257551779889168) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532717199) (lf 981897974504865844) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 1098983323579875366) (lf 1990771) (lf 1990771))) (node (node (lf 26939175837705) (lf 1116982327450206224) (lf 9002893894868871446548) (lf 26939175837705)) (node (lf 4362477609) (lf 123151745187864) (lf 4362477609) (lf 4362477609)) (node (lf 990909030104334484) (lf 9150666037728258162766) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8255135803) (lf 990896933730746424) (lf 8255135803) (lf 8255135803))) (node (node (lf 3825410057) (lf 981880387217866798) (lf 134148204068900) (lf 3825410057)) (node (lf 31339772715033) (lf 8264961085922410414108) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832853149) (lf 76972189581324) (lf 14832853149) (lf 14832853149)) (node (lf 17249018081) (lf 1098993770618060882) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564815) (lf 1117012567442522202) (lf 1062964968028782640) (lf 1564815)) (node (lf 1663171) (lf 8043735271623384268840) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 105013293416468) (lf 16040911047) (lf 16040911047)) (node (lf 3375413) (lf 1098953083654111240) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 801715507442368520) (lf 155653)) (node (lf 4362346525) (lf 1117024659922944112) (lf 129749620686896) (lf 4362346525)) (node (lf 14295801989) (lf 8855401018067335692328) (lf 14295801989) (lf 14295801989)) (node (lf 1108016365720617126) (lf 1062972117538930708) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9731907719) (lf 3514795) (lf 828739304229896204) (lf 9731907719)) (node (lf 57727649128457) (lf 7822347307946563190800) (lf 57727649128457) (lf 57727649128457)) (node (lf 16174932113) (lf 1080980466318344244) (lf 16174932113) (lf 16174932113)) (node (lf 16577896691) (lf 860288695306485802) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035244966473436856328) (lf 92369915805720) (lf 8117513229723985657876) (lf 10035244966473436856328)) (node (lf 7583703057) (lf 954863182198259736) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 8265123246295321624660) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 1098983324787834936) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959660571) (lf 1116988376039227438) (lf 828753594659766310) (lf 3959660571)) (node (lf 66524816023605) (lf 7822284264148849655836) (lf 66524816023605) (lf 66524816023605)) (node (lf 1008927827197329564) (lf 105012756086796) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3187075) (lf 1062970471157170268) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3522881) (lf 7305577262904345001996) (lf 1597579)) (node (lf 319523) (lf 6198808649475800924176) (lf 9002956961756329164850) (lf 319523)) (node (lf 13356277897) (lf 8264961095818015064110) (lf 13356277897) (lf 13356277897)) (node (lf 15906726091) (lf 122608700391460) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 3506545) (lf 9003001976861882023948) (lf 13624270987)) (node (lf 129204361715851) (lf 9150666003643397701648) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410953392339) (lf 9150449851752004452406) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724904574675183108148) (lf 105015306240048) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12013723795) (lf 123156241842200) (lf 891806189405683748) (lf 12013723795)) (node (lf 1089973376418857106) (lf 954876376337989656) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5839167513) (lf 630578720997998600) (lf 5839167513) (lf 5839167513)) (node (lf 2105565) (lf 122608700686404) (lf 2105565) (lf 2105565))) (node (node (lf 85837127537679366701088780) (lf 878307492936286266) (lf 8707664936990316838954) (lf 85837127537679366701088780)) (node (lf 1116998273120780456) (lf 9150566931048665137180) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 942181) (lf 945860934504169484) (lf 942181) (lf 942181)) (node (lf 3440913) (lf 630578717843881992) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 990868890009763852) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 8264898028930557345808) (lf 9003074058645175894072) (lf 88859811120682653817520134)) (node (lf 1053955576127045770) (lf 8265096203806836424750) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 129755190755364) (lf 1957999) (lf 1957999))) (node (node (lf 702640716170477700) (lf 89619861536784) (lf 765693303735009300) (lf 702640716170477700)) (node (lf 1351106279309082636) (lf 819747494782369816) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 51132995625029) (lf 8265069192104676802624) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130791) (lf 14966128688) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980840616371454885892) (lf 963877533110681628) (lf 882803388063301668) (lf 83418980840616371454885892)) (node (lf 1499191) (lf 1117012562409111576) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 801715506838388744) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105591) (lf 108858631249990) (lf 2105591) (lf 2105591))) (node (node (lf 14832378013) (lf 1080969474624847936) (lf 1098976173398310960) (lf 14832378013)) (node (lf 1532061) (lf 981877083783725096) (lf 1532061) (lf 1532061)) (node (lf 1990891) (lf 747678908379611156) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 9002677715489687502856) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3277145) (lf 9002776796880513089548) (lf 13355786375)) (node (lf 22542605918217) (lf 1080943082922737680) (lf 8707854105766852788298) (lf 22542605918217)) (node (lf 1695823) (lf 954865381221548084) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 909832139229970470) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745239183) (lf 927848735286345744) (lf 1062930883168043028) (lf 11745239183)) (node (lf 1071961176664260750) (lf 963865983540641816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330785989) (lf 8043735292514105196622) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775554745) (lf 105015306682418) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282159239) (lf 1116999921246863400) (lf 108858631045156) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 7822203199355556839452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869853) (lf 105012488110088) (lf 6241869853) (lf 6241869853)) (node (lf 8658034801) (lf 1098989372571549770) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319063) (lf 1117009263874179107) (lf 909835981346619440) (lf 1319063)) (node (lf 96718788228421268019740704) (lf 7896071247040891846696) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852564517) (lf 891817739512496148) (lf 7852564517) (lf 7852564517)) (node (lf 3457325) (lf 747672311913824264) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 7453367386077380771848) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 783705503086870544) (lf 9002893911361545863218) (lf 6509830169)) (node (lf 12027736550504854511682) (lf 9150566937645734903848) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66528037642281) (lf 122606686879780) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11342520453) (lf 3260771) (lf 7453367388276404027404) (lf 11342520453)) (node (lf 12349415590) (lf 7896161305839299887120) (lf 12349415590) (lf 12349415590)) (node (lf 16175079569) (lf 1080981565829988404) (lf 16175079569) (lf 16175079569)) (node (lf 16577880275) (lf 891817740988891178) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940489) (lf 95662008287256) (lf 1098959680724336660) (lf 9731940489)) (node (lf 91882494649641645491159056) (lf 1116992771199516696) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 103367511432038389123694614) (lf 8265123247394833252438) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846119099) (lf 1004411581708681284) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361547) (lf 116559171977268) (lf 91266444820518) (lf 10537361547)) (node (lf 35737953443865) (lf 7822347314543632957468) (lf 35737953443865) (lf 35737953443865)) (node (lf 778327) (lf 1004400582834143244) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 1099000919389798492) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3260741) (lf 666609717644263436) (lf 1089541)) (node (lf 1400995) (lf 7600761199080276983824) (lf 1098976173398753330) (lf 1400995)) (node (lf 1663051) (lf 8264979110216524578862) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 111063492804644) (lf 16846250187) (lf 16846250187))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 747678904554389524) (lf 7453250302387237781643)) (node (lf 1053944578863022218) (lf 819740897712504856) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120410819158163) (lf 9150539923744552026166) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662549) (lf 107764957872176) (lf 16443662549) (lf 16443662549))) (node (node (lf 14161436819) (lf 136350381572120) (lf 1098971775351734308) (lf 14161436819)) (node (lf 64325255864371) (lf 1117005965339246616) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120967253) (lf 1004384089891045384) (lf 8120967253) (lf 8120967253)) (node (lf 1941725) (lf 1098986074036666436) (lf 1941725) (lf 1941725))) (node (node (lf 10478164982626875768844) (lf 1008908582051905594) (lf 9002893906963499352106) (lf 10478164982626875768844)) (node (lf 11585104751532957909018) (lf 783718697629237288) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 942187) (lf 105012756545548) (lf 942187) (lf 942187)) (node (lf 3178773) (lf 7453115184498247565320) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221666949) (lf 3440975) (lf 747674507178983436) (lf 13221666949)) (node (lf 100616656707719) (lf 6715398548333900709904) (lf 8117477227315245695044) (lf 100616656707719)) (node (lf 7315480645) (lf 8265105211006091182126) (lf 7315480645) (lf 7315480645)) (node (lf 7449731119) (lf 134155384815652) (lf 7449731119) (lf 7449731119))) (node (node (lf 85771370446980) (lf 756694357259911184) (lf 7453250299084138692628) (lf 85771370446980)) (node (lf 1433647) (lf 954855485616750616) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 8265096213702441074752) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880247) (lf 134148203995184) (lf 16577880247) (lf 16577880247))) (node (node (lf 85771907383428) (lf 1080953531236483100) (lf 990889780730806308) (lf 85771907383428)) (node (lf 93696104730989123407757334) (lf 6420223628153316507676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 1004410478170505224) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056439) (lf 1062972120894373958) (lf 2056439) (lf 2056439))) (node (node (lf 14832345229) (lf 963883583041880142) (lf 945857082320945200) (lf 14832345229)) (node (lf 516155) (lf 7084369471799921393704) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 1004396185324437524) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 801715503818375176) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3440987) (lf 891789696731316236) (lf 13355901063)) (node (lf 57727649128487) (lf 8264961079325340647440) (lf 9003074078436385194076) (lf 57727649128487)) (node (lf 13893198023) (lf 954868679756480564) (lf 13893198023) (lf 13893198023)) (node (lf 13577312605488510992432) (lf 990896932522786854) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11745222791) (lf 963877532305375248) (lf 801722104512135188) (lf 11745222791)) (node (lf 4362477615) (lf 1116988373152940056) (lf 4362477615) (lf 4362477615)) (node (lf 117112149942421) (lf 8043744299713359953998) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315284664) (lf 1062972119552196658) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1677910037) (lf 864786796906020910) (lf 1062960569982205988) (lf 1677910037)) (node (lf 35737953558581) (lf 864776894657495068) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820701) (lf 1062924286098661384) (lf 6241820701) (lf 6241820701)) (node (lf 8657969217) (lf 1004423677276291154) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269911) (lf 1008923975214694486) (lf 1098987168514752560) (lf 1269911)) (node (lf 1597507) (lf 9150449844055423057960) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 1004413777510744084) (lf 16443547845) (lf 16443547845)) (node (lf 3457327) (lf 8707628889501600137224) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 990866691792273416) (lf 1335429)) (node (lf 10805813393) (lf 864770297587499024) (lf 891810589734125618) (lf 10805813393)) (node (lf 98531217821735768159698950) (lf 819750793317351470) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860044840) (lf 6375735332) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 2885787659) (lf 3211625) (lf 7453376395475658784780) (lf 2885787659)) (node (lf 12349415560) (lf 9150539902853831098384) (lf 12349415560) (lf 12349415560)) (node (lf 63228026216531) (lf 1080987063388209204) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 945860936517435434) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 107214866432024) (lf 882796790993436708) (lf 1204243)) (node (lf 63225878470707) (lf 1080966172666970136) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804116066455) (lf 9150593984532266614870) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846266589) (lf 945863686705791044) (lf 16846266589) (lf 16846266589))) (node (node (lf 14698111123) (lf 136347495333923) (lf 828753597881057318) (lf 14698111123)) (node (lf 106115288719529) (lf 7896161312436369653788) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827031) (lf 882782499154460684) (lf 1827031) (lf 1827031)) (node (lf 3383707) (lf 134153237332072) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 765688905285795852) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 9150287701274697891856) (lf 8707746009480191049784) (lf 88255274414891845003001860)) (node (lf 7181393995) (lf 8265006131814288850990) (lf 7181393995) (lf 7181393995)) (node (lf 1941613) (lf 115455096930340) (lf 1941613) (lf 1941613))) (node (node (lf 1946263563) (lf 3449251) (lf 828743699055018004) (lf 1946263563)) (node (lf 7315267627) (lf 954848888546885656) (lf 7315267627) (lf 7315267627)) (node (lf 8929188018558074372242) (lf 7822284280641524072506) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443547861) (lf 122608834625584) (lf 16443547861) (lf 16443547861))) (node (node (lf 29139004497941) (lf 783715955829489692) (lf 108856349163556) (lf 29139004497941)) (node (lf 31339638464533) (lf 1080980466318344216) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549304248956272724) (lf 860278797419986952) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1056879) (lf 1004413780866187334) (lf 1056879) (lf 1056879))) (node (node (lf 10537361549) (lf 927847087293972544) (lf 828760191729549360) (lf 10537361549)) (node (lf 16845856947) (lf 8855220874082240544808) (lf 16845856947) (lf 16845856947)) (node (lf 1925349) (lf 1062926485121916940) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 8707493781512778776584) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543577607) (lf 3162451) (lf 6567806579146423091212) (lf 1543577607)) (node (lf 6715398561535624495238) (lf 8043564121643404345360) (lf 9002956971651933814852) (lf 6715398561535624495238)) (node (lf 7315480589) (lf 9150593962542034059310) (lf 7315480589) (lf 7315480589)) (node (lf 16175194287) (lf 860285396503117862) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973575) (lf 89619861766160) (lf 801722100888240148) (lf 1140973575)) (node (lf 91277957943850287122137102) (lf 1080956277062172696) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6241820693) (lf 8855401031261475225664) (lf 6241820693) (lf 6241820693)) (node (lf 9150697582724241866934) (lf 882803389875388466) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 954848892909928580) (lf 92369915904040) (lf 101162049536036) (lf 954848892909928580)) (node (lf 101717107859607) (lf 7600815248872875294748) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 909832137216704520) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 1004418179181199434) (lf 2023663) (lf 2023663))) (node (node (lf 270351) (lf 1117005970372755534) (lf 1098979471933243440) (lf 270351)) (node (lf 1564859) (lf 9150404808059149271080) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 860285395295158292) (lf 7315726437) (lf 7315726437)) (node (lf 3309861) (lf 909801896485879816) (lf 3309861) (lf 3309861)))) (node (node (node (lf 22541129293829) (lf 3178845) (lf 76972793659404) (lf 22541129293829)) (node (lf 31339370061861) (lf 8264979093723850162192) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893165199) (lf 1116998268757737524) (lf 13893165199) (lf 13893165199)) (node (lf 16175194349) (lf 122606687420454) (lf 16175194349) (lf 16175194349))) (node (node (lf 1187857) (lf 1008913528579162128) (lf 7748515297854340235284) (lf 1187857)) (node (lf 35737416622097) (lf 116553870114840) (lf 35737416622097) (lf 35737416622097)) (node (lf 134705007206549) (lf 9150566958536455831630) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056315) (lf 891817741928415288) (lf 2056315) (lf 2056315))) (node (node (lf 1677893641) (lf 954870335063883822) (lf 1062970465587003428) (lf 1677893641)) (node (lf 35737953558569) (lf 1080949679992504348) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890977949) (lf 860268902083624972) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105569) (lf 1062964973599031378) (lf 2105569) (lf 2105569))) (node (node (lf 1237135) (lf 1117010368419266646) (lf 1098989367538040880) (lf 1237135)) (node (lf 680003) (lf 8855364989270316662824) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 990896931314827284) (lf 7047274567) (lf 7047274567)) (node (lf 3326257) (lf 990866690986606600) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 666609713886167052) (lf 1335431)) (node (lf 15100813457) (lf 981863889643962384) (lf 909824988243640370) (lf 15100813457)) (node (lf 14430036103) (lf 1008901980485484590) (lf 14430036103) (lf 14430036103)) (node (lf 7315742763) (lf 122607492284452) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403029131) (lf 3285391) (lf 8707773006888699510796) (lf 10403029131)) (node (lf 7181131819) (lf 8265123208911926280208) (lf 7181131819) (lf 7181131819)) (node (lf 102157552558725185994768402) (lf 8264979114614571089974) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 64329148440629) (lf 1062954526829281322) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10134659219) (lf 116561319460888) (lf 93461709930532) (lf 10134659219)) (node (lf 133603213598867) (lf 963875879145439256) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108007568553853078) (lf 9150666044325327929434) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17248985309) (lf 990899676537126980) (lf 17248985309) (lf 17248985309))) (node (node (lf 8043618171440365453450) (lf 954870335600754742) (lf 990885382684278826) (lf 8043618171440365453450)) (node (lf 105565532897448) (lf 9150539909450900865052) (lf 105565532897448) (lf 105565532897448)) (node (lf 12987084341976450695200) (lf 1004411577950584844) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293449) (lf 5460866824533992112136) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 882782497342259212) (lf 2483200005)) (node (lf 56628540153895) (lf 7600815242275805528080) (lf 8707773031077955321912) (lf 56628540153895)) (node (lf 129207314800843) (lf 8265069182209072152622) (lf 129207314800843) (lf 129207314800843)) (node (lf 925805) (lf 122610311200804) (lf 925805) (lf 925805))) (node (node (lf 106501) (lf 3383707) (lf 81370840072212) (lf 106501)) (node (lf 3288637453) (lf 1080949679992307736) (lf 3288637453) (lf 3288637453)) (node (lf 6241820755) (lf 8855446063959214129210) (lf 6241820755) (lf 6241820755)) (node (lf 7986896951) (lf 120952655151152) (lf 7986896951) (lf 7986896951))) (node (node (lf 46732801187861) (lf 864780749122306076) (lf 6979715108) (lf 46732801187861)) (node (lf 11363446580124630417428) (lf 1080981565829988376) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 51133398278219) (lf 105012487651336) (lf 51133398278219) (lf 51133398278219)) (node (lf 974959) (lf 990900782491205702) (lf 974959) (lf 974959))) (node (node (lf 10805813397) (lf 981890282822516800) (lf 945853783786012720) (lf 10805813397)) (node (lf 102816351084699) (lf 864783491727261736) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 105013292859412) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 666607514862911496) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4765048839) (lf 3342675) (lf 7748398199865981878284) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 819734300642934800) (lf 1098986069003403332) (lf 8486322024707295297670)) (node (lf 7315628045) (lf 963870381587218484) (lf 7315628045) (lf 7315628045)) (node (lf 16040911023) (lf 882810541465698342) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301723143) (lf 878304191582781456) (lf 909808493555744788) (lf 5301723143)) (node (lf 131403384971407) (lf 837765192095219736) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045637) (lf 8855446067257749012544) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131113) (lf 945860937054306354) (lf 8121131113) (lf 8121131113))) (node (node (lf 5838675991) (lf 1008898686447255592) (lf 990899676335603748) (lf 5838675991)) (node (lf 135801968418983) (lf 8264898035527627112476) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555817045) (lf 1004418174752014344) (lf 53332555817045) (lf 53332555817045)) (node (lf 1958079) (lf 122609103339594) (lf 1958079) (lf 1958079))) (node (node (lf 188431) (lf 981901280086278228) (lf 990899676335603760) (lf 188431)) (node (lf 11806208975238511067168) (lf 8855274917277769089064) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7852630117) (lf 828743701672427540) (lf 7852630117) (lf 7852630117)) (node (lf 3309863) (lf 1062924286098178056) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740061028098481635332) (lf 3408225) (lf 8707664920497642422284) (lf 9740061028098481635332)) (node (lf 57728185999397) (lf 7896071233846752313360) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092016033906830) (lf 1117005965339246644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 1099000915765919782) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035172900632860393480) (lf 1116999919636250640) (lf 9002902902068126203924) (lf 10035172900632860393480)) (node (lf 3288670225) (lf 131948911951896) (lf 3288670225) (lf 3288670225)) (node (lf 1098999269653364884) (lf 8043744303011894837332) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056435) (lf 105015709335608) (lf 2056435) (lf 2056435))) (node (node (lf 84626873552489231146975240) (lf 1008901984982138926) (lf 1099008059235991588) (lf 84626873552489231146975240)) (node (lf 66524279136297) (lf 9150404801462079504412) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305045) (lf 122604942032908) (lf 15101305045) (lf 15101305045)) (node (lf 17249018049) (lf 1099000918718709842) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826959) (lf 1080987066810892384) (lf 1098993765584617520) (lf 1826959)) (node (lf 1728707) (lf 8265096200508301541416) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 81370840555540) (lf 16040911015) (lf 16040911015)) (node (lf 3391797) (lf 7305712368694143107080) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 9002812823478508863496) (lf 286725)) (node (lf 6509830173) (lf 1117024662070427760) (lf 134148204068912) (lf 6509830173)) (node (lf 15369543813) (lf 9150548923247225389096) (lf 15369543813) (lf 15369543813)) (node (lf 66528037642343) (lf 1098983322371915796) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11342520455) (lf 3539297) (lf 8707691942095406694412) (lf 11342520455)) (node (lf 57728185999369) (lf 7896134284241535614992) (lf 57728185999369) (lf 57728185999369)) (node (lf 1974497) (lf 1117009263874179124) (lf 1974497) (lf 1974497)) (node (lf 16846332147) (lf 882810541734133802) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956877) (lf 107213658325016) (lf 9002956945263654748180) (lf 9731956877)) (node (lf 35737416572945) (lf 963870381587218456) (lf 35737416572945) (lf 35737416572945)) (node (lf 5839151175) (lf 8855446078252865290324) (lf 5839151175) (lf 5839151175)) (node (lf 16846315707) (lf 1099000916973879352) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107144219) (lf 1116999921649516590) (lf 882796790993518630) (lf 6107144219)) (node (lf 31339638497305) (lf 8043645193033766928412) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826911) (lf 76972189679628) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 1062970465587028060) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3547567) (lf 7453151215494289850380) (lf 1335443)) (node (lf 352291) (lf 6420169578360718196752) (lf 990889781536456754) (lf 352291)) (node (lf 1630345) (lf 8855256906177794457646) (lf 1630345) (lf 1630345)) (node (lf 15906726059) (lf 108864469516324) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476885643) (lf 3539313) (lf 1062926485121990668) (lf 11476885643)) (node (lf 837765199679471754) (lf 756690501989793816) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605092925651) (lf 7896161326730020814902) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724918087123332661300) (lf 122607492284464) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 14161207443) (lf 123158389325848) (lf 990885382684229668) (lf 14161207443)) (node (lf 8929061901273685835922) (lf 963883575726948376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120967255) (lf 1004379691844468744) (lf 8120967255) (lf 8120967255)) (node (lf 16443613405) (lf 1062957277017636932) (lf 16443613405) (lf 16443613405))) (node (node (lf 10478164982626875818004) (lf 927843788759089210) (lf 9002812842170206535722) (lf 10478164982626875818004)) (node (lf 136352328261800) (lf 8855446047466539712540) (lf 136352328261800) (lf 136352328261800)) (node (lf 942183) (lf 1004418175020449804) (lf 942183) (lf 942183)) (node (lf 3457297) (lf 6567671468958578475016) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 76972793561100) (lf 13221568645)) (node (lf 100617059377319) (lf 8855193839290336739344) (lf 7453376426261984362564) (lf 100617059377319)) (node (lf 1053962173196812426) (lf 8855392014166615818286) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211047) (lf 129749620613156) (lf 7584211047) (lf 7584211047))) (node (node (lf 702640716170477700) (lf 107212047581200) (lf 6567806583544469602324) (lf 702640716170477700)) (node (lf 1351139265060618276) (lf 837761893560287256) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 64327672045651) (lf 9150512907644345892928) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130775) (lf 129755190755376) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980840616371656237060) (lf 981874339434151964) (lf 891810587452260388) (lf 83418980840616371656237060)) (node (lf 93694038668630720082395158) (lf 1080987063388209176) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825607806998102042) (lf 1004400582565707784) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105583) (lf 122608834904134) (lf 2105583) (lf 2105583))) (node (node (lf 10537312397) (lf 1080971125838446656) (lf 882806686598234160) (lf 10537312397)) (node (lf 1581213) (lf 1008898681950601256) (lf 1581213) (lf 1581213)) (node (lf 1925315) (lf 1004393986301149204) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 747672307484622856) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3342681) (lf 801717702841729036) (lf 11208351879)) (node (lf 57727112241189) (lf 1116971880478572560) (lf 9003002010946742485066) (lf 57727112241189)) (node (lf 12322920488879339946054) (lf 1008908577555300404) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 62129722695729) (lf 1004413778718703654) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13892722831) (lf 954852740864573456) (lf 1098959680723877908) (lf 13892722831)) (node (lf 1071961176664227982) (lf 981880382318559256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206611) (lf 8265096221399022469198) (lf 134705007206611) (lf 134705007206611)) (node (lf 141303956283577) (lf 122607492726834) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642887) (lf 95668450787374) (lf 1062958370958917668) (lf 14429642887)) (node (lf 9076653869361651826838) (lf 8264925057125391384604) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321749) (lf 74773770788872) (lf 6510321749) (lf 6510321749)) (node (lf 8658034785) (lf 1099000918181838922) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319055) (lf 1117009263874179139) (lf 990900775847247920) (lf 1319055)) (node (lf 12953526433) (lf 8043645199630836695080) (lf 12953526433) (lf 12953526433)) (node (lf 6778560549) (lf 891794096455729172) (lf 6778560549) (lf 6778560549)) (node (lf 3506477) (lf 8707610875103090622472) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 882780300735184904) (lf 1106053)) (node (lf 4362346513) (lf 79168327057424) (lf 7453376416366379712562) (lf 4362346513)) (node (lf 12027664488512300269574) (lf 8855446054063609479208) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196226605860044900) (lf 105014769303588) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11342585993) (lf 3309923) (lf 7748515293456293724172) (lf 11342585993)) (node (lf 11342758024) (lf 8043735258429244735504) (lf 11342758024) (lf 11342758024)) (node (lf 131956429406352) (lf 1117010363385823284) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577880243) (lf 1004411579963850794) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805715085) (lf 107214061027352) (lf 91262686642212) (lf 10805715085)) (node (lf 1466419) (lf 954865381221548056) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 8855419057754612645974) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846332141) (lf 909834889686761540) (lf 16846332141) (lf 16846332141))) (node (node (lf 12550643867) (lf 116561319460916) (lf 1062940778772693030) (lf 12550643867)) (node (lf 66524816023593) (lf 7896134290838605381660) (lf 66524816023593) (lf 66524816023593)) (node (lf 778319) (lf 860288693293219852) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 129755190755432) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3293509) (lf 8707529812508821061644) (lf 872488965)) (node (lf 1466531) (lf 7822122127965194256400) (lf 7453367412465659838520) (lf 1466531)) (node (lf 6107553867) (lf 8855274920576303972398) (lf 6107553867) (lf 6107553867)) (node (lf 16846250155) (lf 111057050353700) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 3309941) (lf 765693303332306964) (lf 1155085)) (node (lf 8633913991695749628042) (lf 837755296490422296) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361377491) (lf 8855446061760190873654) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114405) (lf 107758515421232) (lf 16712114405) (lf 16712114405))) (node (node (lf 7748434236364146507923) (lf 136352529055768) (lf 97859890708516) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 963886874261880856) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510256153) (lf 105012487553032) (lf 6510256153) (lf 6510256153)) (node (lf 1153058959936815324) (lf 1099000917779185732) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 86322065875085) (lf 1008913531397734458) (lf 9003001993354556440618) (lf 86322065875085)) (node (lf 11585104751532957843482) (lf 7084333443002902364200) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 942115) (lf 76972794044428) (lf 942115) (lf 942115)) (node (lf 3277077) (lf 7748263089678137262088) (lf 3277077) (lf 3277077)))) (node (node (node (lf 882786900221427845) (lf 3457359) (lf 747674510937079820) (lf 882786900221427845)) (node (lf 127005875314855) (lf 6862972500923845558288) (lf 8707773037675025088580) (lf 127005875314855)) (node (lf 5033730061) (lf 9150548926545760272430) (lf 5033730061) (lf 5033730061)) (node (lf 16175194347) (lf 1004396186532397094) (lf 16175194347) (lf 16175194347))) (node (node (lf 85771571798148) (lf 878294295977984016) (lf 8117333085738890510356) (lf 85771571798148)) (node (lf 26941189349415) (lf 963862685005709336) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158293) (lf 8855392024062220468288) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781975) (lf 134155384815664) (lf 16577781975) (lf 16577781975))) (node (node (lf 954848892909928580) (lf 1080971123422527516) (lf 97863514603556) (lf 954848892909928580)) (node (lf 101717107957927) (lf 756690502795198492) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 891817738707189768) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056431) (lf 1098987173548294214) (lf 2056431) (lf 2056431))) (node (node (lf 8117288054694580748428) (lf 1008919577168183374) (lf 990893079265738800) (lf 8117288054694580748428)) (node (lf 516151) (lf 7822239234749645635624) (lf 516151) (lf 516151)) (node (lf 1597603) (lf 105013292957716) (lf 1597603) (lf 1597603)) (node (lf 3178789) (lf 828737101985251336) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3473755) (lf 909804095509233676) (lf 13356032135)) (node (lf 31338833174537) (lf 8855256889685120040976) (lf 1099008059235991656) (lf 31338833174537)) (node (lf 16040714443) (lf 963875879145439284) (lf 16040714443) (lf 16040714443)) (node (lf 13577380161132323242032) (lf 1004423674323501094) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 13892706439) (lf 981874338628845584) (lf 8707664924895688933396) (lf 13892706439)) (node (lf 3288719377) (lf 100059182432280) (lf 3288719377) (lf 3288719377)) (node (lf 134704470319253) (lf 8265105228598277226574) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905708437688) (lf 1098983324385181746) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1677910025) (lf 878307492130979886) (lf 115455700910116) (lf 1677910025)) (node (lf 31339772813353) (lf 954848888547082268) (lf 31339772813353) (lf 31339772813353)) (node (lf 12839366271999406669852) (lf 1062972116733624328) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8657838145) (lf 115461539561554) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269903) (lf 1008923977362178134) (lf 990902974870536240) (lf 1269903)) (node (lf 565315) (lf 7822347321140702724136) (lf 565315) (lf 565315)) (node (lf 134156258156740) (lf 945860935041040404) (lf 134156258156740) (lf 134156258156740)) (node (lf 3506479) (lf 828737101985349640) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 1062924286098735112) (lf 1597573)) (node (lf 12953329821) (lf 927820693310210064) (lf 9002902918560800620594) (lf 12953329821)) (node (lf 14430101703) (lf 864786790262145070) (lf 14430101703) (lf 14430101703)) (node (lf 13282196226605860028456) (lf 14965669924) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5033271307) (lf 3260777) (lf 8707754992490189996044) (lf 5033271307)) (node (lf 1400875) (lf 8265105194513416765456) (lf 1400875) (lf 1400875)) (node (lf 50033618214931) (lf 1117015860944044084) (lf 50033618214931) (lf 50033618214931)) (node (lf 9224480056519836713138) (lf 1004418177033715754) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422724115) (lf 107215269134360) (lf 91266444738596) (lf 3422724115)) (node (lf 92487031301390908245950482) (lf 1116994970222805016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553951430) (lf 9150666042126304673878) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056429) (lf 945863680263340100) (lf 2056429) (lf 2056429))) (node (node (lf 12550627467) (lf 136347495456820) (lf 1062940778773151782) (lf 12550627467)) (node (lf 136902151184567) (lf 8043735265026314502172) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827023) (lf 1004410478438940684) (lf 1827023) (lf 1827023)) (node (lf 3178761) (lf 134155384815720) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 76969035464716) (lf 1409392645)) (node (lf 1368103) (lf 6420223621556246741008) (lf 9002893914660080746552) (lf 1368103)) (node (lf 58829979639883) (lf 8855301942174068244526) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194667) (lf 122609640030244) (lf 7584194667) (lf 7584194667))) (node (node (lf 1946296333) (lf 3187075) (lf 882786895388770324) (lf 1946296333)) (node (lf 2885984269) (lf 963856087935844376) (lf 2885984269) (lf 2885984269)) (node (lf 8929206032956583854226) (lf 8043735281518988918842) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1117027414004498644) (lf 122609103093808) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 46731190542357) (lf 107212853116956) (lf 111055640854564) (lf 46731190542357)) (node (lf 64325255864357) (lf 1117009263874179096) (lf 64325255864357) (lf 64325255864357)) (node (lf 1549291054145634328) (lf 1004393985495842824) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1056863) (lf 945864786217418822) (lf 1056863) (lf 1056863))) (node (node (lf 121506572230797) (lf 927848738507571264) (lf 882803388063301680) (lf 121506572230797)) (node (lf 12550758555) (lf 9150368779262130241576) (lf 12550758555) (lf 12550758555)) (node (lf 1990885) (lf 1062972117002059788) (lf 1990885) (lf 1990885)) (node (lf 3490073) (lf 9002641686692668473352) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617319431) (lf 3195219) (lf 6789167508031340363788) (lf 2617319431)) (node (lf 8486322024707362447522) (lf 8264925050528321617936) (lf 8707854102468317904964) (lf 8486322024707362447522)) (node (lf 7315628101) (lf 9150666020136072118318) (lf 7315628101) (lf 7315628101)) (node (lf 16040943823) (lf 1004400584578973734) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154255887) (lf 107212047810576) (lf 828743699055116308) (lf 3154255887)) (node (lf 91277957943849737030778894) (lf 1116985074618007576) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7852433477) (lf 9150548936441364922432) (lf 7852433477) (lf 7852433477)) (node (lf 2039929) (lf 1004410480989077554) (lf 2039929) (lf 2039929))) (node (node (lf 116558702747780) (lf 878307491728326696) (lf 1062950674377408548) (lf 116558702747780)) (node (lf 135802102669479) (lf 7822176177757792567324) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 1004413776705437704) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023647) (lf 990902975072010314) (lf 2023647) (lf 2023647))) (node (node (lf 778273) (lf 963886874261880867) (lf 891820483057057840) (lf 778273)) (node (lf 1564855) (lf 7822257249148155150376) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 801722103908155412) (lf 7852597349) (lf 7852597349)) (node (lf 3326245) (lf 945830694041714696) (lf 3326245) (lf 3326245)))) (node (node (node (lf 22541666230281) (lf 3277149) (lf 1062926485121531916) (lf 22541666230281)) (node (lf 26940786647049) (lf 8855274904083629555728) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714383) (lf 954876376337989684) (lf 16040714383) (lf 16040714383)) (node (lf 17248952557) (lf 1062954526560845862) (lf 17248952557) (lf 17248952557))) (node (node (lf 26939175854093) (lf 1080953530431176720) (lf 8117450179329202356244) (lf 26939175854093)) (node (lf 62126769446959) (lf 117653515960344) (lf 62126769446959) (lf 62126769446959)) (node (lf 134704470204565) (lf 8855446074954330406990) (lf 134704470204565) (lf 134704470204565)) (node (lf 8255332411) (lf 1004411580903374904) (lf 8255332411) (lf 8255332411))) (node (node (lf 3825410069) (lf 963865988708352046) (lf 1098999263142838308) (lf 3825410069)) (node (lf 35737953558553) (lf 1116978477548339228) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832853205) (lf 1004384090159480844) (lf 14832853205) (lf 14832853205)) (node (lf 2105537) (lf 1062964968028889170) (lf 2105537) (lf 2105537))) (node (node (lf 1564823) (lf 1008926174237950042) (lf 990907372917112880) (lf 1564823)) (node (lf 1614019) (lf 9150512894450206359592) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 990873288258060308) (lf 7047274535) (lf 7047274535)) (node (lf 3162419) (lf 74773770403848) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 6567707499954620760076) (lf 1597575)) (node (lf 15101075617) (lf 1008885487810838544) (lf 9002920932959310135346) (lf 15101075617)) (node (lf 127008023109831) (lf 1080959575597154350) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 105015708942372) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476770955) (lf 3375473) (lf 8707809035685718540300) (lf 11476770955)) (node (lf 32438747488267) (lf 9150566924451595370512) (lf 32438747488267) (lf 32438747488267)) (node (lf 102158438002440724053245970) (lf 7822284278442500816950) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528305913909) (lf 1062972119015325738) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10403094675) (lf 117658683621400) (lf 801734195516096548) (lf 10403094675)) (node (lf 837769598262853778) (lf 1008911876090232856) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798001593970114710) (lf 9150666047623862812768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105589) (lf 1004423676336767044) (lf 2105589) (lf 2105589))) (node (node (lf 1286173) (lf 1008913531129298998) (lf 93465468076074) (lf 1286173)) (node (lf 1116998273120780456) (lf 8043744272225569259548) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 15101304993) (lf 909804095509356556) (lf 15101304993) (lf 15101304993)) (node (lf 3326217) (lf 630578717038575624) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 891789696731217932) (lf 4630683653)) (node (lf 30239724199943) (lf 7822176171160722800656) (lf 9002956965054864048184) (lf 30239724199943)) (node (lf 120410416439435) (lf 9150512897748741242926) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175177963) (lf 12818645028) (lf 16175177963) (lf 16175177963))) (node (node (lf 237581) (lf 3408255) (lf 1062930883167944724) (lf 237581)) (node (lf 7315267621) (lf 1116978477548142616) (lf 7315267621) (lf 7315267621)) (node (lf 5704933445) (lf 9150593969139103825978) (lf 5704933445) (lf 5704933445)) (node (lf 7986798647) (lf 122610311200816) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980732527781374738436) (lf 878307490923020316) (lf 129749620228132) (lf 83418980732527781374738436)) (node (lf 11363716797751741530148) (lf 1117010363385823256) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 51133398278171) (lf 74773166424072) (lf 51133398278171) (lf 51133398278171)) (node (lf 909407) (lf 990900776048754758) (lf 909407) (lf 909407))) (node (node (lf 121506840682645) (lf 981891934036115520) (lf 990889780730806320) (lf 121506840682645)) (node (lf 9224227823600260169882) (lf 927833887449972776) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 81370236092436) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 6567707497755597504520) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597689991) (lf 3539287) (lf 8117333081340843999244) (lf 9597689991)) (node (lf 1384489) (lf 864770297587728400) (lf 9003074065242245660740) (lf 1384489)) (node (lf 1495245658788495372) (lf 1008906378532012084) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16040714415) (lf 1004410480183771174) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301985295) (lf 864780748316999696) (lf 945837291111579668) (lf 5301985295)) (node (lf 131403384938639) (lf 864786790262095896) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995510293) (lf 9150593972437638709312) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077753) (lf 1004418177570586674) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838921751) (lf 1008913530189774888) (lf 107759119400996) (lf 5838921751)) (node (lf 135801968320663) (lf 8855193845887406506012) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321755) (lf 990896930509520904) (lf 6510321755) (lf 6510321755)) (node (lf 1827007) (lf 1062960575552520266) (lf 1827007) (lf 1827007))) (node (node (lf 778255) (lf 1008922875703066708) (lf 107759119401008) (lf 778255)) (node (lf 11806492703664705568816) (lf 9150422822457658785832) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7315693637) (lf 882810540257738772) (lf 7315693637) (lf 7315693637)) (node (lf 3326247) (lf 1098953083654012936) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740061028098951421958) (lf 3440993) (lf 7231952416195958210572) (lf 9740061028098951421958)) (node (lf 57727112224777) (lf 8265006115321614434320) (lf 57727112224777) (lf 57727112224777)) (node (lf 1843407) (lf 963886874261880884) (lf 1843407) (lf 1843407)) (node (lf 7852679219) (lf 105014769352746) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035244958226898321416) (lf 85764256006168) (lf 7748542319452104507412) (lf 10035244958226898321416)) (node (lf 7583703081) (lf 136347495333912) (lf 7583703081) (lf 7583703081)) (node (lf 1098995421161226388) (lf 8265105231896812109908) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056427) (lf 101162049855544) (lf 2056427) (lf 2056427))) (node (node (lf 1269787) (lf 1008913530592428078) (lf 765703199339659302) (lf 1269787)) (node (lf 66524279136281) (lf 7822257242551085383708) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890928797) (lf 860278797688422412) (lf 123709890928797) (lf 123709890928797)) (node (lf 17248952513) (lf 120959097700444) (lf 17248952513) (lf 17248952513))) (node (node (lf 8191210140627507527822) (lf 1080987068958376032) (lf 120953259130928) (lf 8191210140627507527822)) (node (lf 1613893) (lf 8855392010868080934952) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 122605479460884) (lf 16577781959) (lf 16577781959)) (node (lf 3424565) (lf 7453286321284087955464) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 548869) (lf 3473719) (lf 828737105206640648) (lf 548869)) (node (lf 2214797329) (lf 702640708586242064) (lf 1099008059235991600) (lf 2214797329)) (node (lf 1026937276495052932) (lf 8265123222106065813544) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129454243881) (lf 1099000914557960212) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 92918464454789) (lf 3162467) (lf 9002839847275296391180) (lf 92918464454789)) (node (lf 101716168335497) (lf 8265069165716397735952) (lf 101716168335497) (lf 101716168335497)) (node (lf 1843345) (lf 981902372551442484) (lf 1843345) (lf 1843345)) (node (lf 16443662547) (lf 882798991828877354) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956873) (lf 95660598911000) (lf 8707854076080038838292) (lf 9731956873)) (node (lf 62125695639569) (lf 1008906378532012056) (lf 62125695639569) (lf 62125695639569)) (node (lf 5839151127) (lf 9150593983432754987092) (lf 5839151127) (lf 5839151127)) (node (lf 16846250203) (lf 891820491177246788) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107389979) (lf 102265520603188) (lf 909818389160394790) (lf 6107389979)) (node (lf 66524279119913) (lf 8265006121918684200988) (lf 66524279119913) (lf 66524279119913)) (node (lf 794719) (lf 122604942131212) (lf 794719) (lf 794719)) (node (lf 3260675) (lf 1062972122370768988) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3178821) (lf 7748299120674179547148) (lf 1597587)) (node (lf 417827) (lf 702640710196887568) (lf 8707854092572713254962) (lf 417827)) (node (lf 1613961) (lf 9150404811357684154414) (lf 1613961) (lf 1613961)) (node (lf 16040943819) (lf 108858027065380) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624369291) (lf 3178869) (lf 1098955282677825548) (lf 13624369291)) (node (lf 1053944579064422562) (lf 783712100156669976) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 118211795902611) (lf 8265096208204882935862) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712114419) (lf 105015708942384) (lf 16712114419) (lf 16712114419))) (node (node (lf 12013756563) (lf 131952334995480) (lf 93465468026916) (lf 12013756563)) (node (lf 31339638579237) (lf 1008919572671741976) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510272537) (lf 860268901815189512) (lf 6510272537) (lf 6510272537)) (node (lf 2007277) (lf 1062957271447494724) (lf 2007277) (lf 2007277))) (node (node (lf 10478164982626875817996) (lf 954865386523361338) (lf 8117450191423830261802) (lf 10478164982626875817996)) (node (lf 1531963) (lf 9150593952646429409308) (lf 1531963) (lf 1531963)) (node (lf 843843) (lf 990868890211549196) (lf 843843) (lf 843843)) (node (lf 3490065) (lf 7231754255613330292744) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000375941) (lf 3359055) (lf 1062926485121433612) (lf 10000375941)) (node (lf 96218610196615) (lf 9150341744470226436112) (lf 8707755023276515573828) (lf 96218610196615)) (node (lf 8634058124478159274122) (lf 9150539919346505515054) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 129757338239012) (lf 7584211023) (lf 7584211023))) (node (node (lf 79174300680324) (lf 734172510832263184) (lf 6789167512429386874900) (lf 79174300680324)) (node (lf 1351139265060618252) (lf 864783491727163416) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 51132995624981) (lf 7896161332227578953792) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130743) (lf 129757338239024) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670547) (lf 1008895937198424092) (lf 909824986230177828) (lf 117108525670547)) (node (lf 93696104730989123407855654) (lf 1117015860944044056) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439179) (lf 860288693024784392) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105567) (lf 1062958376529264710) (lf 2105567) (lf 2105567))) (node (node (lf 121506572181645) (lf 1116999922857476160) (lf 891813885987192880) (lf 121506572181645)) (node (lf 12886425756) (lf 1080956277062271016) (lf 12886425756) (lf 12886425756)) (node (lf 1925283) (lf 860280997248581652) (lf 1925283) (lf 1925283)) (node (lf 3440927) (lf 765686706262540296) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 828739301008605196) (lf 13355835527)) (node (lf 31339370061863) (lf 7084369458605781860368) (lf 9003002015344788996178) (lf 31339370061863)) (node (lf 12322920488879339945998) (lf 1116994970222805044) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 70926084153393) (lf 945860936248999974) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 11745222795) (lf 954870333050617872) (lf 7231925398996240449556) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 1008901980485435416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330785941) (lf 8855392031758801862734) (lf 121510330785941) (lf 121510330785941)) (node (lf 140754200477940) (lf 1062954527366152242) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14429905047) (lf 819750800632234030) (lf 1098987168514752548) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 8855220867485170778140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555767837) (lf 122604674154504) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034753) (lf 990907379560972370) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564833) (lf 1117009268907638868) (lf 108858631045168) (lf 1564833)) (node (lf 17248559289) (lf 8265006128515753967656) (lf 17248559289) (lf 17248559289)) (node (lf 16443613413) (lf 1004411578487455764) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 765686706665242632) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 8707745983091911983112) (lf 1138821)) (node (lf 6509830161) (lf 819734300642705424) (lf 7748524321546269409330) (lf 6509830161)) (node (lf 12027736546106338197510) (lf 9150593959243499175976) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282160193960349040680) (lf 122606955348004) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 756683911430455428) (lf 3342691) (lf 8117450174931155845132) (lf 756683911430455428)) (node (lf 101166412513416) (lf 8265096187314162008080) (lf 101166412513416) (lf 101166412513416)) (node (lf 1728595) (lf 1008926169741606964) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 909832139498405930) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805715081) (lf 13086654488) (lf 801731996492808228) (lf 10805715081)) (node (lf 32439284441139) (lf 963872580610506776) (lf 32439284441139) (lf 32439284441139)) (node (lf 118211661586583) (lf 9150566962934502342742) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846332125) (lf 909834883244310596) (lf 16846332125) (lf 16846332125))) (node (node (lf 14698127515) (lf 123158389325876) (lf 1098969576328527910) (lf 14698127515)) (node (lf 66524816023577) (lf 8265069172313467502620) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843423) (lf 1004403881369075724) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 129749620686943) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 9002677717688710758412) (lf 1409359877)) (node (lf 3557105701) (lf 8264843985735028801552) (lf 7748515317645549535288) (lf 3557105701)) (node (lf 7181295691) (lf 9150422825756193669166) (lf 7181295691) (lf 7181295691)) (node (lf 15772246187) (lf 122609103093796) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559947) (lf 3342709) (lf 81367081975828) (lf 15944059559947)) (node (lf 3288686629) (lf 864776894657298456) (lf 3288686629) (lf 3288686629)) (node (lf 8929206034056162730178) (lf 9150593966940080570422) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114389) (lf 122608700391472) (lf 16712114389) (lf 16712114389))) (node (node (lf 1220629) (lf 756694358065217564) (lf 101158828245028) (lf 1220629)) (node (lf 64324987412517) (lf 981901273039798296) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120868889) (lf 74773166325768) (lf 8120868889) (lf 8120868889)) (node (lf 1056891) (lf 909835989198389318) (lf 1056891) (lf 1056891))) (node (node (lf 10537361557) (lf 1080966176089964602) (lf 1062942977796407338) (lf 10537361557)) (node (lf 12550824107) (lf 7822203205952626606120) (lf 12550824107) (lf 12550824107)) (node (lf 106994141370981130044981282) (lf 122604942589964) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 8117197971152999383048) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3490127) (lf 8707610877302113878028) (lf 1105927)) (node (lf 100617059360903) (lf 7084333429808762830864) (lf 8117513256112264724548) (lf 100617059360903)) (node (lf 7315628107) (lf 8265123225404600696878) (lf 7315628107) (lf 7315628107)) (node (lf 16175194343) (lf 105014500917286) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 783715955024183312) (lf 8707628896098669903892) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 981877083783626776) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6241820741) (lf 9150539929242110165056) (lf 6241820741) (lf 6241820741)) (node (lf 16577781943) (lf 860288695843356722) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558702747794) (lf 1116999920441557020) (lf 1062947375842476068) (lf 116558702747794)) (node (lf 101717107957911) (lf 6715371533333206204444) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675210) (lf 891787499385962504) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056415) (lf 1099000917913403462) (lf 2056415) (lf 2056415))) (node (node (lf 270363) (lf 1008919579315667022) (lf 101162049536048) (lf 270363)) (node (lf 516143) (lf 8264961092519480180776) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 81370236190740) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 882780298319003656) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3490139) (lf 945832893065068556) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 9150404794865009737744) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893197967) (lf 1008911876090232884) (lf 13893197967) (lf 13893197967)) (node (lf 13577380161132323209264) (lf 105014501376038) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 13892968591) (lf 981891930814890000) (lf 8707691946493453205524) (lf 13892968591)) (node (lf 7583703087) (lf 102258474123288) (lf 7583703087) (lf 7583703087)) (node (lf 134705007206597) (lf 9150548944137946316878) (lf 134705007206597) (lf 134705007206597)) (node (lf 140754200477880) (lf 1099000916571226162) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 2214797333) (lf 954858784151683107) (lf 1062964968028782628) (lf 2214797333)) (node (lf 31339772813337) (lf 981870486713958428) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709890978005) (lf 1098983321566609416) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105593) (lf 115455701016658) (lf 2105593) (lf 2105593))) (node (node (lf 1564827) (lf 1080981571400237142) (lf 111057654333488) (lf 1564827)) (node (lf 581699) (lf 8043708250025619996712) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 945837291984273428) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 882780298319101960) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 666609713080860684) (lf 1138823)) (node (lf 15100813469) (lf 954842291477086224) (lf 7748542335944778924082) (lf 15100813469)) (node (lf 13893165191) (lf 954858784151732270) (lf 13893165191) (lf 13893165191)) (node (lf 1925227) (lf 105015306240036) (lf 1925227) (lf 1925227))) (node (node (lf 5033517067) (lf 3309929) (lf 7748542315054057996300) (lf 5033517067)) (node (lf 3959808043) (lf 8855401004873196158992) (lf 3959808043) (lf 3959808043)) (node (lf 63227757748243) (lf 1117024657037197364) (lf 63227757748243) (lf 63227757748243)) (node (lf 2007157) (lf 1004423674591936554) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 113262784528408) (lf 1062940778772611108) (lf 5570207763)) (node (lf 92487031319405306755432466) (lf 927847081589604376) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 999917328870719638) (lf 8855446081551400173658) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056413) (lf 1004418178778546244) (lf 2056413) (lf 2056413))) (node (node (lf 14698111115) (lf 878307492667850806) (lf 828755793683021866) (lf 14698111115)) (node (lf 136901614297257) (lf 8265096193911231774748) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843297) (lf 891817738975625228) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 1099008064269221996) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 801717702841630732) (lf 2483134469)) (node (lf 30239724216359) (lf 756683905725431824) (lf 8707755016679445807160) (lf 30239724216359)) (node (lf 50033081278475) (lf 9150449847353957941294) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584194667) (lf 120959097602084) (lf 7584194667) (lf 7584194667))) (node (node (lf 1946296333) (lf 3219847) (lf 891794094777729044) (lf 1946296333)) (node (lf 7315218469) (lf 981870486713761816) (lf 7315218469) (lf 7315218469)) (node (lf 8929206034056095482002) (lf 8265096210403906191418) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 115455096930352) (lf 2023543) (lf 2023543))) (node (node (lf 46732801155093) (lf 878301993364799516) (lf 115454224236580) (lf 46732801155093)) (node (lf 64325255864341) (lf 981902372551442456) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549304248285167640) (lf 860280996443275272) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 1007735) (lf 945864779774967878) (lf 1007735) (lf 1007735))) (node (node (lf 14832345243) (lf 954870336271843392) (lf 891810587452260400) (lf 14832345243)) (node (lf 16845856939) (lf 819747494782468136) (lf 16845856939) (lf 16845856939)) (node (lf 1876163) (lf 1098983321835044876) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 666607514057605128) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764803079) (lf 3277139) (lf 7231889365801174908940) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 8855220860888101011472) (lf 9003002007648207601732) (lf 8486285992611741450374)) (node (lf 6241689613) (lf 864791188308672564) (lf 6241689613) (lf 6241689613)) (node (lf 16040943791) (lf 860288695038050342) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301739535) (lf 819744752043212816) (lf 882786895388868628) (lf 5301739535)) (node (lf 96218744414351) (lf 95661001654296) (lf 96218744414351) (lf 96218744414351)) (node (lf 5704818709) (lf 8265123235300205346880) (lf 5704818709) (lf 5704818709)) (node (lf 8121147497) (lf 891817741525762098) (lf 8121147497) (lf 8121147497))) (node (node (lf 1237015) (lf 954855490918711336) (lf 1098979471933243428) (lf 1237015)) (node (lf 135802102669463) (lf 7895963154052764991516) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956382669815962) (lf 945860934235734024) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 1004423676739420234) (lf 2023615) (lf 2023615))) (node (node (lf 221207) (lf 963886879429279828) (lf 909834881834975280) (lf 221207)) (node (lf 1564847) (lf 8043618178033072422952) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 1004400583371014164) (lf 7047258181) (lf 7047258181)) (node (lf 3162407) (lf 990866690986508296) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9739988966106397196292) (lf 3318163) (lf 1098955282677366796) (lf 9739988966106397196292)) (node (lf 57727649128485) (lf 9150422809263519252496) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405532717255) (lf 963883575726948404) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541484) (lf 1062972118746890278) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 26939175854089) (lf 1080971122617221136) (lf 8707745989688981749780) (lf 26939175854089)) (node (lf 62125695688721) (lf 119852807651352) (lf 62125695688721) (lf 62125695688721)) (node (lf 1098999269653364932) (lf 9150593980134220103758) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8255266875) (lf 945860937456959544) (lf 8255266875) (lf 8255266875))) (node (node (lf 2214797321) (lf 963877534318641198) (lf 129749620686884) (lf 2214797321)) (node (lf 66524816023607) (lf 7822239228152575868956) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733455517) (lf 105012755988492) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249018097) (lf 1062972121699680338) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826967) (lf 1008926176385433690) (lf 115455700910128) (lf 1826967)) (node (lf 1630403) (lf 7896161319033439420456) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1004423673115541524) (lf 6912794663) (lf 6912794663)) (node (lf 3309875) (lf 1062924286098276360) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 6789068428839538032652) (lf 1204363)) (node (lf 1008911880453062800) (lf 1080943082922508304) (lf 8117513246216660074546) (lf 1008911880453062800)) (node (lf 8486466157489704943750) (lf 1116988373152989230) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 107764957872164) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 3457393) (lf 990868890815528972) (lf 13624254603)) (node (lf 102816082649227) (lf 8855446040869469945872) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020455122562727954) (lf 8265006136212335362102) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724918087124272316500) (lf 1098983323848310826) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013707411) (lf 117660831105048) (lf 828755793682972708) (lf 12013707411)) (node (lf 1089973376620322978) (lf 1080969471201902616) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6510272597) (lf 14966128703) (lf 6510272597) (lf 6510272597)) (node (lf 17248919773) (lf 107764958167108) (lf 17248919773) (lf 17248919773))) (node (node (lf 51129237020685) (lf 1116999922186387510) (lf 1062942977795948586) (lf 51129237020685)) (node (lf 136352328261814) (lf 8265105201110486532124) (lf 136352328261814) (lf 136352328261814)) (node (lf 1153045214564941984) (lf 909832137485139980) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375377) (lf 6124949611188743929864) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 909804095509135372) (lf 4630814725)) (node (lf 56628540203047) (lf 7895963147455695224848) (lf 8707854095871248138296) (lf 56628540203047)) (node (lf 1053962173398212802) (lf 7896161322331974303790) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175177957) (lf 6980100132) (lf 16175177957) (lf 16175177957))) (node (node (lf 86321394720907) (lf 3441023) (lf 1098959680723779604) (lf 86321394720907)) (node (lf 7315267597) (lf 783718697226534936) (lf 7315267597) (lf 7315267597)) (node (lf 7852433491) (lf 9150666026733141884986) (lf 7852433491) (lf 7852433491)) (node (lf 7986667575) (lf 12818645040) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840616371656237074) (lf 927831143905607708) (lf 134148203610148) (lf 83418980840616371656237074)) (node (lf 11363716797751741530132) (lf 1008926169741606936) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 67626206978075) (lf 122604673695752) (lf 67626206978075) (lf 67626206978075)) (node (lf 115457138689183988937637950) (lf 1004423676470984774) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10805813389) (lf 1008911880586788928) (lf 97863514603568) (lf 10805813389)) (node (lf 12953542813) (lf 954855485616848936) (lf 12953542813) (lf 12953542813)) (node (lf 1892547) (lf 122605478903828) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 6789068426640514777096) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3178841) (lf 765688909446594572) (lf 10134560903)) (node (lf 26940786663461) (lf 954842291477315600) (lf 8707773038774536716358) (lf 26940786663461)) (node (lf 1495254456089526284) (lf 1080963973643681844) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 8855513644349823500462) (lf 891817740720455718) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956875) (lf 878307490117713936) (lf 990873288056373268) (lf 9731956875)) (node (lf 855780147877691534) (lf 927837185984806936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045589) (lf 9150666030031676768320) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121131065) (lf 990896933328093234) (lf 8121131065) (lf 8121131065))) (node (node (lf 12282159251) (lf 1080956280485314600) (lf 1062957271447273508) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 9150341751067296202780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 990866691188293640) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445859000902036996286) (lf 1062960569982378058) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86441664369572614215221262) (lf 1008922877850550356) (lf 1062957271447273520) (lf 86441664369572614215221262)) (node (lf 11806492703664705568800) (lf 7600923341861002149928) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315693605) (lf 882786897200971796) (lf 7315693605) (lf 7315693605)) (node (lf 3375405) (lf 747672308155727880) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740061028098951421956) (lf 3473761) (lf 7453313345080875483148) (lf 9740061028098951421956)) (node (lf 31339370061833) (lf 8855301925681393827856) (lf 31339370061833) (lf 31339370061833)) (node (lf 1974479) (lf 981901273039798324) (lf 1974479) (lf 1974479)) (node (lf 8255332435) (lf 122606955397162) (lf 8255332435) (lf 8255332435))) (node (node (lf 10035244966473436872716) (lf 85766403489816) (lf 8117477200926966628372) (lf 10035244966473436872716)) (node (lf 4362477585) (lf 837769590141796376) (lf 4362477585) (lf 4362477585)) (node (lf 9003002017000365523092) (lf 8855401042256591503444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056411) (lf 122607895380024) (lf 2056411) (lf 2056411))) (node (node (lf 1946378259) (lf 1080959579020197934) (lf 8707628905994274553894) (lf 1946378259)) (node (lf 35737953542185) (lf 8264979100320919928860) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101304989) (lf 1004393985764278284) (lf 15101304989) (lf 15101304989)) (node (lf 17248821441) (lf 120953259155548) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214830105) (lf 1117015863829921888) (lf 1062970465587003440) (lf 2214830105)) (node (lf 11953940565910645915652) (lf 9150539916047970631720) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 1062954525352886292) (lf 16577781927) (lf 16577781927)) (node (lf 3506485) (lf 7748434226463977652232) (lf 3506485) (lf 3506485)))))))
set_option maxRecDepth 524288 in
private def p40374 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb8a9e2c79308514f0e0908152a7830b7c07580e3011d1f163e281dea77f00f41ff53bda6720ffa402c8b310094eee03281fca7734afc18a53b78ca619da9dac489192d4ece35093b187fe4ebe41688aca75b1ebc45653ab8bd2101a9d4c63d0c7e173a9d3c19702a94e96030806d08514e8e3af82dd03f94e860368601083d4e7e07580e700510ffe1f683fea73b15ec2cf539b85f60bf453f5399897e136426a90f289670fec259539787ae038c96453958406060c0d25393832e037c0fe47c1904a1f029c8c52f0a56148459c538f8c9e19342e7538da71a4e3c563837715854e3e1c7837d17954e361c8837b071a2c029c5c0610086023a9c4c7f5104d4e1e87c84c124a54e163a1874b0e594dd61f6803d02824ce41ff44b38d2612ca651cca326e94e0e1fd83f509f94e062c986cd0832146a9bfd1e121ca132c8fd44b3825612ca9bec77125fa4d942e7537b885211ac20f53798b7e007412c537780c2023a651cca307160dd45e94ca397d60de4651537596162b541b98b20a6e7048425a5371802a0074047536fa6ca4da29b6c043029a4dae00c808ea6d3018412c53678b22164c25753658bfe17ec3af4315844e0c529b1c3fb024212ca97ec77125f94d861fd84b2a6bf17cc02b935d8c2201ec9adc8970f3721dc3cd535981aa0b4a9abc62f01520aaa172c3d705c94d562eb8610a6a7196c32b85cea6a3141429b534f885211c420f534b957a4d2605a8a2087d31dfc1f4508fa6924d2c847844b21414d2e9a4934b089242429a6c5d707fd4d2e2279349a136426422a908aa68f43540b98feca68b4a249a2934718ae0e3c630534786ea0df46395345a5122bf4576837715e14d0e3a587410ddd4d06141826920994cfe7f28ff704d6405299ec3d30d0a1a241de533b88a2113492a482d90ee20b23d7c8770f5d4ce641787b1902e1ec299bc45508ae3eca3c9c6010f254cd609d81a4a66719241e782f701aa0b42998c5870ed2166a997c67d09b204540a083150fea1eaa996d3150ede1d7a995c3f70b2a164c20f532982e613640a053278cfa136408a86a3257e0c5a3fac8b50fe94c9699285e30bbe4972992d15f0bb64582991c12b096d0d261e68348a6431e5c414530387924c0a98fc3f700ce03bc20f531d813e110298dc593251e00a40c481fc8fcf22ec3f353198b0e166c0d1931790f61ee645c87b8a56b1da42c3864708d219bc95a8846a62b1bf437d85ce819b189c32f40c98192003c06642578452095a989c09f08851e4e1148792a6230f443bd839507d14c3e1e883e8a61b076407f530b830a150a984c09f08894c1e38184a90aa54c162c382112606166c410888191062202981c21107c54c06023883100514bfe37c818707554bf6326875ea5f7163c2be859ea5f316441e9870b0ebd4bde349812b06414bd607192f384320442978c33109c204540a152ef8bb208ca976c5f700b61042975c07925d31f3c3cbc8b70f2d4b9e023814aa5cb042c06252e3823e4b8602381c502951bc611087cd104e224411983ff0d3a1842376c6f10e861bb296fc7710e594b763c18826a5b7030c0d681b903f94b6602f805d001a042496bc3b503f904260df810901854b56368816706c54b4e266811702854b4636881670a314b3e0a192cd8fa21eb644d87aca59707940f182e50ea60d92964c65305c9055637f8552829f0554008814ea58f4b1c15e82bb1f654b1e7ce82bf1fb54b1604e80c2a5670fe495952b79062052a959c62f0152110a002c00500064ada418c11d023607f2039c0f301ae01cc07b8831006200bc95952c38a261b4a95fc7f5116a229a955c6110faf4aac3eb4831806600c4016802f00564a7c80b903b253a1084824903d0baa20c2959d2bf215d20c62f98007256620c2960c3d705c54afe01592bd838a033295dc5950cba11ea93fc22d24fd4ae64488610a56f19f418a47dda3b6113c8eb478f8f1e1f7241cc87710714ad645d889c907b22d441e47838f0620c2959c78311224ac636d8610a55f001400085f504814ab641892ab916a2242954c7bd108b2284422529d87ea4a72953c44f23b5215e44888a725491e263c48856800f001c00088938be6103a3c2c78511254a9630885a50d3d20ce3c28832a547108483552a18db641da94fc031005a411294ec5eb09ea101a16fc3d705bd4a6e210903ca53322d43eb52978bea184294ac20b0b0e01d42cd929382064a4643f87a591421e92947c16102ca00a20afc16302be00a2946c6ff031e154a3c9c06d04b10f861e483e08f2319243b4858901aa083c2cd887910fe1e4c3c888670f4a227c2a180ff08a619b2945c11f0641021e040808700514a26944928b07120dc4580528ba512328c1b78b20a5130e0c1b583811615467e83090510582467a830c2bd05760abc830511ba06a44f415c911aa50f08a416b82a4a50b45ec89f82bf20914a0e16082bd20ed4a06296852b0a3e2cf293fc11f0d120c8293ed27d2462113491c527d88a2115c916527ba4f648ec22c922ca4f7114c2269232a4f31d243a381b1037a07f293bc34d073d26064c089c511be0bdc4b64981a4ee260417988f6a4ef0bd418488d0a4eb019403481fca4e701242035271808e054a881c4bd099e440a7cdd2711f3600b401890169f3749c47db80371f3549c6017803500763e72937c21107bd) (ReplayFast.packedGroup 6 0x18ec44d818f0cda1554323864928274d5c63d8c1f01de4b02997d2c1101a4cbaa08c7731919503e23e8c7aa817128c0aa53fd840a4ff2338c1990e161552335c6710e6619aa9fdc2050b354c66101940c991b325c5e49319192a1da417e93ef16ea0f146398211190b4ed42ae8565192232142c8928d094632342938afca7df08142b4859b276a21ec63987b927f54c6664b8bc928164c64a028b74a633121c5328201016e4c643d087a50f72207ca068c730782087463393ef27e950363b583e0a6334c64081540b97920c1c2438a64860b1e9c41042c5860a0f146398bc905f2501464a82110eda0f8440f889b10361f8441087a70786319c1628c970912299405c80ff01ae11fc63d54098b26128c94642c58c760b24162866d01720a5414b864314ca307ca03c0e3258150162bf93e8a8071f8c40f54018eda0f829ffc6b30e594ff69d09317034d4f4607193e2a76b1db49e883e0a52b035c233430596ea0c1464a856917922dd41828c9515fa4ed453282fb00ea081405b929502061db43d08c730f720f040d3818318cd4fee1e08c67017a4fd60c181a6a76b0c1464a8b750ad22dd41828c95040a4fd49da8bc8a7f3069c9fbd3170b354fd62448481192e31ec3b486470b3621fc9f9c89b0c7619b29dac2fd27694fc637f8554914b208c45253ef917a15ac64253ed8436167a9f5c0bd0c760b22182cafd090e29945e493eb043a31cc1d2838b060a44ba9f5cafd16ea121c45e814f190a04d45328b75016e032417d901aa7d3085c2cf53e78b36220445153e5908e1e7a9f1c65325814f8632e92c085a7192c169537fa7324dfa9efc10327bb1e943de53db8f1220aa9ecc0b5019240d29ebc27122750fa61e883e8a7ab035c63d53d387be4f4641088810b354e8e41687c8a73b47448e2845920cd4e6e03a80b502054e4e02e805f03f94e363c587c8a5274a4c9d0538781fe19b43d488a4a6fb005c047537b8bc24eca9b7c4150a354d6606b8100a69b44c42f0913ea677194c170532f852a0eb2994c12b264f1a4c191531980ea2bf2985c22926f91bc62f086f0a60b0f5c9d152db808e4b6a97ec3f926f54b6600b92d8a54b175495247918aba1e42171c22905c54bc6114936ea5df089c99352cb844e4cba937c2052631215e2ea885699474e649c348c1805e4ca245fc3c9260922f62c7939c91770be49cd48b98b224e4a45bc453267522d6019934c91671bf497e48b1879e4d62455d38d194522862c4930a913f079c965489387de224a441c22125dd0426020810890ef00f4978486f8d861b9a1f1c3c907c50b461e782d088730fc421c459b8b0e166a205c3ef081510461f7841086970f341a542438446090a120c22304810b4e1e782d2868f0f341a34345879a0d1216ac3cf05a90b3e1e782ce846708841194317844e0c5a412c3c924dd0f7e1e483de87bb0f241ee43db87920f6a24ec3f3093910361f7840c881f0fbc207441387de104a24cc3f3093112861f984a089370fcc24d45418b1215022a1c5890a85119e2c684668f8f20943e34823904a208a405c82510151ea641287a883bf220c0ef47bf91061efa427c883109d205e441886e8f4f220c3d347b591061ed2005c81700151fce40b87f28fab205c3ea479d902e1e723c5c8770f15216643b88589137228444f484d914221323f5c8a10fd51f8e45087e28ffb22cc3fe4869917221a2421c8b91085203e45c880e8ff722e43fd47e191721f823c6c8bb0f19219e45d8866908f22ec423480d91762032400c8bb1001223e44d88aa90eb226c43a48639136218a41fc8b1107d1fbe45887ee90c322dc4304887916a221a3c0c8b50f01214e45a88528e7f230439f488d917a1cfa445c8bf0e7d16be44585ae911322242d74887910e16ba3e5c88f0b5d1f2644685ae83bf1f240ef47c78f96077a3e1c7c703bd1e363e181de80171e34005478b8f16002a3c3c78700151e063c0800aa79f012c278840687530f2c1d443ab87960eaa1d6c3cb075915162c485448a17162c28544658b1a1192234c58d08d1127e1f9849ea207135c88153ab87ea4eaa9d3c591274d05562c8815487d308741f4536984524da2939c3f524e54dce1fd9372a743083c99853038eda4c0a98ec3f926394c8e3499322a6130fe498452fb842e4bea97fc3cb25fd4c4e1fc9312a5db0fbc97653078b224c1a964c3d725914a362bc928c85c30f5c17042e787ae0b9a23dc59508f50a9611582a4855308ac15442a784560a9a2a7c5910a9d101e1fa8406888f0fe4223444187f2110221fc3f9087d4a2e116928a86c30f541b0436587aa0d921b3c3d506cd12be1fd84ae877b0f4c1de42598452096212ac22904a9096e114825a855708ac155528781424a1a18ec22d06390c861168320896f0fec25b44b187f612c2129c22904a514762c9851c8a37164c28d45198b2614621afc3d506bd0d8e1ea8362864b08b4192431f845a0c7a191c22d06450ab611582ac883f0fdc20f444387f2110a222c3f9088912d61fd84b48a2b164c28a45178b26145a2cfc58f0b3d155e2c885568aa716442a945518b2215422aac5910aa94de61fb93a0a6cf0fec9b3535784564d5a2e6c5cd26f14b462c992d0a5ef08b497b52d587aa4b529e6c04b25394f2e03282568f6722cc3d953c9890e32529e3c1d903410b8e12982590bf6)) (q (ReplayFast.packedGroup 6 0x516c3448dc11cf20ce470454cf87aa0f5c0308252a8d71924a3554cd90022062a65c76b041a0c2418254c9845608a417054c78eee19da346c6910d19531635c830f06e20d1a3c8c2f70f21530e35586b326a553063a1851a95fb037457e45af8f1216baa5fc7430ea619daa5ec1990e16154aa5dc76f0d5e1baaa5cc0df01c200a2a5bc57d03031de49f440b3816606040d354b58d9e0d9aa59c20f285152c635f815d069552be10c94a38732528aa56c3bf27dd52ae4028810a953203c4465015a406405413a9176a94f09e489d54a58bca0ffaa51c77b261d5286a50828104e645daa50d13d04f6480a803d0072942454c13a91cea9430a0c13e912ea00f3fb480382771f99527e4058884a60302741159300a93b0df40ac86b90695526ea4d82c1057e44eaa4dd073057a4112a4cd49920ce0af481c549985820afc8975497a10a0aec8aa5495a2ee480c15d90a4a487490c92086df24d9490e36d86e12485524e05e9074a92314a42978cfca4c7059c28e524ba11e22dc925845924c504a6094812503f9523e15f9172a91b128c28a548b817a2a92a44cb5b05fa2e92a43c00d002e032aa42c3d3031a07f29d7d3af0d3d520e15a8e10a89f0574a274c85852e3212a40c423052551f61d6947d07c1500614b86f9030e5004a3fc3ad28fb203c40d547b813a51e631282a88fbf192414b82c70fbe1f8c3f3881f05a2074ca06547784225002a3ac6890d694cce37c9332a61b08043d387bf2619504e94880fea7bf1da410794128f87010406147b38946146207bd3df034103d60c183cb040203dc0d080f501f21f0c3d9817a81ef1eec3db87b30f1a03dc0bd5469a8d2064c18e5473869a0a32121c0550485511e32e9446a8e30b7c0f98366a8d34bdca34831ea8df18b4155546d826607fc0d2546b85ee19b2a34c6910aa5519e16f829f02bd519618c939ea8c7213443f54618312051c0e6545f861e4bfaa2ec30f0755516e08f831ca8b3059c28d545781ae035461e545585ca091c12783a0a8a74e7c172545187f60fe42a8544781de0b92999c2972666511c1d6544f8d7e0d22a26c0190295512e3e388508f471e8c0bd544987264c3c3a187452881511e40787e8a88b011c96254438f0a2222a20c24505ca07cc1b253e189464b420bfc0ef27c104c6098817ea87f1e14414543d80924eaaa1dc043272600a2a1cc043286f4e4c04754358f72069a9dac211276950ce08f8150a86316cc2e186b481a30344233542f826a068aa16c86910f550ae1f081a70f7e2082a14c0d701fd505ea1583fea827191c9f2c0d7270d021e0c4818b010d4c6e060931aa7ab06240c58028a79306440fe4c9790d22122639c2170afe31ca64ad07120d211248364c918f3e191c2168c7b908e119a639c7730b3d319e22691de98c31b243af4c1f885a2bf632584668d1b1a343af4a658c960b424cac6110f0a1f3a4c9c99308ae11448eb4993a3b611348f643118946154c3a5851885930354324938681a34f9407f40cf8c4a0a9a039c0730912034406742c5841a0bfc16240d1890a01ca067ca65192a034406782ff18e50b1605c830481a70a5c1d640d1841e033c639876d00e602e423f93d50609033e1e28afc80e701cc5328487192101ce64b8303192e2bf4162825d132a264c1e283c318e6319c3b5820d0c7602e4a069429060a208440c881b103e307c06781d901a6034406b87a7101a1f8444d8c7b02060b1c164866d0cd61974039829511061ce417387cd075609143c0831118c1324664b8afd192a1da41e283c318e60844180940d276a207c2ac889b0c7615743368c910c86191c32486ff031e504c2aa4b75816a50a257ecafd16ea4f22997c23505192dd65ba8c9709122bf25bacb75040a1da4997830118e60f0463381830ad202f49fc53ef85be0b9432b82aaa65f1da49f78b7495fb4cbc64b8afd090a3252997cafd192a299431d94170e564cbca07c773043a167a3d1c7b30f454cbea078c7295fb2994a168c970ee22dd405a8201019215a457e82ff05da31cc60f83c118ce060c0d387b70f72203443d859b0e5e0eb415793b70e56410a57ecb750ad250b464b80b504024fbc57e93b50e5e033c0ec80d701aa31cc0d38c7b183e0f043db8651265e319a57ec58716ea02d410080ff0f3e1e843d287b9103e500463983c118ce2bf41e581830f1a05ac0d0542d96ea0c0c3b493eea8571f5441754298606035414b80ff2666509e3f3879ea84b15c42cf54238df210b42a1542181ba11a2a07cb7506121dac10180b7060a035ca07541f8e16155a0bfc17f03494ff61028303016a4e849fe887f03b21e9407f52958c8e4a52a0ec04701890c161f0830501fd0c6e382819106360ef2a0bcb75017a2994064830320e93236452866c990b061c37c83ac9793069c9ee80fe858b505c64a8bc9058a2dd41e28c7304220be464242c5991a1dc41629417192a2f241028569283a31cc3b693b50b3609cc442882310495076a0b8c950ad208146468771058a0f0463380bd0306069c3db87bd0f7220343d2887b0b361cbc1d68295055e0a5c60f86532582033c07180ff14c9506e0308256a8330adc8be530da61a069aa0bc485191950560c78554a823191c2334c8d991a1d143a08761192e2f24a088c9505fa1c8c3ba93ef18e62dd410893b507860f842ae881f1922) (q (ReplayFast.packedGroup 6 0x1272058c5d5066202c23d6c0451efa097425c805710ba3b6c3d68df91c0a17cc2ea86db0c2222443c184110a0a37b47338dd30cfa54623d6c05704ba12e41ea83d1005e05cc03d87990f5a218c79d839f1f2605cc1ea83d12a0e3bec9a892891eda230473381151dc53cee12e802f02e6543ca8f8e671dda1e2c7244edb90ba097425c874903ce13a4277950d0b3e3b6c017805702e601ec3ca878310a63cec7b68505022e3d4620885a509393cee2f988930822118c28295031ece3d44405842d0a4a2cfa76dc05704ba1d5ca8581f50a360f541e88df91bda17cc28284110f062244a8a86e1073e376242ec05704ba12e41e9874907aa1d5c36a86e70d5213a418f885d1bf237b46e985f30a0a04643408e538822378e24e8a8b8f1220da4cac5d9132a220a42ec02f00ae05cc03d879910c64d447b68edb0f1638c2285c25d09720bc4a85874903ce3d046a68de3005e142c277859f10ba1aa45458e2490bb542c2778f3b2a1a05cc1ea83d110161b841cf8ef290172d0c2ae8b468a170bc4a858de302e600bc7a0875703ea146c25c874907aa0f443738f4d0baa1b6c59e8b0b16421afc0ae951d091e399c2858ed710ba0cc44058e53296154766f181731e9a1b6c1e98b1507ae2bac2ea802f09723cd427d81170cf61a7c42b88ad1152214c2bd879b0f0a2d1c03f8615093e1e460c386f90f213df602284270972542c9e693cf09d654747be8f411e9a3cd42ea86db0cf61a7c12e950b115e1f5471283d307aa00c4441832f28b63b5aa8cc5d50c222254a89c88f0d3d3df60f387490b3e07bc3a885530eae1b9ca8581f50a3654947be8f6d0a0a54643a487570dce0f541e89512aa4b015c3a487570dce0974a8581f50a360f541e885f32a4a3de428284110f062244a89951587ae0f443098c4d19aa0bd4a8a55258be6175436d861111221e0c449841108c61414a818f51085a548e5a195218a4e3462a8ec1e70e92167c0f787510aa61d5c37381f50a365472a8fc05700f61e543c185f32a1e10442828f78aa3b35346b18d6f1aba355c36d951b8a0a5466689855d1a1d545e77985051ded545659e8d1319aa343c0bc876d0aba22faa89c39f2a0d5446294853115292a6654c8a210a4e2a82a87c5d50db64d7a966c58d01ba077a747c2a51d01368e1cd8efa9b2f0a9c7404d2182e601ea545c27d07a60f540b9878b063e3b5a3c5c115065a4b32058c67d1cdd0116a8581f507a60f543ab83d7080e003400780110056012c022804904a6096c12e85bb0b7a17bc156878b0886120428d9361016235cc6d18d971a4205cc28284c1165902c63ab81f50a36544ca8783ef0162024c74782b51a5902c61f793611a6e3a4c7478505098202c45454dab90b21f4a3c5c3d307aa0c943c58dab07e20254a8795111d1e544e74582b51c49544669682b51a6d543e6dd82b51b8d3a3e02b83d307aa0c947478e0d1c2e089408a878102e61e5403d4e8f80ae0f4c1ea832504423a3c3c187810822045c08a850326c23b6a747c795017201e26d5ce8f056a38aa3c5cdab1ae6365c6c48d9f1a4235dc6c083ef044e0cb408a8057012e220c3c587d2aa1b1d440f784e909de154aa85c3d507ae5426300806d04b5541ea8386e10dbe3e4aa83cefb0db63c0aa82c03b066605c4966550387aa0f5c21f84412a0316eca7fc01704b54c263119308a9cb1b6c35054df802e0312a68c46b256539e62f9840a9ceb151c9844e6f8db613643504e6b8bd613bc9394e6787a60f5409586930649398e1e983d729f1396e1e983d7019d394e33e81151ca60c543fb87f50f5e229c0a0838f0d41394e1bb83751ca5395e9d681409ca705049d686a09c9f07141e34e098d120c7a178c2f11c11370627981c7029d35f600f815085e3395c72982f1065a0cbc6e08e791c9e35f4357814e9afb07240e28e6b1cb635f272fc62f0559396e22b93cd1cb5393ea688d3387aa0f441cf42f185e2097473785d91a66396c01f88830fa620b41ff84b909ae12f426784d51b82399c7358e7902421a1c9b985471cc611346be81c724e134ce73794d105e21d6c1ea83d707a2537c73a8e5f1a6602341cf8e4f298e19946388c1d05e6298a72fce6f0bb25344178825d07aa0f4401888830f9e1e14a7b86110be6108472f54dfa9be0bc414685e929c9537e73785d929a20bc412e83d507a212e4a7f8dc129be00ec44187d30f9e1ebc3c28141073e1b5430885f302e6397c2118d32a9ff39bc3a4875709ea39e4a7ec6e729f71b6c03954f9813a0a92966c141259a220aa7bc6d5073d53d62f994f380ae1042a78c03b29df05049668232a9db17cc9aa54eb8d0253a608c849ca9c313b4a69c12102a1534614582f09caf0bc412e83d307aa0f4418f92f728b61a247338dc11cf2133419c803b0bc608cc3e8888f29c21b541cf93451cad0bc6a698e5329a20bc2a6ac88f0fa1534e70483d507a2534c178c3d529aa0f4462b8bb707ae0bc2609d4d707390bc61788c12a9ab0f541e8839b29a9539e2f594e5808a101aa71c67d0d4153861e983d5063e19e434486a11cf1537e1e983d50226045418e8e52a9bb1a1c9b954d5a9aa0f4472b94dba9b60dcc1bc8af0a9b72b041ba8bbaa9b30f541e8839aa9af1d243ab86e6a9ab3824a688e5307aa0f44a69c3270736395a178c2f11c9d53461e983d5063e) (ReplayFast.packedGroup 6 0x367c34c8e43007e198c6b494cf050e097478082330dba1f3c3c294ec8cc700fc2f9867d044e0fb402b827d1de6198c3c1888707fe103c26d84c908c610bc7c18f731eba151ca8146999b3e17cc33e822707da0f4c1ea83d70d321bc46968057112609741298255002e16ec1568e0d0c36112c3e48e2b1072353422148938be6089c1f6844b1c563b3c706861b1a821f22378c6970eb61d243ab83d707a2533c14386771c22387437486650dba315466f808d05e62a8a34cc67d07a60f541eb869904ba09f41298255299e224c00b85bb0c360ab469b450b81a21bc471e8ee3007e399c2858d971ed91bc6a8586f11c4a3b5c01f8e670a163cd46cbc25d1b2d3a3e11987d1111e1a8a378ce8f1cce142c12e86f11c863dcc01f8d978992355ea0b82328de3142c12e8e670be60fb41e983d507ae1a64718867b09921bc412d85bb0b7a0c9400f811f055a36ec706803d044a186c9d183fe8de30fb41e983d507ae013c00b801900c20c9469685c3116a0ab44138e0d044a355a285c3d307aa0f5c12982550032142a34cc03f044217cc1f682330de21f4c3e7882d0f0a0ffca76860f0d3218d444340d181a2365a747d50b07aa0f5c7688ed71c2e3b9c01f8ef704a6097477d88829b2f0f4c1eb8ebf1c2e3b9c74785bb056e365a77dc25d0be61f3c3c2860f0cca3a8a77bce8f0b760f4c1eb8017055a0adc7404e8f87a60f541eb825b002e0adc7474ebf87a60f541eb8e8b863e0c742de8e838032096a6d5c3d307aa3cac7048ed081a303446cfce3d1f1a0af475f4d4d88c6103a068c0d11b3e35346a9cf25057a3aaa6a6d50b007e35346b48f47299e0a1c12e8f01064e220c3e787850dc253b26a6ce8b1d9e353415b8d369a9b0f541eb806104b616ec6d54893889600fc1f68ef7044e0f4c44487cb10661f54449825d11060c9c15b8e8b26ae3a0c1438d369127542c1ea83d704a60954a67804f002e16ec6a68d530886118c4494ef7aa160f541eb85ef0be6096c0308d4c9d171d441e9875b07aa0f5c6d585bb0c62096c00b82a49b570f4c1eb82bd056e0a9c73e4d9f81a2542c1ea83d71c3e34b47128e491c86533c03085f304ba384412d86650b7a183c4488d9f089638aa6cfc3ed044e3b3c706861b1b3e221a068c2272a160f4c1ea83d701a2097413e825304aa387c7128e491c86013c00b85bb0b7a17bc1f682ad1c1a186c2258e2b0886118c44988331b3e2222068d50b1b5603447838db19c4a3d1c6d8844b1e5d36c6a858ecf056e3a2a068c0d11c3e390c2258e2b0be60fbc1138ecf1c1a186c6a087c90cf2367e3408e3107aa0f5c22a84591c6e35dc2728547013e12d422280190b76096a6a0c0330be6015c41c879b105a104403d8b0f8a460ffa068c5f300ae00c40688f251a820f4c1e88883065a37741e382c1038a3642331c0310be6015c1ea83d1105e20a43ce87d50f0a01e4441860f0c220c9c18186d5073e3a9a068c0310be6015c1f780d1116a209c41788290f061e7458740d180620f4c1e88d9f1b62116422580d111060cb415b8dc71c9e3602068c5f300ae1f343e987cf0f061e6c3c2889300f601e4307820701ae199433180d09b6300c42f980571d3636c43e987cf0f361e1403d852f0c2136c61e983d111060ad41968db11c9e37fa779c0310be6015c1ea83d10f2a1f34448807b110618441c486d5073e3c026cfcd9f1d9e3d742268e631b613b3e1e983d70c5e02a41564d9f88b2112c767809d0152367a767c3d307ae0a9272fc6650c1d36ae1e983d71e5639247cb82b71d3e11642258db71ec6027c72f4d4787aa0f4441788290f3a1f543c2807b110618441c486d5073e3c0a6a0c7cd0fa61f3c3c1879b161f1e14208807b0a521842022c2f12a160f4c1ea83d7008a16c42e885b30b6a17ac2f4825504b6097402780170032018415683251a8210045878e491f2e0adc74f4b0f87a60f5419283d7055a2c3c70b8e81056e3b9a587c3d307aa0c940fa87490eae089c33e851b0dce4d846d58b0f1a8e12fc79a4b0f8db60f4c1eb82ad0be62c3c3088e0d1aae22426d5c67d1e8238f47b68031065e141425f81190466358e6d5849c9abb00c419788829aaf17cc1f78783110e224c30e861b08c6110c7ae4d419ade35a46a68d631a5a34dc6a0861b07de17cc36d82210cfa510c3084b0f8be6184444c87d507aa0f44018935f110605e41978b0e9a8f3d047128ed71e9a00c433e832f0db61a84a6a88829a4f00442034b0f873e3b3a42ec1730f151eb63c087cd0465142e2de8324808b0bc4a8581f507a61d241ea875707ae0f4402284270a36142c129825529b2013c00b80190b7616f42f786ef055a0c944558e831d9e3bcc77d8d4710ba3bdca8b86810f59217627584e91bb23c0c08a833101624eb446047ad87de12e4208883b106e1e243d68dd909d653a477b47ad844a0f4c1eb802f022a05cc0058b0f053a2b8a285c2f1008a109c3ab950b03ea146c25c83d30e92079c1ea825d1efa142c3d68d271ac617cc42e8d6f09d213bca868d570b3e141408b8d5d0daa1aa418f8d411a5a1a042ec849d0c221e1442a4d5d9a4e045c2828d5d0be63b6c6a08681093a2154419840b08c6540c6a9853b166e343c79dc5311a153b6e1e983d51c1121762f985d50db61844448889510a6223c0588d411cce355c28281170cf6)))) (q (q (ReplayFast.packedGroup 6 0x264c64a4e49a036436c22690d69c8708a41454e378eee1bba718c2831cbd38aea888a989c3f17547374e17874e0aaa702c05b048137fe6ff832f06623eda6ffcfbd06723f2a6fcc3af26ad37ce00484109bbb1b6c2994dd38dfe153a6e6c6250c81371e31184429b7718bc2224db7831e155a6b1c27d0cf604646b18d5c9b130ebc1914d81a5a20c826bbc7d1111e39ba6b9c5f300ae103a65ac34d04b1090e2fa82428fdf17cc30847d9869a0c823a8c6d124c50c4e01b80311f4d0a763f787d8847f011c0a9823d803e032a11cc03f2949024611c8091196a1d4411e823f053a0c4a11fc3130e521c9c11f43138626179401f8ee300890c4e2f2803f0972505a11eccb5012212e43a883131b1235cc11e8d771b6d08f633e832d008a37e411e4313996a024418987270f5b1cac28043138626398c6dd8e9a8627398c767429d8f5a374c19c8eec847f08fc6ff832d1dcd08fe14e832d047d0a766f984551bfd08e604884b9196a1d447688ddd04723c946c88e63056e3a1214dc67d0d4508e619680450e4e3cac33e8f070479024665a80911b221d447688ddd065a0f5c11c8c171cc63a1476b8044847b00ec2f18e8e8473377426c84d31e561ca478c4091996a1d4411c8d7309ae1d446c4823d1b02045419685e5007e0fb402283d307aa0f5c62c8c63182e0c4c11b82330f9a1f54048423d822a0cb426b823c85331e3440c423d808a0f4c1ea83d718b2318c11e8c16847308e4267823909ae37cc39484d51c0908ee101942a8473398c11c8dc71cc63a0419683d707a231ac60b82eb1cf908e611c8e171ba63bb419c8ea3008a0f5c1668c168473385c6e687ad0472385c7644239822a179401f83ed008a088c1e983d70cfa505c1198e1f047208ec11b8c2905320a6c9c6423d853a08f23d6c32f065a381211ec5e5007e0fb41118237047a1eb270fc3d307aa0f5c64c82971841385e15b87271b770abc76247cb8082032a11fc4551dbd0246022822307a60f5c11f823d0f961e0430b8091055935de1ea83d10d5e0e7a65ac7511c2e387c6bb83d307a232d47278dba996b35dc65a8e2b115a38c47248e0d8cfa0cc47064e2b8f5e38ac7248e318e521c9c71b84551c8538ae1e983d110ee06741e34e0d8bc21a8a69bc547088132d61e983d1099e38dc0e583c68ea334dc6bb8e6707a60f541eb831d28b60c7c00f85c30d120ab47068e311c3e36ec265875107a61d743a483d707a20f1c0e5928d1c6e13fc39693091c5614ec65a8297188136ae4139299048134de1868d370bca178c6d54df984be360a6f6c011003e031a6cfc017018d35be008801f0189355e1ff93db093934de77b803f1de6399c0228d6f06d209846ab8ded1db638146cf84c90cf608cc3e8888f1a6d355e6b78ef709ae011401f82610666355a69bc6a10daa34da6b7cef71de635bc7808df9007e399c76d8f6d1f260ce478182329e03011412f825d07aa0f441cd8ea69def3bcc733830d008a3c4c6ee803b1e023bdc78182331e0f097c7554f038cf6133408b87cd0fa61f4442987af111e12740a085290d413c0619c8daa9df719ec3514ef7861a36aa779c3d307aa516a771c2331d3f097c1308ea69adf0f4c1ea945b1add3a4e36e86a09adf35bc1e983d507ae0c7418f801f0b860ab46e38dcd855e3732441d417110535be771803f008a099474f88830fa620b46b783d307aa3a4c7048db69d2700fc022826511061f4c4168ef31d260f4c1ea83d7013a0ab42e1831e9d27399c74984cb07fd3bce01f804504ca220c73383d307aa3bcc7048f789de701142fa83d307aa045c265831f0cf21a247794e9f87a60f541eb8339063a0c7c00f85c30d120ab474f8ec9855e3b22779c3ed008a088c3e68853110e127c30d861d0a723e5c9848f629dc70c341e983d51dc6516c6d583391bb93b8e7338f1307e6364402285f504ca0c3411183d307aa0f5c18e945b063e36ac089801f1bba19e42e1803b099a0ab44418e850f9a214c443849f0c36187429c8f2526123c3276bc2cd1d553b3e15e82b71cf93afe0ba81409c4b0baca004dd985da0bfc61a4db18be6183a6d1c68726c1367e19a83391bb1365e0e280ca9adf13841ff4d6980660ffc99080789aa7178419a8d4d807e355a6a3c8390f9134de1ea83d1268934ce1e983d507ae0bc61539501054903463cd8c12808b011406882f10bb2175c70f42f19e3e179471e40d1808a03441784d2d83920532449c6610c1d1a6631193128657536c5db40d181a20cac34c87490eae224c3738d329827015c03d48938e921d5c374950700e51bc637486dd00e51a6639380d086573afc19586990e4e3caa195cebf07aa0f443788e170656387469b8d2d00661c9c724867d0e5638dc26d83ff1056223ca7b869e86570cac3938e488de31bc444983270e4e304a6a0c4b907fd34ee006801902a134de14394ce9827304c01f950b1e9a3e4c78185f30a160a1c6b780571a8e0ffc39584cf1f11304e12e94cf04ba0f541e88da304ee09f469d48939d7e1c9c77646f19d7e0cbc75182af1cb63a02285c3d507a2304a068c0d10a163afc34c86f11c7a0cbc77146f19d7e1a5ca8583d507a234dc7128e431c2e19f419586f11c3a34b4449825d182534de75f832f1dce0af475146999c3e0cbc768450b8a16198e6a98e1e8a170344a85850b1b62) (q (ReplayFast.packedGroup 6 0x11446fecdfd1ead3c366fb84511bd53b963c2860c9c83113478e4dfd88ae3c426d7c6891b13047c1914d6784ee3ad268fc6891b112bbe2c88595263927563c18853093a126c2d2842d081505ae4ea8f8102d63c8c6d787251ef23e424eac16b1e4611247ae416b82d636bc57784f528fd16662c2858f0b2634042938d068b0b163c2c9853d8a6252420b5cdaf02d63c8c29e93cd1bf914f60b58f2328562bba0b5cdaf1dce3dc425e853d02d600fc720453d8bca390214cc05b0bee103a0b5c3ff02d6163c6d78ee71ee2164468182991e323e0214cc53b1eb905ae4138aef0e8e164c3aa85270a623404377836915de149c2c985311a02164467d89d50b2a338410588531b5e3b9c7b883f31a3e161463e8f0d093a3d9c3408ee51ace37f40b5813317261ca41e28f81198e14f42cc829907bd3c663928f889acf36bc2c9927f023e359a786cdaf1dce3dc42c98113022e04646fe8ee524fe359e0a8834d072e010c7398bf71e56359a6d7c58f0b2616447ca93ad1e463c642f08f791eb63e44224844d1f0236bc7868f450b0606740e38dfd007a498c78f8f7107f64c8c9b38ee50cf23ef278fc67b1e8e4b4a786caef1e3e359c9e793ad1e463c7c6b3803309723c647ad844d1b5e11247c08f950bc22bbc2738f710cf60ffc415888f0d3e14a42988f0c9e3f4eb47918f191eb611346d784491f02042c78f93ad1e4612e47ca85e10b2616446fe84fd270600f499183ff1dca20ac4478e0ca75b16442ca94171b5e4c747ad93ad1f22113c7c0938d27ca109c6b353ad8b2a1644a0b8daf263a3d6ca1e84271ace4eb49f28f80a82f2bbca0b8f5b08a611447c88f8121b651fe6fe942b884e05cc6b354179f063a6c7c8845b084e3e049f28d66a80314c467747878f121e1a9d6caef275a05cc29d8dfd1f2e3dc29f2caef09e24f3e0b98dfca75b2bbc3a3858f0b261d542c886e71e7654846874f3b8b1e164c2c885291e754e8e031932a9e8b13842648f451bf94e362c785910396160a993c4e91dcd498e19c8e409f7b0cc42c78591287a3ef42c18f23033a178435193ad10ed436e2f493ce9f7b164c2c884b909c213347918f71275600442584f9789d63b8a7c9c5930b221654220843f003e170c25b4f8d89e2160a7bec5910b2a02a431784469ec71a241914f459dc63dc277fc58f0b223a642168f7c9d33163c2ca8f6295df2bbc74c8eff1f223e347bc8f2309c63d147b84f8d9dfe2bbc7c4c58f0b22160c7c88f791e463e0c7ad8453039636ba7c1c5910b2a110421f800f0b66101a7bccf1908963d6a7b6c7330b353d9e06c80db0f013bfe74d8f5b15de1c9474c87470b1e1d542ca86e71dfe10b47b1cb270a4a2caa77fc58f0b222cfc74c87470eaa1b9c7bc4af78b22165455b842d15612bbe7208aef1bfa3e0474c858f03d207c42c885951ec607347b6832d1dca3b0c7b88af70a4a2cfc29d931d1eb52bde7c08aef1bfa3d9c7b6832d1dca3b0c7b884c71ec60f0c344831f1dfe2bdc7c4839716692bde5778dfd1eda0cb47728ec31ee22bdc74c4f6795de37f47c0858f1f2a0ce47b34f6395de37f47c08e991eda0cb47728ec31ee2131c7b98af795ee3d8a7b9c58f0b223dca57bcaef1bfa3db41968ee515ee3b0e2c985911dbd2bde577842109f12bbe7c08aef029e2bdc39384f51f2211547914af795de39047c0874f0e8e16447ca872d1d8636bc023930902963d6c090811f1ee23b9429d832f15ed3b0e7618e4095df39047c18ee5038a36bc1e283c31dfe0da4577832f1f1a3e52577c58f0b222be457b8aef15e2061c37c876d04220ad4a3f83de9f1b07146d7872705823e427c1c3c30e8e1d5408f8323264e1a243738f829f1308bc5654f839f023e547b884c51d32163c7c18b310a4a2cd27c1cf831d313b0e15d8ec29f073dc427b8f458a0a10847a24f7d967e3de62928b429e9b2ae42ae8ab69e8f4eb43514eff9e9a3e5477f8f810b1e3d1c7b34f4d9e9a3db27b9cb2f1662157c5594f6d9f02163c7b3c59115f2157457b4f4d9dfe3a640fb85930eaa16547a68e4106660c9c6fe8ee5029e49fc2768f6706c93d3677f87271f223d340e28daf058239027b3d3791ee23d8e2828f449e9b3d346fe4f5d9e323d6a532c0dd14c93d361998e409e1b164c2c8858f1a1616547868cec9e8f0cd47204f418b262cb279ad33902793cbe29a886110513cae1318e409e4b1d643a386769e3f071c0644f198b22165498e8e9b1b5e11647c84f138df252a4a2f4f078ed60f7274cc5950b262c942c88b371e263c1c2168daf1f223d6c15c92b31d313c1e2ca8593164a164459b8e9b1e0d3c4e2ca8593164a164459b8f0da63a3c1e2168f5a9e0702743128f0187820aaa767c82f0f3a3b3c6094e819d023a6c73387251b513bde25c84bd1dc63692740cdaf1b72135436d8e809db7164c2c886790cf63694751c121096d3a062eb8edb1d02225c4168ea307fd3bb62948c889dc7164c2c88ee29dcf1a1c9b34ee3824212c276fc3fb26453b6e6bd82771b0d3b5e1a183149da30ce41194ecf90521e14417879d104e1e0c2f98d7300ae183c03c86470606081c9f24ec99b364de46bf4ea3807e35ea74dc5910b2a3a3e311843e9d03175c2c9859529da366c9bc92971afd399e22484571b4122b62d083fe800b178445388ad0fea20b400283fe992b) (ReplayFast.packedGroup 6 0x3b24a7e944a9f1b16842d2858f022e00f49ba83ff104e214c24e852719013a4e0e385829cdf17cc2fa84b91d263a647738e6f2a4212f47b34e938be617d425f84d109b2548478c8f911b8939be25c85f30bea3b9ca9084c10976088c78c8e6b1d912d0e2f985f51686088c7648e6f2a423a4c25d84bd097e3c647b38e6b1d313a4e2fa85f31cde548472c8b431e1a09ec6e282231d921b843aa87470dde16842d2858f0b22220c7b38aef1ef2548c74c8e93114e22bc42987d50466000c24f853b1e32071c7c6552389ea1662441c03f110539be5a18f0d1b8a17d42f98e590dc216842d28deb1f2e3b8c74c8f67097200fc9d94b438bea17cc72c86e10eaa1d1c37785930b2216540ba892d1686045c08a95212646395e76c93791ca92d0e2f985f51cb205d43aa87470dde1b842c78b470b262cf428f8591168616842d285951dfe15747bc8f19263a1ca47648e99006a395c73755218b26165473493791e713a4e2d085a51d25547e995804f00f554762c985951aa24de469a54fd8b221654225931d1ef14c2634b87470eaa53f277acdc504463b2475980472656005c6cb4e598b26165477a93791cb13b6e13e8d5c9a833a043938dc5044605ac2c885ef0b52169c2d085f50be63c3474c8ec926123de476d8e611caa4cac0278063295234d40188d5d0f9a1f4c3cd882d00f203cca8e8e4d012e1e0408c8e691f2e3b8c6a08f66aa3b011c0e292c49db7011c0b585930b2a4de476d809d1b2d3b6e2f98e8d0be60abc7594ec98b2616547644e81844605ac2c985951d0217d42f98ec925c63712740cdc5023e1c9c1118e8125c236e2740c7270e8e1d5476d86e71d01546614393689d0337141a6928b0b6a170c74081c50c82545e24480c89d0337141118e811b2a012ca2d811f073e0efc0a55515a5321e52a54c26504fa34d276dd5151d8637149718dc5044605ac6d294a91db635fc26282650db65462a8acdc50e4e088c0b58d7b1c963c34a8a86252a2d546e3eb8240aa2f02741d782aa9e1b164c2ca8f0caa2b16449848e2f1c1e187411285d51d8638d433d83f3023e221c45381c524e212e4a74550f813a0aa2a54cdc5044652a46d4550d823e540e0e29270aa0309dc13e8d3e9be727543c18df2a9ef1e7441d4eed8b1e164c57acaf51dda2be257ac5250a622bd2687c5051a1d4ae663c88869bd713b47714de79d0236526e8d3cd1b89372e085938a9b8b088c0b58d751b7e37147018dcb1ba237842c893091bd611243928df69ba316449848deb0bb212542c9943d1cd613a46fb8df10a76109c2108d2b1bce09f402b850508222cdc3c18f3b2571372e1118d751b8a380c6e58de10b224c246f584490e5637da63cc5910b2a10cc2178c789b97088c6ba8dc51c06381ca7b8dbf02d61254a1e8427097234ac36d827d2a3137161118d750b221654a818dbf0442372c6e28e0729ee05ac24a85d907e222243c282231aea37440b58dbf0bb212542c78595091a1b6c330860c888f16442ca809f088d372e30c861b1bd63df46e54dd1892a042c6958e311ba137161118d752a0237847358df715de3712a80c5910b2a5402a81d31d1bd5540698e844b1bd553de2c985910cf619f46f88edf1bad53a636d869ea9b7229c34f5293841e4a4aa54ce8121b63652a48c3210779505e7b0853b1eed37162278dea8447088c74d8dc5282e36faa3fc4e51dcd505ea3f8dc50446505c22d8e3aa82f505c22c8e22a87f50fc9aa547f9b8a391a74ec01f02a537161118dc51d39512e2c985950bea17cc7de4e9d9efa3a72a15c01f0295505e2788f829d3b0b0415a8e9c9b8b3a6c111cdc50576088c3958eb508a63b1a9d6c11f029516662cc8b349b8b4eb472382231b8a4f3c2268e2ea7cb50fc1ff53cfa1b6388a9d6c4531c5d3b967728828a757010c9b58150a5a717d402a82710481498e2c9859500ae01547decf4b26f239da7cac62505553e462738ee29f0318744434f0d8bea17cc6fece0b26f238a26e2c2231bd6114c3958e028447088c78644958b2616542fa85f31b8a4de46f34223892a37f411184511f013e2636d86e11e093e060b58f651f121b6c7c04f898e8e1d543734f819f2e3d4c2c785930b221084a8d8f329ef3164c2ca85f50be639949bc8f329ee3512c2334f678b2616542fa85f31eb739749bc8f0a99df09dc7574223892a37f40b587470eaa1b9c7ad8f111e5a1b6c7b88e5d1ece17d411186db0baa0fc429d8f171ca633bc33c88890f0a18441328e229ee33cb436d84d10baa0fc42c985910b2a4de478585f31ece14ec78b83fb2646394c76a8cef0cf2089c44388a70d420cbc7114f678b1e164c2c895231a1d3d769bc84289eb7115c24a4f238912190274cc5930b2a39ec9bc8f4e99df163c2c98595086a33dc67785271d31394e2c985911d45390626d85d70b26164409084b70cf21a7a24acdfd02d63d5c7c580951e46394c720816b1f1617543a387551f2e3dac37386db1e320fc42c785930b2216547a285051e7e4de42118e6d1ac2088c02a82710c22224444b87810f361254a90807a9e8b164c2c885951a1e10b46774e5389723c640008003007200b478e8d611f2e108c7b58f3f0cf614147294f239eae3c8c7208f2b80964eaa791c4531f0d3c7e15d8ebc9e33164c2ca85f50be639b49bc8f3e9bfb3c349e68dfd1c82))) (q (ReplayFast.packedGroup 6 0x137c2638f7a888f12e42238ee709a613647c5444789a613047b5406380c607da21ac44d1cc907de2c985951bf9018e0fb8e99088e018ca8e80310bb20af421a84931dda3b6c19c83351cae3a0472c449383ee3a64031951d04fa176424a87cf0f0a4ac221ac5930b2a3ef20fbc44710ba54841f980632a3a00c413e85d9092a07dc6e284c30e4e10d427a8893116a20bc414879d0f0a183c718830324c601e2223c5930b2a3acc9bc8e50886b07dc031951d04fa371426187270b26165421a9379279a10a221ac7590e8e19dc1468e770cca2ff20fbc1f700c6547413e85a92a0a396442e952107e600c42ec8221092a163c2c985910b2a05cc3c58e570d121f2c9bc8e51051a0aec5678ac915a22b3476485250926184444888870c2e10d422347cb9cc21f2c759485d80c65474018827d0b2616441fd93231cae2d0c74c8ee71bd612e442e8dc49687164c2c883fb2646395c031951d04fa35743e8888f0162018ca8e827d0b2616441fd93231cae35743e8888f065e19f42ec84c329c9111e2238e649127164c2ca8f5a8987088c7648dc50b1e164c2c8859509723b8ca90889326f22d0c78584c31d263cfa5a1cdc509723b8ca9093cd1685224e6e284b91dc654844498b43897e3a62449cdc509723b8ca9082231d92163c2c888931cba130c7498e6c912712e4441c5eb24e516a608b81150b5254843498e5683ef12e426c84c11dad018e2128eb3084a109c7858e2900c607dc2dd82bb1d92111c799872708963d2a3e5c2af069a0c7c1d78e8c8de30c7c1d782e28b53164c2c88113022e12dca904599838a5072031c1f70b8216fc2dd84950e8e164c3aa85951d32175437885a926f2108c03186e71cba1b6c26a8599110604bc3e58e0b1cae00fc19793b291073a6426a86f10b2616446e284fd007a4c8c9d983311cad1f2e1f682231b8a3b247058043023e111c110803f005239941ff809d104e3e0472646f18b26164433d867d2a424c8c72b45a99c52088473080611d3217540fb85c10b7e16f42dd84950b521f2c1118dc51d92010c72986f1088e548479983f3110e1874746809d0052044c08f8d511cad1f2e7148e99067200ec2ea8eb304ee35dc11945a9912216a42ea849525611bc619783351cae39642d3c34d251507de9d18e2903ee395c6a08e59274639842d38b43066a371474c88830e521c9c7858f3f08aa3d2a2d3c1f71cae350472c93a30e8e1d543e58f0b0b4e371444186f11d31220e3a387550bd613d437794748f9707dc72b8d411cb209ec2ec93a3007e08cc3e787850f963b2422684591e663a6c7a547cb83ee395c6a08e5904f6176424a858f0b2a042c449848c8f5f010404e92e48b4f07dc72b8ec32a42350472c803b04f6176411987d30f5e045c2608ebe83ef4e8c7308061092a1d640fd81f70eaa089c18685a71cb20d8c12c825b04ba38a496085d9064e3df479983f111063a643e58115007608cc3e687d30f5e372ca908681257135467be8f3307e202746a84dcb9dce12e475f4d518fea089c44383170c2e385a3e5c2231b8a3b2404e81c50f95220e72c87470eaa1a5c37845a7a74638a42d3832d0bb2109c78584d7110616a613b8eb28b4f398414382231b8a372c76444958bde17d42f985a72a3a4e8c7308495044637147648d511cae16a472c82871b9535462f785f50be6169ca8e93a3092a37146a08e591f1a4c2474c84f509e63d9c78c872708aa512a6a0d3a31aa112562fa85f30b4e547424a85ef1cc23c345a1c32d0666395c5a18e588b4f169c13e8f0c8b4f17d42f985a71cae16a472c84951e1a0cb41978dc51a823a64a2587291e324f3422a8f668b5312541938f0c8b4f39bc03885f30bea17bc3a3858f0b261d542c885950b4e396437781791f1a1b8459a8e990d1216a49bc842909de202c78c45a983ee1d5473083652656006419045a7892a17cc2fa8ef50b4e3a6419c8f0c8b4f1a242fa85f31d86548477a811702e600bc2d385a90bde164c2ca94d526f24caca8f8f79009e00643ca8ec90f020c8c04983af1c9953563ac81fb1cc20d34190831f00320ebc960825a9ef317d42f98ec32a42045c0b9802f0b4e16a42f785930b2a4de4995951f009e00643ca878106460ebc726809715de3de277acd411e1a512c2fa85f30bde0af477a4e578b26165472b5309892a17cc2fa82231b8a3b2478683272a1a3b627c6c495066a3c32776c27d04653b5e74c8ee72a413746a6a82329aa339845a1c28700c232d224ac5f50be612549848e98892b39bc5a185f30bea16842d285ef0b2616446e8952107f64c8c6f58ee709d21a1c24a8f67096e00f4089801907fe4dd4995882702e639846a88ed90fea3b5a6e8ce6f168617cc2fa85a50bde163c2c98f8d1ba23bb46e284f52a473204a7ec52718f93bb677680730b1e045c0b9951d08463984a8c8343069a3b6418a87f710b2127429386af190137467c68e6f29fa3c342fa85f32a3a39bc2d0803104fa08cc3e987af0f3601ec0048dd0a9fb2d0c2f985f50b4a17bc2118e612a320a1c0308cb506863b647868119062a1fdc3d78dd19ba200ec0a04ed79dae54627c6ce6f0b4216947b38f8d29fa13cc24a8117007a4dd41ff882710a6127429486af00e553f67c68f67091e2d0c2f985f509f204bca7e4f8d9ece39bc5a185f30bea3e34a7ec2231a82) (q (ReplayFast.packedGroup 6 0x355e18093189aa3035c32384689a8302741554d358e8a1d343964d278ede1b9a686c4c109b2135c7968ee71e2d33ee0c28b9d840a069a55ac783110e10bc6b947cb9eca3df475044478cfa0c520b7c3390662386a02cc059264e111c0b787291ed505be223806302de016424a85050b2607a40f88729279a37140e687cb084e35840b98ab48f9736a401a80b70f96109c6b047cb80ae05cc20894f700ed130e0b98b38888f018c0b780590b1e164c0f481f10b2215642238505279a073424985690ac6342a249c58f0b2616445ce855d173d111e2ac816f00b24c9c0f481f11b4a088c09781cd033e163c2c884270f96356a0b7c059084e016403193271cd64f346e284471ab600bc0b9816f09262bbc7a98eff0daa38d426185d926bd124e6e2858f0b26164421384931ab5111e2f593271cd64f340b78dc50092101c5778505084e163c2c98591088e3554249c173166e157459c44478b26164429d8b371e761abc7a2416f9b8a2bbc2c985910b2a3dac7ab8505084e35840b98b37085a2c9202cc44700b237146f582230926175c031816f1b1636946bd8ef70d0204642828cef807e355a2c2c50529d5111e02c8dc50446124c21a927f069a05bc2eb84951af6363c77b803f04f61b84a1f83fe82df018c20487270852042c3ac87470b1e165433b848c80b31ca402c8493088e018c2eb803d07fe20a43c2812f0b1e164c0b78cef09f22cb459885050a4a1612677c5930b22224e34384b682df0164249844700c6175c01e83ff10521e1441787b1025e164c089802726ea04f40ce816f11263b0c27c8b2d1ee614147b5489391263b841968e3a9127175c393889308aa391a449c495065a09dc72f8eea82df04bc2c985911d7a38547b9832d09f24c8c7524059886a33bc24984470bae00f41ff88290f0a164c2c8805928fe1a1c25b801102ea05bc449810b1f2632520b7c0610bae1254047825d26aa183c298852902dd224e24984470b26175c01e83ff10521e1424a858f11261834298852909123442449ccef0216124c02c947f0cca224c15d8f931cce38ea02cc493088e018c2eb803d07fe20a43c280590a5214142c2c4c329d901662c28175086a33bc0308493088e018c2eb803d07fe20a43c2882b10c6209c3c184950b1e164c2c8859508160164685853302de3444307848904ba023c216800f008211046d08e2f05763ad20b7c7470b1e164c0f4860b18020a1c0468ea9261e54441848cd080b3175c01e83ff10521e140b788270f061254205841100b20024298860d0c8e1da42cd8879108e119c330885319f6042c216849b089a369267dc58f0b2a12322c2c493088e018c2eb803d07fe20a43c2882b10c604bc2c985910ab213e42c294ed1a1a14cc2ae8cfa9a1b018c28284c299df018c20484288927018c20484291a1a164c2c88cef1e2e51fc34384b71c46044c0088f1d088e176401d84931a4e124c2ec843500c2111c0ba8ef1050e023c0858eaf1b2a09dc0cf8af699df34342238063086a164c2828e23092634d40ba8ef1050e33bc5e04d358bb2045c01d8d2799de53ba686c0630eb21d1c2c98591044637143938d951bd63ca478b85051a4e13cc78e8aef1e2214ec75786770cca3432693cf290eb21d1c2c785931d5e19dc3328d11167614b467f4af780764b3c11948939bce36d242ec3af06c51bc60998bc4898738d413b8eb8886b164c2c8885d1cca1bc472e85d7112612e421a83fb2646395469383ff1056223c2618dc5016239eca3f8af689873e442768e6d1cf6130c7204d27807e382a5a1c00107fd10d67348b43086a35fa5a1c0630a0a224c25c86f11cba175c204842910ba399424a858f0b2a042c225848d1cee19846f988910c1a1c9c26148938de2397442e8e65086a35fc4498af7889239b221ac6f11cba217421a48938de239742eb8063081210a424a858f0b221654085848d0b0619840ce81c71b8a111c01e83ff105e20a43d887850c1a130c2c2947f027a045c73446f190ba399403187470eaa224c6bf8af71cda39ac37384c30de24e3257bc8931afe21747328af7287a113c73b4af790ba399403187470eaa109c57b8f9709ea39a437384c30a0a3d1257bcd3500c6164c2c88dc502e62bdc2748e690a0a14ec59b4af78e8e163c3aa85910dce130c405489390ba39940f481f1015a088c09788931cda0734213819f1a6a05cc57b489391261cac73b489390ba114c73246f189c61bc47a2485d80c60fbc24a8f7d1c9a08945778d7f0446111c42e8e9b1cee174c30d88931f0613bc2718e7b1cd2045c282867b0b5f16bc24e48939d3639dc5778d7f08b2397242ecaef1afe088c736885d1cba2bbc22b8d7e90bb04bc736858f03d207c42c88aef1afe07340cf84271a6a1f2e0b98f4c8de3141473445a9822a19f49dc80b089871b6c73d44938eba07ec19c8333065a124c73d8f051dde0184143834d196a16f43784493865a0ccc2138e5d1de23b5414386890eb207ec030834d04a60c7c1d792c0888f111c24984d709b23cb2249c4c1088e12e477384d71e2d111e0318447097216d49b385eb09264e3421384c2888f109c25c80630b26164422392730986349c25844c38986356c26687291ae1130e0978f9b0986130471a44c380ae12542ec827d02e6304c9af87950f061484208449389263e2c2668f6a8927) (ReplayFast.packedGroup 6 0x559c1419521aada45da61acc3517d20bac5d9550580da095a990cfc504d63f62969c34101e616cc2d884870902197c07192d307ca4bd4a8a82fd0ba216c43ad87591e8a40ccab3956f03fa53740158049008e457cabb81731d524c8403f52d385fa0bbc18080f30ba22f9c31d91771fb6541488b85f525a601543ed92990f36224403e85310c21541618082fd0c763f6c3b485b10e9a1d643a287531e8a40ccab880ad021a4c140be81b316a215a49378173158d40ce034950494770124065434194760da43a290332a420a3411a954707260e645318a1f14da2a8ca4e88030ff654cc54884010bda1a5c1a0853102662a7c97d8a30aa8f40ccabc952194764ae45229521281e4bc4ab9552194765562819ca3b0b6616c4aba828d2af60e64aa3847d2a42197c96382d901f240caaa3d33f2a8d55eeaba9579851a28ec53f82452a520e7aabac2fb14761d4c95c95570cba1234a0792f11e1a1ca469392850db63042aa1c6b115a604dc5fe4a3b8b6616c451d828d2aea0e64aa1847d0cbe548416c9570aaef42ec33290bcaaeb0bbc18183010e8a293c16c9571267e4bc49f480c894770bf41778303060228e451a865d147655d4a0792f10c7655c482392b3017a45ac511842d0ae62902abac30305fa0bbc99f8a34a06740cc1599046aae73c3414192c6a6834d0496355719e1a1994894d1290562411aab7c6652adb0acc893556b818e51560739454aad32ff417d8a908faf17d496987d70c1d559e7ed8fc785663f1aab2c2bf056640caab1cdff1fb9529e3b38209294d558666d8b1f0a4e334a9b3c74d0e8a4d9aaafd55d168a14ac599555d8a6214bc682555b992614c457d5559a67e555a80ecbc717a22b4c5fe8bdb026e0c3c80e82bf21d952560f6949505bd555eaab8a4505d2295aaabc2ed05f62ecaaaaca1f05da2ba2aa9ca6305da3072a33c3b106455196a3281f328cd51963ad87590ea607f4a328366aaa331c4aa7c2ff14c5553666d82eb18a1552e3fe87baaa9331c41758c1caa8f0bb46eccc5515d214c46284a7f9bb229fc1758a56aa8b14c450f4c3585f20ba461a52b9a57222ec522554385de0c0c99f8a59141614c452a5541941a2984a9fc53100e554f656e953b8a6230caa9cca130a6229f2a9bc63b017a40b2a9ac30f1cdd54ce09b869d06813afe3a287530ddd396672c8ebeaa63109428d4e998eb61d64020808f1d324f02a97d529074954b6030805f06cd54ae12d800d00d254aaa6fc00d29bd54aea6e8dfcaa531d143a995278d5a1b9aa92c331221d548606481cb281d547e0d980c2aa2b4ac4a86c3c11a814af602392bcaa0b0d4c12c54ef8d5a0e7aa72c45308cd537604d81b3019553568bb91170bea1094213916522be016c72887db253220e444892ed0a524d52a66c0571ad1529ea4e94cd07bd4e268aa866522a50c5633e8115062a4e241ff5495876a02949f75475876a0aaaa31c75b0eb20c8418f83b1024607f2a2cc1c9029d515604e82dea89707940df92c505bd508e0e58d34a8270f0419153bf878a03229dcc21501914ece3ad8759038a4ada965d2cb274707cc088539ba6b601e29b3c57b0e594c263a68745048a0b6439681cb078e4c24065535f84324c3a99fc65d09194c8e0df80c8a613007c04d94908afb15f424652f183960322977c129096d4b663a287530dcd4b3e141933ea59b11b495952cb8b6616c43ad90e9022237f4071865ea2d345a48ad844f22b145a6225845522d14ae617f82fb17d14ac607182dea51b30441808beaa4c70b6432f522ba4564564229903aa4571164225903ea217027406350fb884e0a32875c4810cbd43a60f081ed02213ef609183209f1b00cc7c0c05525a6545403c4f7982163dce02080c69ecf11b49894f5b8cfa4dea7abc7f5062d3d162d985b11e893d361098110888f04542234f4585b2095c00b82a89e7f0b641534f3b81d65152164c2f705910c1610683049e3b08049cd4f198c4e11123c5c03b0f153c36a4d94948fbf0bd43ef4f0ba99e4bc2782c33125dd3bfe19892ca9d930bb47644ef789aa3a9270bc1271c2d35fe9c88d7e9abb083c6ae4cfb8abe33ea776c5d91dd93bd62eb93be8b530cc42d44ef1879e4b3260fc0dd183d3bae0c394229dcf1df49874d0d89723432121c27104850c4e01f83129dc71dcc45e48b587da22d2412c76d10493b5e27694dc9ce716449464435886a39ca764c2e911953afe803827305023f62754c4d707fd3a962f083fe9d3f151c2224e99813a017403092d91d034fbc1524e7b9062054a73bc6d128b139be35c83489cdb027404c92c09cd3166ca3184689ccf007c008810d03820312732c7530e9a1a549c74e6183d6078c0e64e5f8eb61d4c2c981650a36397603381fc9cb301c4803828584fe0a14a534e57842603840fe4e55822a2bda728c5f504813936726832f065a43ea726d0e906724852720ce4124560ce48754e41865e0cb48854e319d3e011270bc1f103de382e34683229bfb165407281fc923f08a41fb86012629247648e891f0b9d27fe101820d0412281a4f8c9f10a4e27fa6f9c21104122d1a6f5cabd026e2e6a6e5cdcb1bd631ac0998b189bd704ec09a8af09b972abc5b581371705363e103820b154135fe9408b472502148c6894d77861e0cfa6b0c6550b9d357617b80d528264e8245fc76d117d))))) (q (q (q (ReplayFast.packedGroup 6 0x2d745228ad3026603d41e08bda9ca341ec2f592b90596174415e906105760c0c78690911e8a00fc8278f8d0bea4b1c212909500b639443ed9299107220b444892ed29ab0ffc2909354a05740ac332902ca7730f1445d507b9b560af483082bb27720ebc854832f20f54ee62da85b3057a418415d82ab2152007c197832320f536ae6d58bc6a7131ca4a07531f8e9a1d643a2875320664c12967d3bf1175298e17d8a629b570c0c51b429985fa0c0c5114281a6f24c7c16f41098e8a0a646d5810905024c3c0f192cf06820a2c42ec5b30b621d4c03082d91e7e217412d53779a3a2d248b7c5271a29296e52d830322dd4b3e3a292cea5034a049dc9550a5030c04181901d14ce0dc452e4281821236ac04682990502042285bc301060629e2140ca7f0e8a1d4c14582d92a420a0437786e1215754bc80ec30106062a02140d1550566447a084cdab05321d1408490ab07d24d7c95c938905961d143a98f0d203a0a045698c0d0a621bbc60850ab880a197416585d10e8a1d4c1a08f0d27123d1414092810bea1094855805b1ca24a6444890b70bd61ba494286dd186942de78693770c1d04266d582990e8a42dc020930f26be4df408450b79b56042c45d42678502099c88a4dab853242dc1498daaa89731541768aa294b7512c52d8a0d06e2283a52dc37d0712296aa25ca6f00e60dbc5104daba89636aaa32ca4706063042a25c74526be4ae432e83e9091936ae1498daaa7734ee417f836b14d94ee666f837119414e26a4c91549b5722ec965821b080a0d047a2889f1b5542de14c8745216e4b3e987935f27714a365128a0b026629228b7d16f00e6317c1be8afaa2df45bc1c48371161145be658836f169144a618182fd14792f465e88bc706de2b4a85bc299052642da53fca7f06020c0c1778a4ea16f0a6445d8487080a197485b92cf1cb22b4c5f48381178d42de18082fd27122b1c31d81791fb536ae85b84050cba4b3c72c8daaa16f0c0417e938917962b1c1b78bba9f8b3f1417c8391163d3f16569838f17d13a6603482589b572b4c5f4837517a109fe13f82671f8930d694682f905fa337a1a0d56522510a661a08e99011a0a6214ec29d06152c3e02d8e508fe3459c85b833122890a661a08e99050e09742d985d10b6210943f88f0d215617cc940805b161e0f9461a865f08c60a6441d87830f1e224412082ef1b6130d602d8f0d0be616d42e8875b0eb20b2c12087db253220e444892ed0c2236c428185050a52149429083032ae219948b78a1d142e0b6c09484b70ade503a587c05b0be617445878a7f1b620b2ca8d4b0f86020c0c177866529aa284a3f8c3411d32109c0458425050e09742d985d10b624af4a25955728ca1fc4a9085f31b5636c444888970f0620b461a865f2aaa118c2058007161d36aea9085f305de55dcab7803d09ae445c1ff805b1b551fc63f8915ea8cb448c1599164a8970d0421385ed257a512cab98a7ea8970d0474c84270bda4af40458425050e16dc3a29495289655cca94839f28ca39dc3598729078e4fa46bf9542aaf3072cabad3e9091955ce18083032aee297450981370d6629e2a8fc09b2a3d55b62988a9eaacf027c0634c35986a0b7aaabcd412a8f0efc962552f95460bfc66f516ba6520d9a889d16b22bd3a661a084251d32042ca979113090e109c24085ed074239dc6bf93770d66550eaaf8d08a6ef3c34ab886652566411a8b5c2bf2075444e0858f0d020e16cc2d8874d0eb21d141ca8f0b090e109c24092d90cbe1ac416f92b322d64ffc135911720621164889516b8cca411e8af9047089a45aa855d03d057e459274cc341084a109c2f68e9921554a0688b82bf206142ae95c82cb074239dc940901d21560bec54b8a1f0a522a8a855cad3182214a4601501d9e1a0c0c17e95710cca28247a294d49d334ae445d83e50b6a16cc3ad874d0eb21d143a983950d623c2c9d58e99292a4e4c047800f00220c8485583bf295a0aac0f995710a36407417d8a971522148c50f50ab9e1a1ac49bb90ab148a2f1c5ae9543016a405a855c2fb04d6298c5488a31027642aa9ffcad317fa14b4606537786060bf4abb8a37141204cc51152b9aaae0c0c17782fd146922ee95c88bb06020c0c51c528180824ddc74c4c3581ce031a3f8c2b32241101661a830105de0bf45d64341868216cc2d887450ea61fc41468405090e120432f824527fe3c3496592f503c653bc2f686e7250a100421086db0a3634249408d1ca7ff16cc2028481090e4c4caa3839927fe1004aacd55f169245ee684852d1a39101614685b50b6616c4240865f01c6091416c95712ade043498991772a8e0e64a31914f27fe17ac202917b27661b6cabb833100e5551e24085b326260a342d8865f0b6a4ffc2f59309880a4c22a99cb2119ba14b4667552baa564b2aa86c19907794b4e02494dc8fe30d042d985b121d64b4c1a083690b66197424392cf25ea1fc4a8695328fe319742d98369090e4b3c97a80f3181a545416583d906161fc43cd83e50b621d343ac87450ea63d148199567260a5374006802b04b201fc1ca93418a623042967c5b322e654cc7a292b3259e0afc9a08d41013a0f0c065804927ff17b43949168a2e71d343a28be9181a20943b68211104222042cd85590aca4ffc5fe5169a2d245ac8af844922e54b3e9679176aa67) (q (ReplayFast.packedGroup 6 0xac488f54ff953e0bb46284b6794620bb45b354ef856240ea60ec2e918a230746128c2d16ce08bc18785692295535608485e70ea61d14120935f293f1b9c1d0548586620ce48a654678e8a1d4c1cc86e8a8370bbc1818a5894970bbc1818a4aa7a70c0c1778a54952f1caca074a7b826637aa120d3d304822a5c53d82f915a54f4e54b8a7b163d2a5e12088bb090e04242f387450ea61b9c54b824114f60be461a8cd38a62303254bc241117629ec08484870bce1d143a986e719b614c461a424194f6090404693b30212179c3a287530dce09040468a7b0ea654bc66982ff27a614bc5488ee303c61094294851b152d4f4e04682ff2ad9334e53d8241011a54bc3a9941b0a5214bc66993d31999510e0f08552a83754bc9fac53119b54ece58f82ff143d4d561c78375196129ee1808a7a9f8b15ec2804a7b94f622ec08485e70e8a1d4c24386e705fa4d545f34a7b860204242f387450ea61b9c7e282410606284c80e93b30ea614a42978a7b216e4f4e77181e32a614ee60b084b4a76704242f387450ea63f149d986e720394ece18183012a7146be2988a129f8b0234120c2411176121c12081090bce1d143a993b91f8a09049d982f9181a14c4569500da2ba09d48064fc5821246bc9d9824117d230d47e283a5200d4ece18093b2a783056473753b3848222ec24393b2a7731b9c61a53b385fa090408485e70e8a1d4c5f386e726ab2fac2988ac6a61308149fa52918aaa153c0c99360a4f715a49e951b18eda4f4a8d7c5e725b1468e2b08cd69c9b390485d47f19c9a1fc27e1d0d1055e42fa76dc769017a15a42cd887d10f621fc402884311360d2c230845f0cd21aec35e9355085e510a0ebc2050d721d8c2b4859b10fa21ec40287b90696075c5ce4e7b8ae215525e8c28d048a1f3a120c24102120a3412285e70e8a1d4c37387cf873e0a4a120d27b14fd062609981a8821316e40c48241011a04223cbd30905de0c0456e410997a216e408482af057a0904079818904ba0a3411a92911f8600c403f87970f9e0af41468235055e3f0c16c91af20c20914071810d00623bb42dc85b70b6a1d6c3ac946323463b6c19691b1219e530c02381c51cf54c2658f82eb15d14b3ea4a81fc97a316e408482af057a09040c4808d051a08d494880e305b23f0c83092cf0432413c5e852cf8b7204240c48241011a0a3494882d920c2091414985b529de4c242f652af8be62652948c5b9048249ee2d985b121d533fe2938cfea2ff5154a5680caa2e7015c850d39b1b6141ee4188168a09f011c9d94fe58b6616c432f821907261d6c143952a9c0b0f641cf485da4f6421483e844b20fd1f6e122839e8bef17dc2094241831204243a28e0520c23f94120828b10ba0b640f1930f14fd090615e82bb04ba1f6c78690611fca022c2d985d10b621d6c3ac8287209e17d43078891112e4a64416824105960bb432f8a7f054e0aa4aaa83e5077e03a4aa992b7146204cc816424185760af412092af212a108c84883ff0972133c26b90a128b240b27f2c5b30b620a3414982d914fe0aa41c994fe961f059c1b247db8b663f9415e906105760bbc3ed83c11e7d1f6e786825d0ba20a348278425084e17d484a9091161e016c01f87db253220e4416889129aa10427f2c25d0ba23f9415e9061057629fc177830306020b648278f0d14261094213909521222c3c01f87db107220b41ff852325d93f968308a7f05b20a32702d3bf1c093f0e7f582d91fc93d1619691a29c0b29fc32e87452af203225efcc7309192f460b990ce853b4a4407d42418bee38120c4c1090ba22f440c48bdf04324b2c21282bd20c20aec7a29095209e17dc02d825f053a0bbc12084270fb64a647869091107220b44488611007e0ffc29092ec853b0aec15e90611e8a413c12f82192596109484a805b0bee0f6407985b3053a0b2c1e082a6853b0a741204f81824e519a5efc18917a204243a682bd20c20aec2028f450cba525482792b304be426c5ef8bf3085a30242aa848722e61ca496c90a90dbe30425efc2bb057a4184202865d2566426c12f82cb0e9a0c045ef842d17ca155c2aa8f0d04be121c5f380f31f024b1c2138ac70bda14b42728be09f0300c47c0424f825212d20c4cbd1021216c415e82af03123f0c12f82752772093c2d985b12a1e506c8bf4fc38312042415782bd17a216cc2d890eb0b623f0c127c04120f6537405f824e9f871d1410c935f0b6654542d882351e8a4c7c9dc94dd001a011c65a90cf23460cb40b98ac083132f442438405021206247e192cf05f208bc63853b99fd63d147f252cf821210140c48fc3015a2fa46068b5d04221db42b4859b22e621ec3dc81a906662f1a7e1c65d057a02b42d9874d06020bf45f38b510ed2081498985690b3621ec3dc884319f6069c2308be502fa0ff42aa87290bd906265e88189080937fe6ff8fc3065a401283dc74504324d7c02080cb29ba027498f93c0849f08643a2935f01c64c7ca56418981c616dc2d8875b0eb2084c05f80c103660f0c0fe81891d324fba0d4c1a9039e06aa0c4c75b0eb2057ca4281fd27de0624127802897a304249678bd104be0af483082bb1e8a413a728d49f0b352f4695c88bb0e8a4ee472882bd20c20aec7a294951b5641ec9879085113e2f4283dc2db0eb61d641f281fd02ae0da432e8bf30b1a) (ReplayFast.packedGroup 6 0x170c32f52ff8d5619cc9b3488d8b1a3bac37c888c8a8b10b40c386f925fe1514247830d1cc912b62568e728963160425855a1894a1462acfd421081255b2acec5690b35566e28a84e908514cd60c19334ab331abc69355978e9a1d142c086ab0e5922f610d88bcab2b18a4a875593a6524b42ac8c3fd08512236434888cab1f187c320558d87264d7a6b0c6591ac1562e00a802301955626a619366a05f04ec05b902eab0f55f43a8558589521a52abfc2452afd560e1fd83f70a2956060468292aaff059c1b392d12afb08b41fd86930b9d51261c99449048a227aabdc4f90e5213f2abcc1b5019555ce1cd86eaaae308ac11492b0aadf1a1c35a556d894a1452ab2c6530cae04243205563894a4b42619d2cb05da30ca93dc21124f55576aae82fb05d22962aaecbb505da291aaadc42d1ee1555e1c08072a773146c9dc8514aa7b028415455399dd6325c60f5535826e2d52a98c80f0f89549e2f386e6831302f40c4549f900a0d227f1c27704be3f8a1a0c20b1cd104261a084890211518e141826904ea44527f5c2af1fd53d9e2978a7886830d04242810886833d9c1a081090ca64b2c7f287450ea6518c17585312a4e2962a31c7450ea614c4a938a80a59729f4830c2eb14a93f9650582eb14253d9e1a081090ca61d143a98f6705fe0bb4a938c369ecf0d04084865305fe0bb4a9e4bad8af2505251cc3c5140d242e3b28205017a15a42cd887910f6211c3dc8afd183e06a45ce842b143604ec0be85550aea285a483c3af054d04c62c48f1281f7121457340b38ca2194c56f89071216190c3b283c5154e083c06b80b90ad239a42cd887b10fe1ee43d280b3026203ea1a0c3c50192042431f86530b660f0415381aba0c20d0209ccc23061e30aa098c057035604c409c87810f2a304a51acbad146a0be41748a4e946b2eb451a82eb14712eb617d82ff05da2eb276dc16706cd32be2988a08958b02e451142dd995e3032120cae905d22b4a084c2410e8a2b149af8edb02123f940bbc08d051904262da8241158a08643a2935f1db60e4c071946302ee0b7408485e728ce2d2412e80f315f617a42e8808d051a4b2c16c904f1c8237fc1e2953915753b6e08485e70ea61d141208ac526be05dc16e949f15f62b4c11785e71db62d241e2872b15763d9c98fc48716893d9e2b491710db645d2562c17705ba0904084931f2aa91bd617e82ef157d0b7608485e704822b14a33874504ba05dc2f485b50b661744a9a935f043202341b48393051a4b2c24382351fca0b6416e80ad209e3d9ca3183c507821cac37a8b47157a54c458a53f7840a15a49fb5551a62e4c2237ac0ad0dea2bb457c81d715511bd63b183030e9a190c7208dff0c0a54e455c88ff155623f45568587079a1ae478994c5156e20142aa888b29ba1bdc37a802b110e1e5403f55398db63f0c09c813b00fe1e7441783ff22c20abc8d5553586060bbc084824102ee282c98fc65d152e1232562c241263e09040bb82fd078a0f04562548ba8aa4fba562cad1154a2b14a4595318ad21da410293f7a7ee4c22a94c2fd06062822518ca3116b95456a94951516e554a60998135190542fe34e8137217d545609b8b98a17f42fc15d902ea8cb14a451f4177848205dc98fca97021105de0bb82410212179ca3292b928ce4c7aa7fc53129fd429e15d90a6a9ab1ae43b18f13078229caa32c65d02ee1232789c3cd1e254c7e98f94ff0a62512a98fd41b0a624f4a7dcc2ef060629227dbc24505153b6e3a287531c9b0e543744cbda2560ac48244a3185f628c2657c2fb153d2e6e1818a4294f7082c1038a428ccf0bf4a324177890e05dc12081090bce199c6498a7b29aa519ca9f4a7b8e8a4d7c1ca955b00e5199e0bb8745048208649af80f307b204242f485e70b6a1744333825d0726023414692cb1fca0b6416e904f0596518c1e2872b06161fcc44c8e410c2a1404726466784821d149af81090bce1d4ca4f85b30b6243ac07181090e8a090410c872b07820f149af839502ee17a42f385b314f64b2c8278d410a024ac41a68dff0cce30442978bfc94f71d6c3ac8089256e1404aae917a8ccf0a0c13a951482ef1d14120821926be0da408485e90bce18cc2da86430cce0974a338393011a0a349658fe505b20b74827848128c60f141e0872b02ee4c7c03949e59f6e0abc7dc49e396e204d46404177846a17446ff85011c9a29ec7e1816d02ee2e6c657852d13ca33a44f18edb195532be6578cbd1a0e0c3c26a90e697372e9c2968b9a9c9b14bca8d81332a523932a8dc531172d199e3a281090bce1d4c37386669c833904a8ace4d290a45e2333c5b30b62199c875531f8a5e14c42808c808ccf199c03982fd0a622f12333c0e3021209043a2935f074208641e083c50bce16cc2d895152a624bd4056904f1a824ac41a6931f2a3637fc0be86670506303c5af8569026649baa98d5150e8a09049af83a1084a39dc17e8c0f2a57149c602551581c604243a2824104324d7c1d083c10bce16cca8a92f5209e3504958834d2a3637fc0b995298db63f0aa90c05729ea53dea7b80789bff37fcab1551b9c8239340b98fd8aa2b1d14120935f0742109473b82fd0a5214c4600511faa2a0bb4612911f185954565368a75223f0564a9a505598220bec5514a6394c636aa81cd11f20720abc82a511f8576))) (q (ReplayFast.packedGroup 6 0xe2429788cc91ab0af415d902c919b2a4465c8ce70b1a03d2465c52f1951227e1c486530cba2e9467a8a9f195a04cc2c6815901ea0f0465d42dd8cd205b432982dd043a3b8c297912890b304cc09b8b768d2b15eca074669878a1d1434a821926be55c4071876302da194c32b865d021221641d0808d090e4bd4056904f2b1e562c9a983c11a824ac411a8669113e31745b889e318ca52740ff86ab0306202469a87bf0ab2069a44fc643026604dc5bf8b79171e546c35c858d0d563c4c69a85751741216634a816d090e2162446c135177d21663a2958d043255c407182fd021225749a988592ac6222e2948c0090b3194ca4482fd178a04cc3ad8759029e2fec34e85291802059c0fe949505b219a43938fc28d2b0c0c0b686952892222c42c88f1111a235a445c695289205b432e888b113e22361e686b90ec60c0c32e86430a5e503c2ac821d1dc60f042b88a8314e22234546489f843a0c0c771852f14d1222e18186430ea62a1c5358a610b1a14bca888a8f094a14640f594d5153615d498348598ca604249a983c5002a042418188d5004e008c46480c3029604ccac780bd20551a5618182fd02da194c08488cd11962e6c9a983e907420c0c17e852f0a5244a4ab18a3e8a7f15d425494690d2912b61e2890083af0b64334416d8ca6042448281d702da2d242568b1f05f22b4c32986570cb61d4cac7853f16120ddc3b2859724f6557cacb8aba8a7f55fc3e444ad8ca6075c0b68b490a7e24143a2935f095a02341d0852b1666558c3e4c525167512b632992f5015a12b41e28aba895b1d9410285690b3621ec3dc930907822c4a0b6c1d7120a194c32b865b02121d4c0b6853119be30d43e493550eda209441088810416166c29385690aba34545d484ad1a351f26abf916e8def0b6444f4605a932525a0b6c1d70a7e194c3a2935f0a6205b404683a1084a39dc8b7416d8a7e14c4039874504324d7c1b481d701c624142cb86530cae4bd4056904f078a0f045d48cbf1a8204cc2b4818326124ac44f2816d24de1eec11a8731100a0d2c29695430a4e32c4ab18d1483af14fc17e83010ed2075c3028ad51642023497a80ad078a0f0455e93f716291816180860503ae1d4c084865b0cae14fc3298c350dee0e7cac08c348def55fc2938cd48c0b1d1429f935f06d208640eb807304161da407189050ca6195c08486050742023497a904f2b1e0f141e08d41256208d433481331bd62dec5c086ab02b20c3c69a83450ab23942334d5770c130af415790ce8c0b1d1417e958d0a5a149c5ff95631809075e29f89270a62075c1cf82fd0602560456341d78a62249c3b4853f120a19e42c386530cae04243a2864326be0e841b4808d25ea02b4ac783c507823504958823514720f3435c81d7155223fc47e8aad1e26531431d8ab7100e201444d888b0cd21bdc30286090f92216429585250db62acc24c86ab095249a251ccaab27ee2bfa493c30105fa14fc48286570cb604243a98531124e2b1cabf85251635249e3a2958d0a5614945659563159914fe32987450a7e249c51c952f20aa4c3ca24821517522a8c5a48cb102b254bc2c38a5b0e7e01ca51cc9270a7e241432987450ea614c450f82ff163e4c3c0f185970a4a557cad08b3a924f14fc48287450ea60c0c493901d261e078c51085970a5a2a4cad08a98924f0c0c180853f120a1d343a28643124e14c45098a0f261e078450686b90ed2161c1e08a111e2614ac50d8a17095215d42a94927a8e25124493453f8b0e194c1b48a63147214fca978aa319622d240ac8073078a2ea439fc13301ea0f0465f453f9472194caa287651472298c48285970b0e194c32e86430ea6083c2988b0916520f3435c80d70a4a557c59d956d094a102428c84691cd2055c0f58851109a15643e3873f260e14fc5a04a3994c624142cb865d0e9a190c3a983030ed228e480e8a21151229bcaa0820b153214b454984a52ada146420481eb14ee166c2ac9307153a157c1e28a3294ef21e4406884708ca10ac2ab8a9d28be0f0453b4a3986060c048d787690606298c1b489050ea614c4507852b0a4a285c50c84a50a32055c0f595a72b52081451c55a98b3615649838a1b0abe28e2ad3c74d0ea621f44028e6f061a1aac34a55698d2a14640b0831c94c7298c32994492156298ca24865328e214c49d9547186020c0c8d74a638ca6249c5318a1f05f62b4a531c6530a62199a493c6530cce14c4a944905920a249c084957126a60fd41fb808d085124a62988914924f194c084892726a6298c329892894c7281418188fa9253298c298892894c70c0c4b1c5311189249e49389629407280c47a82ff1385280e180830311b9258e501830311f1249e4b18531124d258e1818531118525864b089c505fe23da4b0c3010606237a482c6530212298cab89353120a281417e896292ab25544e282f912c1255617e830112a92416329890494c70424329866714c651c49a989058a622412a38c65311761d14115822905be07946d5c3a1261d298e32987532ad2298c9a989050a4e23ac18189ee94c708ac114822d28e1241649482fd120928c66d582fd14c50a6614c8a308ccf199c82a55698ea6059cab4875107ee4d4c114822d06cd55a632b865b0ea60fecabe935304520d9a894d1292ad1569602380caab4704cc03953678b7a) (q (ReplayFast.packedGroup 6 0x7fc0998297030602f40d087b7101a0eb437c94251811151607a80fb05d6069c2a283c519be31cc9fa454581ea03ec17581a7117a23f445e80f501f6069c05987452b1a15141e08ba9196232fc03981ff02b20a5c0c1830f075220542408ef119f122f646880b30e8a22f2468c0f501f60bac0d388d111ae23f69fa8cde91af234407a81a70a8a45ea468c48701652336a43825a91970e245dd453f8a6214fa400c22b045a26eca8689a081f7069c0b680f518aa02cc07d88010d2a04e2400c7450a6222f4aa640fb81ea069c0b68c550a5e311207ac489016705b407a869d01660bb41778a21143e0f145068a0701f628741e080c91422074434a80bd052e285c0a7813b203103ee1e28a070ca228543a6890a816705b407a8aeb14160c0c57480fb14161a7417d830315d202cc56b469d9fca0bb417f8adc81eb05b408480f514fe1cfc40088cb05fe1a742988c328d3b30544b5896d271e1a746398b608d3b02e40ce813301924bfc0a78c310d3a40bc2b587292051232e400816d01ea1cfc53f8109149e232c29892ca91970e3c1048767119e23449c78a4907be20843df88cb18e62892465c133017a06240d085590ac615ac0be8a53260e2942400c16d01ea1cfc53f810905da0bac2988a7d11ba237c9c792ff1ecd1cfe39f8a5905fe30da39fc2ed05d62a0207ac1a702da190c3a983c50e7e512c32888011b1e01cc4658b6914b230f405a813328ae163407a8ee703c60f0461783cb030606843db88470f1a11a40ad81590812313461392d52652147207aca590ca230f42c6955d00e60f145b4813306d20e4c613815901ea0f0461748cb82121cfc17688f902da069ca2588fb271e20041e28a330ca22a2455086430ea614b4549856903121edc54c88472b3d20060b681a70e7e1214a25473f878a04e40b683c1034e0fa424283692572554c5b3839303fe04cc88f880910061efc407873f05da29d4536829703060c3c1d4473f985a295c0c180b5034104e609c84890a8904e62a2865102720bb40b68531150e163406e8a61078a0bb451781ff05d2290c1e7838902660f040e88a73052e060c39f839314d6056418781df102a0ea239fd0c7257a40e22a2c3c502720ba40d3816d0e8a53fc9af8369078214c46068ba5192632ecac68297030632b418793c129560ea209cc3c502da14c45b28c1b03fe0e240998545184605641e08c2b0272060c737880910061efc3fd81a105760cea2a2c16d0a62069c628865118760f145b28c1b02660e240ff810912fa193c326897b0b9e1d343a287530e7e2954ac683c117620744615822f0306200435580bd03421eec3db87fd101a219c19d8545061a561462748019836310c0a7869d215a3f0c159872721791cfe61d858d078a2d94099838905f62ec41c9930f03c60f041b18c2b2afa03d40ad92d11895075e85682b32179069e0b681a7090e0c04177816d03ae54ec61b41d782da069c17783c50782075c0398b69185e04cc0c1873f090e314a39fc7690ad202f493741d782da069c243816d034e0f043a2935f06d20f1417781d72b1a14c460d8b651856308c09c813303fe060c0ac8e6f10121efc05e81a083af05b417e82ef0a622ec20e8c629054d069e18182ef0cc229fca0d853127a614bca07857b14a105b6329816d03a2069c0eb8b1f168a0bfc2438a1e83af069c0e8816d06020c0c58e84871425069e39f84870e7e075c0e8816d0ca6042466d86531a3a0e3c3b382092ae2194c4fe93531002530c1ef88210f7e563cacb8d35174a15642ba80bd034e061468b48018ca6557a39fc65303ae0744a97816d113e194c501896102122004329873f05fe14bc548473f8ca61cfa44fccdb05fe2a7a39fc52f1999075e0eb848703ae55c418081d102da197408489c119864d4cab2873f2986565c69a8b870ab215d40ff8cd7030a10b431d80bd034e4aa422f473f860207440b6873e83af0c0c18081d102da194c0848961140629f40eb8801ab1e56223ffc1092b1d1cfe66e853f8a5e332a0ebc1d106020c0c7b3901c83a30f140eb816d0ca61cfc98f873f03ae05b408482fd03a21a541e095710cba1d343218753168e24945938af915a22c443b1935329861634a248b070d723c4c29f8b3e83a31cfc0b681d70e8a4d7c1b482fd0782121c5a38af915722b445988b1128921a7409d8183160e35dc18787ff0ff21efc400880d1cde0ea40e882b103411cfe0eb816d0ca61cfc5a48b451576287c10e83e904020bec05a836915a651245848afb07822c4c44f8ee31665227e0c1869d027635dcaa581a08e7f075c0b6865d0c860c0ca948a21143a2854a2487630b1a283c35c8a0d078228447898a1b05bb15c4a0741d7878a194c0b682dd03ae34741f4865d19f216345d4873f0ca605b42438d1c8e7f0da45518667289232c403981590e7d19a602f816883af0f1433484870cd20b7403982fd02da303c5d381330ca60424ac7821901c6023497a828d209e075a334c30305ba05b43298109154228cc0398133281e15eca2c8a332b1e0324a9b42dd878a0b7424382dd2ae219a40b6865302121d343a989fd26a60f042948d11113e530cab184a52ad1227e32986692abd0b76334816d0ca60b74649821d1dc614bc64142dd8cd205b4329865d05ba512444f821d1dc60f04a8a88cb02b223342978b98919b) (ReplayFast.packedGroup 6 0x37416953b18d861b042e753a38eee4ea436086a70dd145ae368916aa7331b143734c2f861230ba9c8c77b26bd4dde37f86fb0e96349c35786ad2772106498a53758ede1cb29aad017066240da9a7c2130e5607329a6c6a71a4d01fe0e680ad012101f6362851a800301fc000807ca643178443b867d1e8d27ae90084cf23c124ae49589eb04f609bc886531f8c8e051297fc5fd0ebd4baea648029273e0184172519384be09cc8c942e784520b9a96bd35705cd4b3e1068fde9127140444984f8a59708341f052a98d0e12ba85bd2a905fe42da954ca7906022a4285bd0b7199949ee93d8c710606297293dc3012a9d498e82791db2402138486f492ba39e24ac897524d8e9a1d0433b524bab264b528b5c1671cee4b445cd916aa44f1d043a586e68e1f1d2c3878d26875b0bac14b876b0c920eb416881d303b251f21d6c7e90fce203c40c83ad039e50328d7ca6515fa213c3f64c8d80b205aa0a2c76b191a0f7209fc145000604fa850c0570cca174c14190a0a33f3b9c0f292c8a2f70e2c1b98b06970b159c2ad8b84a2df4774839844d23dd3aa60178ea89c4b084471251058356441280ec6292039447e3398f1299f3179467c4cb1838e32c2514c207145129263b18a489cf71bfc73d511b86fa4f027b8c6c92ad93cfe32594209def18a479f4eed80663bda683c0311dd92eb637f8bac961f1b445874b9b8c0254124f8c58d1ee125865bd896093d7462c130913a925709948c149238dbe1b84902453d9736341a0d3c1a713e224aa0d3c1a7124614a44f541a78a62069a174c53d05d1441688d8feb233e0ad483a4cb99972135426b90e49803303c600852915a100162f080049947328c9cc84d7097a441267fccff1a09433e6658b830abe332266bc06119ad423e0f58552a0ab158c2b48d028d4b178401e84e127621a92351d07304ca412a002c0050d45413e82790e509b6435a827c4df09ba47825ebc18503062f5a6c7c0e3022133fe67f8b331677147c59d4cff8a5a33fa613cc2719b919b63b493e70cd931466c78c50a05f40bc56a8525159940be298952a914b2294617502b8a4e300a814c523180140762fd926288ef176402b84769fd7446c15b919e9fcf40547f2cff704fa44f27f1c5f908e2197a7efc8a528193d6e36d8f5a914b229460d4f8da74e371a7b3d04504c64132789c5e92b1d39467cf82651f6137ae82282712061363ea318fe32641346e2f0917892b3240c4ac852712b509e613c8fde9a2b045c26593749a03178c9034cf98bba175c8bb4ce78bb2177c2f2925899af17ec12b4cc384ca265265fd34d0bc617948f04cbb84e23e32531c57514c532e68f084d921ad32c602384e7278531466588ff518a23f22658ccb127ae4432658c27d04c6462a656cff504f63f2262ad133299a44c211ec0110479314613e82651fbd313e7fb8fc9056e3f9a626c09b0195312e16c824088ef00c49758232819b11dc0664c3d807a13849bd4a738d2629ca61bd0e90aad301689d919d056e480a55cd199056e44c24f2cab913c9286e3f38a648a7f54cc29f8c0493cb286c4f247df8c761f7a61ac0130042032a127c75b0eb2093a617c76b07c5309e6688529163930166028b1c984741cc36e907698371dac3364c058a562c625cdcd010a4e2cd25c0c53d27220ba61748b3096f70fdc1fa84289573286c104820315712de609584fc96ef0fec00a83f5004e2da60a584f896cb189c236843e96c315d43964aff841e2bfa45bd08f249622dc22d845724992bfe05b856927f12ba6994875095bb48fc27990ee956f078c2cf4aad8ae65052555c7eb100d2a9e149835305192a8ea9087f0953f0bdc6214a29841207fc5144a258eb61d6451293bb04b52a763b6927a853b0a742cd4a999ade4b9a544c4151ced29de32a84152b0d29ce09584b494d715c439645f780b617da531c4b709f9298652b8c530a4e313252bc5310a52312a52ac12109ed28469948daf09f1105e0098021018901be20b806e941f4c3c0f1836493c7153c0cd49278b1a556a3e4d377124e1f245a249278a6214a4688490b93c6249c48587c9141d249e4f1892722de28424f1c9e31216283c2928b1b05ea2b8a485c5310a52242a4f1c9271422149c4f14a53889a43da527c689064129263b2876719b528e6070806e944b01a407a4a1b842208141058aae855b18a41564a1583c64e8a508cb4916420bd45754a0f968a2c7417a8ae693cb2c740ff8b8693c7313417a8cd49217242c6254961a69e17e421440f58eb61d343ac874501e925763138442924f347466e82f518a5242e68882f519a1241604d809903f923fea5680c891fb1d6c3ac82d905b64b3a46bc75b0eb20744a9e92d691a3049c1d8831c917b026cabc45459fd63f6a120c629055105b6187944e81f702940fe40f5a6ca096a059c16d01f603d405986f5048102ce05984870e8a02cc07d816d01ea1e5cac685450212190c1e283c103a222f45748ad715ce2a9c56d8ad90ec6161c35c830f1e2614ac5728ae10aea51a4ac7863b0ad2489a45ec797078a190c1778b0915f62d1455d8b130d720c3c2c38765052e3c4c2958b41166615d4a348569234115165a482ef15d50ba62928b2c834f149448e4139957204ec57c40fb81ea03ec17481a7016605b43a28545080a2f1c6088219078a0f0409c8b5d17b6)))) (q (q (ReplayFast.packedGroup 6 0x1344872436581ae532a174c3a506c90b462cd942d0a85076e22592a682bb057450b81db15962bcc11782fb078a4f6455941db85a22ccc0ed8b350ef60e641e2815d1232246c06482e915c24edc8cf824927450ba61748b31078a2acc2b4815d142e02d41688b3303b62cd417690710e521caca3394c685d30b442428b3285ab1cdc1d542d183b62cd41688b31043a2bcca518acb045e08740ae8a1706060f1455980b503b62cd43bd93eb0fca167c2ac930c85a3057450b83c505a22aca14ec0d72569076e0ae8a1703b62ccc1e28ab3053a2cc4168c56927f90a760ed8b3302ba285c18183c5156602d4100829d0c762b2c305866b11461e9c07f80d708fa2c8a14ec15d078a03240ed8b330ec6057450b8303078a2acc05a82010c760b24570944920ea1c9c0a78af30e560f0483b901b20e20cc42b1906528d22cba0edc48502ba285c1e28ab3040202d459881db10fe1e941678ae10ca615a443d87b926122c3442187650efa0ba49db863308fe117c2308b2327ce0ff406b842d053a2cbc038941f25f2143421442cf85da035407f41db8eca56720aec2cf166a057414a81db01c64f449608af3166602cc16a8acb045e0b4235fc331227d0b560ed815d052a038c96083c1161a0b3c59a93d116661d8c0598643256208d45799449160653149f98806859f52bc565815d052a08641e88af3045e0b5459982fd03b6038c958931105c62c0c1e08019059e0c7489641db83b6057216ac15d052a4f440edc3c115c20a5c586415d82ba1dd4ac6821926222cd45658af3045e076c17e82d18c1644ea0edc489166505761e28ab307a2246448d8b030eea0574599935f15e60f041b48b0d03060c3c1d48811102620143f5944f165a164c16a8349068e076c11a939715c208dc56594af067a0b443af86cd0d924ea433b42d18c8602cc168433d8e2a493216ac77502ba2ccc9af836916062bcc1e08b0d061e0f14559818307522044402944f165a164c40987eb07a21adc35c8b35295e2b2c16a8ae10ca64edc38a875e82bb1dd458183d10e7652bc5798acb06da0bf411782cf02ba1adc35f8b2d0b26246448d93770ebe1b9c9a6946f0d2e1ab4591833d26a61fe450d8ae0859f2bcc18782ce82bb0f14559815d03060b3e1e08b0c82bb1ceca578acb05fa2c0c10c8af306da0f441678ae101c60f0458683a9102220141a4834702ba08d4a4a42cf8c9208dc55582ce8e771dd45818219078a2acc59a83c1161a060c9878af307420c3c1d48811100a531411a817685ab08dc1a2834703b61cec16a415d82ae05747a081fc9f0f038c95892c103fa196c74c40fb854a028407d4aab95560d1a183c307046e035432488b1284e0402130c26104c63fb213cc27923053c761ca86c70ddd1e8e1c28075040e04cc3d18f1c96eb08045ba4f6b8c46111278fd07b03f93b86873920b065a43e22eec5dd0bae17849364d1b8bae346a173c22b05cd2c3e73b8b9b161d3aae3bb83970ddd36469c786768cc736443314e8588d6110a6c8cd911d56396c1588e849b230f4c1e88d911c9e024275ec8311d2f010c0a84e3b8412083450e4317862e38ea6fbc0f9214136a62c78595021612323fac50529e90c5e7c38727062d1f3604e8f78862f0c5c74b82af1d790c5e18b8f1f1b510c5e7c58df706723dacada809d2b763b843e687f5062e0e9cadc47cd867200ec2f187cd2b6e08caaddc09d075e56e67ca8f869bef37dc75e82bb2b7137462f18dd11df556e66d4809d1b2f011c6cb4f879f0e0af475e4f6b822e04547b555b782d609dc75e55b58cfa19ec7b5cee11d863daaad9cad316ba04cc5e355b18efa19daad7c1e3261d56b63628514ab571ac435485ceab130f5c32d875e832f065cac45533808254caad4c6c52b4f1dec3774a73a5aa29cc96855a182663202acfc7030b9e10ec2aa44cb9eea132c793555f87f2179caaf559789b237eaac9c04b080d56260c98028aacb1344ab2542b801e50aaac3c6ff0aad507e0cc941e8e071c0c38385ceab0b2a2c20644c98bc21322abfc0a7088955e6009802502993a760078e9caaef134478d55119cf254446ee556d8c42188c2a75529aa5254daab4c4d91a51559626c8df4aabf188c2e7555b8b1a162404b861d0871553e2c685890b16161c685841519e155362dd8640aa9732c47004ddd8b16161c6ee5545833a0322aa1c3391a0d54ee41588632a094dce273937289931324a9d5541a7b60ffaa9dc3ff27b654de2c4858b0cf61262a99c09f005154be9ed8498aa57162c2c38173098214d4a6a952990a6217aa8dca8b29a954464318836aa0b05cc29a4e798b1a162c73c54ff90c614d2a6ac5890b16045c24d54cd824200a2a4bc0570819522612d85bd063d51f600c824b063951c63c188910c7636c28d8c211236151be35386ad1ac1518e1ea86c70ebd515e35b8753069608d41724dbb815236ea65eccbd05760abc8315275802600840635143a4ea096a873d14306720cbc8735421817202f451353f9a0860cbc83c53f787f6129c9cf53d3876e51ba8a1d0b50662450a964c65325924f4c17051078d1a0c7a87bd10721ee112488053d7a5664f5c22153f5a3fe47b422990708d171a3c345875ea173136c27090b8a7cf371c95993d781ce4b029e9c0e705551a1634286830ebd4f0638083bca777051c0a4939e85a7) (q (ReplayFast.packedGroup 6 0x483e09592d0a3074acc1704c5f98be460c1ba836f18e148362968d10a4170ccc26b8d4ca387129c8ddc1611dc146863b786ee99f31a1c25a4ce799ce33e48af85d322b9467e35386ad0b9d465620a87c8a32739b43e14f1d8ef63c728c1cafb06d62c7a817cb5b16be14c45524c01a05e30028abc6c50da20e82650d22f097e48d262fcc5f16120e0465050f9a1f2134487a514b8bfa1b1420f51499d7e02ca8a3cee107413a5e0908e96a22f451c1358277222d451e8bb825f232942c62a384fca14313cca2c4fe98c4a3fa283dc26b208941e673680c6a00b039406f8442a00732bc52150019ffe444413591529fff09dc8c94ffd9cda032a7fdd1530db6455a58cc15d16313fa67ca82a701420b926a6c5e51a993e2e36286ee9e83038c1724ee18d8a146276dc2050abe166a742c63b0ad219b2727c6251a8137dead593989be71dc49db413fa77a04fa630c6d11db5306e8e1832d21c92d267709160892f015c1f987830f02125ca7a40938126116415f91b4967b139459e4617a6b618422d7d4ff106d02be051846f0881024e0578093058242c2057c427015e1024229845b279a012c2d69229200248942ed849f243e13ac09084070b6a37ca2d6c4f128b1127e28285f30db612fc33d8b4900121044a898836815f108416091448127024c0578421242502be22d849f012602bc24784b9084e10847c58ffa815f185c2718e4e8127127c25c80350126138c2d780af1836109c2d68ffe9837045c5a4c67b0bb6141436d849d10a6536a057d221015e109c80145af893e024c27184ef0972488c05784272009024e22d809308a6486405485ae8127127c229845b1692024c27192190c5e16be15c91a08127024c2d786178842483a2d7c0930b5e00d491085ad9bee46ea049c5af093e116c04985ac815f05cc08b83f3006a02ba2d6c173022e0fcc25c80350842306c057c0570a0a185c2d685a5082220ec3d8879d001604f40578076983748442779214812716bc08b8b49093e12e401a84530cf60b0421080928c2f05cc08b803500ae141424e8f4110b5024e8a391450c5e4474112809307e6015c282800b10b612722d7c49f08b62d2460d84e309de185c25c8453084e3ffc7fe900507e6045c31785db0cf610847f48ffb044a400c28285f30b5d306e213900096932d2424f8c6109c6116c2298c1b057646ea630c45b0582452a5a4c49f0972114c22d8117169248642228443084e14e4231846b2002484402b850518c12d2608b849f0972114c2778e85084e10848028ffd20063fec33d84430be614142318b4909393a1624f84b90582114c83c91471d0a451283cc11708a6015c1609147088a110c282853908c63186ac2849a983731848a44b499836215224fc45308b6127c008801f080e16cc5a482c118c3452c74f914696932d24210907b0982318224fd079093e2d24210907b9f160b048a64f8b806a05cc16091452292015c28294f5022e20ec7a0c7b10f3a04f405b8076893f3d0424f8b4908a64d8458a85031f153d0624f8b4908b641ec90f93610a063d0283dcf410a0a393e21092109be7174c9b085031be62c54727914a9be7174c6f99146a0f3127c5a4845308b6130463093610a063d0458a8f8ba28e177c210921b1be737cc9064f41a296177c21092251c9f48446f9c27d28e253d2630c2c12291034606887d2893f2d24229845b0b8616d4203800f093e136426084211be6111463092250a8e48826f9d2170d0e4872630c5c3088611142318c610d0e151c9144c618ba64524907827d28e235ca24fc5b5080e003c2e186791692114c22d8c610842489490d92131d3e110c22280572442118c29c81170a0a561424f4c61969216d4203800f0b8619e4229845b0582452c8a38445084214e48a28c611d3e4522630c117093e2a2c3fa4b49884e2d2260dc83308152d261608fca967b1a1c58ac54709692c2e12282e495d30dd417a88a495572ba496a48138612297a403c3d307a2393a39dc5471dad0d1e4098b491556306c39d80e325820a54172823510262d241eb82fd15aa09145858807078a4d7c1e08347157a01cc1b48287162a060c18792f5075239b440893d3100a1d7ca5885931679201e40988071691306e4098b490eea201a555c30314410d1e39d80e325820a5417283c526be0f0455e8073162a060c1a34a1b991a1a12409c81316420bfc2448a209087164c63048138912204a1a3c369046a1adc1aa8b0b061e0ea4a5583469027288417d8ad50e761dc41e28485168e51241e08677161601cc58a830f26962af43b8873b07ae1cac064856920f20c5c883480786022c8239dc8070e751fe625c814f24c51cee4098b21078a19745958a2101ae1cec5a388131642087455e820101664d2407f87a10f720f040398b150ff23b8c59a48138ca62d2432e8b2b0c861dac4038a210612083406b836525961fac410884f29c9201e39d8487168d1fe62b593348fd70c247ef47e58bce190211dc0bd0475074e21686f9030e3bac168886d03a62134233473b8fca2af40598597078a1cec59047e58ad2081405986531692190c31d866c8e77194c5a486431be63f7c329863b16911cde2808e9f09f9150e0b386d125aa0d9c12283a48a2717ac20343b18a26107a192c3b10649118631d8c1a8207010ca6640fd81fa074c08143ab89a6) (ReplayFast.packedGroup 6 0x12b40568815138a237c00e896d0ab20b7c6ae89c0895b237c25689c10f22205c2bf855a902f007440a898107ea0fe464a4791895a27042e689bd003a20544c083f907f61e44836853b20dd1e4625689c105be007440a898120e10b7e2e689bd003a20544c0896d11be03542ac857f0af624f44db8201030a03fc3d087b905bd12b640a89c511be00744b684ad0ab2357446f83fb0f2226f4739855a8f23237c40b8539003a25b440a89c511be165c2c187910786268a40bc5810ab702dc49e44ad902a27141fa83fb25264f9c4de8633095a156c49489b709ee1abc4e34815902e2052420c3f907f6561a40bc4851382237c107801d12da0fe41fd93f301720b3c9e4879f052e211c4d18c1f28cd205623f89b4895b00744b686490cc2237c4c088ee82030054013814b27050076080801d01c6008c2e2801507f20fec2568b7b07820aac40a88170aae537488248178782008c2e282ab280e1d6407193ef0eea4d7c10c83d7004e16fc0cd81fd20660a1cac592f4902b0f0401185c505564f442db8640895b12b400e85b70b8a3c8a256c01d090e12b22e6c571252512b6080893d28ca26d400e80e3004600541fc83fb138208140658569017a12244e286470c76426c336842d12aa26f45bd808d186d0b7ea178914820316dc2e281010c82007401185c505bd040600e80230b8a040416fc1d327a10406a32801d078a26d41fc8bad137a10b408080e30046271431d91f10786255412293ee8203008c2e2810103a70f0c1554101803a172401394070e9a074c080818d2921074e0e588da820300741e289a307f20feca03874d1b6e26f407182df046a1d149e8899728ca26d44c4945f102220544028817298a271c08086af136e158477541018b6e1714320872c803b519408088410b9a12b4502801d0afe123200ec343003a16fc0e98259137224c20e9c1d30732253c48085310a5e25242bd894083a7074c502894d126a15641f48949274221f440283e9129237aca51894f0a6224026f5c3e912920794480815906de14c4a2b95a7129d28163298485078a25244808531129e1caca6349b9a6e23142256c5cd020212b4420496383ca26e249bc35504b123be107866c895b12b40e988ef12c64dc45028deb072a24da6f5c015004e0f1449a814b126201d41c28fbf1f9a0ce43949008940b0f144a748ef87ee0fec49b8751078a23ba49bc3c5126d258ea248937133e23de10a94a291df14a44a148e38b1a245a2e6c1010b9a210246dc72b220923266f5827d1ecd21ee9ee8cfa83a7074c47985cd0afe23222e6c0230b8a00540ce80c307821cac155910483a7074c47b877d0e564eda0e9c5cd11b61da42ac81d3119208142cd887b0f7202f498445cd83a623241fd83f9283e23bc0c287690ab208142cd887b0f72156405e8b9c83a7074c4b188fa83a7281410a85c5294617340e983bf2591074e2ac946511c60fe447b86470ed20f0c5d688db03a623ba502c215140a4c4447d4a0587ee0fec3a8852511d5210608083c5108127f64fe8a010ed228124fec7630eca27f2420c1010046005406288409edb4fe48514c97a37a4804197913896f7008c2e2874d0e0226e615592c090834f9c42085b70b8a4a4c32087750e2a0f04013801d004617142df92c90556066c12c93e303ca07ec0f9930f06aa4c12420c3f507f222dc2db80230b8a19041e082ab25924f8c0f28ee7050e2dea22fc77d276d040622f865302011d86a088c971141117e22f89c1090a040222fc3fb07f2117c4de941f1346164484c855911be04041eb87711ce61bfc2ba893d0ebe26dc05b81830ec2271c3b2926f026a24523b0c6c50a3e26e222fd0990ab2237c1079465136a035c21687610c66210405c845e90832104422884710fe3db42334761a8ca26d421690990ab2237c107810101ae1d842cd8879108e219c2338eeb0e72268c4509471878624f23b0c761276d426646f8023002a031ca3289b507f24a4c4de855d085a02e484c529387f20fec6e94101938a237c18181009923145c4dc4101a8e251944da89c511be035c6398b7b127a01c41009293020232444de5471a8ca1232949c3f907f62eb437f893d0a9e15642b889c1016e4a4aa32c65d28c9519ea0f89bca8cb0fdc1fc80ef08f550b63629582a7e7237c176896ca7d70fdc1fc86430c8e11ec4e453e787ea0fe445b53d985ea4ed29e4d4b3284e29924b9c3f707f2035406b8972a77b14c429393bd13ce1b144ec53bd8a4e560c4ec534b81de4aea4b9c9c9257625ca9a4cf632652049c0aa52b5872a1b1c1b181e326214a9e2d885bd1b2148d634784aea45748d45215047a456411a38fc71f0e261d7a8acc5e72445422e10c9310a0f711ac6e3504d8d1612d281fc2ef16952e562ae85690aca2e52800c7790ddd3ffe7ff903f007245627ffc037007e422a133cfff04ce4002818d03104be41ea818d04d04ee40c2873cbc50a5a2b025a4d0e716912f2e1c0836f179549b630f86210ebd48be9178404a46b0bfc5f3522f917602cc7a0522985ae4f247ca5225a8ca2822911d3530b9e18949604a8195020be452352158a564852910d515157604ec57d521f8e1a1c4c280521d8d8e52ea90dc7c905fa300290cc61f0c4a501a90bcad1181e14bc5fd5215959614c45ff5183a88e25748c15213a7a60f9c3af521198c2))) (q (ReplayFast.packedGroup 6 0xfdc1fd80230a2e560c0ab86b7285a1d44248899f00e626c418784650691124606c83f707f6008c28b81570ea214c4488890f0922244a06cc3f707f6008c28b81e3003a560c3a1859f02ae50b43a8802707ea00544928a01133a14bc1be80d909ee13e434b812f0296263c1e189ad09230c3c737846590061fec6bb43f9a93e20420a6d10321ea130492740db8c8e1faa011c0db004627b4639801d004e0fd400a83fb16d2036c01189430b8a16fc2db85c9123a007401383f5002a0fec4ec814d026a440c87a83cd897643ca011c01d004e00541e6846516ee24540a6940f0ef2121c242847d0046167c4ff83c903c20794a2883f90a46056c4a089e113b6239c4e493eb12e6061449343f99242246c1fc891688cb0f3400e83f507f61244496852108ca246a248c01d07ea0fec2488465908213e21e6c46518e60f32248c5231251119600e83f507f6060448a86af09ed036e00e83f507f6036c27b84910d5e1192248c01d07f60fd406d84f70b9216dc2e285bf123a14c435789f288cb14942a043f987f20fec248842d08ca135c87e401d803a072cac5801c8aaf328426a84bd24791506293892c820314b440b40db8b2e17242db85c50b7e245443489d8803b007406d810112290f364a68a0082030f342c08100879b007439283cc87d70e6414540db81b600721e6c3f507ee0fec1e683eb08ca114c2a0908c879b0fdc1fd83cd12aa113484e850521291506282908888cb0fd41fb83f907f621221f5c45908960faa1e6c3f507ee0fec9288505248d036e242848708fa036c2bd83cc87d70fdc1fc83fb2126141484b43cd82b6148c1fc89e112da239c4e48201016e035c32383cd0b9a276a1e6c185085a36744f840db890e11f41fc83fb118a245c2bd891b18e617344808921016e1244216909681b34ef44ef401d87ee1194ac1875307f20fec28b81f308f607ac3a5855711f60f340ab942d102a15641f583f5003a036c4fe85410c961e1c0ff878d140227e44e98edb085a21e47ff886701b11e360ff83f907f6155c1f583f50a6227dc4e78185085a3ffc06c88710f8251b44c74541a85a23aa06dc46501b631cc2bd89010a82250206dc4652b060fdc1fd8517003a1d4c1fc81f308f607ac3a5855711f60f340ab80db03fe15042bd89db139227840c2842d27d627c424380d711cd150625c88ee81b706741fd802707ea00542bd872912360534651401d890a2054232890d033a0fdcac1875307f20fec28b81f308f607ac3a5855711f60f340ab942d0ab20fac1fa858309721e1c0ff80db140227e44e9842d1ffe03644368867109a21e457e859b130a1db400e40db82ae0fd41fc853113ee273c2168fff030a16240ff83cd07d60364435886d10e2201442687c7293a2bf406b823512fa4e5c47940d9830a089c45085410e720464a7589f110b6036406d800a8f0f089c1f583f507f224944968921122e238c3b28205030a10b476d8fff10f2219c3c6854101b2036c08c878729d52436a1684850c9623ae25c88ef124a205e295892c8c97192c48085811235192e3258531129216044ef464ba85a279c2c0894e88cb11944f6864b18e6250a325c46513da121c475848508fa27bc4e58817040202dc325481786120bdc49a464b81ae03fc3cf85cd108e27a4216941088cb11944ec85c90b6e17142df886888cb11944f985c90b6e17142df857b1279119648689430ab21b5432580230af615d44f689e908ca205a325c6d5121a250c1ec85590af615d44f689e908ca192a486c5c90b6e17142df858118e624324aac3f707f20fec4aa496d8a4631cc4a04955a4c2141492f494d8a52249249ec9ed0a62247249ac01d12ed245648a89df12574ef448d49158a3e148c492490d93b227b4434c52d1239212692485052489205e4e5946512ee205c475848327b227ba40bd46512ee0bcc9da41a3816e068a325c01d12ee272c24088eb08fe27bc283c0b71ab911960c28205102e17242db85c50b7e24742168507121a00743b6859b05a221e439c884710ce119428285408a0f10b41e78c1f0c96037442489f110d2141c2a04817833a009c1fa801507f6149c4f986af102d23ee1fb83fb285a1d44488899f0a5e14c44cd857b133923be1fb83fb0a2e07cc1fc95830ea611ec0f5874b0aae50b401380150a5e14b44fc89d3140231cc243814d129e23ec09a80b7085a409240ac55907ea0fdc1fc83fb122a23bc40a87512b06145ca16874b03d624ac2ab872909fa266c4f3891b13b6446c9de880913be1efc6398941030a51b240ac915126a2764477881507ee0fec48d93bd13be31cc243894111ce04cc05b90270a0a408a49ac92b0e524e0a498c6c7200123be477892b83922102477c729122a23ba494c52913cd245625c802707ea00541fd87291a5a328a477d3831319237e95f86a090fb072c97244a18b1616242504841804e00540a54817829613f240ac027002a34b23c8c6c71d5515fe197937a8ab74b741ff44ad857e02b43198fea84cf099c49542df8aba54e2011c023090212b44de884103d64a4c2ba89b705be27041fb83fb0a3e3242256c2df136a270400e896d0aba10b460f95391092211c4d1886910f251c4450872f1db50b7e243802385be27042568023002a31cc06242df85be4a4c4de84ad015a007440a89c512da237c2ae8d5c85bf) (q (ReplayFast.packedGroup 6 0xb460c2820505a11b2628a8e770d920c82241c09f0092031c2f4862309061902207cd47081d26761028e8493371d4c3a286e8933315bc2cf81e30f65265e025812109d605424c7c68709d24d8230ac03329ea015c41d87830f3a224403d852f29d9184e30a85a10c2526360178d20931317e497f4015802a488a4c3c01522b1261600a919e930700549534981802a514a4bfc0151bed040e00a810292fb0054ad5497b802a54ca4bcc0152b3d1c0e00a870292ef00546c84197802a065a4bac01525d525ce00a93ba92e3005498d496d802a4f524b5c01526ed25a600a93a292cf00549d84965802a51ba043c015010d255600a8d6092a30054732494f802a530a4a6c0152971252600a9300928700549a94941802a50ea49ec015275124d600a938e92670054985492d802a4cb2495c0152629057e00a815e925300549474029802a00a22e7c0150b9d0b5640e8819100a203416a49279012200c3df87fb101e068419d82b507512496a0d944a888f111c9424921845e246657a807291bf406419c906290734d54824468f8d1e152425b47f785b206aa2d4c2bb057a4242223c2bb057a42a200dc0250026006c22390af029607240e29139206a115c8988229084e3142223c02500262464223892504ca052c0e282b520e5111e48c8229004a004c860814b038a0ad4825401b9242006c1148c5105ce08b449382370b5200ec13288df237e481422385e30fee20e441692ed07fe479c21191dc8b5308b489d912d0b5244fa46fc03b04ca46fc902867d1dfe111c2f1852911bd249e173822d045208ac8c5918122fa463c33e81150162229c14b8f56924304bc00d822d1242390413286bf8d7e44b200dc2290036099a48cc22904564674132917c803708a4628825d045a006c009808f12320e846308487034f172c2dc85c70b82069a48cc25d0026006c1148c51011e1ca4173822d004a1abc2438151125208dc49289272272134c4cc89dd1232318429389d6924f08b413291bf124e47f2494c22d0452460488691892182249e19684d313152496857826521c124861168229124244641969190924308b411483392a4924761d188ab004509be0228e3d04de387227fc20509fd173626885cc90fb010443e4261808a286a12fc25f04c123f637f8b6091af23f446b431983220c621d8c5fd07610c9609383249237179468d4917842238ea48ac20d185d244e360934c92233b24173490f813a4f4a486c01505960b9c9cf490985fa307246bc62911ad240632c8a7691f715ac82a447784fa11da2fdc5fb144901be076806e91f30dd4a53428182fe0a02136c279221a44bc1368fc891e70b9c14b8986830f061c99948ef8c763f7a475c55d0cd9239e05c863b270d0b263b482c891c71b14acc435f804a004c0a542eb85ce0bac17688dc85cf0d7c114822b25620b9a467c22918a1105e85e8329229d0b9e1af82e7082e233c24648c3918614c447c48cf845208ac99d48c9a7820f1a462c0b7127d122e11488c91ca23e7206dc20d01b50b9e077865d05cd105e1af9571045208ac99d94c90916105c438d1050b72171c3204761885a1d82245c74528090d7e1af848b10d7171c2dc864110e10d7e1af848b12fe18ec4b583010b8e16e4320822d186a0714871913d23820cb44b248698b8e16e4320822b24ea4412245c35f12d6122c242897b276a15a42b2855d126625c44bc940912ea149c484448b90d60d7c4b5822b05fe06ac467872b091625ec4348933017a15a482e82af208521a61af896b05fe233c245897b0042171c2418965088621a45d691b10aba25e2435c35f12d649d4245897b118a21ac8d848c5986a49d4245897b0042171c2ae89790906110c5d6487184564412435c96510d30d7c4b5838112110d862b493b486bf25941af896712120d844c1837d10d20f044b4830f2236200c1e287fb126604cc6bb436186c2254411483ea86c30d7c4b383c112d20d84438896486c30d8412e886b12c90d8612e835f12ce0f044b48965074221c21afc909045a08a4630897506be0e54294898286bf08b4114836106be1d0cad74871861e08b41b6822f228121ae4a8822f078225a41168229072a259c187910f225a09ac8a6486990d20f14499486992ca24240ce8697045a009411580130266052c0808869215e0ac461a901690d308ac116869702020cbc15790d285ab0b541a445c58332171242dc21b1dc521362a086ed10931b1c1cd431986320ef2420c65d12b9205e3579226902b18b4a874811813e50723f5c6730cea1a123e3c5f50bb2099430847c18bca175c89d46b7807a1ada3c6c3ab21bd1e1e36186028d6f3cd41ff464ba79a22da2e6c4d5097e493a2e4c4d1099e12ec92945c5845a08ac38583bc8b7f41b48eb845923e10b2610782c88b6f159445f45418eee1b9a27fc5672669124605a829720a109e6130827888cb495c22690a287f749f484041dba3fe076c8f6423b830a158c11d43f78b0213fa1fac77526bd040685690c5065e4342011d039004503668cb912f056e4742013c385072201ca011d197225e0ad4833401d81c62c2a00ac02707ea00541fd801d01b2008c49584f9025e052c1fd801d07ea0364011892b07ee13e2011c0d9004650b408043f7804650b41fb83fb0ea2007401383f5002a054427b83c30d2e11941e2934488cb) (ReplayFast.packedGroup 6 0x734503461d8b2a164421f8049221638bc1578e90844b025c4618224892f015402b8062844b05ac2eb85950b2210fc75a84950cc238bc13b803f0c1e225c41683ff055e136c39387ca812f3c94244844908a219841128097084e18746ca409782d6237404b95011c2a0a0c698409782d612543ae87590e9e1d1c3aa87d71d5e34fc70a8049084208842ec80312216180c759860f1cfe26c444488911132025c76684970faa550c46c8eb88faf05ac3ac81fb0eaa238403182350c060b94210947b1a96388c74485d9059a1f5a470c5bd0eba1d643a787470eaa102430189b111c2352c698804922160abc69c48e182d61254463860f11321f5444b879b11221e0c4708e231e5a550c95e8dc491c30124885805702d61fd44c68dc51ca638d41578e9491bb05ac24a875d0eb21d3c3a387551b0e379c69284210506180c6cd89b100ae36e42ea860f1122225c3c1879b0fea26346d288d99f2e3712112c16b092a030c22888c30cc208946c38de70bd2109c21085cf1a4a366c33c82831af622261f882210bb2183c55a8890844b112411284270c3b01047578e2322160abc744422582d6030c1128063046a230c2c7859318a20a3430e85e70b9e244c600461d8b1e164c3aa8541180108960b5849501860fc446186610ab207ec3aa8409085217a4024943d0b9e442c33c93e30192566435583c5038a371427d8ec3118e187446c822511121e14307860d04ba0e947c448d99cfe34e40b9869c8c3b31e430e816f1d41230e46185bb0b86171c49e48d3801a367a2e2c0570b89231e2ea85d91c95230e3a388c2918b11542278f10918716cc2e385c312ed130e2618db508a23d82261c45b089e3682249c5bb0b2216547c9931d0882231400b8f832656124c261845b1b3636e46d285db093e05aa261c5591b6a088c09784fa892723142ac81e903e213d40e684c31c063ddc6da8f4b0a0a067c24944c38ab207c40f481cd0b1e164c22d8d9b1aea369421385051a4a230c26148c5918a3ca422d8d94918b115422b8db4918715a424948a38aba4cc2137ce3104dd21ee007937c90f30104a1b486b90d62b842988c4690d714ac2968aea90d3485c90a8bff0a5a2b52400c3d10efa1a2a3f4cb9b1ced1cce297852d19ed1bce3798b2b0a4a2c92379c52728011b260df92c48b8b14140b981170a6a217c3c188531ea1159e2758f2a8a131b240b085168a0f20ac414888f0f0a4a921d6c45b23bd0b7681a9065065e41da061c0c308fe21a2167c20f01fd030e17382cf0c92030c16e82f701aa12b41d692cf2996116c9da44ad841e035417b876910a2211c3d48879113a03fc2cd845b28d50eb616e82cf095a4a5406182e70ed20eb4451946b089e114c6ae44ff8ad2141a256c2e713660f141e0893f16ea26921d6c20f05ce035417b87a701fe0eb44d983c511890eb610780d505ee1e9c07f87691102166c228929485bb0b3c061876905ce238416e88dd078a0f0446388d911a608141778183052e29943f688810f7e213c7788edb09fe3cfc0ab850911da239420488e90946145a16ec8e101860b9c167864905ea4ed4a3b82111fbe2084427844f15f9030e17383ad059e030c25683c50782251c49c818705ba2512256c2e7075a035416782f70c9208ac2b389b3259e12b4a65456785ce0eb406a82cf05ee030c32485c50ace24ea2e2c2e701aa0b3c17b86491322159e3b592cf29964b2c248c821109e114c94a43ad81860b3c33082e7118e238447883c50786280c4c888d9052e0eb48d786f30df210ac55688ec81870b3c010819d0026030c330886a87d74394869832f215d0d7e187813321a50bae05b94ca859f0b9c17580d507d623d41af85670b8a0b3c4d7893a859f083c173849105da02d416787a5103e51dc4d08701100117164e689ab137e171439989f48acf0fac1af8567078226aa2b3c8f505d60fac2b383c11271159e10782e709220bb405a82cf0f3e1e8442387b9078226944d493c915fa23cc21585690dfe2e740d4817d027615542ba89a68923083c17380b510f60b3a175c3eb11ea0d7c46388f111b21714476855f07820bac9da88dc87d70d7c11484911222159c47882eb07d6230a2b3c2ed05cd124624888f506be0b9c46388e111e208140c18297235e299421587ed0fd222044278ef1101e3cfc069872f0de61be42cd88ed0ab2159c284854f11ca128c474449191ea0d7c1738491139a251c14b8201016a2994a1382ce8923008447a8013018626dc173822b092224fa4dbc9b705cd23d61e288f4936f0a5c4dac0b9279123d647a835f05ce26d447088f111ba51dc410884f15fa10ac17383c3175a236471288ec936b0b9c4c889b5139a0f0c4d58297235e299421587e9175a203c64289f4936b0b9c06a89af8eda0b124c8c2e713660f0c4d08297235e299421587e9175a203c64289ba929708a414648f5878a0baa1afc48511ea31cc4a5820113a20b9c010801301860bb405a82cf0f3e1e943f3881f14ca0a5c4d783c113860d7c4c883db206a0ccc80d407f83de079c03f453d970235fc29e406b80d639724b6c76927f518be05b930c860b02d417f8304855325b40e640a9815218bc154473381ae0bfc10680b9058a10b407f873318f61e7a477c647060223ba4d8c235191a4d924d6c0ed0051268ea438110933f0ef40fe82d72795)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbf469f416f8d2e10bc04b83171f22356c33d84bf086e05bc290cd31012e0c5c9c690db1a4a0b046b6416f9a62352c01f816e886f025c18b8f911ab612fc21b442f9a62002c04b83170972148434b842f1a9600fc6a686171f22356c33d816f0daa34c42c785931241185e69884b90d2e10bc6a5803f294a20ac4478d2b09fa123c706813c885f34c42f184b90016025c18b84f109c634ac6ad803b0cf6045c30b849d0a0a54740b584950db610bc4ca46178972002c42988a71df5148625c8097062e35c42778d4b1a6235c40058d4d098705ac2178c8c892f14ac2908c8880b301640f444378016163c2c983f39902149463e42cd812e0c5c68682cd1e5a381c25e8f911ef50b366868097062e135425f8de11f223c5a02cc6d50016025c18b87470eaa05ac373849500b251fc21782d11c6a0fcc0b984c105990b460188994859b025c18b947f02d6002c57982cd09de388c71a83f30bae3452166c00b02d632344058d0683ef1e744c641e98016163c2c9891882df002c6a5937b1ae104f62c985911a8a3b7c6ad400b8eba0b34005813d02de013c0f48e4b1a6207dc6df802f02e605ac24a88c704e21b6c9ae416f827a002c166875d02de07a609e800b0f961d743a3858f0b261d543738dc50a7a0ce427e84211e9d05be7258e291a6207dc6df932b0bde05ac46382710db6185c24b413d82de04bc09e8e1b25c6222209ec2cd0016025c18b945909e212e43ae813d1ae2352c46185e3007e4f9209ec2cd00161d743a3858f0b261d540b586e704fa018c9978c0080171f2c3ae816f00163b7426181e925c60fc2005c2cd118a002c09e875d012e0c5c3a3858f0b261d540b586e70fea14f46b88d4b067213c4695413d88125642005c8c5012e0c5c3c188270016516446c84b90471002e41b88630f1220ec3d88505118a08841f782cd0eba025c2c785930b2a23747038d71022e13040b9802f027a015c005849d09362ce45929351086e19fc3b282d091bb0ce46e248d982de025c18b812f28b213c476a92e304463652462c7cb0eba025c18b8e4b086638d428284bf11b2388c46288370f12127408b85ad1b7d23161668d310f96231471a48d9859a34c43e58e350eba392c77688270f0623163fa816a918754740b586db0f8d22261118d7a859b0b344448dc50f961d740b78097062e0724021945902964eb425c84f102263bbc70d8edd1daa19ec2f18cee859b1f2c0b78097062e230c0e48043275a109416648c39b8a22263ae812f0f96109c3a387550dce163c2c9887d89fa14f224bc42f1a62125c4c6480ba5d2098e018805504c601ea3ebc03907fd1f2e04b8317091e51fc7c884c28f03007c15543f3812e0c5c2c785911b8a088c2798e931af505be1f9812f061a025c18b872902dd1d7604b8729062d1d3e50e8a190a4a28821f9c3f31b89124e006944c87e70fcc1978097062e1d3c39484928e9f025c395831689273b343a387550dce05ac3ac858f0b263e6433b86650f910fce04b831704463e441138e351af61a0404b83170e52011c725816b118e072470a83f31a62052c00f887c87e70a0c04b83171f2238d41f984950db618444488897110e20b42498eed279e391a30ec36f193d186e021814a827f00f409f453b8a0a4bb2261c5910b2605bc76f81e91be10a6e2f1832f053510ce33d867d086638d2249c6190c3638bc7be8e0e88673b0c70d443186624c82217c235295209c469843f1844636921e5c03b19850b3676e85051db1089617a8fde81a70f2c06e953101a507a67bd83391c6905be0b78e071b7e0cbc6eb416f82de3bbc1968e4a81f3170c2da8640812f07a404b80f908a2112411282cd1bce36a4757875903f6164c2ca842926f20b94a3d8e89055e388a166c22503d203e422882cd02d6018c11a875903f610846cd82e51d6651ec74682af1c510b3611281e901f211443ac81fb0b26164421884271a4a34fc1f88c8d264e08d46ad82e50a761414a3d8c49059a34e21f8c3f102d612543a387550b2216546b886e70baa1b6c2498d5b1f2e3b0c6e28d45044e19f405888a7110e10bc2198cf28927164c2c884c288630894393822503d203e40b580970e8e163c3aa8595086237142b388c70dce123407984930b2616447258e350db6130e29d8d0e8927015c0389501006201e4a90879d0a0a22647bd86db0fdd10c60f480f9012e00bc097816b00ae0fc42ac87470b1e164c3aa859102e61b9c29e87c9101613ec36d860b1d8626347778795044e04543c18781086235ca112c1e901f2112422780970ab21d3c3a384c31e5236a42108f4b0e5a35b42c98591279a4c9c6e28f77282e05cc2828b3683d316442ca8e9b092610fa07cc16b012e163c2ca80f9118a3c447b084570bae36842468da901e6355475a8283044a3a44312947b0596190465d85e700c63d9402b84db1ad103e60f480f90c4a3a4475a8225855e38ba07cc16b012e130c7b08da9084235547998eb50cca0a0c07c41e982d6025c0f481f11ec2199475a41e983d2109c6aa41e982d6025c717827d03d207c62f4864083d303e42108f3281f305ac7b085d301f1025e3ac8747012e19da07cc05702d612543078891112e1e0c3cd87f5131a23647a94097812e16542c888c3087e15640f481f11d6a08947888489084e355430e8da1044603e4097819f02e6) (ReplayFast.packedGroup 6 0xed40528f94886705ac97a9219051a091c122829307ae120432081090e2a1c840fe8a19085105ae0b585e90d6e27020b5c29302d60e640598433277d286e4cf830313875454910815c88673c0ca03416b851a286c4e1816b02fe4bc42194a218e2a1c840fe416b93861c9c0b54a1b851a091c12282930212179c50d92f102d605fc219c7212aea03220b5c3d705ae10cc0b54a1b8852501c48783d70e4207f42408a19a2960e7a506c2ef182928164a281fa8eb71d243ad867682873d1c0a146fb8df6173a1d8c3b10851280e0538dc694033134874461f8cb6187a3e1d4550f8527f64cd94c693f33b3c45a49378bfe24da4fbc7710cee042405989350d4e266a4facc5f13e60c041818a6706de29724f9c9f306024eca4f9ca1306062c7a4f8d0c9219a112486549efaa1210a24f6d5870b0527a611a804503f6057c2c849e7803225d24f0c74b0e821ba24e7c6531cda273a4efc1c1036a07ea4eed0ad225621dc88e46b7a43207c20fbc4d702e63aa435b882f001207da0b5c0f91bda03242148c7329a212345d68415096e05ac65190b688670274219941c8c3f1d4c3a280b30c3e261437449db82fe12324ecce6d1ee5275e3638d26938f0f5c4e3898693a7165c2994433813a10cc0dc8069096127460b481fa939f12244df49cd823e24124d4c63f0ee21ec438689a891e73bb436d88f31051272e5dd8301178d27264b382848dd71dbc37549c78e32164a4e2c47b0919141e36d84d50a0e3bb24e1d2190c8127064df958f1cd926fe02480c6937b31cc06449bb8092442a4dcd50f0b76027415292b9051a0e4c12d800d2a8d26de53f808d080926964d28a3493670d34a8449b18082442a3c8c77726861e444d7c31704b526ae30b80c693530c5c2e749a79c6e1bb42f38966934b122420249a182160a4a4a0c11f00511afe4a086be933f267c4d08a0d0276281a4d0c135026e289a4cfca1714be04cc516499192561cb24c4c333066e44fa4a4d13f2506481a4a3d043291e44e2381c7030a9d2516091816892830ce460d493f857a0acc892493ba272466c15b91fe9267181449949398bc600ec7684933a9324742496c9290a2d24464318532920b130c19048f58dfe066a0b7c16f09f523ce3c2861291e31484a4348ed875e4ca2474c77328492396235937891c301a403281fa91bb04ac34987d891b309f46a648c78baa4a5a1ddc3bb03f521de270887726723a92462c04304d5230e1e8835506a61d1c459c0a503f522be3638e4c911344fc902827d1ff121e622184410c56154a418c10d0961002e005899e9003002c400406b801601aa405c00b286d1fae00588788f97002c4c447b180161faa3afc00b220d1d7600592288eb3002c93647558016413238fc00b0e3d1d1e00592128d43002c78f40fb801603ea346c00b1f0d1a2e00595888d0b002c75e467f8016382a30bc00b12091656005868a8b27002c34245918016450a2c7c00b28c514860058e568987002c34644b180162522094c00b0251127e0058940892b002ca1c448380164e4a21ac00b260910ce00592da885f002c45943f1801624ca18bc00b26c90b360058f0a850b002c496426b80164ada111c00b106107f6005875e83f7002c0fe41e986d20a1472c8cac82df002c34592ee82d7160428084fb096e2eb4058c09f0906371a04bcb1d0a3e2c6a031c063012e2fec2938bf6812f14b4814406395962b3428f8ad080b3259c375400b8016018c02c8097062e164c2c8810b019237b42584063801610bc03181fb0a0a0ff402c8097062e1d1c2c785930eaa042c06481c71b8a34340b786e710f9002e03181fb0a0a025c18b800b1b8a088c7c88da4801710bc03181fb0a0a0fc40b7816b00163bd4415888f016209ac72586db03d109ae15d8ecd085e002c36d86a482df05ac04b831728fe32341358e348163025c18b8da528fe3b0c6dc80b11b15018e0b58063086605bc1664433884a0162166ce2904d710bc00582651a9905be21783fd012e0c5c16684bd02dd07ee24a843303f6163c217859307fa1d1c3aa816b04d62bbc1f88f9319fa10d437384fd1a2604bc36d82231b7110d60b5842f012e0c5c64684f325da37143c188271de909ae0b5842f012e0c5c2c7859304d651fc6468f5325da1e0c41384bd1dea33f42798dc484d705ac3a3858f0b261d543738f650db6344a0fdc4950866163c2c9849f1afe05ac0fd826b1802359c717426b885e002c12e8d4d1c5d07ee2c9858f093e069c02c87470b22165474d843f0b66170c0fd808d12ee12320fdc5950b2210bc2c9858f093e10fc2dd8441002e2bbc74d8f7d02d61d640fd8c012582095c21a826b1d8e11646c3449f8e8e1d54377800b0b26127c6368399072a2f0462d84c300161d640fd859305ca306411b843489871d1c3aa8235191a1b9a24fc369012e46c224ac00b0b26165463b43f1885e0ff404b8317059a12f4686947f07e110ce00585930b2210b4643442f886610ba21bc5d5093d10ce2138058885f1d743a387550dce1d74796800b29f605aa0f4c433187905bea3f8f38827b1e146d8405980b204f46b8842f03d234c400586d502d632342618495132a0f2c01f8d2b0a42352a09ec42f1a62163c2c987550d2e05bc69584d9007614f45c0854119fe10dc33e867b027910de69885e300161a8445787d50466)) (q (ReplayFast.packedGroup 6 0x164c27485cf12560a8c0fe80290da60584210851680a305ac130857d0c121c0c25c828d03560b5c9638f0d049208d41cc80b31e760da4a24825d07ae339c2d48429006604f41ff882f10521e743c283b1106205cc4c683470002014c02886d70606183c58485f1069620244278469165211f48ca43b187ca0e641358223001e1d1c1d886d30d42170ca3a43b1a7a6105428683b103f60ed40cd93570aea153a304c57d073202cc736828d049251241308609137e072ca0780b31cda10a44ed83bf03660f941eb82d70e8e35040fd85c325851fde0d786a08e07286c0a78830827b015c45a8d6910520c0c09e460984c203220ebc60903ad15f62be828b048a227c0b5860504c227d22bec2610ffe49ec4f987f7050e511c44f816b01162b3438181c9106204dc2be90b68e070b2c17381810e0614b485b8b0b05ca26040f2946096170b2c173865b0cae25f64be92d8959b06ac16582e7078e0a841db8a771a4e259c21385ec94ef1dbc16582e70dc61a2c4c2489f84c21fdc3ff889f00823afc83c4a279bda031c0b4861693b318ac0fe489f84c21fdc02082872ad51ffe130816b21561ffc786889f0dc2181244fc2610fee27cc059828705ca0794855852f0a6242dc77187028fff02cc3fb826113b11fde130816b051a0a4c1248245048e1ffc96381ab0fee0b5c5e889f307ae227c0b98831035e07240dd81810d421c0c362852d2b3242da44fc1ab05960b9c1eb83c70ede1c0415081fd130e27249c285ed080205cca2c88308fff09841468245048e2f4406481cb0ffe227c0c089bb13b5227e06481cb03660f5c0c084291bda1234077841513a11ffe13093228e07227c1808acc84c3023413046df930a1bb2332d237057a45422d4c5a9222512c6196920884c30a34123824504920a4c1eb86df295e4bd40598e6d280e1d1c2588a3b04c112c610c80e305960b9c1eb83bf12e235042e186d284c3121c14682470dbe4bd41eb8219295e02cca0382931cda1d1c1f383d9048a092411a816b04ba02cca038e6d01c60b2c17383d709024acc11e84b104c21b4c1d881fb076a066c6a087290b661c0c25186b4896302cc73680cb00560f5c11e89050902339c071940709624f4c07982cb0bda1ffc6a085c30da6140c1d8842903f614340cd84fd194614e44fc8dff1c822d241ff8d69104e20bc00488530fe6126c18586650a0e49a24fcc07315e6271e2988c808fff0b2c17383d705420ed42e781fb108605a236fc6df01660b2c1738a668dbf0a4c1b4828d048a0924071816b05960b9c1eb94070dbe4b1c0888f4d04361ffc1e3839f0ede1c0415089870e5a27242ac8401029e20c46e58173060246c45a249c18db605cc1a3483191aa405c15f90bc8fff038c36f8f4d280e0a341228249052605ac16582e707ae0f1c1cf87010542261c2f689c88dbf1b7ca03890f05260a34123824507ae0e7c4c382cb05ce39b40248029280e038c1eb810d106204a43ff49878dc61b940fe47ff8092032c0e584fb080e16cc1e18d408dbf0a3412382450526501c487839f07ae10a4240914b0ede07f235bcce722ee45947ed89f922bd187e27084df24a9108e4218a2682d70b2c17386df02d60e64a51877b0516187c37681e5046a0924130898682d71b7c0b587ff084617a435b89c114ee271c39392d894ef0924122951914ee27d401149c785960b9c1eb82e10f0e18944e446df82d61ffc2f486b7138202cc36f94490782296c57782492a32271a577cfe905c11b7e05987ff0bd21adc4e0871507ae1c840fe872702d642ac36f8ab585960b9c143839f05c21b3c36586250b9d271e6e680228d6f1adc3ffc16b138e1ffc556c7270dd9289e1eb82d7014a3e540fd801f02d11ffe393808d050e0e64395808b05960b9c3ff8a270a024b6427b812113011ffe3ff82e0944f27cc39592d9144e2ad47f449c7955a05ac046808b05960b9c0598aef051609241228b0b14b6008c16b89c7166e1cac1e083c51f2a007c0a58500966f0f1450d814f21660aec80f4b25855e0aec6a6905695eb449c15890448dbf2bd437086df214e45e2585c0b305960b9c855928100460b5c4e38af59ff60aec84186db210d2bbe059816b050e0b847f483c1016605ac14382e11fd20b9407382cb05ce2ab4042808d215627cc93d872715de42fc3d690b695df040c55a872b09ed2b361818a7c956b0f0c0a74aad82d6023404582cb05ce2ab455a861f20f12ad604682cb05ce0a1c3e18ab514ce0b8255ac3c31c9d2ab60b5808b011a10ce059907882d705ac2f4828d04921adc21987210e561c9c53b92d91559237e15782bb11bd2ab60bf92c103ca167c2464a7785960b9c1eb8625144b0b644e444338d6e0a3412282930e5610cc0bf839f08cb503c24644338bd237320b5c433051a091c122829302d60e64059872b281e2864395940f08520f941eb92c10c4a02940fd8a2502d2007c78041318c8e04c20b5c43302d60a34123824504920a4c16582e7073e1194533c10914bb244c4a1446588521194077914b0e4e349a232c72b085227cc16582e707ae4b0431289c7139216d4513846508fa1de48a586e6944f49ec28090b7026e328c4768b4909aa133c8844465885253443958a2508ca13dc09084b7175a19c41e34465a16e4d8c2e685c908ca4992512c41509192866077848c814b) (q (ReplayFast.packedGroup 6 0x1b9c49b82e48ebb0b6400a88bb009e0be43ae86df884a1996243866485b30be400a88bb142a1fc436f876f07ae1b1c1e383af076e0d9c16c81fc8dbf00543f8876f05960b9c1eb83c707360a841db830b03fa1b0c36f47f1802a22ec07182f90222086c027875d078e0e941d792d52435199673b921a85f30b2c173809d121e08f406594870056010402382f90cca299c3844665847a521c04e80cb0056010402382f9121e005445d80e307ae02cc917810d078e0ebc1da854303f60d740fe877324350be6487809d002a22ec07183d7021a0be43b7861f05ca0e6c18542f9802a22ec07180f3009e0f5c91783a311561e4c12c861f1cb219942dd871d05560ebc1da81fb05f205a46ff8e410a0654823aec3a311561812384c76f0b1d0c2e32d8708809f00541eb86250e421c5402783c11f2a005c00f830b01f23734a09810903fa3fa430f8937256a1b441f4921a809f1c543908625002a013c3ae8f95002e0c2a3aec0150e421c54027863f05960b9c31283d70ca607f40b5882f074a2264393872b075e0f0c41782cb05ce0f5c32981fd02d600543ae84890fe2121491547f181921fcc4ee8b508ebb21dc5dd8ac1176e01cc9cb823511f1013e38a8721014a00541eb8dcd117616c408480e303fa0b9402783c71c9e1d747a6404f802a22ec0718dcd02120b9438a872107ae07f407985e90b620be407c8727014a0ebc1e1899b0daa1b1c1cd82cd0f26187c72c804f290e124c7208b491f3637fc3f8807926b653b24cdc0151176038c17283d703fa0e944cd875d1cb1266e00a88bb01c60b941eb81fd01e60be44cd854306ba07ec10d921a93bb02f42b48f6c939708f4973499b859a1e4c30f86d3290e124c2818e411f362a8c6ff42f993960be417e8c7092eb149c5ab4969958254fc5e2493f94120c0c569489984ce0b3472c487797760bfc51b482f8ca60b2c17383d70eee259c0fe430b85960b9c1eb86530c7e0c2c96447f385fe32bc540475da6d2043c1ae81fa8c3f0c5c12c44dd94860c0c6064423840a0804521430b83fa0c5c0b5825880a30d540fe401585960b9c1eb825d00a21984329801527c64cec9e881ed03ca07cc124842307b21214ad8877d1dce528c143872709ba32f438a893d078a2004261884305020c2c096890d009a100c29e430b829e12e402980b906160abc82f905320b63e8482c85051ac50c2e30f830b0a0a4102284d2f70a110c2e57a861f0baa36c444888990f061fcca7a830b01723e72382d4ef22411ade15782bb164a0cbc829461fa07a0ac489144dd80a2194c21195b1002a4cec9f181e529463b9c3938287090a091407393d102fe198412e92f1257a26fc34c80c91bda0efc18e850109ba05744e38e41169237fc47981731f8504f61ff882f0faa04f41578d4d065a24e48d2413d8c3e21dc7ee9179027a459a30fcfcb228a04f48a644dd8c3e1adc15784dd234e137c8d544dd89ba13848d646b78d6e456c26f91608d6f137427091748c3f3f0c4f882af217242d2211c051084637ca159c2bd05662774890461d835602b435b82af1a9a46a22bec57d09be137492e82bd22c115f649f861f24d5108e02880152676091412484232a324f8c07382cb05ce25a47bc93450045108e028801526760914124863d13361f3a151ccc90aba332a10fcc6f0c3a2c72092c74b2a4e188438285ce802b014432982cb05ce0f5c2118771276e189431f87150e561c9c21381fd12ce049424283c125924a1c12480151002210c27b853c824b014432983d70ee24edc31f82cb05ce189409292c904924a1c00a85950e2a108c0fe896702d6109c393872b011a121427b82a2824b0f0c14f83af00a21dc49db863f0c4a0b2c173865307ae1c540fe89670846109c39380a5011a12140458ab5043e25d4145875d023604942be49e7801a279a4edc8430d9a173a4d8c2490b9d0a8e9a282a2812f025c4d849c98832180a4d8ccc71996149c58c4097812e14b42918cd088470a4c1468247048a09240288653136256c41f2833d0845271e4e3807288470f5c3be865305960b9c1e08423127926c61468245052601444d8839e938310a423f93789363092432994c70c4a266e32982cb05ce0f5c31f89c8854714fc17f82a3133628742978aa0933715948d8489f8416284a3ffc2b3218d1d3ea03874526bd1c2616582e70166195c4c2899a8be304242f8431b86360ef438485ce8daf4aec24646cfa10a41fc22790808c13452c21445f194ba02ca2bec12d09fa24a429e450d82524d82234c72303f910ce529910087634084816844b20490d1e09481cb09f50a8e50b8a930a622a3a130c4d709b2134c92b416b8d9e1b2c2e7405180a215f4130816b05460d1c47b870306971abc376434780a205ac15186050afa51241308a5a85470144149808b0afa098421988f72292464a029ce2b0e9d01462be83c502d609842be944907ce0e640598051050e0f5c17082e501ce1d1c02987030596022c48681f3292a0b9c15183c10ebe0aac09685bb0b864fdc36942a38afa51241cc80b31e76014414383d705c20b940738747059607cc173810307820aac2dd85c30da6109428b4053816626c417040518afa0f14146816b0c1206ac16b92c71e1a09242be839901663cec1f283e72892098416582e707ae1c0c0288401080609ac41889c1088e) (ReplayFast.packedGroup 6 0x547c47043bd88520ef40058015078a521c1298c51090e1204283914b08d256649ff82ef176214b45d74507843221da234c6f515a51016470825287e32eac1778bc6877b002c4f7828c8617063430b819a85fb084c0e640e7846a011438a872129ba0d8a00ac00b080a005407382fd051a0a4c0d582998e2a1c8414c42fd801629fc20280e721d2005417e8f4d042607e41854363862e164218cd14b1a4d0c2e005828d0356164438a8721062d0bf60058405002a039c53f83c707a61c0487482fd27810c0643c88b685fb002c14681ab0e4203e418b82bd9d060c82075c15f0319039e00a800b14fe10141468293053e013c07581c501cd03ae005840514fe0a34149829f046a011400a82fd06aa0e5c1a680b301d60f1c1288701077a0c640ca8199189a4b9c24084410092075c8b482af057a3d1217ec00b080a0a341498235008a0f1c380948704b60c5c3b7839e853f08d4022822900161c5439083170532096c466800d002e038410981b313d10a6611a804506aa0e5c05981fc81cf075c0b98796809f151415e8fc6802b002c53f8405009e1204243801501520a341498d33203a039c1aa839704a222dc2108e771215094638b846881cf002c53f804f09021014146901d1a66005496382932a12039c1e383b70f2e0e7c214876f130e05cc39685ad106101a669981e500d1013e0058a7f080a0274731950f054a16ec1da828d009e2a9c0c6c10d020a07ea075d54906022832073cd3321d23d341098069aa7a16ec2c8404f84b601a447840158016101431294791cb60a9c00b83b71b9a16c40848721051a0a4c0fe835504b5002e00a804f001603ac99d80e70ee20bf438a82cc81cf002c07593e301ce013c7bc81aa81d7013c0058015031a09441e280eb0166196c185839526d21f0c14f40eb809e00541e2800b04a2464c0d583f101d50946a0392b104321d3c059865b26225462027c04f06c6094432982fd2b6109461b1804f04a202cc1ca830a84a3013c1b183f1078a002c00a9407258228c414c80e704a204cc0d5859903ad0fc63ba800b07ae1c5439388af01660b8496081fd03ca0d549874363831a37cc0c6804f05fb194c16582e707ae0be631e87710c7e1c5416dc16b03f90b663a583b306c50636005801505960b9c45d85f1280d03ae3ba82d8809f013c0c680eb053d0b6638a8064853f002c00a81ab0ef61c5439392d900cb0f5c17092c100ca187a075c0150016013c07593be831b0054005804f01664b040f2887681d70f5c07192b104324bd4171868d001a06cc500404f8016005402788bb26764f8c03282590b6216ec0758777105e1c549db40eb8016005402788bb26764f8c03282590bfe16f42d883a300164cec16582e707ae27dc38a83f0809f002c00a82cb05ce0f5c071940725620b8c3a98745021202cc00680691286013c1e3852103663d32027c04f031a2802027d33d2ae5002e00a80eb05b2013c16d8507016656c426e800b016656c40478041008620c41e282510dbe0a62128c93f05f60bf450f400b81661094071821901120b9417c860926be1d040058aab2435002e12882cb05ce0f5c1d7829f076a057c00544dd802e279a16dc2d9078a0b6a15fd031057e445a16dc4dd002a03ac16c804f0b520b6c3bd93b70e06205c34a82cd0fe50b6e2d484dd009e0b6400a82da8b5313740278f0d01d60b6400a83d701c608644628489084e121c41885a919ce135c01e83ff1056218c3f883a12436181428186e102ea14da26ec7af01d70b6402784dd0a0e02ccad882d909ba03ac283c77b115e1c4437b40eb802a0b6407592f5009e3c349638283078a141a333d2fb0919141e49f866714621c0c1c4860507ca3b8c3ae44dd809e0b6400a80eb25ea0b6c3bd93b705960b9c78692c7050624fc28383bf26ae05cc41881c9281e226426e84210a5a44a44b986d6913310a43c987f3a88e1232283c015009e0b643bd93b71e1a0a0c49f829914621c0c09988170d5e20c4223872d09e2141c2d442db816656c452d83a10c0903ae16c890f01d60b6c37bc77b26220e5437b858e85b70b6c16c804f016656c43f980c90396503c50c47f3802a0b6c16c804f016656c433380eb05ca0be43048e59127e1d7629884dc8c130f9446142f9843a230c1f442db85b2086407580e3211602cc17288c307e903ae48782d9002a0f5c17c94470eba1fcc0f280eb05b626ec43b877b0c1207f243bc7751b551fce17c875d013a23fc16c475d85f20b6407186c98782522a17cc90f05b200541eb82d705f21b2400687750c3d1b7e0998a308d934b1436486de85f30f5c00a82d905ae086436f809d14760be236fc3bf036635040fd85bb1d310be600a93c485b30b640278df285b3005445d80e305b20be47a6804f0fe2005445d80e305b20be47a686df002a013c17c88bb01c60b647a684271e1a16a424092b3116e411c0e4827711aa482c1cd860485f3027400a88bb05b2030416582e704260f5c07181b303f6057c17c875d05f2005445d82d90182027416582e704260f5c07181b303f6057c48788e10ede187a3aec0151176038c172839b1d7d12c68aa84b121dd0be600a88bb05b2027406082cb05ce084c1eb80e3036607ec0af922f1d3216ec0e942d9802a22ec02782f905b21d743f8c76f01c612042138083256622dc39492d90dda)))) (q (q (ReplayFast.packedGroup 6 0x41a489882b523311a36111812909f919962dd841e8cb70004a0c910c8afb00042be462b8002360c76282c11c210eee1ea83ba8c3b2b04563838315a90eee0b383bb25a915f62be91de8c27000462746098d1e13f2126c24d0c09151672d85448c0b18f431f892b05b517c636281688b53261496c457d80022ae206cc00101b115160008e7d2906360a2a0c235008a1c544d745078bbe3402253c357073d024e8328093238111a61038a2e817702ec64944658c5611ea1f8cc0110d20efe25385168773057c1cd433b958e149c5f142ff87a20274aca8746857f2b9c52b8c52856707144e542b189fa328c0ae42af84c2442214fc5930b2a13f20ebc7590c81073e90792d48357259c3734131851601841458e370eae1e42084c6c51a4d040605f897081d718b42be40bb968a04cc5d2404f87820e7a00ac1231209002e385950c800300040058015018602ec02780eb257228d4212875b0eee56c424289830ea604241d4893519ae3afc96c868707ca145408082bf00c503ae02780bb002a030c09894c7021203aa098c1310002002c4db83c1009e0e6447b80bb002a0a2c0d58703243a0bc2098c001009e002c4db88f70261013e05d8015001602cc02792b92b6228d2027c0b30176013c0bdc7710ced013e000808b0176005400589b70a0e24941e283c10566075c1c4804f072624cc95e817b0ffe43ba0bdd2c5013a0efc1524131802a032205dc0150186002c39380bb257218fc31e817b0016005405d8a350782033c1e280c90e4e17c205dc7270e42000400580850176073c1cc81310dd20a2c361825a839f02ec39380150186002c53f863f0c7a05ee4b385408177000404287150e4e1c8400a80c3001602cc05d82ff07a20f141e081fd019e0a2c18b825b0d96032449e85a9124902ee059800104ba1c9c390801500160da417f83d1078a0f041c980cf0ebe013c33080c9084e11941578cbd0772175c30984d5112e225435b882d111e0ffc34f80bb0cfa40da027c00100e2002c28389250566075c14f8159009e0c3c88d880910061ed43fd880f02f60cec0e782b085ff005400582ff14fd0bbe0df8a2682030104a8f87ea802b0004005808d0106005424489b707a208641e281012116094c0858107057e231423483f1106204cc81f95b2820300040468489001626dc10c84250cca21da00ac4890e4e1cac00a84870002023400589b7078a0f0484580f9063e24241f8810b0a89005624480b30002023439080150e2a0f440fe8219020221da065c6170195005600589a48003005400087710cee02cc08482ef018603aa1d4c64d12f90bfe39f848507520bfa00ac0010c7a002c1778015146a18fc1e280c90e2a1c9c3be83d1018618144b3867303f918160058a3507820a9c2f8c3b92ab916a665e84650dba008a1dcc4650db632f200ac293000200543be82ef018618f431f8727077202cc1e0871500160f14395847f07ca0a3431e863f0efa0f440fe816b062e0d8c49e825b1002005c00c8dc713c516664358c42855f1c1415782bb20ad15f61db82a6853316549b04015851a08d40228293002a0bbc061800100161dc439387150c7e18f414c83170b9e096c00b9479197a244c39f86db08cb2bd415782bb20bd0ea6298869c802b0004005828d052608d402287710e2a0a6400a8317037e06cc2c842ff98660bfc83042ef89120002176c1e703f20442075c91312690056a43800100160a341498235008a1dc438a8299135d000600a83c50001013e0278a7505da30b2027c30305de2932000c015001603ac02780eb002a1dd41e882190016000450a83c101f6563484580b303561c540fe81018da2121c90d40eb802a0f0400580eb25720a34080947d29110ac615783a8853f292c14f4101801603ac95c80150eea075c1e082b300020f44146846505e21c9c38a831704b6124c46f883905620402075c00b0002005410c811101c203ac12983d1142a0f0407d8487035600541e08001001603e4395872718a20c7c1f885458a8a0bbc60689dd16b915165a589dd176103ae0058015000203aa29bd51524422cca283d55506060bbc50542b39f72554a0ebc1d705651196005828d05e206aa1dcc39900b10aceaa9955502662d9a14fca6d05da30920ebc30305de4a3209ec26b0296124c15940eb8432044407090e907a20a34149825b00d20f9c8828715062d000600a800b000203ac027c04f257104c63bd88ae81d7005400083d1009e04f409880bf018206cc075413d85ce233c177895e826300541fa823d290e121c00a8001009e422c059821907a20f9c09883c10cfe318490d4131926e0d4c0fe8617031a0ee447a404f87260a4a000c015277e00541e28015043204f402483d1290e08f4065861702d21084000877b0d8a1b9cacd85128003521c11e801504320f4409e80490196185c0b485030902121c04e89cb29ba03cc0058775078221dc9af825d051a0a7c2c88363009e075c2d886ff02e6101c00084b90f32218c29b85350eca04c46ec8b1316520b7c5a0413185de2b6456f8adb15ae2b9435c8130877b1054232413d802a0f4400583bd2572097414682932a1226e41cc83e507ce249495e850704b60c5c38a871102790ace00f80f0827b013c0eb802f19ce03246f692f1033a0efc18e857d056604f45a4925924ba1b6430e4507801a) (q (ReplayFast.packedGroup 6 0x27ae356828493cf1b1c4dc4973823e2de2316c77b0d8e25ca314c62d0c52261a4f1d2d90ef21bb491389dd8b1e0e6a4edc37f070a2c621bdc37b15d9274619c94fa9393438419c920487d709e41f549b98ede075c37349b78ede4684373839b07aa075a4d3d27d20f9217601f885c85b70f5416d49a58e5632524ced0352262113489a499ba77214f24c0c98118ce41d24c0c44b1301260e4ae844308821c1c4c3498188a641a248ecc9508fa371a47cc17f26ae4d2a47bc6f720d200dc89846f7807e1bda449c8930dd122be47b84d711e1224e04b806322f60e2c1b9851f1609148e2918b3b1689148e291920c8daf00e436b485d806e00ec81046a591e2111c35288f682c3146c28a81611679210e05491048dd31ba44218c9d06f22c623b3c0c3011e1d9c2e7484d909a27aa3fdc76f0ff5213626a84d123b51e365cb8b930a4e2aca1d5c3ab0f1a136490046b78d6e47723d8c923239e1b6c8e947aba0d200d486b46f7807240d235cc2372219075e2f3871903ad1ade8c28265226110c6218912c8c1316c4aa644dd80224daa15ac50109fa15bc25b4125891221ec15a812509ba1df4ad893b704811376244812508fe0ad49598427090a109443d84dd0eee4edc120867689bb0e9442e88ab071a22ba24ad0e122760cb48df43cb93aa1eaa171d1e123e6113483b4125856a18943398675091211fc9598427084a21ec061866128f2396c7ca84dd011e0044015804305c61b544d386b9109a1e1c0928987120a00041e582791c910f2e65c916f0c1212548c291310796435a304c5a50bea1bda171c4890ce621ec15a947909ba023c02180111f2a396c312867508fe4acc21380c305c6179c39287b10e021ad43ff867111250b8e2448427056a11fc959887b0ce651e426e808f00860b8c00083151c92248c4c4807285c71224339887b056a51e426e808f0086004472d86250cea109c242842501860e8473b86b706aa26a417181fc892b175c77283fe856b441415a84890186125431e89a6892b0ad4244842708fe21ec6e386730d7221341cd83d10eee1b5439383e5123a12540008cb90d1e45bc7248279007a182482583cb2069125647c81af0929247648288d10022202a426c7770912030ca6780610c3e24dc31089a90dcd1ae63bb8f1d0b1e1c344264609889a47cc7ad91b8856b0ad42428425123a1824133910510d219cc7b886b911cd24761d082b50d6d182624486088d6f12242128e77090a18260008053180202e43514315a392419c22691c485c7182429e42b5891211fc43d82b51b8e441215ac061299e0ad417181e507423b9c48e42b580c21adc18a877d2b620ad498781e52582095c4bec715062d0ad624486b72b621df4a6780c306aa0d343ac89a90002109c65f82b4862b12242128e77084e12141d280010046014c600916f017209ec81a42b58912109473b834300c2023c015938b084e121465c805301721a3c15a9065062a41da4b9c395141d25c68e6906708ae4712223c447129124ee000893a85a309f41684909841224224afc001180917f62fe92c28753193c1d4401583ea0052034c2d700d1255e000899c8477000411d47f1a9922602218c4e108610b1e00082c68587000416146918d221fc249fd571018524f62a384e30b66111400f85b5096924960458085011a030c01448e78c7e18f424480c30b9d0c5e11a8316862b0cc418a43038606239a3a3c3d10e8d1e8e311873685f70bec3d149098c922ba247fc309259d0ad685790c3056a406a1e5c5f5079523e630d811d092903c607881fa91ef44c48ef82c120d123c600090af21c60b0480d48df8082367c04742af899e0aba130c26121f1235686b9131065a46d2157c4d5055d15de27e85010aee12da466d1e122620ce486b48c391862c74637838517cd230e461838106fe2b42461caf907162f1245ec01704ad22ee5ff8be1071e2b2a457ce77180122661c48cce912b0e0c1c08b34843f087c44a8af906d62c1a44ac3750702317243bc44b2471065e0cb81fa9093049c0fd46e98dd22b2a421c38b06e62c0a0cac01f032a524241cc453247120c6a84828c905f24a428c45a98ee2260c33b864d0b51203e4078fab08963eca407c459089a4042304c6090a0109d613a917090131b148d0475b8c7e1dc449e892b10850166721875b00b20a2a3adce430ee21d6ca5f898313fa10bc4c24059846a01143b8863f0c7a26a402c4803871e555a400c39f049b1dc411a8045045209323ffc9db03f91afe3bb898284f304bc35f427392ce5662134c25f225e3f34134911084bf09e412f827504e63f823fdc96703561c340fe47f187660c7a3f5c0a708811fa647082568f8702fc06080288ecf01843c343dd8ece0f723dac04911791ebe0b586028f3308d412a8317808a0c5a3cbcc6117361d420b7c3d502de1e463f48c608ebb2e14867473f8aba15a45ac4197832e55fa382c01f1b8d1c0e00d89568def43048c28c3d231d1bd642486e68dd32f841ba8bcc86770cec5f34325864a281236fc48313a11b762b4856516a91b66603856316b507a60f4900685bf2ee45de8bc517560b7c5e146d7807a405a1c6c027071a0dfc1c38b20871b0e3403943bf82c20efa35cc6cd13910e361c8838d15e11ade3298cd68d471a8c81a469fa262478419791b48d3b0f4c0fd468f8002) (ReplayFast.packedGroup 6 0x17202fc01b003e008430d80890dda01761e2838d20ce01740e491cc8043022400d887b090e10942138021003e017c0d3818b149e04949c89343115e1c641668266831732e437683070a12062a0d3c05f0112006c43d8487084a39dc4c0853c83171bb429e405f8112006c213801f00be043c52786af024b1c9c1d6405f8112006c43d8481090e1094213801f024a0f54087805f0d8e26e415a410f8f621bb414f80728113069c00d8089003e029e1e2861a8113006c43d8487084a043c21380df003e04940d383d10112062c1d085850dc6099436f80a70b7d099621384250b7e0584047418ba116127c02fce770e4e017a044c1a707a2006c43d8487021e109c06f801f04ca0e843bd86e70d821b1433486df1172029c0c584b709fa0222132c01b084e069c1e8887b090e109473b908b04f6099443e427b869e1112132c10f11723b7c22241a7884e04941d2839b07aa1b1c04187291372023a044c5831929020e1d289d70735017622b84272389006e044804300ba043c0838083084a121c00d81a704ca0fd41c686ed0d5e054408d807d1125099602e8107021e022404184250036069c0218ea7044600a41158022834f010c1d0839b07a21dec11188c50fee0544362948d2b5a3b5c9cc401b80ba121c21280830112010c087810707aa39dc1118151005212e400d89588113109c19282650112069c02e827b272222ba13dc32504f609940d3805d07360f4418a4325834e260413d81a700ba0f5413283158902260c2df42e39d3e170c58a427b84ca069c36a805d021e041c04192d9244e1bb44eb839b07a21dec0fe86c10d8a0c941f586a484cf0e6c35391a104ce1b0caaf82e284cb099404481a700ba049424384811b8e27642c29391062a28148b7899d04f61a8a18ac6e906291616371839b07a226e2132c089034e01740928083090e120496c92270dda371c384839b07a21dec4dc89f10d8a09940314539a1c2481419891be89bb436434591ea85c7267418a8e4906660caa044c1a700ba043c083808901061abc25c84fd0dda53640948029045a006c1f58952834f109c0d3805d084a121c1718727093e0e841fa86b6893f39dc29e42e380ba121c21281a7197214f473b8509060d069e0d3805d084e12041714127824e048c34e831e88cb0e3475342e38e4e16fc04785750881069e21381a6853f200c89790d50672474a0d3c1a7074213f43d892f707d601ca113c54b096d069e1ea805d021e041c27e81290112020c2128487005239dc0d3405d8186137402e83d1044e186c10a81af093d089e02e8427044e0a7c17184650ef616fc04785392306210a29cc70f059911961d0877507824c3c38881e5059a3a0488243ad87420eb21f6c02706de2f4a1d6c093273a0eb41948327215d0eb603986e11e190c1e1d087b100e62ffc4ed90d523a60cc48d942e3884e0a7c113805d09ba0b8c18386d50d490c1e1e882e30ef62722171c3a10f6201cc40183eb063a0ebc011429f8e4e089c02e83d1084a109c26e812500e232e414f877b244e1b9c4e482cd0d821b14171815d177e316452f8c83040e09941839183182d0b8e5318500853f0e8417187b100e614241f54227853e109473b805d1e3a089c9c4853c844f0a7c1d684251cee017478e8427044e11f4a07856f088216fa113c425084e1374092805f98021f2448c8ce71242181c02f846d1ec5017e25c87ab0126235411383ed00be0ffc272882710a611943408585110e18d48f44465a26e0cb486e444587d6246214fc427075a109473b805d1e3a0a7c29e847d056b16fc9599104853f0eb42128e7700ba109c1e884dd024a1404222877f056a15bc14f8b650b7d111624687370b7d0eb639383ac887703e435a43ad884a39dc02e8f1d084e0b8e1d6853d08fa371c72482e3133a27448b743ad8f463f1472482e314362672047c05f20d20eb48ed405f80be115422b907480bf47fc22c907080bb049429c89a5088a4eac26e861b296e123421284270696010c047805d00be137430d93ab2716030c1cd94d90d8e54b421d86b10d5225543b38465130d10ee03e85ed25b21b9c3c3847b24f213dc34984b7087655f2222c539134a111421386e5130222be9ce88af0dd1260675f93430e111b9629c89a5088a0d2a236c3af2209111629c89a507361b1c1ea8125130211141cd83d508fa260c4f14445891a11b469386e50c4e111497c935722091cde39b84fd0b8610ec25b49818a72109c2dfc9810b7d269621383a50d6f0e349ce46a39012018a1b6c38506fe0db458045578c86229229cc425084e1adc29c8aad024a109c21286b70d4614e67b585390c460e941c691c520ce471c37b87c108ae473474f87250aae472c8e983ff0a0a19eca9746b7884e2692351c39b0d8e26da132c6a30d6e45bc4ce844d04c9287e26784d721bd286e19c8918941f259496c4a0da6822b4a505c62303e128168e284d721a9280689790d5065a46ca4fed0b10a01276636383d51371272696c890507d5189e31389d89243248489d4989a4c6151c9bf47ab8f5600f401c901a919708bc8574803931242bc19a90e48d170ce4899461d939244ea21ac68b206610d214dc29b23650e361c6861d1006232c5f549f7a5b227d6384839a93e71c4491349f18b1e187a132c265230d0cbe89a91b9065e47ca4f7c1210c35))) (q (ReplayFast.packedGroup 6 0x13e23d1c77f08f5197e32f81fc8eff03a44d647798eb23f8c0fe4767805a374236cc73f0db1180e3a286028ecb3e347474705895e4d8438292908e9f19240a245e19d4a17849d74737801e35f232fc3170cbd1c6650b8a79152229a44848a508e1f15948d140db97322e0c51680db17151bbe0af83668dd31bfc91a46e59236178c2ec925a8da731ac641931f18e91ade00c8cb48b9b16549b145c98b921732358c55d18fd0ec65ca83b08d4b1d0c35246a9a5a214f22e6c5cd24ae12f493345618ac215ac5d046a58e961d4c3ff46a38aca1584647469d95121232345c0b701f919be18f93670ebd11be48d87d6824f049c19041978c4611bc0cb466984aa0c5c3808235008a09541298405062e005c00c88f48cb74cdc807845b1f4d18d65cb80b5151d0dde0e4938486e30dc41bb838306d632aa1b8c377193a0dc46674607802e3e521bbc07318d60ddc62c458591563a9a050c0a1116510f608f867e85df2cd458c838315e5031e063801705dd02ae21e80aa86fb2d7c1be8b4e8b07161430385831639181e1c4838119b90cae195860708ae116491f4607a10a1154840459b8e020f1a2c2c07318de0e3c57c458387062d1a1b6c58306da115443b4583a46648fc224923a8a47080450e4497841e081450344658522009a1fdc6ab0d66173a1b6d231089e48b2195d2332462116c83e42f3a44a291a136cbeb05e62ed2044c36d011109a6039849704d1066e039852b0a5e2be20c0c0190335009e0138aad04d9009e013826d0dda07a41f489310656060404489328303121c735818101910cae013826d0ef21bbc75f8931090e0004214847d22961e4c006801700321fc406388430b7d0226044832a86f302f405c8a2c84db00041bc83fb004e11940f485230046121c639872707761ec41368fa28a47189424281f088cb009c1f4846507f610a423e872b0ee61c54393859f0f9621340f08971192a2474747801702aa107c25181e911750de61fd800103d224cc78686e106f1144622491f087f7009c1f9c48713790fb618b87e884ff1444286426d82f22b52134c3f300e503be32e934b01de4b5a12fc26d04d2097c13f43bb817a2b121c3cd4d1f910de656a817905b10dce55f8ad1136a2b2219fc1fd0f961b4a14ec29d0851066e00b819b11c10b667fb8fc905823e8a0e7c82b0db62442092c22324e1009e00081cf06e60cfc1c6802705b20de41c38125161e24621bccc0112d22c3c1f642d98a461ec2013c373004e0b6219fc373039e1224013847f05b207a40008a0915a22b241078765017252cc3d2887f103e166c98185690c6a2b1a0fbc22f03ed0b660f48ad4804f073c1b9833f071a009c1e8877d180225a41f686d1161e059c96892d50ca64ca416c81fc867f07a41bc85310002073c2448a430172073c244833e86f307a41b981cf0912291c00080b9067f4d1c95e9066861b18ec8e841cf83d2073a14ec481083d073e0008373180221a44b4830d071a0fb41fd8a89161e4b540e78e7727c2558c506832308120eec2c28ad515922824370829c861b0dcc4b488691802160c5448b0f25aa073c73b93e12ac60c8c204830d06f2283419f8ac715920844477433f8002181a186cc0125aa0c341dd833f141a1da42c28ac9159e2824323820f01ae39a42af8635878a2a922c2c769041614c45fa8c0b148e191c06b8e690abe0f145af433f981e0cfc56843bb8432038c1dd874e867f30345f886470ec600045218a7b1aa2212c42888470ffa1ea444e93590cde05cc36d833e8b070dcc4348c010002160c2c28a0d0c0e2b5456383dd042220844408a9d11462a94a048ace8c0f21a4600820b0a622fac981882111022a744518b5f2812302a2c2c96910d230040008c0f15a230345f38bcf0ec60f7440e8821100a1efc88d830f17b21c041e18b5b047606246038559094606642a945838b060dcc2c28a0d078a181c55289570ad2191c9fe8ac909022822303c373141a25a4434853116be04cc31d85690e4e2b722c2c58306e625a45688c0d078a2d6c099863b017a1c9c87789cb2109160e00087b106e6160c3038a0d12d221a4600800117a62fac2c2930328122064605880d28be0f0c5ee460786e600043d88c0e8b070dcc4b480010b0628341e287b10b0b2b545af820b0ad24cc498b81888b07303c5688bcf078a2d6c09981ff07822f641878183124e446a1fdcc0f07122b421f6c3ed15aa0dc456143ed87120fb21bccad1181a2f9c5f8820911dd0dce37681a783d20fea044c089034d0db61b6837915e20dcc576437987160de462b45238efa194c393867688674b443c985150a2e17fc74c43fba3421abc3628062879b02d467d42af862a0c8a130c90525ee047c27d414da206053426983cc837b0abc13041b1808606f40d8880a876323ec5cb43ad8e321c3416d4391817a0b1a1c2cb1b0a4a2c820dbc1c3036e07ea113c501044e13f218dc1c52af10c1e32d918c8037006c08583068323064418d437b837e06cc0fd432586464d9c33f431582462122183c8df00350b36111815084f72c2c7a042678d8e1b9a132c527187d069e561836b158d062e93e83fb134e112483f412587220dea044c3851795017e1d8843308a61164878405d8a4633fa010cc9315f6149c645401b8002006c00f800f0042054402f86af0036007c010861b0112) (q (ReplayFast.packedGroup 6 0x22ec09e84250205029e03780ab084a1cac73b83bf0a02029c1cf41978f8244c42ec91dc827b01cc0a286db0279051689d8d4d23b904f68f08d4d227d040e07e83eb0e6e534c49640fd9cee1422067c2dd08ae325a055c727077a01bc1438085011602ac1cb8399019e10944898787244e03f423e8c7307e6053c39586a303ce325207ec06f077a02ac12e8287010a022c1cb8399019e109448987870daa01c4319872b020603f42e494d3037903f63728369216e231404b805d028a3c1c3228821103e1e9c44d866b0c22225c246882d288e11bc07e871882070004426952315e5033e21289130f0e1dbc06195990d5e1d5c39584f70a0222cc29289ef02d22eb40dd81972ae902ae0678c73019202ac4e880f908fa1cac38a86a313b1033e29e80ab80de030c09e80ab18e615ec30480f901920004067955f1929033e48887ac81571c9c1de806f027a1094045808501861eb439592bd09ee22cc4f7810313f60f0c24688f90efe03e406780ab0a4904f60378425077a022c14380c30ce611fc302839f0e4e04f2302c63f0c7a1ebc302413d8c7a0f441e283c125921cac1f2813c85030004140443b8bce10ea351c7050ec917361229446894b3eec4a98ff888630fac21842c78d460a0663588bf190101be3938905077a01bc1cc876f1a4e4b6421494d70d8a1cac2528281216e17340f34281877a01bc214872b094a349c36286c3073218cc1b4828d10f61ea44728281052a025c48b83db13260b1a295c6231929129669386c50d86244c292828d10f6239414080a527e1079e0de90b680df241439583bd0e421c543f9806f152e167c1cf81e70da221243d5406f8fe601bc48283690e160e7c2528a890a551c2e48283bd07260f4438a87210e151fce48287150e4201bc39587f308fa2a5c9f480f90e0a03242e48765216e32523f9c06f0a791b4e1f586d2867f49dc1f5406f920a1cac1de833f00de11f47718773073e03e40f081e7042e140438a942b1b8e39ec2928e770da221243bc406f867e0e7c1ea8905077a12340378a8912c20a341aa8a20894b241453f83bd0fe60e7a19fc9050e560ef41c983c50d2a0f043ba80c90e2a000428084f728b6227c252839307a20cfa44fc91913c6014a295c6330a550cc680d907706624192107c20f113d24161de80c30c7a18fc339828d08521dc448f84291382542c3ff43d387a62412455d0df237a0cc49004387870e3fba218c4312262435c72a91b488633534218913e8aa321e42a847878ce61e1c47343bd8e4e0ef43b78d2704ce1b141cd89ff0e56503c00d88ab00c527fe1de8d270d861dbc133839b0d8a1cac28088b3078a4af4249861b25fa27624fdc1af0295178633d85e093f30b6c1d049f1a13e3ebc13e9042877b0e9439383bc8e1703e419f443f8c464acc21f8dc70e1606521deca97003627c439583bd257a0f141e0942b1f2a10a483d848d02fe4ae464a43bd93e21cac54b801b0a0210a41de853c93e30e841e880c30ce60be24f4c3eb033510c66a68431215d278e05c82dc93b3000464a475993fe2aba32fc7590cbd05ae0b5839e93a3121429e49c9865e114416e413d827a14024e3c5870b161634676427584ea404a4e2c293051602144dcc31704b526de21382928c071d0c301499d933a01ca4dac79b001201ea302c3d50c0923ee31e89308b8b13042e2462ba9be23ea0c8c0250321106636684188a8b1514315406983da01a235fc5c10d7d250611689409353030c24489fa8617043418540d38b1a034a207c20117910fbe1f7840e8c0b1dc43024931845226a2387c22913d10a8e38782a2915f14b450447339eba0a42295d559115e191c4988733165614ac5934931964633942988ce886fb0df455241498292051c014433f885212342388415067d1ac6498918e892f082c24b46a38d461ac464049ad874a009a163d403058d066e0cd89f88fe709143f9490d921a250c960424b974e158c68c4163803607a2037c0850496058c037455d8ad215745d149a7a5aa24624d2c743156d26765b5838f15510c5618a831c8833106428a4983840202dc9c34981863e25a61ea83510eb125662ae856916dd254e19c8fc88d231a4446883629263430419c910c924f108473b44cda3ea437c26692008f47030c21087a3091924869509072923b10844e2491b8fb216f465a4483837606bc24146e58dca246c8b085d522b924464f784f692130d441d981fc87a70f4c18e482f9d3a4f0c41748afaab222bc29f48fb818635bc4bd48f5811a006a46fc287003523563b993ec918b2334945869e8a4b13dc45984b6857f0afc530852515d522ee4269459197117362e685c89173146429e48b394aa1402457c91711491bde37b85e091574f1462848a39736314244ec28304ee3f5a449c9c702b920c687485908d1b0e4c41845778d1a15da292c5250a622b8a443cb5f016e291a440c28304ee3f3a43fc17f1b764d2a43ec22b0492289243dc28d072e542243bd13123ba09f47f748139906204c6354851869a3a2a2b0d2e702372a6408d811d03190ec65ca85610761212e1aa839e81e323841a980f090930914146480d98a2018a405c2350089200e25d91d88fef2e6c21447e9921a4b023ebd13923fa09f47f940a38146371a08fc73702a2057c08f83668f571de421447a988fa3d723d2d27f25ee) (ReplayFast.packedGroup 6 0x42841f383a12386006c437829c82a3006c075821907a2051c4a6832f022103ae18082190ef60544023804307a243a450a8dfd25ea0034292914b01d64412292c043009610a2180c3c502a20c041e88043008e43a410c8a151bfa4bd42438047029e0e8402181110096149427387190cbf4b4460045258086012c023800f001a22dc057844327c216ec14e430182a20f141e88043008e43a410c8a151bfa012c00794af00d2053c27684f30601054602183d102a252bc393806882a305441e283a1029e003c021804725ea0f448748219142a37f4025801109121dd41e087270e2a1cac19283ed18c20d9c3658dc727e214920a8c4890096010c02383c507a243a410c8a151bfa00343bd814f0d5e4e643da4013802600940a84625a20a11b43c0831c8bf3139ca69459190ba1b5a28fcc9307022d121d4cd8d08ae3be2179c48907520bcc52343a98912121480142f38912121452182f3147e030c3bb86bf0cee19344bf88af14790bce17984890eee19dc061848514860ea428f8a3c85e7122428182f28abb04a459e45218ade128c4cc859f0e96510a283c1fd06a21d7a23bc5950ffe12da20ec41d0a35032e0658ff484ab0d5412a443fa06a3e8c13e9072834708040d14437942a044407180fa88331e4c20281eb00f90e1e1aa8704867f03844d14051a88e1974028419180923ff2065c17321c101b6244801500d2032c1cb832f03221824109806c83230054065806909121824a5783c7072e03e494581910e424e6424987c0832312240f8804b0bd218940c8814a865f07142b040cb819601a400a82a58392039e913937480f301e49ad87ee81970054034814f092652bc1e3876f0e024e6439684f11a4e1b0c14e40a9829214f2034c33f091201a430480a904320e4c06540a9873e01a424487150e422124073828c80d30054034814f04260cfc6c7873707860a948824069867e28548748015051a08a40348521070e3d32034c28d067e0054a15885b0832312c197806910920d540548251116d01a61cf806925e50cbea15828d1896265c02584f10a9e4eb49c28dbb0e8e0e7c424832e88330cfc88243b7a0ee11648f0438781be0522197c489124e2464485832e868f07f41aa89ae865f0b749fa8451065d01b66c7806c867f0acc00a43198db633da0b4c41b0fd503360668670828b3f640b990ba81d703ac46b81fc819b17e4066412789c6101a065d2f500d9005600a8489051a049c39087150196039e1aa84810cbd032e00a84890c1203e439580cb21d20bf414681270632164400b8019043251e43ec88c88197049c00a84890e5609740798105021a0a34390871501ce2a9c1c9839706aa0dec0658a210ef2563c00080490ba2498c19f814481cf0c6400680e6824f049c0718f4d25ea0054244921903e2212439580f9078e120421f89d8824f0a341238015091248640f8884901c61cac319825d06d2043407c8127068e05a4a5785010002498c369416981c6122408680f9024e48640f8800107d605a21a3c17f0cba02947278a21031a0f041e1839f047a17c218cc0f504b617fc510406d90620a3200ac01500da086434680e30726528c12e842102d210dc1e0831482d3000465c813c802b01b41c98219051a0054088806922090056036839304320a3412e80f307ce0edc00a86e50d2210dc1c34015890e0414114804929ba0c640c688e10b2217ec1b184070bfe005440a83470f8605a420c948d09c610dc284893a876f0edc214443780020faa1c3c001070d0ede1468247020a01b41c9821929460124a6e818d090e0edc07e8944876f08a41db81010f860d1c29e43b7809208f47fe81690ea6000428a83eb0336138c69a43a789f614f21c3ccb9028b05141c38c551a9a11dc8ea4347868e08f218cc5b10bda4b4c2c842f1886e44da036c48700d90a863a6890f280d01b6146848105e201b4210831905420a3412e839f154e00040c6833f0f0e04f2178c48105420434082828d04520da4214804929ba06344708aa7073e489c96c82f1280e39b47fe92b30f5200a40e58129282a13ec00083eb07560b1a178caa7051a1dbc1b142a1851a0a8493b82f101c63d341e383af25b2501a178c28d054211b442842a1a1d20a341b4855d05e2038c6c78f4d04360f1c46483b705424dd443e85590bda1004140c001088e23c41f584d905010bc62ae8397051a00042839105088e23c417883a71e0a024a2aec28d00020cfc0398f0d0db6111a125c55d04951fae4948a388ccb1224ab0457781c203943329004814f14044ef89290aed017e053817300bd1f0624484810f6b10a4304841e8f5f189c80247ad800216fa3d5d39b0c211ea61d783148f0f32e43da83aa8e33228c21440a7901e029a081c10310ed1c2e088808f0147028c64a47078dfe4a42382d01d03f917762ee93248d4752848e8924104ee45522a6c54d0fd519161fa83c68c0b1754a744275913a09d2283c507227a174c89d450992b214222a7d4bd26ae0aac383854e8b930f4487492f50809148e32489568a132dc42b18c8e841f245c10743bd922e0ef41038a7c88df477c6a6913c87e707fc29142b594de0ad452c43bd922e083c58e42b5846e291a0f3c0010569040e440900c8157115422590fe814f403c80584531f4d01be39380ab0212000405583bd00de022c12e80c3014e))))) (q (q (q (ReplayFast.packedGroup 6 0x10721dec3fd0b21083e1de8597041d0f5610283f281e30f5407845e7aaf220ba08fc68d0525004e009811e8203084c0804595927e24322c2c5c313010eb62f383ac8acf08142b480bd2aa24cc210dc21b11d11446357937488cf1bfc53541a381ae061421681a30f6e211c43384670e722282285d24d0912030c3b8872d0d5625da284c1ff0402080c509406d80da0e6a059c0b3021d13e646f9446898739d42a385c3015e12d4733812888ef00546e643d18d7e50f20fad30712f1031e00090e4810b0104ab3407f88d61a62034c48900d201bc31e87710186021403f870d07f60c5c13f407f8e5601fa042c47f091201bc061842908ca1ccc33986012a161d6a03fc48900d201bc31f863d0ee2030c27b8293051619cc0428235049a01142a08595136101a64db807f21b612142b384f50ce611fc21390fb0eca18f424480c30c7e08d40228771049a09846e9827300d212e412e800107a207d400089c90a1101fe87d84770c7e18f43b88489018619cc498807f12fa173a03fc5950e5613ea034c0c700d21224064858100fe11de022823521f5031e33984890192031c03781c5091203242c088d31bda18fc31e87710186140490f84f907f6130c23b40c7818e18fc31e848901861a9451040c78092122406480c305f2031a261c7710912030c37f8bad062e25ec23243d78002151426183ea87a3325c8fa907124023fcc3b39138836b00a403589291cbe06d215ac4550a2109be54f8d0484db133c40141ef838e272a034c1ef07a209b40348045046a0a2a136c1ef0a1609bc3a48489008a0f543ab83d707a21b9ca8382b504da1612369d43d00dd07be1ea927f1cc607bc1e881c5119112ce000894720e20b048ff43ed84e24aac12142ed81fa12ca135ca8f276a29e2040c08111ea1afc17686ca81031a8435f88f5002a09aca6c848911ea121c35f872b0c82563c311848127e21c8438a808107ca0f0497a83ed0a0e314400082df004a0faa35fc72b11ea122439086bf0bd2100c505958f29ba03e49f882b30772020427d83d1078a2884036823d22ae12da365c06d05251afe39582b30a011ade04683a487470d5449b82550746521c97a46a191ea009a347c68f2a6a2d32347c133111909563a58743062e0952342c74306a20f4a331c6210df5158636386ea827f05cc26b813e871f29cc29e42ef85de0e3c44a8898871f01cc1c78c6a855b250c156451b8d520e7a1f1c91707c510c635389768753030c00880191bda0aa2191cded06450a762dd85b328622642055d0f7015643d422790f0851f498c218418794be305c63f8c83030e318a13fc28b003509ae176806c83eb0f141cf416393c21cb2026c25d02c500562f4804d00de00520dac51b0a2e1d0c3a585550ea9041e13f81fa81ef080405a80f6802b179c00a8107029e04f6000810e820f179c2f4872b0a0222cc00a861b0cbd03ae05e8b86811b01b4405828c809b1cac026408787a203ac135408180d201b437a83a4809b01341fa804d04320f4400a85e90bce16c4040922725b252bc3bd81fd00361b1419f829c810301342f385e9002a0f4410c940f01020e4c00d85b100021204214833f083e0f048b592d126524bd42b0850113d102061d0808d00d901362f383b9009a01a61ea94d7073d013647a83b90c7e179c03683a513ce0e6a00ac1f5036a0f1409e82130bd2179c2dc806900fe073438a8087009a0aa4040801513ee0e92040c027274a0a3a034c1f5027a16e434781f5036a0f1409e82130bce1c841d486630102099c1d2808d00d102061cf839b1a4e1b140368081020e1a82331c13d077323d432f43a98bd2179c1ea866329ae4d141cf83a883eb04f405f8d97027a042c32f80c1036a0f142f485e70b7201fc00a94dd017e03041dc818c836b04f42f485e70b7216c4639858103ea02b40e381b50216030405f8091031a197c494806d206620320fac13d0b6607d4071953d11b507d62bc813d0b021adc9a785e718e616d49b981f504261a1408841f58eae07d4a6b88b88d6f04f410985b903da021c088468fa1d2021e043801a827b17a4037865f0bce18fc63983c30e5612342f485b50b66109400d80010dda0974426813d11f2043c15381c51b12033c34746918b6a16c435b87d88cbf0a4c01345f9a5ee52f4a3445f1846a011411489ea8aa3163c2f84125838e04920a1c67d022a050a292c39900b10cbe1ca8b0e8603229441087a7109e539407f41518036009a08ec6230fc9034e01281c9038a034c08e814702a2503c29e4151803608641ca85c918a1047600d8219038a044401280eb0239034e00d8219038a044407080df25ea285401280eb01a60476467894c81a72504090811c804b03ac10c801b0566044450a92f501be03844a080d30242009408ec797228d034e1e2814a804b034c2cb8c01004a034c2cb811d02a2018a08ec01b04320acc08880e5024243a406f830101a6154407580e11282053c19784f5023a1cfc00080bd192e2d32197c6af1165047639f800120e1034e180940f060203ac10c83d115a20cbc6078395179e05641e2814b04d62d6c08e812101c603940ff8bb117e20f040aa8bd9180e2f5c37c80d2865f03ac36a83a1078a1b5410c83d1029609ac9d6812101c61e5c600430181d6121c2fc8301072a197a180c0eb0392052ca2c849309e2) (q (ReplayFast.packedGroup 6 0x1b141238d2686bf0dfc1c58af2852308441048b30848f1a9c3568943004e05de4f986d681a7001417380d3048e05dc47a95810522195c12483d9130a2f42166c1011e990a4612482910dc617c2148c2451c0905060a08b0306d62bca123c8f50d9505a6046829082830e041ba8c5881a71224622800515c208244778481187100160698005182e05a410c8b19048e0fd43ba83c507820e4c5b18c2902823084000835e848f05a41e2814e81a700140b48baf009a091c069814e848f00145d785ef048e01341d0834d188e1224622860b182e000424a424782d20f140b494af000a305c58c8b630266053c5d78001119500160b4821901c6031c00282470432038ca57801b02221dec1509311054745fca6e82798d4a187a123c21901c652bc00d81110ef60a84988800d0c3e1b22063c2cd0086011c088400582d22c6400280c70d2e23d41e280010912270c1e0877507ea038c10c8111067e0234150948b047a0e8c48d81fd04f2190c5b68957090e3202063c8f5078a0f041fa80e3043204440638001011a222434740c7a8621c9c6a081730c250016071821911ea044424083f50eea0f041e2948b000a031ca1887290e4e4c4c44180aa800b038c088823d067e0a8434b808d07420e8c21a891b06865374000804907d6434c86b867d000905a61738c3102d214fc6398001091233345c1814f1b9614fc31d821b1992158c871872b21bd05a60b48b83078e121c66587010ede091c0fe86c5012d091e2448ccd0c86255a0b4c169090e332a0b4c21301c623d42cd82a31b1e030405f8101048e05a22cdc597012d0a8e2448ccd01c618ec47a8b190416165c10980010902009c660839b0c8e059c33681fb031e0a8a266cd7300ae53da262c4cd0e0a437426280c68537166c39642339fda44bc8e980310bc6374411991cb0fa24bdc447829a81a3341c01880d08e0b133426384df23f51bee52f8c8318d60d9463a44c397da2ff45f083651479011602284c280db01140364145808a0512053c045014d045602281148237011408d4141808a05020dac04503690b3602282cc8d9701143654125808a0492241c0450905041e0228106814301140504507808a141a20cc04508311576022855c80a301140284437808a10da1c3c045070d0d1e0228346862b011418a46f9808a242217cc04505f110f6022843c8533011414c42af808a0aba130c04504c106c602281b0830301140c041b7808a06da080c045020118a602286288a1b01142864325808a0c921bdc04506f5189e02286268deb01143ad46eb808a2882372c0450ff51b7e02286de84a30114128430b808a0c2a0c6c04503190d8e02283628c3f011430f46d7808a261a366c04511f51ae602289308d4b0114470406b808a01aa349c0450f951a46022875e8d1b011438f40fb808a03ea33fc0450cfd185e02286168b2701142c94685808a37f2094c045025110be022842e850b01141424223808a088a0fec04503f907ee02281fa8cdf1ecc251908e8c8b011424480c325be10bc1fd41d7808a075a180c20d0612191c06b83011229186e4a1940682e33fdc0b890e2825b04b42aa92a88c3301144d545ef84ba006c62845dfaa124b449bc45a79082501a2cac0150c81151605a8b5c87df158c3b043ed8bea0fb202dc05b07dd14ee2ef85d924050c1e000830685ef0a4c146811f13662322167c2f701aa0b3a284c32125ee006403b896089ef194c99f4493842a0e6a0aec68f02ba1046552813b1581032e19c80ca8123141420840458122011411a8493084e0a34a6c44e38a1228a43ac40918a8a02b40484493808a08d413f8045046a119202ac0550066175c2fa87aa8123201c04844119bc653ca202c61b0e6e072427b43cb8d26169a1dfc4e92add0cde2448ad285e70bcc52242e384e2231a0e0c46b2625029e0e0809f0a8e39d426180af0b86029a03cc05700f108be30c83ee828b0d4c202414189120c74468866f024637f2043c645078e2dfc588800104320e54a578c6519362f641178133215e021c24980e304a61ae4615412780363eea08bc93d09c6101c007801105c500be3198f0d0d0a112c017800123b9032e01d893929e226d43e9402f828239ac0178001240900be2138145084200bc26c8141024e000431d92f10912032c8fb84e3166500be01781170a0a00048f3411789b20ce42ef81170cf6127442988a70d1905160a0812700024382093c049024d0506342844f000247f2017c685089e45c4342844b22ba00bc2138fd8805f1a142299045009200bc093c4f1100e071c08d8152805f1a1401790ba822b3dc428a92d1125a145c1df87430e96026c04e81e30b2a0d8a017c02f0842458a03bd1bb1b0100be22990451cd601dc8bc85d1081200bc8b684e3022a19f4176914c822b45e426c840905da52148a681151e8e2302017d17909b200bc08b867b0282390419b915300e2051428289d5093a1e5442a8c131066097429d8691222901de017807108a641140248e6b080e049c21084b922da45e48b181450a0a050408b867b00ae275424e8e41066e1e5442a9153182601dc41981cb04ba03cc29d841129be44542f78cb48283045c01781730a0a0f2c0a0468d897e3bea342c00123dd180677989cc855b08ac15641f983f21eba233c77308cd16463a98684883b0e5c00d43f38d9a) (ReplayFast.packedGroup 6 0x2c42758494837b123c25f82b883471084053412f99623cf2058c0a7084e162c6ac8f6f29ea108479b40a781ee029c0979577016204be09780a7012a0a440de81a306fe11541c584491ebd0dfe0538291037a04bc0d18047012a3e1422595671ea9068e0538291034603dc27080951bea11547004291825e029c0d585890b0e364c78d829110e655142b64291812a3c9c0538f1b089e3c3c0d58d93025e0e2c3c180951e4e029c78d844f1e1e068c2c685890b0e055c784846b0a0233942338ce2834704bc05381ab012a068c6c98f271e36352422780851e1d068e07b84d5034604bc053809506fe3e146af82911bea112c7aa838b838a2042148c0a701ee00f42128f3d05223dfa1bfc09501ee1154722803f0991068e05381bc825f029c097837f034602541c541a3835623d4691412f825e029c0d581a31b26377c086810504464b820d1c4db01ee135401980f7034611547bf44db8066025407b8f8509b613260d18f8e8717042c1c541bd835602546d984551b4d04be09780a70b1a161c0de8501092b121c2408ce48717357c22a8d6a86ff06ac6c9810b1a910d1604f809d06fd029e053826483df38040a5c44b1bd1029e053849503de052c0e3c033007a34a20a5c0f709aa068c752882b10c60e2c69480f709aa00f40d18d64823716342c585870a6a217c431878310560d12053c4950082029c0e3811b0295029e05380f709aa10946f295111bf5029e07b84d5092a042c0618041012a04bc01e84c903463e3c7b7844b1eb2029c3154495835612546c944e189c2162c2c3953b1dd912560d58d79035603dc01f84d5034636b221cc58d0b0e271c2518ce4886b16342c585f68747114c22c8f0e857316342c582b9106e0e8c21a8f428747162c2c386db1cf214cca948f368573162c2c3878910c654dc29986db1edd06c61418eac835706ac04a80f703623c9c21084271e923e3c6b58e790baa1b6c3c188910fde09f472241b1835603dc2c6858b03620ae479084271e86359402b840d106e1e2443184531eb20e2c1d184b9097e1344ac98f6f127a3dfa1d1d5371ede045c22d8f7e8717162c2c38dfb2b2e541215cc4211e4106c60d884210356114c78794d105723a1a0d8c0f703561b6c2c5858703623c241c5853310be214c22995371e623cdc08b845b1e790e2e07b84bf09a23cdc79e811708a63cc20d8c6db0bb6162c2c38e790be620dc3c18863112214cc22986110972136425f84d104ba0e2c21388f51bbe3c6c0d8936c871710a41c5827d1ab2265c694438b9c5a38e408b8e32835703dc01c81ab012a11647c740b189aa03da04ac0b1069202541afc6230b2a0c662c68587091211fc24280b9150d025604a835f089a115c3958f54835713540d140958bd202c407b858d0b0e108404a838b0c46282c00086610cea11fc2428ec1135206ac18c4095884216342c4858b0b0e0e8c6cc8f43012a1b6c24a853310be218441e88a9087216ac3024495897213647958de48747109c2c6858b074639e421ac40d00ae35921d1c837106a1e0c431883f1122556c1d183db80023b021d1c5f30baa17a42c585870db614cc30684b909b219847958dcd1b910e2e2c585871eb23cc436d8e79106e218c29984b909b23cac6f4437f9d0e556c787435f8162364c07b858d1e421b6c1af848708fa31cc03786ed017a2e421afc58706be01bc37680b915410d7e2c685870902271c0848cf6869300046c2434596861032162c6732b1d068e2c5858703450a4675281cfa5ba39e20d1c1cf1d4902c60d18699090202c20d1c0b107a2068c132c0011d59068e05880f70b1a16242c3848709021afc6788ce500022eb4270823f1b9d02c60008265019231cc0d18bad0af202c4ab380851d763ab403780471a7a3b04827829f052109962428489019211fc132429191b2384a132c58d0b12161c34c8bad19e1068e39e858903aa077439a858715360c0c68b41578b1a162ca4b40f780023b2a02dc00115c2016c07b8c310702305a07bcae100b6305c1e28b630266001452883c11852060c0bc80f680b7016c6188157078a2d8a0abcc17000a294405b8157188615a402d8c3115c2081c148813303461a2c07f807503b22ebc93785250ed231120d1cae10ad21e843dc818882af016c6188ae1000a294410e835f18e6305c5b18133281e23a42ac81a31881016e02d847d090a30e41bf8c4480b7305c0028a5118861db402d8633071630fc0ab82910d8a001452882e708fe311447f86430ede25ac0fe405b95c2099445f855905220b9c362805b058a1dbc380872d12ca07f2162c76d000a055c528405b800a29443b68c2900b6055e61c80d70589016e14886c5000a2944570820707b62074402896f08c62a2423f936f082a3084622815701fa0c3c8e08349068a46dc31c86370d7a1aec02d438b8a4e2b821bfc005060229421bac63f0c7a1b921b5d27308510a46148886b090a310a1afc47d18710a466228ae10b3200145288207188e1d8c23e8c3901ae191c1814247885619c2069cb312b422e5a002c0d3000a091c565820909122ff4477848117d9091e1b5800505ce034c1238487052223d4000863b06ea0d7c2408291114a191c6708ce50a4e2c8a1bac76f0d8a25ac01381fd06d2155a1b5c00501a623d41ec89ac848f121c2448c4511ea034c173955900ba))) (q (ReplayFast.packedGroup 6 0x55c26b80a71c7e055c26b80a70bca08e408d882702ea1e0c77e843511be39c20abc15700f63c8473c8835107e0d140d88f791a9106c60ab807b1e4239e40588f15036a32c46ef883b0f3a015c0d8898c836b055c04a80b11e2a01ec78d81b51a920ae46ef81ef808e53820dac1571e4239e403d8835107e0d147bc404580f637a40228df482c301ec0228cb103dd055e21380950bd602c403d93cd24e612e42748def024a3562058c0b100f602540b084b9097613040ab93cd1b823c6a0b0c0b102c2215441981b502c221544198427035506d673c8f2082c302c42c685890b16535408c849b0932002408985a50cf2104c41d88370f1e218c04a858b0b0e14cc0b081b51bbe37546fd84270dc234a46ed8a4f0fb20d0c0e7c2431b8506d604a84f51da649fc0cf8dae82c301eca81815780f602544418dde816316342c4858b097a02c424d8499000606d2058c58d0b1621543c488331056102c20685a1168501ee0ab821501620d2403d80390b1a16242c584bd02c2126c24c81b58012168c2ad840c82c301ec10a80b102ae12f41a480390b1a162c42a8789106620ac456840a82af08540588095036a08840ab859d039e058403d8def09ae029c7b74215812a06d411081570b3a073c03d83490e4a085422c8f74842b0254110872502c201ec1a4821508b2380210ac09504421c94212807b069254ac22c8d6a816302540da822102ae16740e78161069201ec01c8de51e6e135c0588f42839f151c057855c831f135c2678df482af16242c38215031e2e842c68cf1069212040ab418f869202f41a4807b0b0e085422c858d171e162c5cf818f02c20ff404a81b50e4a10542a38e011e92132c0538f8e831f08541a4818f091211fc2c68587171e02dc543418f812a073c08e818e842b0854110c37f031d085604a872502c201ec1a485890b0e15e422c8e010b02135c68141cf80f60d2422684571ea905860b081b580f60d2404a844d08b2115c7af87251ea905860b081b5031d04ee2908743027506f628a89a50a2d06d61af834882c3058404a873b012a01ec1a484590e4a0d2403d80391eea3ba47c78119097a4f6c07b4161812a1ca404a927f1b5e067ca19800f02c20bb483d818f80f60d2422c84571f0905862c4858b0b0e52f40b0846b08fa063a0cfc0950b1a16242c5858709e613b4a5e92d10441063e3a88d0a82c316342c4858b25a233aa0abc0b7153504ee3a0866e80f7025403d81bd0e4a3c9c1a4807b036a055c0c781cf037a105404a83a302c21b142c0834900f606d40c7819f037a16242c3813b0af2340a09dc34900f606d46ef819f037a16242c3813b1a3214bc59f41bd80f6055c0e7848101860d240da818f012a3c6c730936f07e61a0c2288f0f2abe06f20e7c19f0692073c18c848c839f06d403d8587033e16346ef88f5164e05cc6a4419f869206d403d8c73031f377c0c7847d090e163405e80b91455063e04a858d0b0e063c5c7819f0e523c6a0c7c4810b0e02f405c8a2e82af0d242c5858702ae063c5cf89c7090202dc54a418f8b1a162c243847d171a02dc54241578b1a16242c58157031e11f42b98cea831f16242c585870af2342a0abc07b036a3c6c6398156827702542608f150a8e0e8c0e7407b836a01ec09d8559042a01ec730858d0b12162c10b81cd031e108423e93e9298233aa10ac4210ab2398404a85eb02ae145c03e83be82af15641a4873d0b12162c2c38d0b138e063c22d847f090207346888a95042a23fc668413b845e000475d407b812a109c210813b00f612e427784e902ae34a46a78d592a3606aa0abc157024a068ea958f3682af16242c38de51bea055c0d1883680f70d2421084270b1a3e6c11f8d291bca37ec6de815700ae09f42ec85f310761e0c266879d112203cc03d86110a5e0de211fc349047e108404a82631c4e049426987291c71098e21082631076055c15d8eb084c702542898011001a10842c3879d07163d0c09285c500ae05cc2698f6f131a098c7bf8cf9131e152412e8e710e36249c30f438b8f3a09f4160837f1e9205cc609437f8e4e025215cc4d3024908fe2138d2f057634f209dc0950e5204ea117c729012904ee210842706923e6c117819f1c72357c79e8f7f04fa05cc092813b01a108be2c68d291bca37ec6de827d016a1332110cd0b08fa33aa0dac1b50691073e3928f26837b116c79341b5836a02540de8f0f039e3c9c18c811c839f0b0471041bd812a114c2288f270e4a3c6a0dad3cd012906ae73c81571ac9068e43a856c82331a0408c84a081ef175c1ff40b18bae5504a6a40a7839e3bd204ac0a7035602c46bc8095084e348a04ac1ab016236b413e81ab0162029c6d680f7012a36cc2ed84210db636643f792ad02ad02c6053809501ee163402480b1034612e4213840708421744ab295692b2e06f436d84d91c0237bc6de8de5008a0884018827d255e17cc02b8de90d3608ba0d1c0a7036a02c407b9511034608fc148c4211bc908fe053842101ee377443287d52a86544471341a381ee06d4a8881a3014e109c6a741b58162029c6fd84211e8604942138d64824b162c2c381730b5e055a058c125097202c2092d2bd021a041411180a700920c6c203823f024a120424385b3017e06b44e38443036902c61ed92bd014e03dc2c685871bba217c3c188532a6e) (q (ReplayFast.packedGroup 6 0x26c02283c518e6286453f40a78086004c1e28c7306f60e7c0b3834f00021112050c5dd051d02563908043008a0f1438a81bf012a07f403789bf094e185a04ac09b1e26025204dc083008a026c03486d281371dc4a11867680870004021872b0086011403780450086349c04186c31226239c63980130ede4b641cb83c30d220fac1d586c5078a0da45058bad013612dc27d82c68137282c1d481e51239010e04183970ede004c1b483c518e64b646939385078615640e585810d220a02009c0830136029c1528287078a07241cf8d3502f6109c0e48d3500860ddc00981470fe20114061848302920f0c0e283c5080a02844769357054e31845d685c31d45029e04d82a5014d028617080a0814f026c0dd83c3038a020c1e2828d073e2f441a980fb2209028653f808e8137020c0228c73012a012c7958069028e3c4c50587a2812b0114037408382a20f14041407f93ae0e9203dc3c301420b5c7ca81b70e59019e1f5834d053d01263cc85ff04b2181c0324045808a04141bd83c50092019c357807b073e011405f80c10912057c1ab871d0e2217042e3893f21d607f203dc04502162684013406780f601240338045020a02fc0608213078a07141bd807f1a6a0414085808d00da1adc1a7815f0e121dbc49f86ff02dd01fe022810b00fe009a044c03b028501fe022810b0d9501ee02480450e4e1afa024c067008a041408580ad042612241e280c707860124a1e80f9055e01fc0eb843b0dc6197a024c06704260f0c0228105018e02fc060810b078a012469a81b306f601ec494815f062a01b404a85b10b6616d46a0850d280e1c3c0b480010112097c1f584c5046502561e28049008a02fc060810500ce0dec10980c700f6057c1e18315015a101c03fc00109120fac9318005190631ac3ef8c6280f716e41168001080e0fac931898a8093084c0228105018e019c060810b078a144c024822b0002252c03d80890736036203dc5cb045a08a4630850d029a1c0a024c045020a02fc060804902be0dea024c04500ce0f1403d81b30d4e1ab4022821302160f14388804880f703042899431073e4d141b684812625019e0e580448093197c1cd86d7051a250c2fd4045842601141e180490e56109c21b910480930f0c022821311ea3d34874843701c2037c0e6804902923cac882404991ea084c1e18437091221c2022c0450392000447a8f4d042603943854045808a0bf447a90e8808b15e447a8f4d21d202bc9a787ac807b00a43bb86ad0912030c2184029805200f4357943c807b1224037803d003600a43668464807b00a40228427007901162448ded0ce600a401e80410f9a1fa40378130807b19cc14682930d72188436b40298052122403786ec805312246f688d3019219cc3bb80c3084e01242f489cf10de1bb433186e704ce0d1c14684930aa21862004c009007a38fa004c03d01623594004802909ae05cc0ab403d8162002401e8173000234f201ec0090052135c01e858b0b0e3cbc07b40298012029c03d809500523c2402484270a26353c27481a2805310841324009814e002401482911bbd00a601489cb00f500a60e2807a801301ec04a8009008a011c27680670136031403d8047012a13b4343936300fe030c0908d3b0051031603d809509da1a1c9b180a7013e185c2878cb11e7a1124798409b842e4f0a033c07b012a13b40908067013606e4938406780f60254276868726c601fc06181211dae011c05380990efe00a421c8067099e04ba04dc07b012a13b4343936300fe011c083809b035a0312083c07b012a13b43439363008e041c0e285e680ff048402393c3063606b40dc87c3129a05940fd40458012029c03d80951bca011408681050252121c03f84b9031e368c67c854b0a1e063203fc4810872553a022c07b137a029c6f2807b2a9e0114700807f175a0322022c0a71bca553c0048119138e10e425184cf0896011208cc0a71bca11ac0a54009814e00246f28425001237ec0048d29038e37bc25e811b023205e46ed4119812a16242c588b5104e4a64429849b0232044c6ea8a4f06860d340e74009824a002403d85890b163dbc25e8239104e214c24d811325c1055e2c585871e5e08e208dc58b0b0e12f408d8534824b002471f411b8b12162c42f886310a620ac24c85a307fd002600480b1814e10940008eb0801301ec04a85890b1600246ac84bd1a5e08e4413885309360464089811b1a8500262eb803301620ffc4138853001201ec04a85890b1638cc24d81190226386408dd5031b5e067c52740098bae00cc1ff88290f0a209c429873d0b1207540ee87350b1609f40008eb70936126400485a51ad20c0c30740b180f6025425e81b4814f162c0588157023606ac3c18827014e35647b788b50c2a09f471940a7814e06c410a809503de1c940b08156814f046c0ab84d7024a029c6b241ef8236055c0e381ab0f06209c0f785d7031e0ffa0f7c11b03dd085608d8157038e06ac3c18827012a12e427283ff0bae07be6fd8d6505723dfa0d8c09503de01ea08dc3db02ae39e43c18827023602c403d8095036237bc7198239036b133c6e08f688363055c73c8783104e046c04a81b1097213b411c8dbc8363046c0d8807b0082534c6de41b1812a055c73c8783104e046c11c84cf1d2e37d40228725089601ecaa58f848237) (ReplayFast.packedGroup 6 0x4428940ad91ea4fb424486890d6a08b42c7894301524b440568027069a2032056c6b50d8e0e5c8d040a982564ca417680cd0969029e34483af1a3e007c156409f8d12027418f809f01121c74388850706b6018204fc7290bd61a2404e809f045a2554009848d281e0f1a050cabd155e0e0c554409f8d1217ac38e822d12ed02761d79105012f004c0644085862e095a041c35b051501ee24480c31269014e28980111b450116035914a807b0b2c1738942802700f402283c50036009c1d280130082030c35386ad0d5e1b8c1cd8c73078602244a181d122d6006c03185ef220a2e6c1b540418e4e004a01ec0130e4e004c01e808900020214009807b0d5e010401e8045078a31cc1e1809700a61b449a2893301b226ec041405398e60f140228013007a01ec357808500020f0c04b820f0f92014c04e940d10421e9c1868583268a02e41b282cf0de6173415f40978e961d0c1cf85070da224643e4809700a5027661383850137149c2988cd48133470489e832d21c5025e31d80b9238244f483a832d038a438a004c0090f89025600481de81131c7438881fc810b00f40bd4083a39a474422a91c480f700f40bd800100f6010401e8013008a030c1e28c730786020c0078017003e022404e935705522eb438e871119f2164c0fe80950dc6163c7c58084812b50c435a82a70bd6026c7db814d06e24e72044c00f0002004c882893b013e144c15a857c810700f40098045078a020c882871d0e2207f47b9805881070f0c000807b008200f412e8013008a030c1e28c73033a0aac9ab85bb0b66170c37e94310c522eb4142876f0b1e0a4c14586c50d224a1c2578083010a06cc36f81130112435450091d1239a44bc8e584c7190618e457b4089812e05044db814c810b12cc49988f109a6050404b4083852607840f1812d124901ee01e80130e6e01ec041943103a60714882408382ee004a03dc737002600f41e283c30e3a1c440e281bb03fa441402c828b250e088c492405985260a3436b884a80a30004047403d80a200f432e83c30131014601e801300b216d42f5807b010607140284083837e011406180130cb219541fd8965078a020c1bd824f025214345d6816702ca25ec3e740838026011406186590caa0fec23c8bad1bda33e203dc3c3008a0c8a028ce73008a030c009865d0786196432a83fb12ca194400083c518e6072c0a6805080b3011406180130cba0f0c32c865507f6259432883c518e625543438e730396071402c88830299018613f846480b31a24343800100a30bbc0c3851b140100f602c803d05160a4c0308051008a1d143a683170ea6004c0618c73010a13dc2468bad01ea10bc1fd838e80b300f475f4051807a0a2c1e18ef7220900f60208013008a00f4359850b0e8a199a01ec041007a0004047803d0026144c007808b051a312c88240418e52004a01ec0130e521d343a98013008a030c1e28c73078600f432b894f14ee0e7c5e882450082515437793290d5100f601e804517bd00f60df81b300261d343a98045078a31cc3278645007a0e7c0288425093d01461468aa70c2e03c2021c6930851004e02181c9002604f2021c0430026020c02280c300a201ec044877100b20a2c14980610a8202cc17c408980a2004c0228043078a29fc087407b80a2010c0098045078a31cc69a8095078605ec53f829f00f6022499489a68113004c028804500860f1469a817b14fe0a7c1e18e73098a13ec0c3407b8086020c1e1801300f63a2c145407b80a2004c0228043078a34d40bd8a7f053e02540ce9345239a474c89790d52366178c26f808880a301ec0e2804500860f140288a7f0142109c04740a18106004c149407b80860144009808300f61c840d781bb0e2a0a2c1b1856101421bac00a958e81431a9402280c318e61b441ae81fb01d202a203dc04517be01460218013010631cc02887710cee01a402c828b05260934030842504b626e42de85ff0dfe266a028c6731a69010e021804518e613da021c04300f60144050924d25bd0286009807b00a20f0c0418059008a030c639806915de092437a853c80f7010c0098083288209149c283c315dd0146021801300a201ec04ac76f02c501ee02883c30026010c0418045078a31cc9a2807b038a0caca4088f9091901ee1e2934500a20f0c021804500f60c7418f801f0752170c4b1407b8026010c041825d008a067400080a101b226ec4994051808a31cc246847702fd010e0098083078a072c395828b0dda09149a28932802702b405380950086004c04183c500a234d403d809b83ca1f6c172407b839a1f6ca4a4051815a026c04a80430026011463985790b021c8c38b81c309ee1234128817f00a2511c43f807b082a17f41eb8268815b010c1e2839f008a026c53f83c3002631cc05683eb26520d441a78519074e09440db8475091902b602183c5073e004c639819b123216044938500814f0f0c0218013078a31cc3908715014e1d4c283800107d60e7c3688918814f0114375911f00dd026e0218045078a026c31f863d014e19cc37540a7818605aa04dc3c3012a05ec329809983a2441204ac3c3015a4ca4053809503964e1404d804300260114639809907ee123499481f308e6147429e4099813226fa056c0a7013201144df8013015a072c04a808304ba067405040ad814e)))) (q (q (ReplayFast.packedGroup 6 0xeec9ef82c916a62d2c4ba84a308661054a5e80ee82933f9414182771fb5051e01c839a828b15ec07d8510824b08ac0924143872e1582062c5b9018901561388054827b07ac0a2405389d2014a086c6af021901de357807681031c9c040413b80021182098c2f50e9d04be6119066825b02e405e8a328257526c85241218242303c095821d11d2048460784851822121c5238c730c762d7c0008c0b025e191c06b83ef0e5e260a095cbeb0242303c639812b182204b4523888706ca04be23e8bf4825b04842438c0e825704842428c0e8243004c5af856902560484608801316be04b4442896c825b208c6ab83c117d504ae5ee81211822004c2b38b5e82431224523801316be15a405a8001040a04ac07f87a10f7204840d4412b8912291c06b847f17e9048656a95a316bd02460649074806f0a54005403580260f1a019c26d23ea12f48ed402b957a0e045c440079a0a0c246654003806a00ac0958033253a04ac01b8003209200c47da4003806e04ac019800700620484820867b253e00c400184bf01224a6a090c035025611f4019802b02424b64913847f01d204b408b9374825b11fc24087a2800f04ac01a8463006e3ec401980030daa1bb496c812d1f5a10847d48007151604ba096c033084204847ce85e31f6200cc231802b1f52001c41b8783111e22443e387ef1f3e122c11883cb0efe3e9423d94e3022e13444f8403788c604ac0198003005a00dc7ee8fd9084211fc0748fd11fb6001c41b878908a63f4c0978fd5022e04b2097c67b097e141424e412d9fb6116c7eb403380660c4c7e7802d207504ae095834b01da00d2095c4f900360e6447a842708fe29fc47b40359f360ef4213885d207600d485a41298ca6193c32888bd12b9049631489848247060ca2e411b82e6438a033c0670d6102b60b984d9015903de07b86db287d04660a78dcb01c9044e4cf8dcb061214da058c1190af6046c77181e3270202c407d848701861acc495804f0d5e12140f086950ee631cc089847d024639dc36892d506ce150c21283a5070e0bda091d345073e0cac98e836c82373b8c0f19381023202c42bd842109d206f208cc57b18e6044c23e80fb139650ac220864b1dc6078c9c08487018615ec3b980fb132210042f640b1890e030c2bd877301f602c47e241138ade04ea087c84508b904363b788fc810b02142f7410783fa0ecc33f40ed8026053a074c1f10c42108488f8a0b0e5603ec083810d091a24749a581ed01d203b49f889bf021e044c00080130bde0eec36c90708227447c0f886210842282c9a580ed21f6043e3908346821b041c0f885c701f211dc88f8427002a043430d810f0e4e0232087c2550dd5043608381f101f211dc50580150e5603ec24086210b8e447c213861b21f617bc000810b07821dd401287270b0a0f441f590e927e20b7a085c9f50749041e213865e81f7121c07d806f0bd212140098477058a07c439580c30c1217a4331877303fa503c2cf81e1020e1c9c464896904c1041e2f484070022164446440fb890a121c00980c90cbe1cac00a8427000203d6295864081e3109c64a40e580024352070c3a1004d0366a7c843681970dd42d4403984ba006c01c8c5080cb19f401f857e8073097400d877b009a0f9406c80e500721d3430f8279001a537497a84f68073039412e877b009a0f9407080d9003600e49db848d0b920a8407180cb03f900e63939227007209e41da806481cb09743bd804d07ca167c00983c10e2e23a40c0861e81c303643c983c111f10366009866880931b8c04486a70d5a250a01cc6e725b2489c0244033807200cc01f8f9c819b187c150825281971d2c12a8937001a0a8a063c76f0d5e205c35f872c801350d400440c58b6216cc4bf40c1916208d431640b392ce1a32058c401132102be3ee91de815b175413e80ca812317cc048403b8db600ec19c8939132a1f442d2888f1c3d02a6ad68687277100a60148489018616a2053c4290bd60daa020c4890082032204fca1f09a6435a04ec0132a2d018631381c080a3000416c404f809e1abc35986890e521c743938711045a014470483210f4a0ebc1e08019013e186c4dc839f00c1014602786af0e521c74393868900a20f04a09940f1422048c04f958d26be0d3421085ef07e1014604e8051004e013c35783a480a302743448f8100a2025ca39828906b20632028c09d00a251cc4db40518e521c9c028409d809e1ca439388f5012e027c2368a108107196c7e0404f8e521c9c0568001009e23d404b808e809f013c3a9868900ee02b4214865f08e2020c146809d069e0ba434480770cbe013c3a980ad085211c4041828d013a1ca4a09940f242214f204ece0907820e72041c34d11ba4de47de8518809f01dc38e87110112020c32f8351009e141a041c01b011202741a88082813b1c9c47a809700ee08b4394871d053a189203bc0ad0e3a1c9c38886890d5a01dc2c78e09075e02bc47a809c80ef1c9c38e86ad045a1a243888729015a25dc36a89551286029c00080a900ee02c421480af26f20d0c0cb861312be0fb418340b18d123e0439487270e3a1ab41168711015a25dc4a180a902aa3afc05388f5083a025c70481951e3222da057c32100324bdc7de8ee1045a10a434985cf0a124bf431840ad8d121ca438e87270e2217ac04f80ad0642) (q (ReplayFast.packedGroup 6 0x21c45f80390c761992043c487091218ec0438cf51a2e2e942168eeb017a043c43640e38782042a06cd13504fa3fc2060c00107724f342f584210146121c47a8013009e030420184e90d5e032c9688517074228541468c350229032e24487c9123218ec04c40c1802617ac24080a3090e23d493990e9220a4acc39493f107624fd2059c149202902c608d8ff681431da41a04095970e04cc63740238316008c195818b0c4611fc2ca4023a566008a048c41722a901de199832721d900ae4ce80a1071200aa03ac139026a04dc5b8405191e205cc028406f891a15340c640078026022c547806700de32dc5cb8007016e3204665931910421efc0c18a8f041a06840998b3080df2cc4045806719961dac547800719020e041f188210f7e0f0c5cb8133172e2a3c10683050c6a4f1a033c091002601bc3c6809100260f6458c80d900ce01bc03b814f00ea04cca7e407587b22c6404a83990a4e01d45fb409581ca0f6458c8f1d0a4e32941b78c7c80ef053c1ec8b1901162e5c6408133016203944ed836f17f6329ca24805b04de19240608c81029e2e5c1ec8b19026602c407289db17f60dbc653944900b603541e78cfd02b61fb404a8183078232da037c013029e019c04883d9163201dc5cb8c81026602c407289db00de2fea058c133073201d45fd407780ce004c1e0814f00ee01bc0588b5480ef01dc1ec8b190196318c64c813306de056407282fb0165032e045876903062bfa059c39917a901de1ca924a80cf004c0a78a5f000202cc31692b5046a01dc03340b394be0f6458c8a6906de035c1cc8147147902c612e877b1f160e540a34075800201d2048c3e9001a31cc045800106f218ec048407580ea049a045c0131732022c54880b50002053c29b80b08117004c59980cb0166022c66640b38196320c59989db071202ca065c4870196333410c80050596556402e94af065e002420c8ca9000208dc29b814f2181032e5cc8487153a3412059c009295e3422045c381190501be1cc95a880d3060c1c0820302b20c3c16a83df0e5e1cc41fc812280231be4300400d8026003407180b300de17a4034840701160a3424480c30ce6032c400400d81c602cc03785e900d2101c045828d0ee211fc31e800f0886004400695930912030c1cc8393090a19cc35c83d307823e542a0800104924b041f586f503da224c14c89ed075503ee3389415078d02ce07180b3000219cc330801b00de108407d808123fa44e47f991e5006217648b980b9008241c207dc5ef01f6051c1d040fb86aa1baa059c6750e2618fc31e80a301860b1405989f881f309d43eb40e381d201ba06cc3d5092e11a2059c63f0c7a02ca06bc14f133e0392066ca0f0111031e83490731f4623cc83b409f943e027c8ed4083865605d40bc8082815f076c15a80ae80132b4c0048bfd00262d7409a80c7148a053c00085450163032480d4009801230340588ad311c640aa058cad30242334c004c081001231cc5ae40098af6031ca078be9079229145698207097202dc07d80b108fa30246018bf3030a056c06b8008818f031c0098b5c818f0cdc07c8be9178e04cc0ce814507822f6c0638bb3052e00043ba821900364d7c06c80252185031e1e080010eea038c00d935f25ea0094a43948b046a24dc06680c700cd051624393fe81f31a840008369090e303404088be80df01bc051c3b90912051410c88f500021cac07c8111090203a405140f98e5623540a2848901f2004c47a8727011a000435f83d1047a272c3fc941307d632045b68bbf0ad21f5a0a2c1450e4e23d403fc08d00fd051647a872700d904be3478410825308f4185411d8c920892077ca8f145a157c54640c785960b9c4a780888103004c2ac80ef029615ac0a286d917f6031c5688be70102290c05b8423023a3034a6583092632076441087bf02ad0476064811d021a0f1c0a894bc823b1bfc4ad863d0c7e1c9c3b88001058a0be40fe896702420e7409740c7829603bc0a285590db215ac5fd8081148602dc5688bc50dfe031c2a9815f02420e240be8133084606843dd87fd0dfe154c0f594bd17b2374c9d38bc512b603242a781610d2e4d243558d77220a2f3c08e956d2abe0eb409494b482c3000437f8553032652f43ba88fd05ba504c70b867301f1057e0f086af0192000416e931111a1031e5e284a90956054435780c92826000416e408195a202040008bc5017a04cc0af84a9095605443579413018e0b720a8cad102a204820afc489181a18ec05e8ad103fe1bfc9d38dd30a9e52f42a98bd902fa06843de87e307220a5c2d38bb081032b440ff8489181a2f9c0009319017a20843df808102fa055e37881a081032b440aa81510242020408641518946222a0a2c14b0ac615ac2ac80fb17f2121434a848718122f9423e8a4117de02dc1b240fb843603ec5658a09090a1a5405b8ad3158e11f41b28ac881f71bfca0788e9090a03ec0f0847d08ce05540a880b1028a13b4090838d074a039429481331781054651e80b70985052e077855916b62a945a6847d090e503c2428b5314462d445ae8381060103be2ac85970ad21cfc36e86ff01de144481740ef8dfe24bc07784890c7a1dc431f800107760324162827305b60e841be906681df2a9407786ff0a4e2d5c25185531ba6120450140ef96ba18cc5528a230002) (ReplayFast.packedGroup 6 0xb8a068c0091be5033600493b6815309f4068402f80b63cfc660401580121cac0098045000200bc00a80f480eb1b1403e80a103d64dd42aa80a880d701d4035400780ea0332002c005000d035e00280d680cf001403340e9800a03ba071c0050d390386002812c81bf0014a1040dd800a044a024c0750091036e00286fa81b300141bc40d3800a138a065c00505e50326002826a818701d40fa40c1800a036a05fc005102502f603a83fa81770014a2240ab800a267a051c00514fd028603a896a813701d44aa409780ea254204ac005142d02460028a5e811b00145414087800a28b2042c00514d1020e0028a7880ff00145384077800a123203ac005018501be367845b107101b62588077012101ae3bb897680c31ca483b405f800a559a02ec00908be02740bd91050782074202ac009249a0212026c009297d011600280c88083050458c8c9d06de31aa017c00901d100ae2f281f7027d00960028096803b00240bd4019816e50a2004c47f0e56002400d801d0002006200ec00d051619d4339862327ae3a3c37f824d13890066004804101e100260068027001a0a4a002c005003a006400080090146121c009802b0ede0a6c2ac93b5043e050c4614005803a002447a8013005e009400280010146121c24480e5061a02ea017c01313960004051805d273a002400e88f5004b01fc0364005803a006400080a300ba22fc98185b70ab2207c44d800511661404970808e800b0064244808b000a192409d401d80320004004848709120074357801313ca00bc01285b70116001431d811c804b00bc00e80130d5e053c00480a300ba121c0128043009e1b8c39483c7011202ac0228b64805f0024243801d0026279400c8001009a087c01786c70c7602243218fde809b007400986af003200040268381276a0d842b28ab2809b007400986af029e006400080a311ea12241b08b73155218ec0b84045a59a002a00ec02b00320004244801d008a22fc0098569175214c455d4045891200ac00c8001090e2d1468e852907ba344441087bf0026121c0048489149200646498b45041202ec5d280bd0476062429781a11a2e1564045817d2815007601584810032000400480a3090e0114783881f113618ec09d931f026219ac3218cf71876182c5f8801d073e4742022c02b0902006400088bf0ad2004c10888ef156214c45c8402b8032000400484870026160c1b0802a8087053c072802580ea034a00cc009090e006458e8013012a122466d8001014618ec8718487001200642448cdb0c76004c07580010146272c83a4019801200942448b1f00262abc00c8956804b0024012801316d6122463889570c8e12046344025804a01143b7852d0086099a022c00909120134012820b0002002424385310a7e026c24093e1198a3364323863b11d500960048489008a0e7c944804d00020092026c53119bd011600488f50a5a010c03686ec8087002424486af0026022c0028523170500be24384890a3d0096051830c80331204043400987ea006415980090146017424388f50912120421483e7004a047c1d0800100260f0411e832522d6032a012c3e711ea0174214848104320acc08282a10086009419f841f078200bcabd850f094604a2017c001059601740028cb90e52027a012c93f043206cc03580bf295a0b349bc40198032017447a92f5005e10a432f811f004900be47a805d0852086447a802f022243a450a80090146017402287ad01be08643428443088201342bb4045843223d408880df142a43a434280a300ba0ac400085bf1a6e023a017c21911ea044406f8a1521d21a1497a800901460174017805f088611042bb804d008a119404185470bbd0136a1887290621011610c88f50222037c50a90e90d0a110400c800900ba121c04689fd10d100be47a805d0851006600c85ef009a097400483a106a61204051805d090e23d424480011fce040c225802f08aa01bc07c402f81b200ba00cc5ef04ba017447a92f50fed00269c8877b00321b8c10c88f5001204440fc805d01461eb2004d39100321b8ca578219262223d402e84290f2617bc012840909021dec051848700c2015400480a1008a04dc060404591ea01749c88429295e08643bd93110f2617bc00c8055008a106c3718061020a0094051890302020574060c729015502862f790e6801312240048487000a2b2c5f68bfb0102192406e80a080ab1abc00c4045a95e086498888f500ba4e4421487930bde006405186e30daa121c079806304f60bfc02a4019a72252bc10c931111ea017421487930bde0094240877b090e1b9c8ab86c12296011400c822700c5021e3238b1680ab0c1c309857d00aa257a02ec8f501c2017406084810146021c37692d9244e04243849375000216b40718039007744f490392030076438a071c55900020da4243848901c6002419d931f117e2fc2043c0870242017405180e391ea02ca043c05d01821084051848711ea1b5492183a11cee02cc600405d8912017404388f501c3030436540878c76002202ec5ef08420174043807d03c6030496c86ed04ba23d4114813d02ca07cc50a82cd0321021e02e892704ba23d4070405d890e122402e863b0f9101762438489010e18ec02e408784ba000406086ed06d2489c96c848101460ff424387090a2204342ac858101c6))) (q (ReplayFast.packedGroup 6 0xcc422d88aa802f3b7c07e8415002d0076004800b0026139c00e8edf01c64bda00ec019066214e436d80e08017005447e8775006a000400e801f001600d4159846c803f00742ba801f132e4e9c2a7401f8dfe15d400f855501f602943ba88fc803f007400980bb0aea37e4067869e803b007c00e88cc803f15d41f5829f0bf200341a6846711fa005c3ba80350332100406184210c0500762ba83fd0a01006e00a800e80330a7c00680251291005e0048076801f005c8ef800f084e3fda00bc01b240e0ff400c82b3002d006e89e803f001e3fdc26a801d231a006c12e92030bea03da00ec4d5227a003c7fb88df23a21a8c6a9400f80320acc83a8019001e4f34903913d0a7600c403880b324061b6c21091e9017201e200cc01d0032003c7fb401da1c644f400e83390132013c903401d803e006489e92031fee02a400e401f803202c200ec42123d1006621390e3003609748ef84d70076006c12e83fd08de013c04c400fa3be44f400790e30056524c015819d0089003e0079207003200746e080ae803b011c02f4019801e481c00bd0a1011d003e8ef8eed09aa209c41588290f06218c3c282b320ea16fc04781c9002e003c8fc401789ce0362007d20300121b6c07587f5231a47a4472846b0a06274c03b4009803a006419e80090e8a1df40114009890a013419e81fd0ca203340078001004a00243309105052a090400b805501960dcc066804d067a07f4326801f001200948828907048201449e6873709d6100404b401f8012000400f80250b7d006600e80188047003c1d2877713ba0e9200fc01f004a0024882401f88fe4aca00ec00f00350066013800f813a0344014825d001219840118001001e00647fb9075005a10848f4913d0bb236c444888970f061e6c3fa8c1323f2265c02840198032003c0008029003a17cc95180290be6108422991e2803b00a42e98019001e0004011825d0cc2183c2108891112e1e0c3cd801d0582114c89a401d9f4641ac3fa805720de26344cb901a80330024421400f800200240078729011d003e0118661005e0074328895d0c9e004c007804d16ca006400f815300020974063898901b100be00080090b7d00663b88009003223f2011c427001211fc0f34005800a008a014c09d00123c32011c01501cd006621780bc800f3e8c81a907300c202b480d40058052197c003839900021b8c00a83c11e3a006400286af0026012404481d1007204bc85790e3056e430a003c7110052005435686af0ede008c0038293051a0c5c93981252209001e01980290ede013c017806b0d5e00dc3718007002a0e6c3c880630bde2e6c1c380a7220900de01481a6806700a4024865e804700643948023000900be3948019000a008c3948029002a1dbc388804f08fa167c0f181e10d4e1ab4357842124e6144c03e800f00a621e4017803d006a09049e0402f83fa1b5c02c81e9000202049fa402980523afc39480290d4e1ab403d803d000a1abc009814f005e00cc051809e80671abca73402f8732006a014c6af29ce00a436b80130d5e053c39480050d5e0284374814c80531ca400286a70d5e202400094e700664d8c04f40238002027a00cc6af01d90016388876f000a1abc02e858f00821abc02e8711000a1dbc0278013003207f436286d70b1e02440a781190086035c3c680e5104a04cc033881d1042206c59688050f7e1f84a27816d065a03bc1e680b5165e00dc16140198d5e01743888005002a1dbc0fe86c50dae163c048801300321ca42cf804f028207840a780e5004600a406e8a008047008c289805308fa01b40078155088201ba00cc7110ede001436b858f0d5e017400980410231001635786a70d5a01ec045805d000a020c04d8cc1007a00040098b830156156400c879f108e4a54215802f0812005438880752522158c664401980ba006404140058d5e017400980ab0ab2001406986ad0d4e026c3b7804f007a01ec000808b00b61d4c048876b07c220643f380b7010e023404a82d314ca08d414a859f03c2078c9e0836700fe01a404240b78d5e1ab4353807b011600f402d80d505d61ab4353809b01561abc03d808b00ba004c5c580c108b60d92002c6ad0d4e026c38880ab0d5e017401e807b0002022c02d801313ca001405b80bf023a021c06a845b299502fe3b485592632208442780bf01d2023457e842b01f502fe06a8304816f1abc35386ad00f6022c00280ab0ab2017401e805b0136005400980830eba330425692951aa210ac20480750e0d02ae357805d0d4e1ab401e807b0002022c02d80bf0156001427f80c8815702fc357805d0d4e1ab401e807b0002022c02d809b0156020c660820101aa02dc07f840f0f3e060c0c288471966332494a8571048d02de357805d0156020c05b80be815702fc35786a70d5a00f403d80010116016c04d801304064c6441088190f7e1f9c06d808d14ca0a5405581a5272a013c0be93c100fd036e05f86af0d4e1ab403d808b00024c643178820817f1abc02e86a70d5a01ec000808b0136004c0438b8317160304106876b07c212441b240918d5e0174635801316da0244640806b017e0d82035c6a70d5a01aa048c6af00262db402e8485012202dc23e80da80cf2164581405d80ba019a077cb0d02662df2035c00900d5006610080188023004421e40eb8db6) (q (ReplayFast.packedGroup 4 0x82008c2b30026053c27984f500020034047400b89ea023a003c01b0022001c0128017001640d401289210032109c7d14019a0ee09f405680312036012c278943308420b74957906a802f0b042298011000e00940058017227e0bc42109132802f045c89a40118e52001a005d073058244ea003c0250c66001c81a812b20e2113c836800b279a406c2138fa3087e134c0b9878b220a37e4832400b800e41c4227906d084241ac319812b084e3e8c49085f3206a0b448828df905b9001e319845b096500160a780038002001c00f8013008a002c25c8017000a1dbc27384f10696002436a8015001e0edc2df807716ca000c00880190d3e01940494019a26244fc2f09136802f007c0098045002e00740038015001600642238015001e004c02286db2935006602284b901c2092c83b906f20e219ec27886f720d1005e0098045002e006449180e0803341dc19a9034802f011483387b101c1001e0008007003e00540078013008a005c27d40078012007c03b846300320a7c1f58013008a002c25c87230046109c210861d000e129443f84dd0db635cc070878310de244c1338857057a17ba011c01f0026011400584fd12e6007476f92f70b22041c0628900803f004c3b9857b002a503c14d401d801a003c00e801709d6023a00bc00b002e) (ReplayFast.packedGroup 3 0x600540098001008a006a001c729002601140008015001e000c004857b01be053c002800720ed0026001801301be00040098045002a003c001892100e6042431d8016800f136480d40058c760022001c015000a004c00380030032000431d800e800f004c022800500021ca400383290666013c896400580260004002942b029e569400184f3002a002a002c0050002039400690af064e013c869400d800a000414f400580260014022800d11e1001600980110009001e003808f001a25c200dc007011d0026004808a8033002429b40178012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40374 : (runProg 6 (evenMask 217) (s40374,get4 s40374 0) p40374).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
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
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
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
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h38 h44 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108 h116 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s40374 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,Z6814,(R u1 Z3 1)⟩,⟨(R u15 Z760 15),Z4716,(R Z7563 u88 88),(R u15 Z760 15)⟩,⟨(R u100 Z1752 100),Z5299,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2636 113),Z6163,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z173,Z3762,Z6978,Z173⟩,⟨Z988,Z4857,Z988,Z988⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5568 u90 90),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u49 Z2932 49),Z6298,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4052 u76 76),Z7150,(R Z378 u40 40)⟩,⟨(R u22 Z1197 22),(R Z4980 u76 76),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R Z2188 u108 108),Z5841,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6486,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4360,(R Z7307 u88 88),(R u15 Z620 15)⟩,⟨Z1406,Z5136,Z1406,Z1406⟩,⟨(R u126 Z2393 126),Z6042,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3317,(R Z6692 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,Z6891,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4749 u76 76),(R Z7620 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5436,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2731 113),(R Z6195 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,Z7032,(R u65 Z232 65)⟩,⟨Z1064,Z4899,Z1064,Z1064⟩,⟨Z2109,Z5605,Z2109,Z2109⟩,⟨Z2989,Z6348,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z441 65),(R Z4104 u76 76),(R Z7192 u82 82),(R u65 Z441 65)⟩,⟨(R Z1285 u90 90),(R Z5010 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2245 44),Z5954,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u126 (R u94 Z3218 94) 126),(R Z6559 u116 116),(R u126 (R u94 Z3218 94) 126),(R u126 (R u94 Z3218 94) 126)⟩⟩,⟨⟨(R Z692 u30 30),Z4470,Z7419,(R Z692 u30 30)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5183,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2509 49),Z6072,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3393,Z6716,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3671,(R Z6911 u82 82),(R u65 Z62 65)⟩,⟨Z940,Z4779,(R Z7685 u116 116),Z940⟩,⟨(R Z1919 u102 102),Z5489,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z6224 u82 82) u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z284,Z3884,(R Z7054 u88 88),Z284⟩,⟨(R u22 Z1095 22),(R (R Z4923 u76 76) u90 90),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u44 Z2140 44),Z5725,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3045 127),(R (R Z6391 u88 88) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z483,Z4164,(R Z7215 u82 82),Z483⟩,⟨(R Z1314 u30 30),(R Z5048 u76 76),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2317,Z5978,Z2317,Z2317⟩,⟨(R u127 Z3248 127),(R Z6590 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z712,Z4540,(R Z7499 u88 88),Z712⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z5229 u90 90),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R u113 Z2533 113),Z6106,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3458,Z6744,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3726,Z6944,(R u65 Z117 65)⟩,⟨Z972,(R Z4822 u90 90),Z7806,Z972⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5519 u90 90),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z2859,Z6260,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z331 79),Z4018,(R (R Z7092 u88 88) u116 116),(R u79 Z331 79)⟩,⟨(R Z1177 u88 88),(R Z4959 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2156,Z5817,Z2156,Z2156⟩,⟨(R u44 Z3091 44),Z6436,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z551 79),Z4244,(R Z7256 u82 82),(R u79 Z551 79)⟩,⟨Z1389,Z5091,Z1389,Z1389⟩,⟨(R u38 Z2353 38),Z6016,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3264,Z6624,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z742 79),Z4664,(R Z7530 u88 88),(R u79 Z742 79)⟩,⟨(R Z1630 u30 30),Z5261,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 Z2549 49),Z6132,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3528,Z6767,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3578,Z6828,(R u1 Z9 1)⟩,⟨(R u15 Z764 15),(R Z4734 u76 76),Z7576,(R u15 Z764 15)⟩,⟨Z1765,Z5304,Z1765,Z1765⟩,⟨Z2658,(R Z6170 u82 82),Z2658,Z2658⟩⟩,⟨⟨(R u100 Z180 100),Z3767,Z6992,(R u100 Z180 100)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4881,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5573 u90 90),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u113 Z2947 113),Z6312,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z390,(R Z4062 u76 76),Z7169,Z390⟩,⟨Z1202,(R Z4988 u76 76),Z1202,Z1202⟩,⟨(R u44 Z2198 44),Z5850,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3165 127),Z6535,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4380 u90 90),(R Z7316 u88 88),(R u79 Z645 79)⟩,⟨Z1410,Z5146,Z1410,Z1410⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6050,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,Z6698,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,Z6897,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4757,Z7629,(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5447,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u113 Z2739 113),(R Z6200 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3843,Z7036,(R u65 Z239 65)⟩,⟨(R Z1072 u86 86),(R (R Z4907 u76 76) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2115,Z5635,Z2115,Z2115⟩,⟨Z2994,(R Z6356 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z450 65),(R Z4112 u76 76),(R Z7200 u82 82),(R u65 Z450 65)⟩,⟨Z1291,(R Z5033 u76 76),Z1291,Z1291⟩,⟨(R u44 Z2252 44),Z5959,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u126 (R u94 Z3222 94) 126),Z6564,(R u126 (R u94 Z3222 94) 126),(R u126 (R u94 Z3222 94) 126)⟩⟩,⟨⟨(R Z696 u30 30),Z4494,Z7451,(R Z696 u30 30)⟩,⟨(R Z1468 u30 30),Z5190,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2517 49),Z6088,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3399,Z6722,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3682,(R Z6916 u82 82),(R u65 Z68 65)⟩,⟨Z950,(R Z4799 u90 90),Z7742,Z950⟩,⟨(R u38 Z1929 38),Z5494,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2815 63),(R Z6230 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3980,Z7072,(R (R Z297 u86 86) u102 102)⟩,⟨(R (R u22 Z1102 22) u30 30),(R Z4929 u76 76),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨Z2144,Z5733,Z2144,Z2144⟩,⟨(R u127 Z3056 127),(R Z6398 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z503,Z4176,(R Z7221 u82 82),Z503⟩,⟨Z1364,(R Z5054 u76 76),Z1364,Z1364⟩,⟨Z2327,Z5991,Z2327,Z2327⟩,⟨(R u127 Z3252 127),Z6595,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4624,(R Z7504 u88 88),(R u94 Z716 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5233 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),Z6111,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3465,(R (R Z6750 u82 82) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R Z6949 u88 88),(R u65 Z128 65)⟩,⟨Z976,Z4831,Z7842,Z976⟩,⟨(R Z2002 u40 40),(R Z5534 u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2880 u40 40),Z6272,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z341 79),Z4026,Z7098,(R u79 Z341 79)⟩,⟨(R u22 Z1183 22),(R Z4963 u76 76),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2170,Z5821,Z2170,Z2170⟩,⟨(R Z3119 u116 116),Z6443,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z562 u76 76),Z4322,(R Z7268 u82 82),(R Z562 u76 76)⟩,⟨Z1394,Z5100,Z1394,Z1394⟩,⟨(R u38 Z2363 38),Z6022,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3272 63),Z6659,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4676,(R Z7537 u88 88),(R u79 Z746 79)⟩,⟨(R Z1657 u88 88),Z5265,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2573 113),Z6139,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3538,Z6780,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,Z6861,(R u65 Z21 65)⟩,⟨(R u15 Z768 15),(R Z4739 u76 76),Z7601,(R u15 Z768 15)⟩,⟨(R Z1789 u36 36),Z5310,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2671 u36 36),(R (R Z6178 u82 82) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z194,Z3793,Z6999,Z194⟩,⟨(R (R Z1021 u88 88) u116 116),Z4886,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2084,(R Z5579 u90 90),Z2084,Z2084⟩,⟨(R u113 Z2956 113),Z6320,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4072 u76 76),(R Z7176 u82 82),(R Z400 u88 88)⟩,⟨Z1247,(R Z4998 u76 76),Z1247,Z1247⟩,⟨Z2231,Z5857,Z2231,Z2231⟩,⟨(R u126 (R u94 Z3210 94) 126),Z6540,(R u126 (R u94 Z3210 94) 126),(R u126 (R u94 Z3210 94) 126)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4410 u90 90),Z7331,(R u79 Z656 79)⟩,⟨Z1414,Z5170,Z1414,Z1414⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6062,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3335,(R Z6704 u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R Z6901 u82 82),(R u1 Z38 1)⟩,⟨Z878,Z4765,Z7648,Z878⟩,⟨(R u38 Z1875 38),Z5457,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2750,(R Z6210 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u38 Z251 38),Z3854,(R Z7040 u82 82),(R u38 Z251 38)⟩,⟨(R u22 Z1079 22),(R Z4913 u76 76),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2131,Z5650,Z2131,Z2131⟩,⟨Z3005,(R Z6367 u88 88),Z3005,Z3005⟩⟩,⟨⟨Z465,Z4124,(R (R Z7205 u82 82) u88 88),Z465⟩,⟨Z1298,(R Z5038 u76 76),Z1298,Z1298⟩,⟨(R u44 Z2261 44),(R Z5964 u82 82),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3233 63),Z6571,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z704,Z4508,Z7488,Z704⟩,⟨(R u94 Z1479 94),Z5218,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2525 113),Z6094,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3420,(R Z6728 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3688,(R Z6932 u88 88),(R u1 Z89 1)⟩,⟨Z961,Z4806,Z7757,Z961⟩,⟨(R u38 Z1933 38),Z5503,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2840 127),(R Z6240 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3992,Z7081,(R u15 Z302 15)⟩,⟨Z1153,(R Z4933 u76 76),Z1153,Z1153⟩,⟨(R u44 Z2148 44),Z5739,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3063 127),Z6410,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4194,(R Z7229 u82 82),(R (R Z509 u76 76) u90 90)⟩,⟨Z1371,Z5062,Z1371,Z1371⟩,⟨Z2343,Z5996,Z2343,Z2343⟩,⟨(R u127 Z3256 127),Z6606,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4638,(R Z7510 u88 88),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5244,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,(R Z6116 u88 88),Z2541,Z2541⟩,⟨Z3493,(R Z6755 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z141,Z3741,(R Z6955 u88 88),Z141⟩,⟨Z980,Z4842,Z980,Z980⟩,⟨(R u104 Z2009 104),(R Z5539 u90 90),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2885 u40 40),(R Z6283 u116 116),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z349,Z4034,Z7129,Z349⟩,⟨Z1187,(R (R Z4968 u76 76) u90 90),Z1187,Z1187⟩,⟨Z2180,Z5828,Z2180,Z2180⟩,⟨(R (R Z3123 u108 108) u116 116),Z6456,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z579,Z4342,(R (R Z7287 u82 82) u116 116),Z579⟩,⟨Z1398,(R Z5111 u90 90),Z1398,Z1398⟩,⟨(R u126 Z2377 126),Z6028,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z6664 u116 116),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4686,(R Z7544 u88 88),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5288,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2595 49),Z6148,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3550,(R Z6798 u88 88),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,Z6886,(R u65 Z25 65)⟩,⟨(R u79 Z792 79),(R Z4745 u76 76),Z7608,(R u79 Z792 79)⟩,⟨(R u100 Z1799 100),(R Z5425 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2706 49),(R Z6183 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,Z7012,(R u65 Z221 65)⟩,⟨(R u22 Z1031 22),Z4892,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2104,Z5591,Z2104,Z2104⟩,⟨Z2968,(R Z6340 u116 116),Z2968,Z2968⟩⟩,⟨⟨(R u1 Z426 1),(R Z4094 u76 76),(R Z7187 u82 82),(R u1 Z426 1)⟩,⟨Z1273,(R Z5005 u76 76),Z1273,Z1273⟩,⟨(R Z2238 u108 108),Z5864,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3214 126),Z6554,(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u79 Z660 79),Z4442,(R Z7401 u88 88),(R u79 Z660 79)⟩,⟨Z1438,Z5175,Z1438,Z1438⟩,⟨(R u44 Z2466 44),Z6067,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3355,Z6712,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R Z6905 u82 82),(R u1 Z42 1)⟩,⟨Z925,Z4773,Z7663,Z925⟩,⟨Z1897,Z5481,Z1897,Z1897⟩,⟨(R u22 Z2766 22),(R Z6219 u82 82),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u38 (R u22 Z263 22) 38),Z3875,(R Z7049 u82 82),(R u38 (R u22 Z263 22) 38)⟩,⟨(R u22 Z1086 22),(R Z4917 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2136,Z5690,Z2136,Z2136⟩,⟨(R u63 Z3025 63),(R Z6380 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z476,Z4142,(R (R Z7211 u82 82) u88 88),Z476⟩,⟨Z1308,(R Z5043 u76 76),Z1308,Z1308⟩,⟨Z2295,Z5972,Z2295,Z2295⟩,⟨(R u63 Z3238 63),Z6580,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z708,Z4532,(R Z7493 u88 88),Z708⟩,⟨(R u94 Z1483 94),(R Z5223 u90 90),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2529 113),Z6100,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3452,Z6733,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3704,Z6937,(R u1 Z101 1)⟩,⟨Z967,Z4811,(R Z7766 u116 116),Z967⟩,⟨(R u38 Z1943 38),(R Z5514 u90 90),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2849 127),Z6248,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4002,(R Z7086 u88 88),(R u15 Z315 15)⟩,⟨Z1168,(R Z4953 u76 76),Z1168,Z1168⟩,⟨(R u44 Z2152 44),Z5745,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3082,Z6416,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z518 15),Z4230,(R Z7249 u82 82),(R u15 Z518 15)⟩,⟨Z1381,Z5068,Z1381,Z1381⟩,⟨Z2348,Z6007,Z2348,Z2348⟩,⟨(R u127 Z3260 127),(R Z6619 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4652,(R Z7525 u88 88),(R u15 Z732 15)⟩,⟨Z1606,Z5254,Z1606,Z1606⟩,⟨(R u49 Z2545 49),Z6122,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3501,(R (R Z6761 u82 82) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3758,Z6967,(R Z164 u36 36)⟩,⟨Z984,Z4852,Z984,Z984⟩,⟨Z2019,(R Z5561 u90 90),Z2019,Z2019⟩,⟨Z2912,Z6290,Z2912,Z2912⟩⟩,⟨⟨Z365,Z4042,Z7136,Z365⟩,⟨(R u22 Z1193 22),(R (R Z4975 u76 76) u90 90),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R Z2184 u108 108),Z5835,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3140 63),Z6478,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u44 Z585 44),Z4350,(R (R Z7291 u82 82) u116 116),(R u44 Z585 44)⟩,⟨Z1402,Z5123,Z1402,Z1402⟩,⟨(R u126 Z2384 126),(R Z6035 u82 82),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 Z3296 127),Z6670,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4704,(R Z7555 u88 88),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5293,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6158 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3563,(R Z6805 u88 88),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,(R Z6815 u116 116),(R u1 Z5 1)⟩,⟨(R u15 Z761 15),Z4722,(R (R Z7564 u88 88) u116 116),(R u15 Z761 15)⟩,⟨(R u100 Z1753 100),Z5300,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2645 u116 116),Z6164,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u100 Z174 100),Z3763,(R Z6979 u116 116),(R u100 Z174 100)⟩,⟨Z989,Z4876,Z989,Z989⟩,⟨(R u104 Z2066 104),(R Z5569 u90 90),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2940 113),Z6302,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4054 u76 76),Z7159,(R Z379 u40 40)⟩,⟨(R u22 Z1198 22),(R Z4984 u76 76),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2189,Z5843,Z2189,Z2189⟩,⟨(R u127 Z3162 127),Z6490,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4362,(R Z7308 u88 88),(R u15 Z621 15)⟩,⟨Z1407,Z5141,Z1407,Z1407⟩,⟨(R Z2396 u102 102),(R Z6046 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3318,Z6694,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,Z6892,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4751,Z7622,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1848 100),Z5439,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2732 113),(R Z6196 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3831,Z7033,(R u65 Z233 65)⟩,⟨Z1065,Z4901,Z1065,Z1065⟩,⟨Z2110,Z5606,Z2110,Z2110⟩,⟨(R Z2990 u62 62),(R Z6350 u88 88),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4106 u76 76),(R Z7193 u82 82),(R u65 Z446 65)⟩,⟨(R Z1286 u90 90),(R Z5029 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2246 44),Z5955,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u126 (R u94 Z3219 94) 126),(R Z6560 u116 116),(R u126 (R u94 Z3219 94) 126),(R u126 (R u94 Z3219 94) 126)⟩⟩,⟨⟨Z693,Z4472,Z7421,Z693⟩,⟨(R Z1445 u76 76),Z5185,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2511 49),Z6078,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3394,(R Z6717 u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,(R Z6913 u82 82),(R u65 Z63 65)⟩,⟨Z941,Z4780,Z7687,Z941⟩,⟨(R Z1920 u102 102),Z5490,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2806,(R Z6226 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R Z294 u86 86),(R Z3974 u76 76),(R Z7068 u88 88),(R Z294 u86 86)⟩,⟨(R (R u22 Z1097 22) u30 30),(R Z4924 u76 76),(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨Z2141,Z5728,Z2141,Z2141⟩,⟨(R u127 Z3049 127),(R (R Z6392 u88 88) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z484,Z4168,(R Z7217 u82 82),Z484⟩,⟨Z1341,(R Z5049 u76 76),Z1341,Z1341⟩,⟨Z2319,Z5979,Z2319,Z2319⟩,⟨(R u127 Z3249 127),(R Z6591 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4542,(R Z7500 u88 88),(R u94 Z713 94)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5230 u90 90),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u113 Z2534 113),Z6107,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,Z6747,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3729,Z6945,(R u65 Z118 65)⟩,⟨Z973,(R Z4823 u90 90),Z7813,Z973⟩,⟨Z1977,(R Z5525 u90 90),Z1977,Z1977⟩,⟨Z2860,Z6262,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z334 79),Z4020,(R Z7093 u88 88),(R u79 Z334 79)⟩,⟨(R Z1179 u88 88),(R Z4960 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2167,Z5818,Z2167,Z2167⟩,⟨Z3101,(R Z6438 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z555 79),Z4248,(R (R Z7262 u82 82) u116 116),(R u79 Z555 79)⟩,⟨Z1390,Z5095,Z1390,Z1390⟩,⟨(R u38 Z2357 38),(R Z6018 u116 116),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3269 63),Z6626,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4665,(R Z7531 u88 88),(R u79 Z743 79)⟩,⟨Z1631,Z5262,Z1631,Z1631⟩,⟨(R u49 Z2550 49),Z6134,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3531,(R Z6776 u116 116),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,Z6840,(R u1 Z18 1)⟩,⟨(R u15 Z765 15),(R Z4736 u76 76),Z7596,(R u15 Z765 15)⟩,⟨(R Z1786 u36 36),Z5305,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2665,(R Z6172 u82 82),Z2665,Z2665⟩⟩,⟨⟨(R u100 Z183 100),Z3771,Z6993,(R u100 Z183 100)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z4883,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u104 Z2076 104),(R Z5574 u90 90),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2952 113),Z6314,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4063 u76 76),(R Z7171 u116 116),(R u104 Z392 104)⟩,⟨Z1207,(R Z4989 u76 76),Z1207,Z1207⟩,⟨Z2215,Z5853,Z2215,Z2215⟩,⟨(R u127 Z3166 127),Z6536,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4394 u90 90),(R (R Z7317 u88 88) u116 116),(R u79 Z646 79)⟩,⟨Z1411,Z5165,Z1411,Z1411⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6052,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,Z6700,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3637,(R Z6898 u116 116),Z35⟩,⟨(R u113 (R u65 Z856 65) 113),Z4760,(R Z7631 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,Z5450,Z1871,Z1871⟩,⟨(R u113 Z2743 113),(R Z6202 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z244,Z3847,(R Z7037 u82 82),Z244⟩,⟨(R Z1074 u86 86),(R Z4908 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2116,Z5636,Z2116,Z2116⟩,⟨(R u126 Z2997 126),(R Z6362 u88 88),(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4114 u76 76),(R Z7201 u82 82),(R u65 Z452 65)⟩,⟨Z1292,(R Z5034 u76 76),Z1292,Z1292⟩,⟨(R u44 Z2254 44),Z5960,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u126 (R u94 Z3223 94) 126),Z6566,(R u126 (R u94 Z3223 94) 126),(R u126 (R u94 Z3223 94) 126)⟩⟩,⟨⟨(R Z697 u30 30),Z4498,Z7452,(R Z697 u30 30)⟩,⟨(R Z1470 u30 30),(R Z5208 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2518 49),(R Z6090 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3412,Z6723,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3683,(R Z6918 u88 88),(R u65 Z70 65)⟩,⟨Z951,Z4800,Z7744,Z951⟩,⟨(R u38 Z1930 38),Z5495,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2826 63),(R Z6232 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3982,Z7074,(R (R Z298 u86 86) u102 102)⟩,⟨Z1129,(R Z4930 u76 76),Z1129,Z1129⟩,⟨Z2145,Z5734,Z2145,Z2145⟩,⟨(R u127 Z3057 127),(R Z6399 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4178,(R Z7223 u82 82),(R (R Z506 u76 76) u90 90)⟩,⟨Z1366,Z5058,Z1366,Z1366⟩,⟨Z2328,Z5992,Z2328,Z2328⟩,⟨(R u127 Z3253 127),Z6596,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u94 Z717 94),Z4628,(R Z7506 u88 88),(R u94 Z717 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5236,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6112,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3467,(R Z6751 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3737,(R Z6950 u88 88),(R u65 Z129 65)⟩,⟨Z977,Z4834,Z7851,Z977⟩,⟨(R u104 Z2004 104),(R Z5535 u90 90),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2882 u40 40),Z6278,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z4028,(R Z7104 u116 116),(R u79 Z343 79)⟩,⟨(R u22 Z1184 22),(R Z4964 u76 76),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2171,Z5823,Z2171,Z2171⟩,⟨(R Z3120 u108 108),Z6444,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u44 Z569 44),Z4326,(R Z7270 u82 82),(R u44 Z569 44)⟩,⟨Z1395,(R Z5104 u90 90),Z1395,Z1395⟩,⟨(R u38 Z2366 38),Z6023,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3273 63),Z6660,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4678,(R Z7538 u88 88),(R u79 Z747 79)⟩,⟨Z1659,Z5266,Z1659,Z1659⟩,⟨(R u113 Z2575 113),Z6140,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3540,Z6791,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,(R Z6878 u116 116),(R u65 Z22 65)⟩,⟨(R u79 Z786 79),(R Z4740 u76 76),(R Z7602 u116 116),(R u79 Z786 79)⟩,⟨Z1791,(R Z5418 u90 90),Z1791,Z1791⟩,⟨(R Z2672 u36 36),(R (R Z6179 u82 82) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u1 Z200 1),Z3794,Z7001,(R u1 Z200 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z4887,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2095,(R Z5581 u90 90),Z2095,Z2095⟩,⟨(R u113 Z2958 113),Z6326,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,(R Z4076 u76 76),(R Z7178 u82 82),Z406⟩,⟨Z1248,(R Z4999 u76 76),Z1248,Z1248⟩,⟨Z2235,Z5858,Z2235,Z2235⟩,⟨(R u126 Z3211 126),Z6546,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4413 u90 90),(R Z7340 u116 116),(R u79 Z657 79)⟩,⟨Z1425,Z5172,Z1425,Z1425⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6063,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3341,(R Z6706 u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R Z6902 u82 82),(R u1 Z39 1)⟩,⟨Z888,Z4766,Z7650,Z888⟩,⟨(R u38 Z1879 38),Z5460,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2753,(R Z6211 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u38 Z256 38),Z3861,(R Z7041 u82 82),(R u38 Z256 38)⟩,⟨(R u22 Z1080 22),(R Z4914 u76 76),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2133,Z5656,Z2133,Z2133⟩,⟨(R u126 Z3008 126),(R Z6368 u88 88),(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨Z471,Z4130,(R (R Z7206 u82 82) u88 88),Z471⟩,⟨Z1302,(R Z5039 u76 76),Z1302,Z1302⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5966,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3234 63),Z6572,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u94 Z705 94),Z4522,(R Z7489 u88 88),(R u94 Z705 94)⟩,⟨(R u94 Z1480 94),Z5219,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2526 113),Z6095,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3434,Z6729,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3697,Z6933,(R u1 Z90 1)⟩,⟨Z964,Z4808,Z7758,Z964⟩,⟨(R u38 Z1934 38),Z5504,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2841 127),Z6242,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z3994 u90 90),(R Z7082 u88 88),(R u15 Z305 15)⟩,⟨Z1154,(R Z4934 u76 76),Z1154,Z1154⟩,⟨(R u44 Z2149 44),Z5740,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3068,Z6411,Z3068,Z3068⟩⟩,⟨⟨(R Z510 u90 90),(R Z4198 u90 90),(R (R Z7235 u82 82) u116 116),(R Z510 u90 90)⟩,⟨Z1375,Z5065,Z1375,Z1375⟩,⟨Z2344,Z5998,Z2344,Z2344⟩,⟨(R u127 Z3257 127),Z6608,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4644,(R Z7511 u88 88),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5245,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2542 49),Z6118,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3495,(R Z6756 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z153,Z3742,(R (R Z6956 u88 88) u116 116),Z153⟩,⟨Z981,Z4845,Z981,Z981⟩,⟨(R u104 Z2010 104),(R Z5540 u90 90),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2888 104),(R Z6284 u116 116),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z353,Z4036,Z7131,Z353⟩,⟨Z1190,(R (R Z4972 u76 76) u90 90),Z1190,Z1190⟩,⟨Z2181,Z5830,Z2181,Z2181⟩,⟨Z3124,Z6458,Z3124,Z3124⟩⟩,⟨⟨(R u44 Z580 44),Z4344,(R Z7288 u82 82),(R u44 Z580 44)⟩,⟨Z1399,(R Z5112 u90 90),Z1399,Z1399⟩,⟨Z2378,Z6030,Z2378,Z2378⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6666,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4688,(R Z7545 u88 88),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5289,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),Z6154,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3551,(R Z6802 u88 88),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R Z6887 u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z793 79),(R Z4746 u76 76),(R Z7609 u116 116),(R u79 Z793 79)⟩,⟨(R u100 Z1800 100),(R Z5427 u90 90),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2707 49),(R Z6184 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3823,Z7014,(R u65 Z225 65)⟩,⟨(R u22 Z1032 22),Z4894,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2105,Z5594,Z2105,Z2105⟩,⟨Z2975,Z6342,Z2975,Z2975⟩⟩,⟨⟨(R u65 Z434 65),(R Z4096 u76 76),(R (R Z7188 u82 82) u88 88),(R u65 Z434 65)⟩,⟨Z1280,(R Z5006 u76 76),Z1280,Z1280⟩,⟨(R Z2240 u108 108),Z5866,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u126 Z3215 126),Z6555,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨Z669,Z4444,(R Z7407 u88 88),Z669⟩,⟨(R (R Z1441 u76 76) u90 90),Z5176,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R Z2478 u40 40),Z6068,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3357,Z6713,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R Z6907 u82 82),(R u1 Z43 1)⟩,⟨Z926,Z4776,Z7665,Z926⟩,⟨Z1911,Z5484,Z1911,Z1911⟩,⟨(R u38 (R u22 Z2769 22) 38),(R Z6220 u82 82),(R u38 (R u22 Z2769 22) 38),(R u38 (R u22 Z2769 22) 38)⟩⟩,⟨⟨(R u38 (R u22 Z266 22) 38),Z3881,(R (R Z7050 u82 82) u116 116),(R u38 (R u22 Z266 22) 38)⟩,⟨(R u22 Z1088 22),(R Z4918 u76 76),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u44 Z2137 44),Z5702,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3031 63),(R Z6387 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z478,Z4146,(R (R (R Z7212 u82 82) u88 88) u116 116),Z478⟩,⟨(R Z1309 u30 30),(R Z5044 u76 76),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2300,(R Z5974 u88 88),Z2300,Z2300⟩,⟨(R u63 Z3241 63),Z6586,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4534,(R Z7495 u88 88),(R u94 Z709 94)⟩,⟨Z1490,(R Z5224 u90 90),Z1490,Z1490⟩,⟨(R u113 Z2530 113),(R Z6102 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3454,(R Z6734 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3706,Z6940,(R u1 Z104 1)⟩,⟨Z969,(R Z4813 u90 90),(R Z7767 u116 116),Z969⟩,⟨(R u38 Z1944 38),(R Z5515 u90 90),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2850 127),Z6254,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4004,(R Z7087 u88 88),(R u15 Z318 15)⟩,⟨Z1171,(R Z4954 u76 76),Z1171,Z1171⟩,⟨Z2153,Z5747,Z2153,Z2153⟩,⟨(R u44 Z3085 44),Z6426,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4238,(R Z7253 u82 82),(R u15 Z519 15)⟩,⟨Z1382,Z5069,Z1382,Z1382⟩,⟨Z2349,Z6008,Z2349,Z2349⟩,⟨(R u127 Z3261 127),(R Z6620 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4656,(R Z7527 u88 88),(R u15 Z735 15)⟩,⟨(R Z1627 u30 30),Z5255,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u49 Z2546 49),Z6123,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3505,(R Z6762 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3759,Z6969,(R Z165 u36 36)⟩,⟨Z985,Z4853,Z985,Z985⟩,⟨Z2029,(R Z5564 u90 90),Z2029,Z2029⟩,⟨(R u49 Z2920 49),Z6292,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z375 u40 40),Z4044,Z7144,(R Z375 u40 40)⟩,⟨(R u22 Z1194 22),(R (R Z4976 u76 76) u90 90),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R Z2185 u108 108),Z5838,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z6482 u116 116),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z586,Z4354,(R Z7292 u82 82),Z586⟩,⟨Z1403,Z5125,Z1403,Z1403⟩,⟨(R u126 Z2386 126),(R Z6036 u82 82),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u127 Z3297 127),Z6672,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4710,(R Z7556 u88 88),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5294,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6159 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3564,Z6809,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,Z6817,(R u1 Z6 1)⟩,⟨(R u15 Z762 15),Z4724,(R (R Z7565 u88 88) u116 116),(R u15 Z762 15)⟩,⟨(R u100 Z1754 100),Z5301,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2652,Z6166,Z2652,Z2652⟩⟩,⟨⟨(R u100 Z177 100),Z3764,Z6980,(R u100 Z177 100)⟩,⟨Z990,Z4877,Z990,Z990⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5570 u90 90),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u113 Z2943 113),Z6310,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4056 u76 76),Z7162,(R u104 Z383 104)⟩,⟨Z1199,(R Z4985 u76 76),Z1199,Z1199⟩,⟨(R u44 Z2191 44),Z5847,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3163 127),Z6492,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4364,(R Z7310 u88 88),(R u15 Z622 15)⟩,⟨Z1408,Z5143,Z1408,Z1408⟩,⟨Z2401,(R Z6047 u88 88),Z2401,Z2401⟩,⟨Z3320,Z6695,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,Z6893,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4753,(R Z7627 u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5440,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u113 Z2733 113),(R Z6198 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3832,(R Z7034 u116 116),(R u65 Z237 65)⟩,⟨(R Z1070 u86 86),(R Z4904 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2112,Z5632,Z2112,Z2112⟩,⟨(R Z2991 u62 62),(R Z6352 u88 88),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4108 u76 76),(R Z7198 u82 82),(R u65 Z447 65)⟩,⟨Z1287,(R Z5030 u76 76),Z1287,Z1287⟩,⟨(R u44 Z2248 44),Z5956,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u126 Z3220 126),Z6562,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R Z694 u30 30),Z4482,Z7422,(R Z694 u30 30)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5187,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2515 49),Z6080,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3395,Z6718,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,(R (R Z6914 u82 82) u116 116),(R u65 Z65 65)⟩,⟨Z948,Z4781,Z7733,Z948⟩,⟨(R Z1922 u102 102),Z5491,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2811 63),(R Z6227 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z295 u102 102),(R Z3976 u76 76),Z7069,(R Z295 u102 102)⟩,⟨(R (R u22 Z1098 22) u30 30),(R Z4925 u76 76),(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨Z2142,Z5730,Z2142,Z2142⟩,⟨(R u127 Z3050 127),(R Z6394 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z485,Z4170,(R Z7218 u82 82),Z485⟩,⟨Z1362,(R Z5051 u76 76),Z1362,Z1362⟩,⟨Z2321,Z5980,Z2321,Z2321⟩,⟨(R u127 Z3250 127),(R Z6592 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u94 Z714 94),Z4544,(R Z7502 u88 88),(R u94 Z714 94)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z5231 u90 90),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R u113 Z2535 113),Z6108,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3462,(R Z6748 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3732,(R Z6946 u88 88),(R u65 Z126 65)⟩,⟨Z974,(R Z4824 u90 90),Z7814,Z974⟩,⟨(R Z1998 u40 40),(R Z5528 u90 90),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2872,Z6264,Z2872,Z2872⟩⟩,⟨⟨(R u79 Z335 79),Z4022,(R Z7094 u88 88),(R u79 Z335 79)⟩,⟨(R Z1180 u88 88),(R Z4961 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2168,Z5819,Z2168,Z2168⟩,⟨Z3110,(R Z6440 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z556 79),(R Z4314 u90 90),(R Z7263 u82 82),(R u79 Z556 79)⟩,⟨Z1392,Z5098,Z1392,Z1392⟩,⟨(R u38 Z2359 38),(R Z6019 u116 116),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3270 63),Z6628,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4667,(R Z7535 u88 88),(R u79 Z744 79)⟩,⟨(R u94 Z1644 94),Z5263,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2551 49),Z6135,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3533,Z6777,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R Z6845 u116 116),(R u65 Z19 65)⟩,⟨(R u15 Z766 15),(R (R Z4737 u76 76) u90 90),Z7597,(R u15 Z766 15)⟩,⟨(R Z1787 u36 36),Z5307,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2668 u36 36),(R Z6174 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u100 Z186 100),Z3773,Z6995,(R u100 Z186 100)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z4884,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5575 u90 90),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2953 113),Z6316,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4064 u76 76),(R (R Z7174 u82 82) u88 88),(R u104 Z394 104)⟩,⟨Z1235,(R Z4995 u76 76),Z1235,Z1235⟩,⟨Z2229,Z5854,Z2229,Z2229⟩,⟨(R u126 Z3208 126),Z6538,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4396 u90 90),(R Z7318 u88 88),(R u79 Z647 79)⟩,⟨Z1412,Z5166,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6054,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3327,(R Z6702 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,Z6899,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4761,Z7644,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1873 38),Z5451,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2744 113),(R Z6203 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z247,Z3848,(R Z7038 u82 82),Z247⟩,⟨Z1075,(R Z4909 u76 76),Z1075,Z1075⟩,⟨Z2121,Z5647,Z2121,Z2121⟩,⟨(R u126 Z3002 126),(R Z6363 u88 88),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨Z455,(R Z4116 u76 76),(R (R Z7202 u82 82) u88 88),Z455⟩,⟨Z1296,(R Z5036 u76 76),Z1296,Z1296⟩,⟨(R u44 Z2255 44),(R Z5962 u82 82),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u126 Z3224 126),Z6568,(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨Z702,Z4500,Z7485,Z702⟩,⟨(R Z1471 u30 30),Z5211,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2522 49),(R Z6091 u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3417,Z6725,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3684,(R Z6929 u116 116),(R Z87 u82 82)⟩,⟨Z952,Z4801,Z7746,Z952⟩,⟨(R u38 Z1931 38),Z5497,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2834 127),Z6236,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3984,Z7078,(R (R Z299 u86 86) u102 102)⟩,⟨Z1130,(R Z4931 u76 76),Z1130,Z1130⟩,⟨Z2146,Z5735,Z2146,Z2146⟩,⟨(R u127 Z3061 127),(R Z6400 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4180,(R (R Z7224 u82 82) u116 116),(R Z507 u76 76)⟩,⟨Z1369,(R Z5059 u90 90),Z1369,Z1369⟩,⟨Z2330,Z5994,Z2330,Z2330⟩,⟨(R u127 Z3254 127),Z6598,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z719,Z4634,(R Z7508 u88 88),Z719⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5240,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2539 113),(R Z6114 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3488,(R Z6752 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3738,(R Z6951 u88 88),(R u65 Z130 65)⟩,⟨Z978,Z4835,(R Z7852 u116 116),Z978⟩,⟨(R u104 Z2006 104),(R Z5536 u90 90),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2883 u40 40),Z6280,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z4030,Z7105,(R u79 Z344 79)⟩,⟨(R u22 Z1185 22),(R (R Z4966 u76 76) u90 90),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2172,Z5824,Z2172,Z2172⟩,⟨(R (R Z3121 u108 108) u116 116),Z6446,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u44 Z574 44),Z4328,(R (R Z7280 u82 82) u116 116),(R u44 Z574 44)⟩,⟨Z1396,(R Z5108 u90 90),Z1396,Z1396⟩,⟨(R Z2371 u62 62),Z6024,(R Z2371 u62 62),(R Z2371 u62 62)⟩,⟨(R u63 Z3274 63),(R Z6662 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4680,(R Z7542 u88 88),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5285,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6146,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3542,(R Z6794 u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R Z6881 u116 116),(R u65 Z23 65)⟩,⟨(R u79 Z787 79),(R Z4743 u76 76),Z7604,(R u79 Z787 79)⟩,⟨(R u100 Z1796 100),(R Z5420 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2673 u36 36),(R (R Z6180 u82 82) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u1 Z201 1),Z3797,Z7007,(R u1 Z201 1)⟩,⟨Z1023,Z4890,Z1023,Z1023⟩,⟨Z2096,(R Z5582 u90 90),Z2096,Z2096⟩,⟨Z2961,Z6328,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z414 1),(R Z4080 u76 76),(R (R Z7185 u82 82) u116 116),(R u1 Z414 1)⟩,⟨Z1259,(R Z5000 u76 76),Z1259,Z1259⟩,⟨(R Z2236 u108 108),Z5860,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 (R u94 Z3212 94) 126),Z6547,(R u126 (R u94 Z3212 94) 126),(R u126 (R u94 Z3212 94) 126)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4415 u90 90),(R Z7395 u116 116),(R u79 Z658 79)⟩,⟨Z1427,Z5173,Z1427,Z1427⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6064,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3351,(R Z6708 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R (R Z6903 u82 82) u88 88),(R u1 Z40 1)⟩,⟨Z917,Z4769,Z7651,Z917⟩,⟨Z1885,Z5461,Z1885,Z1885⟩,⟨(R u38 Z2756 38),(R Z6212 u82 82),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u22 Z261 22),Z3866,(R Z7043 u82 82),(R u22 Z261 22)⟩,⟨(R u22 Z1082 22),(R Z4915 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2134,Z5688,Z2134,Z2134⟩,⟨(R Z3015 u90 90),(R Z6372 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z472,(R Z4136 u90 90),(R (R Z7207 u82 82) u88 88),Z472⟩,⟨Z1303,(R Z5040 u76 76),Z1303,Z1303⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5968,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3235 63),Z6578,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z706,Z4524,(R Z7491 u88 88),Z706⟩,⟨(R u94 Z1481 94),Z5220,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2527 113),Z6096,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3437,Z6730,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3699,Z6934,(R u1 Z91 1)⟩,⟨Z965,Z4809,Z7764,Z965⟩,⟨(R u38 Z1941 38),Z5506,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2846 127),Z6244,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3996 u90 90),(R Z7083 u88 88),(R u15 Z308 15)⟩,⟨Z1155,(R Z4935 u76 76),Z1155,Z1155⟩,⟨(R u44 Z2150 44),Z5741,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3071,Z6412,Z3071,Z3071⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4212,(R Z7236 u82 82),(R (R Z511 u76 76) u90 90)⟩,⟨Z1376,Z5066,Z1376,Z1376⟩,⟨Z2345,Z6000,Z2345,Z2345⟩,⟨(R u127 Z3258 127),Z6615,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4649,(R Z7522 u88 88),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5251,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),Z6119,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3496,(R Z6758 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z158,Z3746,(R Z6957 u88 88),Z158⟩,⟨Z982,Z4846,Z982,Z982⟩,⟨(R u104 Z2013 104),(R Z5559 u90 90),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 Z2899 104),Z6286,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z356,Z4038,Z7133,Z356⟩,⟨Z1191,(R (R Z4973 u76 76) u90 90),Z1191,Z1191⟩,⟨Z2182,Z5832,Z2182,Z2182⟩,⟨(R u63 Z3137 63),Z6460,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u44 Z581 44),Z4346,(R Z7289 u82 82),(R u44 Z581 44)⟩,⟨Z1400,(R Z5113 u90 90),Z1400,Z1400⟩,⟨(R u126 Z2380 126),Z6032,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6667,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4694,(R Z7553 u88 88),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5290,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),Z6155,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3553,(R (R Z6803 u88 88) u116 116),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,Z6888,(R u65 Z27 65)⟩,⟨(R u79 Z794 79),(R Z4747 u76 76),Z7611,(R u79 Z794 79)⟩,⟨Z1808,(R Z5428 u90 90),Z1808,Z1808⟩,⟨(R u49 Z2719 49),(R Z6186 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3826,Z7025,(R u65 Z226 65)⟩,⟨Z1037,Z4896,Z1037,Z1037⟩,⟨Z2107,Z5601,Z2107,Z2107⟩,⟨Z2981,Z6344,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z437 65),(R Z4098 u76 76),(R Z7189 u82 82),(R u65 Z437 65)⟩,⟨(R Z1282 u90 90),(R Z5008 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2241,Z5869,Z2241,Z2241⟩,⟨(R u126 (R u94 Z3216 94) 126),Z6556,(R u126 (R u94 Z3216 94) 126),(R u126 (R u94 Z3216 94) 126)⟩⟩,⟨⟨Z671,Z4456,(R (R Z7408 u88 88) u116 116),Z671⟩,⟨(R Z1442 u90 90),Z5178,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u104 Z2495 104),Z6069,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3359,(R Z6714 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R Z6908 u82 82),(R u1 Z44 1)⟩,⟨Z934,Z4777,Z7677,Z934⟩,⟨Z1912,Z5486,Z1912,Z1912⟩,⟨(R u126 Z2781 126),(R (R Z6222 u82 82) u116 116),(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨(R u38 (R u22 Z267 22) 38),Z3882,(R Z7051 u82 82),(R u38 (R u22 Z267 22) 38)⟩,⟨(R u22 Z1089 22),(R Z4919 u76 76),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u44 Z2138 44),Z5703,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3036 63),(R Z6388 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z481,Z4148,(R (R Z7213 u82 82) u88 88),Z481⟩,⟨(R Z1310 u30 30),(R Z5045 u76 76),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2302,(R Z5975 u88 88),Z2302,Z2302⟩,⟨(R u63 Z3244 63),Z6587,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z710,Z4536,(R Z7497 u88 88),Z710⟩,⟨Z1499,(R Z5227 u90 90),Z1499,Z1499⟩,⟨(R u113 Z2531 113),(R Z6103 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3455,Z6735,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,Z6942,(R u65 Z115 65)⟩,⟨Z970,(R Z4815 u90 90),Z7768,Z970⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z5517 u90 90),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u127 Z2852 127),Z6256,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4006,(R Z7089 u88 88),(R u15 Z320 15)⟩,⟨Z1174,(R Z4955 u76 76),Z1174,Z1174⟩,⟨Z2154,Z5748,Z2154,Z2154⟩,⟨Z3086,Z6428,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z531 15),Z4240,(R (R Z7254 u82 82) u116 116),(R u15 Z531 15)⟩,⟨Z1387,Z5070,Z1387,Z1387⟩,⟨(R u38 Z2350 38),Z6014,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3262 127),Z6622,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4658,(R (R Z7528 u88 88) u116 116),(R u15 Z739 15)⟩,⟨(R Z1628 u30 30),Z5256,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u49 Z2547 49),Z6130,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3506,(R Z6763 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3760,Z6972,(R Z166 u36 36)⟩,⟨Z986,Z4855,Z986,Z986⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5566 u90 90),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u49 Z2921 49),(R Z6294 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4049 u76 76),Z7146,(R Z376 u40 40)⟩,⟨(R u22 Z1195 22),(R (R Z4977 u76 76) u90 90),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R Z2186 u108 108),Z5839,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z6483 u116 116),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z618,Z4356,(R Z7293 u88 88),Z618⟩,⟨Z1404,Z5131,Z1404,Z1404⟩,⟨Z2387,Z6038,Z2387,Z2387⟩,⟨(R u127 Z3299 127),(R Z6690 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4712,(R (R Z7561 u88 88) u116 116),(R u79 Z757 79)⟩,⟨Z1712,Z5295,Z1712,Z1712⟩,⟨(R u113 Z2634 113),(R Z6160 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3566,Z6810,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3577,(R Z6826 u116 116),(R u1 Z7 1)⟩,⟨(R u15 Z763 15),(R Z4733 u76 76),(R Z7566 u88 88),(R u15 Z763 15)⟩,⟨(R Z1763 u102 102),Z5303,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2654,Z6168,Z2654,Z2654⟩⟩,⟨⟨Z179,Z3765,Z6981,Z179⟩,⟨Z1004,Z4879,Z1004,Z1004⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5572 u90 90),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u113 Z2946 113),Z6311,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4061 u76 76),Z7168,(R u104 Z386 104)⟩,⟨Z1201,(R Z4987 u76 76),Z1201,Z1201⟩,⟨(R u44 Z2193 44),Z5848,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3164 127),Z6534,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4374 u90 90),(R Z7312 u88 88),(R u15 Z634 15)⟩,⟨Z1409,Z5144,Z1409,Z1409⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6048 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3323,Z6696,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,Z6895,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4754 u90 90),Z7628,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5441,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2738 113),(R Z6199 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3842,(R Z7035 u116 116),(R u65 Z238 65)⟩,⟨(R Z1071 u86 86),(R Z4906 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2113,Z5634,Z2113,Z2113⟩,⟨(R u126 Z2992 126),(R Z6354 u88 88),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4110 u76 76),(R (R Z7199 u82 82) u116 116),(R u65 Z449 65)⟩,⟨Z1290,(R Z5032 u76 76),Z1290,Z1290⟩,⟨(R u44 Z2249 44),Z5958,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u126 (R u94 Z3221 94) 126),Z6563,(R u126 (R u94 Z3221 94) 126),(R u126 (R u94 Z3221 94) 126)⟩⟩,⟨⟨(R Z695 u30 30),Z4486,Z7449,(R Z695 u30 30)⟩,⟨Z1447,Z5188,Z1447,Z1447⟩,⟨(R u49 Z2516 49),Z6087,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3397,Z6721,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,(R Z6915 u82 82),(R u65 Z66 65)⟩,⟨Z949,Z4782,Z7739,Z949⟩,⟨Z1923,Z5492,Z1923,Z1923⟩,⟨(R u63 Z2814 63),(R Z6228 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3978,Z7070,(R (R Z296 u86 86) u102 102)⟩,⟨(R (R u22 Z1100 22) u30 30),(R Z4926 u76 76),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨Z2143,Z5732,Z2143,Z2143⟩,⟨(R u127 Z3051 127),(R Z6396 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z492,Z4174,(R Z7219 u82 82),Z492⟩,⟨Z1363,(R Z5052 u76 76),Z1363,Z1363⟩,⟨Z2326,Z5982,Z2326,Z2326⟩,⟨(R u127 Z3251 127),Z6594,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z715,Z4548,(R Z7503 u88 88),Z715⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z5232 u90 90),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u113 Z2536 113),Z6110,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3463,(R Z6749 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R Z6947 u88 88),(R u65 Z127 65)⟩,⟨Z975,Z4827,Z7839,Z975⟩,⟨(R Z2001 u40 40),(R Z5530 u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2877,Z6270,Z2877,Z2877⟩⟩,⟨⟨(R u79 Z340 79),Z4024,Z7097,(R u79 Z340 79)⟩,⟨Z1181,(R Z4962 u76 76),Z1181,Z1181⟩,⟨Z2169,Z5820,Z2169,Z2169⟩,⟨(R (R Z3118 u108 108) u116 116),Z6442,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z557 79),Z4318,(R Z7264 u82 82),(R u79 Z557 79)⟩,⟨Z1393,Z5099,Z1393,Z1393⟩,⟨Z2361,(R Z6020 u116 116),Z2361,Z2361⟩,⟨(R u63 Z3271 63),Z6658,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4668,(R (R Z7536 u88 88) u116 116),(R u79 Z745 79)⟩,⟨(R u94 Z1645 94),Z5264,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2572 113),Z6136,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3536,(R Z6779 u88 88),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z6846,(R u65 Z20 65)⟩,⟨(R u15 Z767 15),(R Z4738 u76 76),Z7599,(R u15 Z767 15)⟩,⟨(R Z1788 u36 36),Z5308,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2670 u36 36),(R Z6176 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z188 u76 76),Z3774,Z6997,(R Z188 u76 76)⟩,⟨(R (R Z1020 u82 82) u116 116),Z4885,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2083,(R Z5577 u90 90),Z2083,Z2083⟩,⟨(R u113 Z2955 113),Z6318,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4068 u76 76) u90 90),(R Z7175 u82 82),(R u104 Z397 104)⟩,⟨Z1236,(R Z4996 u76 76),Z1236,Z1236⟩,⟨Z2230,Z5855,Z2230,Z2230⟩,⟨(R u126 Z3209 126),Z6539,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4408 u90 90),(R Z7319 u88 88),(R u79 Z648 79)⟩,⟨Z1413,Z5168,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6056,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3328,(R Z6703 u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,Z6900,(R u1 Z37 1)⟩,⟨(R u22 Z875 22),Z4764,Z7646,(R u22 Z875 22)⟩,⟨(R u38 Z1874 38),Z5452,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2745 113),(R Z6204 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z249,Z3849,(R (R Z7039 u82 82) u88 88),Z249⟩,⟨(R u22 Z1077 22),(R Z4910 u76 76),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2130,Z5648,Z2130,Z2130⟩,⟨(R u126 Z3003 126),(R Z6364 u88 88),(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨Z459,Z4122,(R (R Z7203 u82 82) u88 88),Z459⟩,⟨Z1297,(R Z5037 u76 76),Z1297,Z1297⟩,⟨(R u44 Z2258 44),(R Z5963 u82 82),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3232 63),Z6570,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u94 Z703 94),Z4502,(R Z7486 u116 116),(R u94 Z703 94)⟩,⟨(R u94 Z1478 94),Z5215,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2524 49),(R Z6092 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3418,Z6727,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3686,Z6930,Z88⟩,⟨Z960,Z4802,Z7755,Z960⟩,⟨(R u38 Z1932 38),Z5499,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2837 127),(R Z6238 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z300,Z3990,Z7080,Z300⟩,⟨Z1151,(R Z4932 u76 76),Z1151,Z1151⟩,⟨(R u44 Z2147 44),Z5736,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3062 127),Z6402,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4184,(R Z7225 u82 82),(R (R Z508 u76 76) u90 90)⟩,⟨Z1370,Z5060,Z1370,Z1370⟩,⟨Z2342,Z5995,Z2342,Z2342⟩,⟨(R u127 Z3255 127),Z6600,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4636,(R (R Z7509 u88 88) u116 116),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5243,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6115 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3489,(R Z6754 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3739,(R Z6953 u88 88),Z139⟩,⟨Z979,Z4836,Z979,Z979⟩,⟨(R u104 Z2007 104),(R Z5538 u90 90),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2884 u40 40),(R Z6282 u116 116),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z4032,Z7116,(R u79 Z346 79)⟩,⟨(R u22 Z1186 22),(R (R Z4967 u76 76) u90 90),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2179,Z5826,Z2179,Z2179⟩,⟨(R (R Z3122 u108 108) u116 116),Z6448,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u44 Z578 44),Z4341,(R Z7281 u82 82),(R u44 Z578 44)⟩,⟨Z1397,(R Z5110 u90 90),Z1397,Z1397⟩,⟨Z2375,Z6026,Z2375,Z2375⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6663 u116 116),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4684,(R (R Z7543 u88 88) u116 116),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5287,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,Z6147,Z2594,Z2594⟩,⟨Z3547,(R Z6796 u88 88),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R Z6884 u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z788 79),(R Z4744 u76 76),Z7606,(R u79 Z788 79)⟩,⟨(R u100 Z1798 100),(R Z5424 u90 90),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2700,(R Z6182 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z213 1),Z3799,Z7010,(R u1 Z213 1)⟩,⟨(R u22 Z1025 22),Z4891,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2099,(R Z5584 u90 90),Z2099,Z2099⟩,⟨Z2965,Z6336,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),(R Z4092 u76 76),(R Z7186 u82 82),(R u1 Z415 1)⟩,⟨Z1260,(R Z5004 u76 76),Z1260,Z1260⟩,⟨(R Z2237 u108 108),Z5863,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u126 (R u94 Z3213 94) 126),Z6548,(R u126 (R u94 Z3213 94) 126),(R u126 (R u94 Z3213 94) 126)⟩⟩,⟨⟨(R u79 Z659 79),Z4428,(R Z7399 u88 88),(R u79 Z659 79)⟩,⟨Z1429,Z5174,Z1429,Z1429⟩,⟨Z2454,Z6066,Z2454,Z2454⟩,⟨Z3352,Z6710,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R Z6904 u82 82),(R u1 Z41 1)⟩,⟨Z922,(R Z4770 u90 90),Z7658,Z922⟩,⟨Z1886,Z5462,Z1886,Z1886⟩,⟨(R u22 Z2757 22),(R Z6218 u82 82),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u38 Z262 38),Z3868,(R Z7044 u82 82),(R u38 Z262 38)⟩,⟨(R u22 Z1083 22),(R Z4916 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2135,Z5689,Z2135,Z2135⟩,⟨Z3018,(R Z6379 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z475,Z4140,(R (R Z7209 u82 82) u88 88),Z475⟩,⟨Z1304,(R Z5042 u76 76),Z1304,Z1304⟩,⟨(R u44 (R Z2266 u36 36) 44),Z5970,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u63 Z3237 63),Z6579,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u94 Z707 94),Z4528,(R Z7492 u88 88),(R u94 Z707 94)⟩,⟨(R u94 Z1482 94),(R Z5222 u90 90),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2528 113),Z6098,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3451,(R Z6731 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3703,Z6936,(R u1 Z92 1)⟩,⟨Z966,Z4810,Z7765,Z966⟩,⟨(R u38 Z1942 38),(R Z5510 u90 90),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2847 127),Z6246,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3998,(R Z7085 u88 88),(R u15 Z309 15)⟩,⟨Z1167,(R (R Z4952 u76 76) u90 90),Z1167,Z1167⟩,⟨(R u44 Z2151 44),Z5743,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u44 Z3079 44),Z6414,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z512,Z4226,(R Z7237 u82 82),Z512⟩,⟨Z1377,Z5067,Z1377,Z1377⟩,⟨Z2347,Z6006,Z2347,Z2347⟩,⟨(R u127 Z3259 127),Z6616,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4650,(R Z7523 u88 88),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5253,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2544 49),Z6120,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3498,(R Z6760 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3756,(R Z6958 u88 88),(R Z163 u36 36)⟩,⟨Z983,Z4847,Z983,Z983⟩,⟨Z2015,(R Z5560 u90 90),Z2015,Z2015⟩,⟨(R (R Z2907 u88 88) u116 116),Z6288,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z359,Z4040,Z7135,Z359⟩,⟨Z1192,(R (R Z4974 u76 76) u90 90),Z1192,Z1192⟩,⟨(R Z2183 u108 108),Z5833,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3139 63),Z6470,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u44 Z583 44),Z4348,(R (R Z7290 u82 82) u116 116),(R u44 Z583 44)⟩,⟨Z1401,Z5120,Z1401,Z1401⟩,⟨Z2381,(R Z6034 u82 82),Z2381,Z2381⟩,⟨(R u127 Z3295 127),Z6668,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4696,(R (R Z7554 u88 88) u116 116),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5292,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),Z6156,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3560,(R Z6804 u88 88),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,Z6889,(R u65 Z28 65)⟩,⟨(R Z810 u76 76),(R Z4748 u76 76),Z7619,(R Z810 u76 76)⟩,⟨Z1817,(R Z5429 u90 90),Z1817,Z1817⟩,⟨(R u113 Z2727 113),(R Z6194 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R Z7031 u116 116),(R u65 Z227 65)⟩,⟨Z1063,Z4898,Z1063,Z1063⟩,⟨Z2108,Z5604,Z2108,Z2108⟩,⟨(R Z2986 u62 62),Z6346,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4100 u76 76),(R Z7190 u82 82),(R u65 Z440 65)⟩,⟨(R Z1283 u90 90),(R Z5009 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2243 44),(R Z5942 u116 116),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u126 Z3217 126),(R Z6558 u116 116),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨Z689,Z4464,(R Z7409 u88 88),Z689⟩,⟨(R (R Z1443 u76 76) u90 90),Z5179,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2503 u108 108),Z6070,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3392,Z6715,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,(R Z6909 u82 82),(R u1 Z45 1)⟩,⟨Z935,Z4778,Z7683,Z935⟩,⟨(R Z1918 u102 102),Z5488,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u126 Z2790 126),(R (R Z6223 u82 82) u116 116),(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨Z275,Z3883,(R Z7052 u82 82),Z275⟩,⟨(R u22 Z1092 22),(R Z4922 u76 76),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u44 Z2139 44),Z5705,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3037 63),(R (R Z6390 u88 88) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z482,Z4158,(R (R Z7214 u82 82) u88 88),Z482⟩,⟨(R Z1311 u30 30),(R Z5047 u76 76),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2305,(R Z5976 u88 88),Z2305,Z2305⟩,⟨(R u63 Z3247 63),Z6588,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u94 Z711 94),Z4538,(R (R Z7498 u88 88) u116 116),(R u94 Z711 94)⟩,⟨(R u94 Z1529 94),(R Z5228 u90 90),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2532 113),(R Z6104 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,Z6736,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3725,(R Z6943 u116 116),(R u65 Z116 65)⟩,⟨Z971,(R Z4819 u90 90),Z7774,Z971⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5518 u90 90),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2855,Z6258,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z328 79),Z4008,(R Z7091 u88 88),(R u79 Z328 79)⟩,⟨(R Z1176 u88 88),(R Z4958 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2155,Z5750,Z2155,Z2155⟩,⟨(R u44 Z3087 44),Z6434,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4242,(R Z7255 u82 82),(R u79 Z550 79)⟩,⟨Z1388,Z5071,Z1388,Z1388⟩,⟨Z2352,Z6015,Z2352,Z2352⟩,⟨(R u127 Z3263 127),Z6623,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4660,(R Z7529 u88 88),(R u15 Z741 15)⟩,⟨(R Z1629 u30 30),Z5260,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2548 49),Z6131,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3527,(R Z6765 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3761,Z6974,(R Z167 u36 36)⟩,⟨Z987,Z4856,Z987,Z987⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5567 u90 90),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u49 Z2929 49),(R Z6296 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4051 u76 76),Z7148,(R Z377 u40 40)⟩,⟨(R u22 Z1196 22),(R Z4979 u76 76),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2187,Z5840,Z2187,Z2187⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z6484 u116 116),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4358,Z7305,(R u15 Z619 15)⟩,⟨Z1405,Z5134,Z1405,Z1405⟩,⟨(R u126 Z2390 126),Z6040,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u127 Z3300 127),(R Z6691 u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4714,(R Z7562 u88 88),(R u15 Z759 15)⟩,⟨(R Z1736 u36 36),Z5296,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2635 113),Z6162,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3569,Z6812,Z3569,Z3569⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40374 ok40374)
