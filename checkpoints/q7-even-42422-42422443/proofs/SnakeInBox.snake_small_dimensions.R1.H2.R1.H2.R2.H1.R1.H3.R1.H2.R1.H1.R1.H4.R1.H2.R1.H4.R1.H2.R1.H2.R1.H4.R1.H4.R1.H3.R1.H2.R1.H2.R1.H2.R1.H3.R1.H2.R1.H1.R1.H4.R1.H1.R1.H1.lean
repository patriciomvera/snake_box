import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s33524 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408225) (lf 747678909252026388) (lf 90117)) (node (lf 15100813469) (lf 6420223621556246741008) (lf 118760409792580) (lf 15100813469)) (node (lf 1695823) (lf 7822347324439237607470) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 105015306715186) (lf 16577896691) (lf 16577896691))) (node (node (lf 5033271307) (lf 927848735286345744) (lf 7453232293481722200100) (lf 5033271307)) (node (lf 10994736881380117200906) (lf 981870486713761816) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16443416725) (lf 1080987070501748826) (lf 16443416725) (lf 16443416725)) (node (lf 16712016089) (lf 127550328922192) (lf 16712016089) (lf 16712016089))) (node (node (lf 10738606220) (lf 113261241720910) (lf 9002812839971183280166) (lf 10738606220)) (node (lf 12013838485) (lf 954857689472204828) (lf 12013838485) (lf 12013838485)) (node (lf 1827023) (lf 1004410478438940684) (lf 1827023) (lf 1827023)) (node (lf 17248952545) (lf 1098968476816801800) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698127515) (lf 963886881576763476) (lf 127550328799280) (lf 14698127515)) (node (lf 1135011022429847708) (lf 9150539916047970631720) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1908841) (lf 105014367191076) (lf 1908841) (lf 1908841)) (node (lf 3162419) (lf 1098993765584617480) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1204363) (lf 3309933) (lf 81371108605972) (lf 1204363)) (node (lf 1315106069256880132) (lf 1008900884195442704) (lf 9002920943954426413126) (lf 1315106069256880132)) (node (lf 6510223439) (lf 1117024660661141550) (lf 6510223439) (lf 6510223439)) (node (lf 68727329300565) (lf 107758515519556) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 15944059559947) (lf 13087637528) (lf 1098968476816900132) (lf 15944059559947)) (node (lf 846771849111306380) (lf 113261241024536) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123709622509781) (lf 14497079391) (lf 123709622509781) (lf 123709622509781)) (node (lf 9298289549712696230074) (lf 14967046252) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161436819) (lf 138550009159804) (lf 91266713518118) (lf 14161436819)) (node (lf 65424633258023) (lf 9297978754052024352796) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892581) (lf 860280997248581652) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 111055640854536) (lf 3293453) (lf 3293453))) (node (node (lf 10478020867438799912972) (lf 1135024764781297750) (lf 882803390747803698) (lf 10478020867438799912972)) (node (lf 1663171) (lf 963865989312331822) (lf 1663171) (lf 1663171)) (node (lf 1117024664621449384) (lf 1099000915765919782) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3350935) (lf 738667310071709708) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 846758101054357524) (lf 4630814725)) (node (lf 100617059377319) (lf 1080963975791165456) (lf 1098989367538090058) (lf 100617059377319)) (node (lf 133605092925651) (lf 1080987068354265146) (lf 133605092925651) (lf 133605092925651)) (node (lf 2023543) (lf 1099000917779185732) (lf 2023543) (lf 2023543))) (node (node (lf 6346382602072256233604) (lf 783715955829489692) (lf 891802891542118436) (lf 6346382602072256233604)) (node (lf 11142328842871013425166) (lf 131953609588760) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 16846119123) (lf 122608700391432) (lf 16846119123) (lf 16846119123)) (node (lf 1056863) (lf 909804095508938760) (lf 1056863) (lf 1056863))) (node (node (lf 14295474325) (lf 837769597188259894) (lf 882798992701292586) (lf 14295474325)) (node (lf 67624059232283) (lf 9298167905236374257692) (lf 67624059232283) (lf 67624059232283)) (node (lf 7852597349) (lf 945837291984273428) (lf 7852597349) (lf 7852597349)) (node (lf 3522841) (lf 909830483788398600) (lf 3522841) (lf 3522841))) (node (node (lf 221199) (lf 1135030262339436640) (lf 882808886426894396) (lf 221199)) (node (lf 1035945575395639430) (lf 954876382243618894) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 200119438647402) (lf 105015306240048) (lf 200119438647402) (lf 200119438647402)) (node (lf 3539273) (lf 9002812825677532119052) (lf 3539273) (lf 3539273)))) (node (node (node (lf 11208417415) (lf 116561319460899) (lf 8560199058696801173524) (lf 11208417415)) (node (lf 57727112241161) (lf 9150539902853831098384) (lf 1099005866923688040) (lf 57727112241161)) (node (lf 14564368595) (lf 8043744303011894837332) (lf 14564368595) (lf 14564368595)) (node (lf 2039929) (lf 118760813355082) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 107213927809064) (lf 9003056033251550101540) (lf 1187857)) (node (lf 11289920815357227327522) (lf 131956428505112) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 2072801) (lf 127550328922120) (lf 2072801) (lf 2072801)) (node (lf 2023615) (lf 945837291111350280) (lf 2023615) (lf 2023615))) (node (node (lf 10330320810210796666888) (lf 1008913531397734458) (lf 107757508788272) (lf 10330320810210796666888)) (node (lf 9224227823600260169882) (lf 7822203205952626606120) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 882795693293994020) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 118760543928328) (lf 3309861) (lf 3309861))) (node (node (lf 1826967) (lf 1008885487810838544) (lf 1044938474891575356) (lf 1826967)) (node (lf 12175328519692063694914) (lf 1135030262943416416) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911023) (lf 14967046192) (lf 16040911023) (lf 16040911023)) (node (lf 3293523) (lf 1098955282677628940) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 90119) (lf 3514795) (lf 7231889370199221420052) (lf 90119)) (node (lf 319523) (lf 7822176171160722800656) (lf 972892981386952772) (lf 319523)) (node (lf 61028197556239) (lf 7896161322331974303790) (lf 61028197556239) (lf 61028197556239)) (node (lf 16577880275) (lf 1004410481660166204) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033385995) (lf 981874338628845584) (lf 7231889378995314442276) (lf 5033385995)) (node (lf 129205167038635) (lf 1134992876326060056) (lf 129205167038635) (lf 129205167038635)) (node (lf 12618104422856248672278) (lf 1135039062123446362) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615707) (lf 134148203995216) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570207763) (lf 119858311487578) (lf 7453367402570055188518) (lf 5570207763)) (node (lf 1548437) (lf 131952939335708) (lf 1548437) (lf 1548437)) (node (lf 1585337444088922144) (lf 122604942393356) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3219847) (lf 891803990382395400) (lf 3219847) (lf 3219847))) (node (node (lf 14698111115) (lf 1008922877850550356) (lf 115455969345584) (lf 14698111115)) (node (lf 175925887369248) (lf 1080983768611373096) (lf 175925887369248) (lf 175925887369248)) (node (lf 8121032745) (lf 1099000915631702052) (lf 8121032745) (lf 8121032745)) (node (lf 3309875) (lf 127550597431304) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1597587) (lf 3178869) (lf 7453286327881157722132) (lf 1597587)) (node (lf 15369314469) (lf 6862972500923845558288) (lf 108858899562566) (lf 15369314469)) (node (lf 1513262256791076880) (lf 1080981570527608886) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13724936101522781798484) (lf 1004418178778546244) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1206980094371930122) (lf 102265520603160) (lf 846766895268331556) (lf 1206980094371930122)) (node (lf 846771849111306380) (lf 123156845821976) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1117015867454570708) (lf 122605478772744) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 70926889558125) (lf 127556167499880) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 46730922074131) (lf 927837191689322542) (lf 846770192460939306) (lf 46730922074131)) (node (lf 1396180759362191382) (lf 8043708243428550230044) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1876131) (lf 860285395295158292) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 127550328537096) (lf 3457297) (lf 3457297))) (node (node (lf 12684861595) (lf 131956025802787) (lf 9002920932959310135346) (lf 12684861595)) (node (lf 15369674949) (lf 1135002775152721966) (lf 15369674949) (lf 15369674949)) (node (lf 7315742795) (lf 882810541734133802) (lf 7315742795) (lf 7315742795)) (node (lf 3473729) (lf 846753699786522636) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 7748515297854340235284) (lf 11074183301)) (node (lf 127005875364007) (lf 8264979093723850162192) (lf 1044950569250865232) (lf 127005875364007)) (node (lf 133605092909203) (lf 8265096221399022469198) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147447) (lf 122608834707526) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154239499) (lf 878304192388087836) (lf 909817290051633188) (lf 3154239499)) (node (lf 855780147877691534) (lf 981897974504865816) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956382669815962) (lf 111063492804616) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093889000144529899614) (lf 1044912086343319560) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1677910035) (lf 981884785264377910) (lf 93465736773674) (lf 1677910035)) (node (lf 11585104750433446215706) (lf 819749701456150568) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 7315693637) (lf 1044916484390510612) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 1044938474622779400) (lf 3391773) (lf 3391773))) (node (node (lf 10551960966120767406094) (lf 138554572824700) (lf 891816085681651772) (lf 10551960966120767406094)) (node (lf 4765294601) (lf 1117005968829251662) (lf 4765294601) (lf 4765294601)) (node (lf 7449960527) (lf 107758515421232) (lf 7449960527) (lf 7449960527)) (node (lf 3293515) (lf 882782498147827724) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13745036271623) (lf 734172510832263184) (lf 1044916484390387732) (lf 13745036271623)) (node (lf 57727649128457) (lf 8265123208911926280208) (lf 57727649128457) (lf 57727649128457)) (node (lf 14295916741) (lf 1080983771564163156) (lf 14295916741) (lf 14295916741)) (node (lf 1693423836756623464) (lf 111063493083210) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 44531361882121) (lf 819747502097350696) (lf 7453250308979743342630) (lf 44531361882121)) (node (lf 16308953267) (lf 1135043453861691416) (lf 16308953267) (lf 16308953267)) (node (lf 1745053) (lf 134148203995144) (lf 1745053) (lf 1745053)) (node (lf 2105473) (lf 1098959680723648520) (lf 2105473) (lf 2105473))) (node (node (lf 1261025489527685128) (lf 1135014320964337722) (lf 107759387836464) (lf 1261025489527685128)) (node (lf 68723570860061) (lf 9150368779262130241576) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449927719) (lf 909832139095752740) (lf 7449927719) (lf 7449927719)) (node (lf 3227943) (lf 111056043720712) (lf 3227943) (lf 3227943))) (node (node (lf 1318945) (lf 6198808649475800924176) (lf 7748524331441874059332) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 6863008546213539004462) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140753663541480) (lf 14966161456) (lf 140753663541480) (lf 140753663541480)) (node (lf 3408215) (lf 1044912086612508684) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3260771) (lf 801722100888240148) (lf 1138821)) (node (lf 1368227) (lf 9150341744470226436112) (lf 1044953873959944260) (lf 1368227)) (node (lf 131405532717255) (lf 9150539919346505515054) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 118760075132988) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476770955) (lf 131954482741264) (lf 846766893926055972) (lf 11476770955)) (node (lf 8633913991695816810658) (lf 927833887449874456) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 135804250415303) (lf 1135043461646352504) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599019) (lf 1044950569250971730) (lf 16980599019) (lf 16980599019))) (node (node (lf 10134659219) (lf 123158389948512) (lf 8560172046994641551398) (lf 10134659219)) (node (lf 2007189) (lf 6862972507520915324956) (lf 2007189) (lf 2007189)) (node (lf 15101272225) (lf 1044912086343999500) (lf 15101272225) (lf 15101272225)) (node (lf 3293443) (lf 93461709930504) (lf 3293443) (lf 3293443))) (node (node (lf 15944730714125) (lf 1117009268907638868) (lf 134154915053616) (lf 15944730714125)) (node (lf 175930450772000) (lf 9298167911833444024360) (lf 175930450772000) (lf 175930450772000)) (node (lf 136905372803301) (lf 860290894061338662) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506487) (lf 666609713886167052) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 8560090972305744085012) (lf 1409359877)) (node (lf 30239724216359) (lf 1080959577744588816) (lf 1044953874094161990) (lf 30239724216359)) (node (lf 63228026216531) (lf 1080987068085829686) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549875) (lf 1044942878508122180) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731940491) (lf 123156241842200) (lf 7305793448880598712356) (lf 9731940491)) (node (lf 61026184060971) (lf 819750793317302296) (lf 61026184060971) (lf 61026184060971)) (node (lf 136354476007638) (lf 105014500835336) (lf 136354476007638) (lf 136354476007638)) (node (lf 14020102025499227619388) (lf 1099005867393450088) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 46730922074117) (lf 131953073610798) (lf 6936777505910978658346) (lf 46730922074117)) (node (lf 9076653868811560468630) (lf 9298113862040845713436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892515) (lf 891817739512496148) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 97861903990792) (lf 3277077) (lf 3277077))) (node (node (lf 10537312397) (lf 1117012562409111587) (lf 97863783284786) (lf 10537312397)) (node (lf 5839118407) (lf 131953610555446) (lf 5839118407) (lf 5839118407)) (node (lf 16040943819) (lf 105014769614890) (lf 16040943819) (lf 16040943819)) (node (lf 3178821) (lf 76971183046668) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 3383707) (lf 9002893894868871446548) (lf 1105927)) (node (lf 8486322021408760414342) (lf 8043708236831480463376) (lf 14496399440) (lf 8486322021408760414342)) (node (lf 8929206032956583854226) (lf 8265123242996786741326) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130791) (lf 1044943972181205062) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745239183) (lf 963877533110681628) (lf 1044925280483409956) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 981901273039798296) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101288605) (lf 6375997448) (lf 15101288605) (lf 15101288605)) (node (lf 2105567) (lf 765693303332175880) (lf 2105567) (lf 2105567))) (node (node (lf 5838921751) (lf 131953610481718) (lf 118759201587248) (lf 5838921751)) (node (lf 138001394393259) (lf 963864889532268584) (lf 138001394393259) (lf 138001394393259)) (node (lf 6778560549) (lf 1098983322371915796) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 909834881834975240) (lf 3359007) (lf 3359007))) (node (node (lf 1564833) (lf 756683904919994384) (lf 8560199080687033729084) (lf 1564833)) (node (lf 7047094341) (lf 1117009267364134996) (lf 7047094341) (lf 7047094341)) (node (lf 7449731119) (lf 111063492804656) (lf 7449731119) (lf 7449731119)) (node (lf 3457359) (lf 9002893890470824935436) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1677860873) (lf 107213927612432) (lf 118757188796436) (lf 1677860873)) (node (lf 15637749925) (lf 9150593946049359642640) (lf 15637749925) (lf 15637749925)) (node (lf 134704470319253) (lf 1135039061720793172) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303956283625) (lf 1098989367538212938) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 82209907356971112272592904) (lf 1008898686447255592) (lf 91264834207782) (lf 82209907356971112272592904)) (node (lf 102816619585683) (lf 8264898035527627112476) (lf 102816619585683) (lf 102816619585683)) (node (lf 1826911) (lf 860277698176778252) (lf 1826911) (lf 1826911)) (node (lf 8658034785) (lf 846766893925957640) (lf 8658034785) (lf 8658034785))) (node (node (lf 3959660571) (lf 981897981551394894) (lf 118760543928368) (lf 3959660571)) (node (lf 12685107357) (lf 8264979106917989695528) (lf 12685107357) (lf 12685107357)) (node (lf 16577798375) (lf 122606553006116) (lf 16577798375) (lf 16577798375)) (node (lf 3244331) (lf 115454224498696) (lf 3244331) (lf 3244331))) (node (node (lf 6509830173) (lf 6862891436130552741904) (lf 9002902928456405270596) (lf 6509830173)) (node (lf 15772377291) (lf 9150404811357684154414) (lf 15772377291) (lf 15772377291)) (node (lf 17181843688) (lf 105015306485810) (lf 17181843688) (lf 17181843688)) (node (lf 3539287) (lf 7231862348601457147924) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 81369229557780) (lf 1138823)) (node (lf 1315073083908046852) (lf 837764098355052560) (lf 9003056050843736145988) (lf 1315073083908046852)) (node (lf 999912930287337614) (lf 9150566940944269787182) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727329415253) (lf 1004411581708681284) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11476885643) (lf 1135014318145765392) (lf 945846087204601892) (lf 11476885643)) (node (lf 103915460059301) (lf 1116985074618007576) (lf 103915460059301) (lf 103915460059301)) (node (lf 8191327264458147414166) (lf 12818571312) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315707) (lf 127557845188703) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013723795) (lf 16107724972) (lf 7748542329347709157414) (lf 12013723795)) (node (lf 16443023509) (lf 1080959578549895196) (lf 16443023509) (lf 16443023509)) (node (lf 942181) (lf 1098955282677751820) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 97859890708488) (lf 3293449) (lf 3293449))) (node (node (lf 10477894764999764770828) (lf 1008923977362178134) (lf 8560136024794692288562) (lf 10477894764999764770828)) (node (lf 614467) (lf 819750801236213806) (lf 614467) (lf 614467)) (node (lf 9150666052579048063144) (lf 909832139229970470) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440955) (lf 666609716033650700) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 7453331363877431509012) (lf 2483134469)) (node (lf 56628540137479) (lf 7600878292670588829712) (lf 9003056051943247773766) (lf 56628540137479)) (node (lf 102158438002440724053245970) (lf 9298113878533520130106) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712114405) (lf 107759388057668) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537279629) (lf 138551552344088) (lf 972885282657959972) (lf 10537279629)) (node (lf 61026049810471) (lf 1008901980485435416) (lf 61026049810471) (lf 61026049810471)) (node (lf 12765696389844703002698) (lf 105015306240008) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16980549821) (lf 76969035268104) (lf 16980549821) (lf 16980549821))) (node (node (lf 10537312403) (lf 1116988373153112110) (lf 882798990822244394) (lf 10537312403)) (node (lf 2039977) (lf 1080983767806066716) (lf 2039977) (lf 2039977)) (node (lf 1990819) (lf 105013293219860) (lf 1990819) (lf 1990819)) (node (lf 3408153) (lf 97863783038984) (lf 3408153) (lf 3408153))) (node (node (lf 270359) (lf 131956429054048) (lf 1098997068280528946) (lf 270359)) (node (lf 118211393151111) (lf 1008908582655885370) (lf 118211393151111) (lf 118211393151111)) (node (lf 15772246187) (lf 118758665084970) (lf 15772246187) (lf 15772246187)) (node (lf 3342661) (lf 7231925394598193938444) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617368583) (lf 107212852977692) (lf 891794097328144404) (lf 2617368583)) (node (lf 22542605918217) (lf 9298086833846011674640) (lf 134148204101712) (lf 22542605918217)) (node (lf 46734814781461) (lf 9150593980134220103758) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 111063492853834) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222791) (lf 1116999920441557020) (lf 1044953871812460580) (lf 11745222791)) (node (lf 3288670225) (lf 1008926169741606936) (lf 3288670225) (lf 3288670225)) (node (lf 1794205) (lf 14497079304) (lf 1794205) (lf 1794205)) (node (lf 2056415) (lf 882786895388639240) (lf 2056415) (lf 2056415))) (node (node (lf 14429642887) (lf 927848738104918074) (lf 118759872757808) (lf 14429642887)) (node (lf 7010609527555859234970) (lf 1116987276863143976) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443547845) (lf 105014366699556) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 1044942872669356040) (lf 3178789) (lf 3178789))) (node (node (lf 1564827) (lf 837748699420622864) (lf 1098981670956695612) (lf 1564827)) (node (lf 1477237857751449668) (lf 131956026474586) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 16175194287) (lf 14965932080) (lf 16175194287) (lf 16175194287)) (node (lf 3342673) (lf 945832893065330700) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1138699) (lf 878301992559493136) (lf 1098959680724369428) (lf 1138699)) (node (lf 58827831894059) (lf 9298275985030361579536) (lf 58827831894059) (lf 58827831894059)) (node (lf 134704738771141) (lf 9298140915524447191126) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712114409) (lf 122609640030288) (lf 16712114409) (lf 16712114409))) (node (node (lf 87970662170764) (lf 100067102187574) (lf 1098969576328527910) (lf 87970662170764)) (node (lf 1466533) (lf 783720903631814684) (lf 1466533) (lf 1466533)) (node (lf 778319) (lf 860285394758287372) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 90165322481672) (lf 17249050865) (lf 17249050865))) (node (node (lf 6107127819) (lf 131955221356622) (lf 118760812396592) (lf 6107127819)) (node (lf 12684992669) (lf 8265069178910537269288) (lf 12684992669) (lf 12684992669)) (node (lf 16040911015) (lf 122610043355172) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 134148203872264) (lf 3359023) (lf 3359023))) (node (node (lf 270353) (lf 1080949682139791376) (lf 8560199085085080240196) (lf 270353)) (node (lf 13624713357) (lf 8264979110216524578862) (lf 13624713357) (lf 13624713357)) (node (lf 7986896979) (lf 118759201955890) (lf 7986896979) (lf 7986896979)) (node (lf 3490139) (lf 747678905225494548) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 9002758786880050085908) (lf 155653)) (node (lf 15100813457) (lf 6715371526736136437776) (lf 1044942872669454404) (lf 15100813457)) (node (lf 44535523139655) (lf 8265069182209072152622) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846332147) (lf 1098983324385181746) (lf 16846332147) (lf 16846332147))) (node (node (lf 2885804043) (lf 954852740864573456) (lf 747687703466000420) (lf 2885804043)) (node (lf 102816082665643) (lf 1008892084880637976) (lf 102816082665643) (lf 102816082665643)) (node (lf 134704470204565) (lf 9150593986731289870426) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445854497302812360920) (lf 12818677840) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1204243) (lf 116559776604244) (lf 7231970444888118886438) (lf 1204243)) (node (lf 16443138213) (lf 963864888726962204) (lf 16443138213) (lf 16443138213)) (node (lf 1843297) (lf 1004411577950584844) (lf 1843297) (lf 1843297)) (node (lf 1157563659344281824) (lf 91262686642184) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 12550627475) (lf 981901277938794580) (lf 7248412720) (lf 12550627475)) (node (lf 1564859) (lf 9298113868637915480104) (lf 1564859) (lf 1564859)) (node (lf 8121032807) (lf 90167202013220) (lf 8121032807) (lf 8121032807)) (node (lf 3195187) (lf 127557845188616) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1335435) (lf 3342701) (lf 1098959680723877908) (lf 1335435)) (node (lf 11611218085) (lf 131952939237392) (lf 945864778902536262) (lf 11611218085)) (node (lf 5436465169) (lf 1135039059170656302) (lf 5436465169) (lf 5436465169)) (node (lf 13724936103172250681444) (lf 122608700489796) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 15944059559941) (lf 95660598911000) (lf 801730898994544676) (lf 15944059559941)) (node (lf 103365704237220) (lf 116559775957016) (lf 103365704237220) (lf 103365704237220)) (node (lf 136903762043093) (lf 127556167467103) (lf 136903762043093) (lf 136903762043093)) (node (lf 2072701) (lf 134154915668084) (lf 2072701) (lf 2072701))) (node (node (lf 7748434236364146507923) (lf 138550008840259) (lf 1098969576328790054) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 7822257242551085383708) (lf 65424633258007) (lf 65424633258007)) (node (lf 1925349) (lf 1004396185324437524) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 5369102344) (lf 3326221) (lf 3326221))) (node (node (lf 86322065875085) (lf 1135024766928781398) (lf 9002893911361545863218) (lf 86322065875085)) (node (lf 1728707) (lf 1008901985586118702) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 105014769352746) (lf 1925227) (lf 1925227)) (node (lf 3375425) (lf 972867688861040652) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 7305793440084505690132) (lf 10000375941)) (node (lf 96218610196615) (lf 9150404794865009737744) (lf 118760812675146) (lf 96218610196615)) (node (lf 118211795902611) (lf 9298167921729048674362) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147507) (lf 909835989198389318) (lf 8121147507) (lf 8121147507))) (node (node (lf 1171471) (lf 819744752848519196) (lf 972886382169604132) (lf 1171471)) (node (lf 96218744414351) (lf 131953878056984) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698569883) (lf 108864469516296) (lf 14698569883) (lf 14698569883)) (node (lf 1007735) (lf 76971182751752) (lf 1007735) (lf 1007735))) (node (node (lf 14295408773) (lf 927841589735833654) (lf 972886382572257322) (lf 14295408773)) (node (lf 32439015923739) (lf 1117024659453181980) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258181) (lf 118760074805268) (lf 7047258181) (lf 7047258181)) (node (lf 3244315) (lf 103359462211592) (lf 3244315) (lf 3244315))) (node (node (lf 778267) (lf 1135030264486920288) (lf 972885284268572732) (lf 778267)) (node (lf 8486466157489704943750) (lf 981897980007891022) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441399517284) (lf 105015977410608) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3162443) (lf 846753701128798220) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 138551552344099) (lf 9002920916466635718676) (lf 13355901063)) (node (lf 26940786647049) (lf 9298113855443775946768) (lf 134154915053676) (lf 26940786647049)) (node (lf 119311307530437) (lf 8265105231896812109908) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872528070710259515496) (lf 118760812568650) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 26939175854093) (lf 783718697226534947) (lf 1098968476817391652) (lf 26939175854093)) (node (lf 11289920813158002606098) (lf 1117015860944044056) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1843357) (lf 7248535560) (lf 1843357) (lf 1843357)) (node (lf 1958111) (lf 118757188075528) (lf 1958111) (lf 1958111))) (node (node (lf 10330320810210796666888) (lf 131953878917178) (lf 945863679390810160) (lf 10330320810210796666888)) (node (lf 1548349) (lf 7895990182247599030312) (lf 1548349) (lf 1548349)) (node (lf 7449944167) (lf 1004410480049553444) (lf 7449944167) (lf 7449944167)) (node (lf 3326245) (lf 1044943972181000200) (lf 3326245) (lf 3326245))) (node (node (lf 1564815) (lf 131951059206160) (lf 9003056046445689634876) (lf 1564815)) (node (lf 12175256455500754599946) (lf 136355549380728) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040714415) (lf 127556167467056) (lf 16040714415) (lf 16040714415)) (node (lf 3342675) (lf 1044953870201847820) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 155659) (lf 3539297) (lf 7453250299084138692628) (lf 155659)) (node (lf 352291) (lf 7895963147455695224848) (lf 8560235113882099269700) (lf 352291)) (node (lf 100948774286038799349235726) (lf 8043735274921919152174) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880243) (lf 909832140706365500) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033517067) (lf 1008895936393117712) (lf 765702101975515172) (lf 5033517067)) (node (lf 102816082649227) (lf 94569274605592) (lf 102816082649227) (lf 102816082649227)) (node (lf 12618104422856248573974) (lf 9298276025712291807322) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615675) (lf 118761350226002) (lf 8389615675) (lf 8389615675))) (node (node (lf 3422773267) (lf 123156845821987) (lf 882796791798988838) (lf 3422773267)) (node (lf 2007229) (lf 1116987276057837596) (lf 2007229) (lf 2007229)) (node (lf 12987084341976450596896) (lf 945832893937762316) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3227907) (lf 91264834125832) (lf 3227907) (lf 3227907))) (node (node (lf 14698373275) (lf 131955623100451) (lf 1098993765584617520) (lf 14698373275)) (node (lf 175930450870320) (lf 9150566937645734903848) (lf 175930450870320) (lf 175930450870320)) (node (lf 13282196222757368004648) (lf 860280998456541222) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326259) (lf 1099005860212703240) (lf 3326259) (lf 3326259)))) (node (node (node (lf 7158066364012550996100) (lf 3228021) (lf 801722102901522452) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 7600842263873569800208) (lf 1098987168514834502) (lf 15369347237)) (node (lf 1728595) (lf 8265123229802647207990) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250566740) (lf 118760410701892) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1206980094170578948) (lf 113260637044760) (lf 972880884611383332) (lf 1206980094170578948)) (node (lf 103365704188044) (lf 16107536408) (lf 103365704188044) (lf 103365704188044)) (node (lf 123159866687700) (lf 105014366601224) (lf 123159866687700) (lf 123159866687700)) (node (lf 70926889492541) (lf 127550597431391) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 46731190509587) (lf 954870335063883822) (lf 882798990016774186) (lf 46731190509587)) (node (lf 12282388647) (lf 8265069172313467502620) (lf 12282388647) (lf 12282388647)) (node (lf 1925351) (lf 882810540257738772) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 7248150536) (lf 3490065) (lf 3490065))) (node (node (lf 88521223348365) (lf 131956026400858) (lf 945853783786258482) (lf 88521223348365)) (node (lf 14295801989) (lf 837769597792239670) (lf 14295801989) (lf 14295801989)) (node (lf 7315742763) (lf 1004410480452206634) (lf 7315742763) (lf 7315742763)) (node (lf 3506497) (lf 882782497342357516) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 972885281584218132) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 1080966174814453776) (lf 115455969345616) (lf 6715398561535624495238)) (node (lf 8929206034056162730178) (lf 1080980472626577486) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986798647) (lf 118760544133190) (lf 7986798647) (lf 7986798647))) (node (node (lf 5301985295) (lf 927831143905607708) (lf 972888581192892452) (lf 5301985295)) (node (lf 1071961176664260774) (lf 1008919572671741976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101288661) (lf 111057050353672) (lf 15101288661) (lf 15101288661)) (node (lf 2105595) (lf 76973061799944) (lf 2105595) (lf 2105595))) (node (node (lf 1677910023) (lf 981891933365026870) (lf 846774590507466800) (lf 1677910023)) (node (lf 103916399648939) (lf 837764099965665320) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315693605) (lf 1044957719029415956) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 103361341259784) (lf 3440925) (lf 3440925))) (node (node (lf 1319067) (lf 1135043456478969976) (lf 972886383780216892) (lf 1319067)) (node (lf 7047094343) (lf 1135020367338766414) (lf 7047094343) (lf 7047094343)) (node (lf 7449960495) (lf 122608700391472) (lf 7449960495) (lf 7449960495)) (node (lf 3342667) (lf 972885281047347212) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1677795335) (lf 878287698908119056) (lf 81371108868116) (lf 1677795335)) (node (lf 11342766245) (lf 1080983767000760336) (lf 11342766245) (lf 11342766245)) (node (lf 16443416787) (lf 9150566961834990714964) (lf 16443416787) (lf 16443416787)) (node (lf 1693423836756607080) (lf 111057922941002) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 44533509398541) (lf 837761900606865448) (lf 801731996492890150) (lf 44533509398541)) (node (lf 12550824083) (lf 774711505353768988) (lf 12550824083) (lf 12550824083)) (node (lf 16980287645) (lf 134155384815624) (lf 16980287645) (lf 16980287645)) (node (lf 8658067577) (lf 747687700647411720) (lf 8658067577) (lf 8658067577))) (node (node (lf 1261025489527668744) (lf 954876383787122766) (lf 1098986069003108400) (lf 1261025489527668744)) (node (lf 8389107741) (lf 9297942731852075089960) (lf 8389107741) (lf 8389107741)) (node (lf 7986798631) (lf 1004413778584485924) (lf 7986798631) (lf 7986798631)) (node (lf 3260711) (lf 118760812396552) (lf 3260711) (lf 3260711))) (node (node (lf 2214830105) (lf 774704907478597648) (lf 972886384317087812) (lf 2214830105)) (node (lf 14698537163) (lf 7822239238048180518958) (lf 14698537163) (lf 14698537163)) (node (lf 16175186152) (lf 134153237332016) (lf 16175186152) (lf 16175186152)) (node (lf 3424599) (lf 9003056020057410568204) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 846758097833033748) (lf 1204357)) (node (lf 1400995) (lf 9297915697060171284496) (lf 118760410021956) (lf 1400995)) (node (lf 113813078204559) (lf 9298113871936450363438) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 1044940129527726140) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624254603) (lf 1116982327450206224) (lf 882795691481890852) (lf 13624254603)) (node (lf 8633859947400709554314) (lf 954855485616750616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311441649815) (lf 105013293342740) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599003) (lf 1044957723190165586) (lf 16980599003) (lf 16980599003))) (node (node (lf 10403094675) (lf 16107536419) (lf 882796793678037030) (lf 10403094675)) (node (lf 12684927125) (lf 7600842270470639566876) (lf 12684927125) (lf 12684927125)) (node (lf 17248821409) (lf 105012756578316) (lf 17248821409) (lf 17248821409)) (node (lf 3318163) (lf 93463857414152) (lf 3318163) (lf 3318163))) (node (node (lf 33537051025429) (lf 1135023667417153620) (lf 127550597431344) (lf 33537051025429)) (node (lf 1597507) (lf 1117024660258488360) (lf 1597507) (lf 1597507)) (node (lf 132506789388457) (lf 882810541465698342) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522871) (lf 6567707499954620760076) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 9002812830075578630164) (lf 2483101701)) (node (lf 30239724199943) (lf 9150368766067990708240) (lf 118760544239686) (lf 30239724199943)) (node (lf 50033618214931) (lf 1135039059707527222) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662549) (lf 1044942872669577284) (lf 16443662549) (lf 16443662549))) (node (node (lf 11610988683) (lf 123158389325848) (lf 7453367401470543560740) (lf 11610988683)) (node (lf 26941189316623) (lf 837765192095219736) (lf 26941189316623) (lf 26941189316623)) (node (lf 136354476007636) (lf 105014769303560) (lf 136354476007636) (lf 136354476007636)) (node (lf 14020102025499227553852) (lf 134148204101727) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10182728842672787832836) (lf 131954482987054) (lf 7231970447087142141994) (lf 10182728842672787832836)) (node (lf 1499305) (lf 8043744272225569259548) (lf 1499305) (lf 1499305)) (node (lf 1990891) (lf 891794096455729172) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 945853783786012680) (lf 3293461) (lf 3293461))) (node (node (lf 12684861589) (lf 1117012562409111619) (lf 1098976173398556722) (lf 12684861589)) (node (lf 47834057990151) (lf 1116992774689718326) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943787) (lf 93464864358442) (lf 16040943787) (lf 16040943787)) (node (lf 3227973) (lf 118756651433996) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1006706695) (lf 3441023) (lf 891794095449096212) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 8265069165716397735952) (lf 134154915053648) (lf 8486322024707295297670)) (node (lf 8929206034056095482002) (lf 9150566958536455831630) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 108864469827654) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892722831) (lf 1008895937198424092) (lf 90167201890340) (lf 13892722831)) (node (lf 3288719401) (lf 131955623100440) (lf 3288719401) (lf 3288719401)) (node (lf 1794261) (lf 14965932040) (lf 1794261) (lf 1794261)) (node (lf 2105535) (lf 81367081844744) (lf 2105535) (lf 2105535))) (node (node (lf 12282159251) (lf 1135007172595253302) (lf 1044932977064558640) (lf 12282159251)) (node (lf 102816351084699) (lf 981879288041783336) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443580645) (lf 1098959680724262932) (lf 16443580645) (lf 16443580645)) (node (lf 3440927) (lf 107757508788232) (lf 3440927) (lf 3440927))) (node (node (lf 1826977) (lf 94567663861776) (lf 945859281344397372) (lf 1826977)) (node (lf 5436383241) (lf 1135023665873649748) (lf 5436383241) (lf 5436383241)) (node (lf 16175194347) (lf 122609103093808) (lf 16175194347) (lf 16175194347)) (node (lf 3490127) (lf 909804095912099852) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2751602697) (lf 783715955024183312) (lf 1098997066267262996) (lf 2751602697)) (node (lf 127554691580068) (lf 9298167898639304491024) (lf 127554691580068) (lf 127554691580068)) (node (lf 14564368581) (lf 8265123247394833252438) (lf 14564368581) (lf 14564368581)) (node (lf 141303956283609) (lf 1099000918181838922) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 82209907429036952849072140) (lf 1134999476013858856) (lf 118758396264486) (lf 82209907429036952849072140)) (node (lf 133603213631667) (lf 1080956280014962716) (lf 133603213631667) (lf 133603213631667)) (node (lf 794719) (lf 860278797688422412) (lf 794719) (lf 794719)) (node (lf 1056889) (lf 882795691481792520) (lf 1056889) (lf 1056889))) (node (node (lf 6107144219) (lf 1008919577168183374) (lf 1044943972181000240) (lf 6107144219)) (node (lf 16980091067) (lf 1080966176425066536) (lf 16980091067) (lf 16980091067)) (node (lf 15638257863) (lf 945860936114782244) (lf 15638257863) (lf 15638257863)) (node (lf 3260715) (lf 14496169992) (lf 3260715) (lf 3260715))) (node (node (lf 2214797329) (lf 7600761199080276983824) (lf 909834882237677636) (lf 2214797329)) (node (lf 129207314800843) (lf 9297978763947629002798) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990771) (lf 97862910869554) (lf 1990771) (lf 1990771)) (node (lf 3359067) (lf 738671708118220820) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 945837291111579668) (lf 1204359)) (node (lf 1315106069458231330) (lf 927836090902626320) (lf 1098986069003436100) (lf 1315106069458231330)) (node (lf 1071978770998050958) (lf 1080987067548958766) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867109) (lf 909834889686761540) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13624369291) (lf 107212852920344) (lf 118758262046756) (lf 13624369291)) (node (lf 95119232770189) (lf 95669054717976) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798002144061571222) (lf 105015306608690) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250203) (lf 127558315868264) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161207443) (lf 136350985904248) (lf 909818391442309158) (lf 14161207443)) (node (lf 1098981675118133396) (lf 9150368772665060474908) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 876647) (lf 860277698713649172) (lf 876647) (lf 876647)) (node (lf 3178765) (lf 103358119936008) (lf 3178765) (lf 3178765))) (node (node (lf 10478020867438799962132) (lf 131955757334563) (lf 882803388868755506) (lf 10478020867438799962132)) (node (lf 680003) (lf 837765199745728558) (lf 680003) (lf 680003)) (node (lf 1080992019110461608) (lf 105014501179430) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506491) (lf 9002677717688710758412) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 846758099175309332) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 7822239221555506102288) (lf 118760812445770) (lf 88858040197222780681601030)) (node (lf 102158438020455122562727954) (lf 8265105217603160948794) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712114389) (lf 122608700719172) (lf 16712114389) (lf 16712114389))) (node (node (lf 11611021453) (lf 756694358065217564) (lf 8560172045895129923620) (lf 11611021453)) (node (lf 61026049777679) (lf 131953072652312) (lf 61026049777679) (lf 61026049777679)) (node (lf 12765696389844703002650) (lf 105015977410568) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1153060609606975676) (lf 846753699786227720) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 117108525670547) (lf 1116999921649516590) (lf 7748515309948968140842) (lf 117108525670547)) (node (lf 16644489384) (lf 9150566931048665137180) (lf 16644489384) (lf 16644489384)) (node (lf 8929278100447367282850) (lf 81370236452884) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 1098976173398310920) (lf 3424537) (lf 3424537))) (node (node (lf 270351) (lf 131956429316192) (lf 1044932977333436466) (lf 270351)) (node (lf 1035945575865442498) (lf 131953878990906) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1126030764498567338) (lf 1044940128319766570) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3162439) (lf 7453286323483111211020) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 11544059971) (lf 9002902902068126203924) (lf 4765048839)) (node (lf 57727112241189) (lf 8043735258429244735504) (lf 1044953874899468370) (lf 57727112241189)) (node (lf 64327135158293) (lf 9298167932724164952142) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 111057050402890) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 1134996726765027356) (lf 118758262538276) (lf 13892706439)) (node (lf 1369121227842846736) (lf 131956025802776) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1843413) (lf 14496292872) (lf 1843413) (lf 1843413)) (node (lf 2056383) (lf 891794094777597960) (lf 2056383) (lf 2056383))) (node (node (lf 14429905047) (lf 954870335869190202) (lf 1044938474622779440) (lf 14429905047)) (node (lf 9224227824150620029098) (lf 1135001675372658728) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443547813) (lf 860285396368900132) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 107759387836424) (lf 3195173) (lf 3195173))) (node (node (lf 1826971) (lf 927820693310210064) (lf 1044953873423073340) (lf 1826971)) (node (lf 1477237857080344584) (lf 1117012565899018330) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 16040943823) (lf 115461539381296) (lf 16040943823) (lf 16040943823)) (node (lf 3162451) (lf 118756651696140) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1006739467) (lf 837759150552727568) (lf 747687701318516772) (lf 1006739467)) (node (lf 10994520702000933650442) (lf 94568469200920) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 119311307415701) (lf 1080987070233313366) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712114393) (lf 14496292944) (lf 16712114393) (lf 16712114393))) (node (node (lf 9731948684) (lf 107214598930486) (lf 6936777503711955402790) (lf 9731948684)) (node (lf 1466517) (lf 819749700650844188) (lf 1466517) (lf 1466517)) (node (lf 1843423) (lf 860290892316508172) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 118758261948424) (lf 17249050849) (lf 17249050849))) (node (node (lf 6107389979) (lf 1117005970372755534) (lf 1044946171204288560) (lf 6107389979)) (node (lf 16980091053) (lf 1080977171541508136) (lf 16980091053) (lf 16980091053)) (node (lf 16577781959) (lf 1044940127917113380) (lf 16577781959) (lf 16577781959)) (node (lf 3178801) (lf 118761349333000) (lf 3178801) (lf 3178801))) (node (node (lf 6509830161) (lf 9150287701274697891856) (lf 909834884116725828) (lf 6509830161)) (node (lf 1663117) (lf 1080966176827719726) (lf 1663117) (lf 1663117)) (node (lf 7986896947) (lf 1044940128856637490) (lf 7986896947) (lf 7986896947)) (node (lf 3539291) (lf 6567788569145960087572) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 286725) (lf 3473761) (lf 6567806583544469602324) (lf 286725)) (node (lf 123156108116112) (lf 6862945479326081286160) (lf 107759387934788) (lf 123156108116112)) (node (lf 61028331806795) (lf 9150512897748741242926) (lf 61028331806795) (lf 61028331806795)) (node (lf 16443662547) (lf 882810542942093372) (lf 16443662547) (lf 16443662547))) (node (node (lf 5033287691) (lf 954870333050617872) (lf 972868789983297572) (lf 5033287691)) (node (lf 96218878664843) (lf 131951864545304) (lf 96218878664843) (lf 96218878664843)) (node (lf 9002984002601856041108) (lf 9298167939321234718810) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056315) (lf 7248535632) (lf 2056315) (lf 2056315))) (node (node (lf 1812111379) (lf 116561320181844) (lf 846767994779959334) (lf 1812111379)) (node (lf 16443138197) (lf 981879287236476956) (lf 16443138197) (lf 16443138197)) (node (lf 1585337444088922192) (lf 909832137485139980) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3162371) (lf 846767993437601800) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 981901280086278228) (lf 134148203872304) (lf 14698111123)) (node (lf 1564855) (lf 1080981569588084776) (lf 1564855) (lf 1564855)) (node (lf 66527500754985) (lf 122606553235492) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227955) (lf 14496399368) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1597579) (lf 3285391) (lf 7231925398996240449556) (lf 1597579)) (node (lf 95119098552453) (lf 1116987275252531216) (lf 118760544010310) (lf 95119098552453)) (node (lf 53331750412305) (lf 9298276001523035996206) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724936103172250681428) (lf 945863686705791044) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 9887580933094851559428) (lf 95662008287256) (lf 9002812838871671652388) (lf 9887580933094851559428)) (node (lf 95119165653132) (lf 117659287601176) (lf 95119165653132) (lf 95119165653132)) (node (lf 136904298930391) (lf 122604941836296) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727732084845) (lf 134154915053663) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1220629) (lf 138551552737404) (lf 1098969576329019430) (lf 1220629)) (node (lf 65424633159703) (lf 8264979100320919928860) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990885) (lf 105013292957716) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 115454224236552) (lf 3375377) (lf 3375377))) (node (node (lf 10537361557) (lf 1008926174237950042) (lf 9002902918560800620594) (lf 10537361557)) (node (lf 1613893) (lf 131953073684526) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 122606955397162) (lf 7449976939) (lf 7449976939)) (node (lf 3408193) (lf 747674507178983436) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 7453367392674450538516) (lf 11074117765)) (node (lf 127005338443943) (lf 9297978747454954586128) (lf 9003056054142271029322) (lf 127005338443943)) (node (lf 133605361361107) (lf 1135039059975962682) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147495) (lf 108864469598278) (lf 8121147495) (lf 8121147495))) (node (node (lf 3154255887) (lf 878301993364799516) (lf 8560181053094384680996) (lf 3154255887)) (node (lf 131403384971431) (lf 1116994970222805016) (lf 131403384971431) (lf 131403384971431)) (node (lf 16846119115) (lf 108858027065352) (lf 16846119115) (lf 16846119115)) (node (lf 1007711) (lf 945832893064773640) (lf 1007711) (lf 1007711))) (node (node (lf 954848892909928580) (lf 927848737836482614) (lf 909820588586516522) (lf 954848892909928580)) (node (lf 67623924949035) (lf 1135039057962696732) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258149) (lf 118757188689940) (lf 7047258149) (lf 7047258149)) (node (lf 3277083) (lf 945859281344233480) (lf 3277083) (lf 3277083))) (node (node (lf 188431) (lf 136355549569144) (lf 8560172059089269456956) (lf 188431)) (node (lf 5436399685) (lf 1008919577772163150) (lf 5436399685) (lf 5436399685)) (node (lf 200119438647396) (lf 103360468844592) (lf 200119438647396) (lf 200119438647396)) (node (lf 3244363) (lf 972880883000770572) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13356032135) (lf 89619861536784) (lf 945837291111841812) (lf 13356032135)) (node (lf 57727649128485) (lf 8043744265628499492880) (lf 1099005860212736104) (lf 57727649128485)) (node (lf 134704738771155) (lf 1080981572540874836) (lf 134704738771155) (lf 134704738771155)) (node (lf 1693423836756623476) (lf 122610043666506) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 26939175854089) (lf 783718705078321192) (lf 765703199339659302) (lf 26939175854089)) (node (lf 11289920815357025861650) (lf 136355548954648) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16980385949) (lf 14966161416) (lf 16980385949) (lf 16980385949)) (node (lf 1958079) (lf 1044916484389896200) (lf 1958079) (lf 1958079))) (node (node (lf 1261025489527685140) (lf 131954483085370) (lf 118760409694256) (lf 1261025489527685140)) (node (lf 4094124061) (lf 8264925063722461151272) (lf 4094124061) (lf 4094124061)) (node (lf 7047274567) (lf 891817740586237988) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 108858899480584) (lf 3162407) (lf 3162407))) (node (node (lf 1826959) (lf 1116971880478343184) (lf 7453376426261984362564) (lf 1826959)) (node (lf 12175328513094792527882) (lf 138554572636284) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8855513644349823500462) (lf 12818677808) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490133) (lf 118756651925516) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 8560054943508725055508) (lf 77978150488493595035746308)) (node (lf 417827) (lf 8264898028930557345808) (lf 945863681135755332) (lf 417827)) (node (lf 100949364644900102929465358) (lf 8265096203806836424750) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315731) (lf 103360469008444) (lf 16846315731) (lf 16846315731))) (node (node (lf 9597722763) (lf 1008913528579162128) (lf 972870989006585892) (lf 9597722763)) (node (lf 129205167055019) (lf 783718697226534936) (lf 129205167055019) (lf 129205167055019)) (node (lf 119311441748167) (lf 1117024664016584800) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255135803) (lf 118761349439570) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570256915) (lf 123156846370912) (lf 7748515307749944885286) (lf 5570256915)) (node (lf 1351829) (lf 1135001674567352348) (lf 1351829) (lf 1351829)) (node (lf 12987084341976450596896) (lf 118760074739724) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3260675) (lf 118758396182536) (lf 3260675) (lf 3260675))) (node (node (lf 8043618171440365453450) (lf 131955623747668) (lf 127557845188656) (lf 8043618171440365453450)) (node (lf 175930450870304) (lf 1080987067146305576) (lf 175930450870304) (lf 175930450870304)) (node (lf 136905372803303) (lf 105014500917286) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359031) (lf 134148204101640) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3277173) (lf 7748434233061047418900) (lf 1089541)) (node (lf 8412490009117514285188) (lf 7822203192758487072784) (lf 972892981521170502) (lf 8412490009117514285188)) (node (lf 50033618231379) (lf 1080983769550897206) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641320661) (lf 118760409915460) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1206980094371930116) (lf 113262784528408) (lf 8560136017098110894116) (lf 1206980094371930116)) (node (lf 1433647) (lf 136350985551896) (lf 1433647) (lf 1433647)) (node (lf 1117015867454570708) (lf 90166329114632) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 68727329366077) (lf 1099005865245966440) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15944596496389) (lf 1008901984982138926) (lf 93463857463338) (lf 15944596496389)) (node (lf 12282290327) (lf 1080977170736201756) (lf 12282290327) (lf 12282290327)) (node (lf 1990887) (lf 882786897200971796) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 134148203610120) (lf 3178773) (lf 3178773))) (node (node (lf 10805813397) (lf 131956025802819) (lf 118759201833010) (lf 10805813397)) (node (lf 1026937276495052932) (lf 954863188104085558) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449960523) (lf 891817740988891178) (lf 7449960523) (lf 7449960523)) (node (lf 3522881) (lf 891789696731316236) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 8560172037099036901396) (lf 13221798021)) (node (lf 8486322024707362447522) (lf 9150422809263519252496) (lf 1098993765584617552) (lf 8486322024707362447522)) (node (lf 8043744303020015894674) (lf 8043744299713359953998) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 122610043633734) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956875) (lf 927848736091652124) (lf 945846087204864036) (lf 9731956875)) (node (lf 1071961176664260750) (lf 131955220398104) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1843419) (lf 122609103093768) (lf 1843419) (lf 1843419)) (node (lf 2105591) (lf 1098955282677071880) (lf 2105591) (lf 2105591))) (node (node (lf 3691192343) (lf 1008906383028650038) (lf 882803388063301680) (lf 3691192343)) (node (lf 103916399648923) (lf 927836092513239080) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852564549) (lf 105013293449236) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 1098981670956531720) (lf 3490077) (lf 3490077))) (node (node (lf 1319063) (lf 1135043458626453624) (lf 8560181066288524214332) (lf 1319063)) (node (lf 5436399625) (lf 1008922876307046484) (lf 5436399625) (lf 5436399625)) (node (lf 7449927759) (lf 108864469516336) (lf 7449927759) (lf 7449927759)) (node (lf 3359055) (lf 8560172032700990390284) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1677795333) (lf 756694357259911184) (lf 1098959680724140052) (lf 1677795333)) (node (lf 128104447402149) (lf 9150566924451595370512) (lf 128104447402149) (lf 128104447402149)) (node (lf 14295916693) (lf 1080987070099095636) (lf 14295916693) (lf 14295916693)) (node (lf 136905775456473) (lf 122609103372362) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 44533509398537) (lf 963862690173468712) (lf 846767993437683750) (lf 44533509398537)) (node (lf 16308986035) (lf 6420223628153316507676) (lf 16308986035) (lf 16308986035)) (node (lf 2072733) (lf 860268902083624972) (lf 2072733) (lf 2072733)) (node (lf 8658067553) (lf 765702099425329160) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269787) (lf 963883583041880142) (lf 909835981346619440) (lf 1269787)) (node (lf 1423205656064114716) (lf 1080963977401778216) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 6912794663) (lf 105014366961700) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 1044946171204288520) (lf 3309863) (lf 3309863))) (node (node (lf 2214830097) (lf 6420169578360718196752) (lf 8560181070686570725444) (lf 2214830097)) (node (lf 15772278987) (lf 8264961095818015064110) (lf 15772278987) (lf 15772278987)) (node (lf 17181843694) (lf 134155384815664) (lf 17181843694) (lf 17181843694)) (node (lf 3473751) (lf 738671705970737172) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 882786895388868628) (lf 1335429)) (node (lf 1466531) (lf 783720902826508304) (lf 1098997069488488516) (lf 1466531)) (node (lf 131405532684431) (lf 1080981569990737966) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 105015977803836) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 1116999919636250640) (lf 891802890870849572) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 1008898681950502936) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 135804116164807) (lf 105014367084580) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598971) (lf 115455969452114) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013707411) (lf 16107536547) (lf 9002893904764476096550) (lf 12013707411)) (node (lf 16443220133) (lf 7822203199355556839452) (lf 16443220133) (lf 16443220133)) (node (lf 1153045214564909216) (lf 76973062479884) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326211) (lf 118758664650760) (lf 3326211) (lf 3326211))) (node (node (lf 33537050976269) (lf 981902379597906006) (lf 1099005860212703280) (lf 33537050976269)) (node (lf 565315) (lf 1135039058768003112) (lf 565315) (lf 565315)) (node (lf 136905372803241) (lf 882796792805621798) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359035) (lf 6936642381429482881036) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 7231970434992514236436) (lf 4630585349)) (node (lf 56628540203047) (lf 9297942718657935556624) (lf 1098997069622706246) (lf 56628540203047)) (node (lf 102158438020456222141603906) (lf 8265069188806141919290) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028069) (lf 1044957722250641476) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731940485) (lf 136352529055768) (lf 882795692287361060) (lf 9731940485)) (node (lf 61026184060967) (lf 927837185984806936) (lf 61026184060967) (lf 61026184060967)) (node (lf 1794139) (lf 12818186248) (lf 1794139) (lf 1794139)) (node (lf 16980599029) (lf 666609712007053320) (lf 16980599029) (lf 16980599029))) (node (node (lf 10182981044251920580612) (lf 1116988373152940067) (lf 9002857878166480322602) (lf 10182981044251920580612)) (node (lf 2039991) (lf 8265105201110486532124) (lf 2039991) (lf 2039991)) (node (lf 1925283) (lf 909832138022010900) (lf 1925283) (lf 1925283)) (node (lf 3326229) (lf 118759201587208) (lf 3326229) (lf 3326229))) (node (node (lf 6936696433977169445004) (lf 1135026963804553306) (lf 8560235103986494619698) (lf 6936696433977169445004)) (node (lf 98531217821735768159698950) (lf 1135007173199233078) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250187) (lf 945860936517435434) (lf 16846250187) (lf 16846250187)) (node (lf 3260741) (lf 1044912086343614476) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617319431) (lf 3506559) (lf 7748524305053594992660) (lf 2617319431)) (node (lf 1384489) (lf 1080977169930895376) (lf 127550597431376) (lf 1384489)) (node (lf 1744981) (lf 9298140911126400680014) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 122608834936902) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222795) (lf 1008913529384468508) (lf 1098968476817162276) (lf 11745222795)) (node (lf 26941189333009) (lf 981902372551442456) (lf 26941189333009) (lf 26941189333009)) (node (lf 14698586269) (lf 115455096930312) (lf 14698586269) (lf 14698586269)) (node (lf 2056439) (lf 801722100888010760) (lf 2056439) (lf 2056439))) (node (node (lf 14429642899) (lf 1135014320695902262) (lf 882808885621522480) (lf 14429642899)) (node (lf 138001260109995) (lf 1008900885806055464) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638241477) (lf 860278799299035172) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 945863679390810120) (lf 3490079) (lf 3490079))) (node (node (lf 1269911) (lf 783705503086870544) (lf 118759872921660) (lf 1269911)) (node (lf 7046995977) (lf 1008923975818674262) (lf 7046995977) (lf 7046995977)) (node (lf 16175194343) (lf 12818448432) (lf 16175194343) (lf 16175194343)) (node (lf 3539279) (lf 8560199054298754662412) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2751668233) (lf 878297594512916496) (lf 1044916484659019796) (lf 2751668233)) (node (lf 1400875) (lf 1117024658647875600) (lf 1400875) (lf 1400875)) (node (lf 16443449557) (lf 1080983771698380886) (lf 16443449557) (lf 16443449557)) (node (lf 17249018101) (lf 115461539381328) (lf 17249018101) (lf 17249018101))) (node (node (lf 82209907429036952849072136) (lf 95669055676462) (lf 1044926379994775590) (lf 82209907429036952849072136)) (node (lf 8929061901273685835922) (lf 9150341751067296202780) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778331) (lf 860280996711710732) (lf 778331) (lf 778331)) (node (lf 1056865) (lf 891802890870751240) (lf 1056865) (lf 1056865))) (node (node (lf 6107127827) (lf 1008919579315667022) (lf 108858899480624) (lf 6107127827)) (node (lf 103916399599773) (lf 9150422822457658785832) (lf 103916399599773) (lf 103916399599773)) (node (lf 15638257831) (lf 118760074936356) (lf 15638257831) (lf 15638257831)) (node (lf 3309867) (lf 127550328799240) (lf 3309867) (lf 3309867))) (node (node (lf 270361) (lf 7822122127965194256400) (lf 7748542345840383574084) (lf 270361)) (node (lf 8634058124478159274122) (lf 7822257252446690033710) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 945860937054306354) (lf 7852679251) (lf 7852679251)) (node (lf 3391835) (lf 972867689397911572) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 118757188304916) (lf 1335431)) (node (lf 10773348921001831055364) (lf 954857688666898448) (lf 7748542346939895201862) (lf 10773348921001831055364)) (node (lf 1071978770998018190) (lf 9150593962542034059310) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867093) (lf 909834883244310596) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624500363) (lf 92369915805720) (lf 1044925280483147812) (lf 13624500363)) (node (lf 103915460059277) (lf 100067101294616) (lf 103915460059277) (lf 103915460059277)) (node (lf 9076798002144061472918) (lf 107764958093380) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846250171) (lf 14497079404) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013756563) (lf 136352529481848) (lf 9002920926362240368678) (lf 12013756563)) (node (lf 1499191) (lf 9297942725255005323292) (lf 1499191) (lf 1499191)) (node (lf 942187) (lf 738671709124853780) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 107756703318024) (lf 3244301) (lf 3244301))) (node (node (lf 10478020867438799962124) (lf 131955757965398) (lf 972885283597484082) (lf 10478020867438799962124)) (node (lf 1614019) (lf 927837192293302318) (lf 1614019) (lf 1614019)) (node (lf 1117020816129425576) (lf 105014501408806) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522875) (lf 738667307924226060) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 972880883537641492) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 7896026197850478526480) (lf 1044946171204337738) (lf 88859811084653856798556166)) (node (lf 102158438020456222074355730) (lf 8265123232001670463546) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980549861) (lf 1098986074036666436) (lf 16980549861) (lf 16980549861))) (node (node (lf 11610988677) (lf 94568940011548) (lf 882795694166409252) (lf 11610988677)) (node (lf 11142049619144025096206) (lf 1116988373152940056) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 12765696389844702937114) (lf 107764957872136) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1056887) (lf 882782497342062600) (lf 1056887) (lf 1056887))) (node (node (lf 14295408787) (lf 1135002774548742190) (lf 972885283060613162) (lf 14295408787)) (node (lf 1531963) (lf 9298140883638609985564) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 122605479264276) (lf 1876069) (lf 1876069)) (node (lf 3473689) (lf 882808885621522440) (lf 3473689) (lf 3473689))) (node (node (lf 778273) (lf 1117015863829921888) (lf 9003056040948131495986) (lf 778273)) (node (lf 963883583311200390) (lf 1116994973712973882) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1639378441399517284) (lf 105014769844266) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3375433) (lf 801717704855011340) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11208351879) (lf 107214597963811) (lf 909808493958610964) (lf 11208351879)) (node (lf 26940786663433) (lf 8265096187314162008080) (lf 118761349546066) (lf 26940786663433)) (node (lf 64327135043605) (lf 1117024662808625230) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 122609103142986) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892968591) (lf 1135014318951071772) (lf 1098997067341004836) (lf 13892968591)) (node (lf 1466419) (lf 1117012562409111576) (lf 1466419) (lf 1466419)) (node (lf 16980386005) (lf 14967046152) (lf 16980386005) (lf 16980386005)) (node (lf 2023663) (lf 909808493555515400) (lf 2023663) (lf 2023663))) (node (node (lf 963870385950048390) (lf 963872585778118714) (lf 891820483057057840) (lf 963870385950048390)) (node (lf 9224227824150620029082) (lf 6862972514117985091624) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369543845) (lf 860290893927120932) (lf 15369543845) (lf 15369543845)) (node (lf 3227941) (lf 1098986069003108360) (lf 3227941) (lf 3227941))) (node (node (lf 1237135) (lf 954842291477086224) (lf 118759873151036) (lf 1237135)) (node (lf 1477237857751449608) (lf 131956429127776) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16040943791) (lf 122609640030256) (lf 16040943791) (lf 16040943791)) (node (lf 3227987) (lf 1044912086343876620) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1812045835) (lf 878304191582781456) (lf 6936723459416915230756) (lf 1812045835)) (node (lf 10994736881380318601250) (lf 783712100156669976) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16443416773) (lf 9150593984532266614870) (lf 16443416773) (lf 16443416773)) (node (lf 141303956185305) (lf 14967046224) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 87970662170764) (lf 102266125443130) (lf 7453286337776762372134) (lf 87970662170764)) (node (lf 2007219) (lf 837764099160358940) (lf 2007219) (lf 2007219)) (node (lf 1827035) (lf 882810539720867852) (lf 1827035) (lf 1827035)) (node (lf 17249018097) (lf 1044925280483049480) (lf 17249018097) (lf 17249018097))) (node (node (lf 85232590957988797898440714) (lf 1135020366734786638) (lf 115454224498736) (lf 85232590957988797898440714)) (node (lf 16980091037) (lf 9150512894450206359592) (lf 16980091037) (lf 16980091037)) (node (lf 16577781927) (lf 1044925280483532836) (lf 16577781927) (lf 16577781927)) (node (lf 3244337) (lf 1044950569250865160) (lf 3244337) (lf 3244337))) (node (node (lf 794657) (lf 9297861653864642740240) (lf 9002920942854914785348) (lf 794657)) (node (lf 1613965) (lf 9150422825756193669166) (lf 1613965) (lf 1613965)) (node (lf 8255332403) (lf 1044932977064927282) (lf 8255332403) (lf 8255332403)) (node (lf 3318163) (lf 6936723450620822208532) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 6936741465019331723284) (lf 548869)) (node (lf 303139) (lf 7600815242275805528080) (lf 1098986069003206724) (lf 303139)) (node (lf 61028197556295) (lf 9298086850338686091310) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 882808887433527356) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885902347) (lf 963859940119330832) (lf 8560036937906308562980) (lf 2885902347)) (node (lf 129204361732267) (lf 1116978477548142616) (lf 129204361732267) (lf 129204361732267)) (node (lf 1761367) (lf 1117024663613931610) (lf 1761367) (lf 1761367)) (node (lf 8389615723) (lf 14966161488) (lf 8389615723) (lf 8389615723))) (node (node (lf 3422724115) (lf 117659288232022) (lf 9002857875967457067046) (lf 3422724115)) (node (lf 1548453) (lf 1008900885000749084) (lf 1548453) (lf 1548453)) (node (lf 1585320401457250336) (lf 76972189941772) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3187075) (lf 882796790993436680) (lf 3187075) (lf 3187075))) (node (node (lf 12550627467) (lf 1008922875703066708) (lf 118761349333040) (lf 12550627467)) (node (lf 1564847) (lf 8265123222106065813544) (lf 1564847) (lf 1564847)) (node (lf 8121032805) (lf 1098983323445657636) (lf 8121032805) (lf 8121032805)) (node (lf 3277107) (lf 134154915053576) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1335443) (lf 3482023) (lf 7305712375291212873748) (lf 1335443)) (node (lf 125905692598437) (lf 1135001673762045968) (lf 1044943972181082182) (lf 125905692598437)) (node (lf 6510223377) (lf 1080980471015964726) (lf 6510223377) (lf 6510223377)) (node (lf 13724918087124272316500) (lf 945863680263340100) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1206973497100812292) (lf 107214061027352) (lf 7231970443788607258660) (lf 1206973497100812292)) (node (lf 103365704237196) (lf 119858310889496) (lf 103365704237196) (lf 103365704237196)) (node (lf 136904298930389) (lf 81370235961352) (lf 136904298930389) (lf 136904298930389)) (node (lf 68727732019261) (lf 134155385634932) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 15944596496403) (lf 837765199141748782) (lf 801734195516145706) (lf 15944596496403)) (node (lf 1396180759362289686) (lf 1080966175619760156) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1876163) (lf 122605479002132) (lf 1876163) (lf 1876163)) (node (lf 3440913) (lf 14495907848) (lf 3440913) (lf 3440913))) (node (node (lf 103914386186381) (lf 1008926176385433690) (lf 8560199075189475590194) (lf 103914386186381)) (node (lf 11953940565910645915652) (lf 1116988376643207214) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255283307) (lf 860290894329774122) (lf 8255283307) (lf 8255283307)) (node (lf 3440961) (lf 765688907835981836) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 882786896194338836) (lf 13221601413)) (node (lf 100617059360903) (lf 7600896307069098344464) (lf 118761349333072) (lf 100617059360903)) (node (lf 133605361377491) (lf 8043735292514105196622) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 108858027147334) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301739535) (lf 837759151358033948) (lf 9002902910864219226148) (lf 5301739535)) (node (lf 131403384938639) (lf 1135009369000722456) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410684874907) (lf 122608834625544) (lf 120410684874907) (lf 120410684874907)) (node (lf 974943) (lf 118756651139080) (lf 974943) (lf 974943))) (node (node (lf 1237015) (lf 954870335600754742) (lf 118758664962090) (lf 1237015)) (node (lf 11585104750433446281242) (lf 783720904437121064) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 7852630117) (lf 1044940126843371540) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 118759872757768) (lf 3375389) (lf 3375389))) (node (node (lf 778263) (lf 138554572562556) (lf 882808888305942588) (lf 778263)) (node (lf 7047012421) (lf 131955221168206) (lf 7047012421) (lf 7047012421)) (node (lf 1957999) (lf 107764957872176) (lf 1957999) (lf 1957999)) (node (lf 3260747) (lf 8560136003903971360780) (lf 3260747) (lf 3260747)))) (node (node (node (lf 891803995751956615) (lf 107212047581200) (lf 118757188567060) (lf 891803995751956615)) (node (lf 57727112224777) (lf 1080981567977472016) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311307530389) (lf 8265123246295321624660) (lf 119311307530389) (lf 119311307530389)) (node (lf 1693419988264583272) (lf 1044946171204460618) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 26939175837705) (lf 783718698635870248) (lf 6936741474914936373286) (lf 26939175837705)) (node (lf 12550856883) (lf 138554572242968) (lf 12550856883) (lf 12550856883)) (node (lf 2072789) (lf 134153237331976) (lf 2072789) (lf 2072789)) (node (lf 9445859000902036996286) (lf 81371108376584) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1261021641035644936) (lf 1135009371618508858) (lf 1044942872669356080) (lf 1261021641035644936)) (node (lf 8389107771) (lf 1080959579355201576) (lf 8389107771) (lf 8389107771)) (node (lf 7047274535) (lf 1004411579561197604) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 1098987168514752520) (lf 3211559) (lf 3211559))) (node (node (lf 8191210140627507527822) (lf 1134986279256260624) (lf 891820483728162884) (lf 8191210140627507527822)) (node (lf 12175328519691862294538) (lf 1135043457082949752) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 140753663541480) (lf 7248535600) (lf 140753663541480) (lf 140753663541480)) (node (lf 3359063) (lf 1098997065730392076) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3228003) (lf 9002776801278559600660) (lf 1106053)) (node (lf 1351843) (lf 1080956279209656336) (lf 9002956971651933814852) (lf 1351843)) (node (lf 100949364644900102929432590) (lf 1080980470479093806) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315699) (lf 945859282216828988) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403029131) (lf 131952335257616) (lf 801730896981262372) (lf 10403029131)) (node (lf 6862972516324592599178) (lf 837761893560287256) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 135804250415315) (lf 1135039062526099552) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599027) (lf 122610043732050) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570453523) (lf 123156845822019) (lf 972885282792177702) (lf 5570453523)) (node (lf 2007205) (lf 6715398554930970476572) (lf 2007205) (lf 2007205)) (node (lf 17248821465) (lf 118756651819020) (lf 17248821465) (lf 17248821465)) (node (lf 3285391) (lf 1044926379994693640) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 131955624009812) (lf 14496399408) (lf 1286173)) (node (lf 1441222253529661472) (lf 9150593959243499175976) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 132506789404841) (lf 860285396503117862) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424567) (lf 6051198665889813790732) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3309941) (lf 972875385979420692) (lf 872488965)) (node (lf 1368103) (lf 8264925050528321617936) (lf 9002956972751445442630) (lf 1368103)) (node (lf 63228026200147) (lf 9150566945342316298294) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712114419) (lf 122610043617348) (lf 16712114419) (lf 16712114419))) (node (node (lf 86321394720907) (lf 116561319460888) (lf 846766897147379748) (lf 86321394720907)) (node (lf 26941189349415) (lf 138550008840216) (lf 26941189349415) (lf 26941189349415)) (node (lf 136354006221012) (lf 122606552645640) (lf 136354006221012) (lf 136354006221012)) (node (lf 14020102025499227619436) (lf 1099005860212703327) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 46731190542357) (lf 1008913530592428078) (lf 118758664699946) (lf 46731190542357)) (node (lf 100617327796375) (lf 1080980469271134236) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892547) (lf 1004410478975811604) (lf 1892547) (lf 1892547)) (node (lf 3227925) (lf 882803388063301640) (lf 3227925) (lf 3227925))) (node (node (lf 12684894365) (lf 131956026663002) (lf 1044932977064804402) (lf 12684894365)) (node (lf 1630279) (lf 1008906383632629814) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 909832139498405930) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 909804095509233676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 882795696851353733) (lf 3359103) (lf 882786898073387028) (lf 882795696851353733)) (node (lf 8486285992611741450374) (lf 9297996761853464100880) (lf 127557845188688) (lf 8486285992611741450374)) (node (lf 8929188018558074372242) (lf 8265105228598277226574) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130803) (lf 1044943978019749958) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956871) (lf 954870333855924252) (lf 118758262308900) (lf 9731956871)) (node (lf 1071961176664227982) (lf 1117005965339246616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16980386011) (lf 12818448392) (lf 16980386011) (lf 16980386011)) (node (lf 2105583) (lf 738671705165299720) (lf 2105583) (lf 2105583))) (node (node (lf 5838675991) (lf 1008913531129298998) (lf 97861903990832) (lf 5838675991)) (node (lf 103916399583387) (lf 954857690277511208) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852564517) (lf 122605479493652) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 891820483057057800) (lf 3522845) (lf 3522845))) (node (node (lf 1319055) (lf 702640708586242064) (lf 909830484191166524) (lf 1319055)) (node (lf 7047012361) (lf 131955623821396) (lf 7047012361) (lf 7047012361)) (node (lf 7449927727) (lf 122608834625584) (lf 7449927727) (lf 7449927727)) (node (lf 3440975) (lf 882782500026875916) (lf 3440975) (lf 3440975)))) (node (node (node (lf 22541666230281) (lf 94568939913232) (lf 972892978165727252) (lf 22541666230281)) (node (lf 15637749927) (lf 1080987065535692816) (lf 15637749927) (lf 15637749927)) (node (lf 117112149942421) (lf 1117024663211278420) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130793) (lf 1098989372571549770) (lf 16712130793) (lf 16712130793))) (node (node (lf 82208726765350394861289480) (lf 981877088682983464) (lf 882796790993518630) (lf 82208726765350394861289480)) (node (lf 16308920467) (lf 6862945485923151052828) (lf 16308920467) (lf 16308920467)) (node (lf 1135030266031145116) (lf 666609717040283660) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 1056893) (lf 90163174998024) (lf 1056893) (lf 1056893))) (node (node (lf 1946378259) (lf 981897979403911246) (lf 108857020432432) (lf 1946378259)) (node (lf 12685107373) (lf 9297978760649094119464) (lf 12685107373) (lf 12685107373)) (node (lf 16040927463) (lf 90166329475108) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 1098989367538040840) (lf 3162411) (lf 3162411))) (node (node (lf 270365) (lf 6715317483540607893520) (lf 891820485607211076) (lf 270365)) (node (lf 13893197963) (lf 1080963977804431406) (lf 13893197963) (lf 13893197963)) (node (lf 140753663541480) (lf 882810542271004722) (lf 140753663541480) (lf 140753663541480)) (node (lf 3490135) (lf 6936714443421567451156) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 891794094777827348) (lf 1597573)) (node (lf 1351717) (lf 819749699845537808) (lf 1044942872938086468) (lf 1351717)) (node (lf 1071978770998051014) (lf 8265123225404600696878) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867123) (lf 891820484734795844) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13624270987) (lf 1134996725959720976) (lf 90165322580004) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 131952669949976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9076798002144061571270) (lf 105014769737770) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315739) (lf 1098993770618060882) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161191059) (lf 16107536451) (lf 972886382303821862) (lf 14161191059)) (node (lf 16443220117) (lf 8264925057125391384604) (lf 16443220117) (lf 16443220117)) (node (lf 876645) (lf 1098983321835044876) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 93465736462344) (lf 3211529) (lf 3211529))) (node (node (lf 85835946946058649289785356) (lf 1008923975214694486) (lf 134148204101680) (lf 85835946946058649289785356)) (node (lf 581699) (lf 9298275998224501112872) (lf 581699) (lf 581699)) (node (lf 1117024664621465828) (lf 1004410480183771174) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391803) (lf 7231790286609372577804) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 7305757411287486660628) (lf 1409392645)) (node (lf 56628003266567) (lf 6863008529720864587792) (lf 1044943972449714246) (lf 56628003266567)) (node (lf 102157552558725185994768402) (lf 1080980471284400186) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980582645) (lf 107764958199876) (lf 16980582645) (lf 16980582645))) (node (node (lf 95118293082253) (lf 138549404860440) (lf 7748515306650433257508) (lf 95118293082253)) (node (lf 25841409253391) (lf 954858784151683096) (lf 25841409253391) (lf 25841409253391)) (node (lf 67626072694859) (lf 14965669896) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249050869) (lf 738667307118723080) (lf 17249050869) (lf 17249050869))) (node (node (lf 10182981046450943836164) (lf 1116988376039227438) (lf 7453367404769078444074) (lf 10182981046450943836164)) (node (lf 16711606441) (lf 8265123215508996046876) (lf 16711606441) (lf 16711606441)) (node (lf 1990851) (lf 909808494965243924) (lf 1990851) (lf 1990851)) (node (lf 3375385) (lf 1044932977064558600) (lf 3375385) (lf 3375385))) (node (node (lf 270363) (lf 1135026965952036954) (lf 1044953872751984690) (lf 270363)) (node (lf 127008023109831) (lf 954865387127341114) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 118760074985514) (lf 16846250155) (lf 16846250155)) (node (lf 3293509) (lf 76973062094860) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764803079) (lf 3539327) (lf 972886381095862292) (lf 4764803079)) (node (lf 26940786663461) (lf 9150512881256066826256) (lf 1099005860212703312) (lf 26940786663461)) (node (lf 64327135158341) (lf 1080987069696442446) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880279) (lf 1099000917913403462) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706443) (lf 131952335355932) (lf 972892979239469092) (lf 13892706443)) (node (lf 3288719377) (lf 1008923970718318616) (lf 3288719377) (lf 3288719377)) (node (lf 2072795) (lf 122609640030216) (lf 2072795) (lf 2072795)) (node (lf 2056431) (lf 846758097832804360) (lf 2056431) (lf 2056431))) (node (node (lf 12282159239) (lf 927843788759089210) (lf 103359462211632) (lf 12282159239)) (node (lf 138001260044443) (lf 131952939434024) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638241445) (lf 860280998322323492) (lf 15638241445) (lf 15638241445)) (node (lf 3522847) (lf 118760409694216) (lf 3522847) (lf 3522847))) (node (node (lf 1269903) (lf 819734300642705424) (lf 1044938474622943292) (lf 1269903)) (node (lf 7047094281) (lf 131955758039126) (lf 7047094281) (lf 7047094281)) (node (lf 16175194319) (lf 6375997488) (lf 16175194319) (lf 16175194319)) (node (lf 3293521) (lf 9002920912068589207564) (lf 3293521) (lf 3293521)))) (node (node (node (lf 79790579942186610048679940) (lf 819744752043212816) (lf 9003056024455457079316) (lf 79790579942186610048679940)) (node (lf 32438747488267) (lf 1135039057157390352) (lf 32438747488267) (lf 32438747488267)) (node (lf 14564368533) (lf 9150566962934502342742) (lf 14564368533) (lf 14564368533)) (node (lf 136905641238745) (lf 115455096930384) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 87970662170764) (lf 107214062059566) (lf 91266713255974) (lf 87970662170764)) (node (lf 1548467) (lf 9297915703657241051164) (lf 1548467) (lf 1548467)) (node (lf 778327) (lf 105012756086796) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 909817289648668680) (lf 17249050873) (lf 17249050873))) (node (node (lf 3959644171) (lf 131955221094478) (lf 111056043720752) (lf 3959644171)) (node (lf 139100906021037) (lf 9297996775047603634216) (lf 139100906021037) (lf 139100906021037)) (node (lf 16040911047) (lf 118758262431780) (lf 16040911047) (lf 16040911047)) (node (lf 3326251) (lf 7248412680) (lf 3326251) (lf 3326251))) (node (node (lf 6509830169) (lf 8043483056850111528976) (lf 972888583340376132) (lf 6509830169)) (node (lf 1663173) (lf 7896044228741662457902) (lf 1663173) (lf 1663173)) (node (lf 7852679219) (lf 118760075051058) (lf 7852679219) (lf 7852679219)) (node (lf 3440987) (lf 9002749779680795328532) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597575) (lf 3260781) (lf 1044916484390125588) (lf 1597575)) (node (lf 10773348921001831055364) (lf 963864887921655824) (lf 972888583474593862) (lf 10773348921001831055364)) (node (lf 8781650092016033906830) (lf 9298167915131978907694) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306045013) (lf 1004413780731969604) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1155085) (lf 11544059928) (lf 90167201628196) (lf 1155085)) (node (lf 103915460010125) (lf 102266124582936) (lf 103915460010125) (lf 103915460010125)) (node (lf 9076798001593970114710) (lf 115461539487826) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 14496399455) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161240211) (lf 138550008840227) (lf 118758396526630) (lf 14161240211)) (node (lf 30239992635415) (lf 1080963976596471836) (lf 30239992635415) (lf 30239992635415)) (node (lf 106994141370981130044981282) (lf 860278798225293332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260685) (lf 108856349163528) (lf 3260685) (lf 3260685))) (node (node (lf 10478020865789331144716) (lf 131955758227542) (lf 8560172053591711318066) (lf 10478020865789331144716)) (node (lf 1630403) (lf 954858790057574446) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465768) (lf 1098983323579875366) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3277117) (lf 7305649320498383061004) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 8560136008302017871892) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 8264961079325340647440) (lf 111057922818122) (lf 88859811120682653817520134)) (node (lf 120410953392339) (lf 9150566947541339553850) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298276040563618513108) (lf 1098986069003329604) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11611119757) (lf 107213927710748) (lf 9002893903664964468772) (lf 11611119757)) (node (lf 11142328842871013457934) (lf 1135002771930857496) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14698569931) (lf 107758515421192) (lf 14698569931) (lf 14698569931)) (node (lf 1056879) (lf 891789696731021320) (lf 1056879) (lf 1056879))) (node (node (lf 10537312389) (lf 1135014320159031342) (lf 8560172049193664806954) (lf 10537312389)) (node (lf 33539064487979) (lf 1080987066340999196) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 945860935041040404) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 891816085010481160) (lf 3490073) (lf 3490073))) (node (node (lf 221207) (lf 1117015865977405536) (lf 7305793462074738245692) (lf 221207)) (node (lf 1035941177349128326) (lf 1135009372222488634) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 200118431989860) (lf 1098983323848310826) (lf 200118431989860) (lf 200118431989860)) (node (lf 3457353) (lf 7748434228663000907788) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13355835527) (lf 102265520676922) (lf 7748542319452104507412) (lf 13355835527)) (node (lf 57727649128487) (lf 1080980468465827856) (lf 1098997070428012626) (lf 57727649128487)) (node (lf 1531287650685304900) (lf 1135039061318139982) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 9150697582724241866934) (lf 1004418179181199434) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7600842263877932630150) (lf 94569275613224) (lf 1044925280752042020) (lf 7600842263877932630150)) (node (lf 11289668611578869858322) (lf 1135026961187029016) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 15101239453) (lf 127556167467016) (lf 15101239453) (lf 15101239453)) (node (lf 2023647) (lf 81369229328392) (lf 2023647) (lf 2023647))) (node (node (lf 13745439023113) (lf 1008908582051905594) (lf 909834881834975280) (lf 13745439023113)) (node (lf 9224227824150619963546) (lf 7600842277067709333544) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1099005867796758692) (lf 882810541331480612) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3260709) (lf 108857020432392) (lf 3260709) (lf 3260709))) (node (node (lf 1564823) (lf 981863889643962384) (lf 1098997068951617596) (lf 1564823)) (node (lf 1663051) (lf 1117015864433901664) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 14497079344) (lf 16040911055) (lf 16040911055)) (node (lf 3277139) (lf 76973062357004) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2885787659) (lf 927831143100301328) (lf 7231871364596804927524) (lf 2885787659)) (node (lf 10994736874783047434250) (lf 837755296490422296) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14295802005) (lf 9298167937122211463254) (lf 14295802005) (lf 14295802005)) (node (lf 17249018089) (lf 127556167467088) (lf 17249018089) (lf 17249018089))) (node (node (lf 10738606222) (lf 107214867365946) (lf 801732000385220646) (lf 10738606222)) (node (lf 12685041813) (lf 927836091707932700) (lf 12685041813) (lf 12685041813)) (node (lf 1827031) (lf 882782499154460684) (lf 1827031) (lf 1827031)) (node (lf 17249018081) (lf 90167201529864) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550643867) (lf 1135020368882270286) (lf 14496170032) (lf 12550643867)) (node (lf 139100905906333) (lf 1080980470076440616) (lf 139100905906333) (lf 139100905906333)) (node (lf 15503777959) (lf 1044957720103157796) (lf 15503777959) (lf 15503777959)) (node (lf 3326257) (lf 115455969345544) (lf 3326257) (lf 3326257))) (node (node (lf 10805813393) (lf 774711504548462608) (lf 945863679390908484) (lf 10805813393)) (node (lf 13557596300) (lf 9297996778346138517550) (lf 13557596300) (lf 13557596300)) (node (lf 7718199347) (lf 1044957721042681906) (lf 7718199347) (lf 7718199347)) (node (lf 3375457) (lf 747678907372978196) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p33524 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c34006470b8e160032382c705001908861038547044112ee27a84ba891313dc244448b89ee122a205c4f90815103e27c840e87c70e641f143e787320f9a1f0c39907c110ee1cd843aa6fb13cc284450589e61412283c4f30a0d4d860fe9360a6b30e0c9ac534784264d1a99cc38326714d0e1d19342a5ef15fc97b52df8dea4b7a98ec5af26394bee30892faa5630e54958537b8a964b0294bc387252d4de62aa9278a51f0e0c947528d8aba4a323e4c5570f910b2e1c382ca85a30e1c168441f8a02107a147c213051d0a4e10982928523084c14843f587420fd220cc5010831105e2808416883b140420e4331870a0cc2225c3a308950d861c1836086b70e0c1ad435987060d62128c21104a10936108824c84a70844129429584260a52229c3a308a511361d1844c8497084412543c1873e0f0224fc4ff093d127627f849c893713fc24d42f5842a0bd214bc213052d0f0e1cf83c2877f0e7c1df43bb873e0eea1dec39f077911461d18450892f13fc24b449989fe1262264c4fd09914d9e1cf9366a67f0e8c99f532b84264caa955c4ff2555171610885c4a6ef03fc9bac05d049d4dce0b2937190061cee41c873a8fdf20243f7478f90721e3a9b7c5d90bd14db61418358a6d71ccc41753698dce0b1c0f3536780ca15fc1e15365842a1a5434782f4a6c7036406a802aa6c313cc37a8508a5db1bd4097934f25da4d72837d06f08b6115c825506fa0de1174904444f8746113a9afc38701a24a5a116c52104594d760f7836502e2066a3a7c7af0e9d4d6e0bd868d085a12ea9acc69506b51436279850ca6af15d42ce53558baa174c29d535389e61bc4284866326a3200c41bc839106d4d3e27981f10a114d367a48ec9032a3b9298bc55d262d113e308844ea6970e8c1ce8484a68b4d1458553498df21aea8c5d16b204611648c5444f8242113a9a3c3a10b7214ea9a2c36517790d761c1835c8eef1e843bb5343822e11429a0c4ff09f612b299fc4fd09fe112a2bec57d0af21b9a99ec28306b50b8e10682e2a6770e8c08b844ea6731a541ae52d98df24b6299bc3a3089d1c663fe8718a66b0e7c2b983bea66747c48fe8403240d4cc6108857504994cbe06282c086bf0e0c1af532d87061a541af532b8b72027414a532983fe02dc07e42cf870e0b3a993c2cb264b17842ee853aa647082c03f8280a6434c8490883cf23d54c861ea83c924611dd61cc85af0eea4c7298fc03b26354c76105808b05014c6e2a483a68f6f1ff43db5319821200f422d92ad254a04d2399c7fd0e651cd63d08734a62f013411653158a5614b435052738afe49ca20dc4fb01a6106a989c6ef07194c4603f92c8a26f151c89b530f8a9616ac105807f258209fc986d2870eb14c2e080872ca6134bac37b86e6a60f0e7c28084ff07854ba610192e8a60b19bc33f86e68f03022c13f410190821e0207dc101039e03ea981c0d301f14c06980854f0a96486a980d0bd0a8e42fa97fc26304ba41fa877d09304b243ba97ed2fd240a153492c52fd8a8e152490352fb8242114a97cc55704594bde1959272a5eb155c979c29b25e30114116477990a21de2977c1d103c603e2976c8010e9321243a452eb8d221a3c29d52e981a203fa973d09721e20964791422d841e08b2127c211049d49ce1089272a5cb154c33c8598a5c705cc25e52898a020374944450b89e607f496f850b25c31eac403c809100d4b7e0fe8390a5bb010c088802aa5b70e0c34e92d98ba61b9a96bc4fd07061a7c37352c38a3e4b0c2e1484388ba041c09b421f8a8a087a38bc75b10861c5a96ac5d90bd94b4e1038759043d4b4634a86e6a59f1704966c81d0eb94b2e3f388510e6d4b2601780e9014d4b1e132821ca58b147c961c81910822032960c2070072088295fc5a90b7d4af61038220a57716ac2df52b98d5a170295bc0c1034606ac0f352b58f662076418881ca5671ab4314470f8e1e20b431447c38f8621043d852b18a9a00fc22e83a6a55f116c0848136a55b153c11052ab8cba056c24d52a983e20724284875110a21ffa953c137254b1d7c398c8250e614a8e3e188410e354a860a78647253f05a494ec66925371cfc404883ca533175c2f652978bb20b3a94ac14d0c920ca433492938f1a2144419466d8122030228ac4fb0a2917c6336867d0dcd17162ba826f065a018412845c18b8a145c2e045eb8bd61b3c2f852918b52170a947c69d06b50446089811103cd4a362aa90dea5171e044208828a513178c20d42cd870e0b323c1c00700021e0a93ec50108351dbe93e876e8f7721043e147078e0e1eea941c00500064a0a943c8410edd4a1600280010b5609fa89bc6ad0b85205e2d585a9226d1f7e38787de8e131c2440b5283867e17dc17247878e1e1e1a3c1c5a907c91d9e3b388430f051dd61f287130ee94a062e1927f8f8649f64208818a4f7210c3b347c98aa6155485f42c9870e0b22389c7130f9149e623d83ac8ecb21043b243ad873a0eb293bc7850ee320c43b85275900a1ca6413872882af05540ac802a82a7055c0a9802aa4e70194128527189fa0fac20d48458f2a2144422526f878e0f547b0421d840e0872499c6d30d9605fc1ae489192660b5c448526d80ba01840f3526b84d60aaa7c7d26924d600bc0198f8ea4d749a476780391d6949a60188037007a3ada933c1fd0719) (ReplayFast.packedGroup 6 0xb341678287048a14eaa46c20329171c0428a47eda6a219aa3e8c1d50991025e04b808d07fd1afe06387ed0fce1f443ff840f0d7e521a38bc71704394cf6376933c819b0334067802aa7334e641c8434782e21a2c1a3465b8cb60cc2a44c6f5290f07ec213850ca90b19340a88328a907053c3238488a9031d8c3aa547f85ba185418d547da3263e2413190dea8f7046c01547938a1a51dc3c9880aa5bb024410992dca8f310845965477829a1924194547582b6127aa39c1f702d151c63238664a8df0534a37411b823e046c0f3546f8de24f760fb93dca8db164c2f5546b870605fc0f3546982fe0d7a62eca7508463172a33c6cb0bd95196038940ca8430a4c2ed9420a8c702e407d546188423172a2fc5e301ba1072a1ec15128791e5e3cb87a4a8bb0a4c04a809101f94e560fe9394a8b7109c2108a568b43088c155459f8b3e14842d053d581b2091c167416183f64f5407a40e582e207b4072819701c6039c3a2873b02c103963a587470e761d0c0728160a8b3015411f543f8bc650faa2bc2c928ab0774198545380e205a2a28c5b70529513e0b4873f0f2150dea1b819aa89b1f44402544b829e0722a24c1f72679511e0ad849ca67b4df499e86b0a88b1e4c3645443818e03146025441a6c60b3aa1fc0dd059d50f63268326a8774a24995937ea7c34f843e754398e9a066aa1bc74d0f3550d639d8744a8674f04358543180860302a17c285059950b61a484bd0f421e6aa15c173097550a62bf80650781509e141937f81ba4dfa8efc0a70e461ee281ed1df207a11748e1542583ae03faa11c73b0f4e0e42a10c5b924f9502e0f8812f28164d3a241c48307594e460fe9390a83f062c1ae541d8fea2002a0dc38f033a50663a687aaa82f1c0496a54158df24b529e2c6d72789504e3f394118ffe1432a07c24705e200aa0a5c5570b3905260a5814905c61e1c38653f182e20da49f8540d829a05a2a05d37102d55026391882281e71bbc1b380f2a80f195c373460b8c161b9a15fc5d1057d4fd60bf93f48e271c4c3a95405807602aaa01c69d06bd500638293ff8eb24af2996c283278a075c99653fd82e20d940ce53fb86d61bbc1c7464b86d2192a9fcc6ed0a194fde14186cb0d9e0d7c0eb93c4a7eb0a0c9e286d706bd4fce0b893f18d160d229f7c55907594fb637793eb871e4fa635993e7904a1e929f2c7a109754f8e3df8804a7c31fac24553df83f601c49eec50d26e205a29edc58127b308bc13953d785920b3c2ee8294a7ab49d428653d3871a4e140b453d18196103a9e7c69f09914f3632681510915192e34581710dda07c427987ff10021e543a4882506920d1c0cd819d0d661ac442b807f0b5617dc08385bf10324a1c080875704fe0b8c32585cf101d4f2e16b80c501e70e3c9cc80f2a793033c07f53c781a24f1614182cca7870fd41ff53c18e9e21329dfc203277b034c07f53bb82f61a341a453b984b203ba9dbc17b09794ed614b82a4a76709d415253b18aea093a9d7c14f02d14eb62b98416a7574e240b153a980e603d29d3c1d701f14e9634484bca747152c9d0d37b273f4b342e1539d817207fc981539b825e066a9ccc72b0f554e5e06882cca72b1bd41c7539382e606729c0c0d127014e4637a838f271f4b84286538d8e5203d29c5c5530b39499e37a9266a7131d2439c538785b20e229c2c73f0f554e0e1d883dca7031764166537f8bc60b329b6c5550ae616729b4c7df0f694d6e34484baa67b2094400532784c2427298dc7b70ea54c660e48812a5ff175c2f352e38d12209a96cc0c701e94b1e376937ca56f115c80a52ad8bb20b2a954c79d101543be2ec829d0595215e35885470d6521561c3936890a7010c95b485189e64aa2427c387264d212697f90ee8a131bc428448478a9e4aca421c38326d9210627a935a8d231a4496c477581161dd241cc387267920c61039318905b0e5498d47818b5e1e02413c4f525c5202601e92ac8ffb153c95e421f840e087a3fcc03f10851ebe2a292c685bf083416f4219840e086213ec20b04f90a06105828084ff082c13f43e987320fa211fc209047d08f6104823c8477082411d43e587320f9210dc207043509ee105827a85cb083417242e1841a0b821d3c395074d10e61cd8438876b0e5c1da4435873610d221ec39b087910de1cd8436897b13d425e440d89f2103225cc4f509711d463d787508f5b1ebc3d6479d8f5e1e723c9c7af0f251d063d78740839320240e447e590121f923a6c8090e991f4e40487d28f4320243fc472b90121caa39fc8090e7d00363d0800c8eff1e843bf47638f421d8a391c7a10e451e2e3d0878a8e231ff438847d78ffa1f5a390c7fd0e411f863fe87e08fa3209c3e847bf904e1efa3f5c8390fd5209642488468feb21243fa479790921e5a407c851101d1d0e42887428fe721443f947e790a21f9a3e6c8510f991e5642887948f1b21443c64715904a1c5240ac82510591e7e412879e82fb20c40be47c590621f123bec8310ef91c76418871c8eaf21043ab470590821c123edc8410fb51b2642b86c890272154364481190a61b22407c84f0d91147e408851e901b203c28f4757901a147a3aac8150a3d1d4e409851e83931d540e447518eae07223a2c75303911d0e3a881c882fb1d0c0be47158e8a05f2006c71500191c46388800c8e1b)) (q (ReplayFast.packedGroup 6 0x1ed41d347478bee153401f8363072a33c464a822d053a36046ab8d590b560abc3a387b9074d1d1e083822d0e6a1ddc3c58059026e04d413e82e302e207ac0a687430e8e0672a6acd870bee153401f86a3010718a4a6a882e80b30824041805900195386184830b1a3611746c354d7822e051274bc4571ae6045ca784e4f8a4614cc31f4d658b46170a079c1f901e5211e1e28d64810b021417c884705fa361a6c5c03f074e1ee43d98735103a535c09b4847810a0be46af884719e2362ca7b8d1b298a35cc7278d811a0a3a5a6c5cd810a6633d46ab85ab298a35cc22b85f51b16346c17f8d5d25671ab4314882b103a44da6c5d4c51ae6115c2fa8d8b105e18a43568e9785ee357273fc2af1b85393e6c5882e9b3f0a6c6c84cb18eca08f2423c085108e153417c8d5e908f021417e82f91b0d021604285510a9e32c2042c08505f6211c6cf4e4584ae33da6cfc22d1c8a393c73f8d9f04ae378a6cfc0411b3d39fe17e8eac9c9f393c3308041298a08b473f845d25621ee43da8763102a087431382570bea376a73fc041298a08b473f83a70f721d8c17e821d04ae37aa73fc4591d1619dc74b4e4fa98a393c22c845d05fa3a5a66fc04119bd39d61d38e59a56a16fa727c385067601047274e5384b20872727c25519bd3916a628d3f05fa354422b8d25008208b412b8cde9c87115c1d34dad8dca1b4c2f685969b3f08743b08d8b8f6e4ac269cc6810675021617d8847298a08b464e8e251a5600f46588085043a095c6e340858bea116c084839b045a08243ac87610ebe1f6c3998815087210ec95781350c4e18a4323814f0d1205cc0f586eb0cd24a8441e80550f42072438280850979341622d85f5256533d61c1838729d9337e667821c908f0bec4238cdf07a234e266fc847008208b412d821f298a337c1e88e7499bf1d843db8459074d333ea6a8760908f08b412d821b108e38da661cda9055e371a423c75f102a211c658c2fd1c79211ea628e250bea0bdc17d8e051a56116c423424b9b36086a116c24b045a333c2a28cb11b16337c67a821d19861d7440e94bb0b5616a46d694e91c8533d6667822d04ca099c65a4cc3999e337c125822d0a8a08743ae881d079652ec2d585a91b6253a472c424b845a00cc6678cb11b16092c6614cdf9962333c6c58e5307963a0a667d4ff19be53fc6588d8b1cfe393a65cc33f1b3d092e1e783cb199d08b61168cb90495332667a94e91a0932e61358cb0849753fc6bd8cb11b16092a659c71b0f760f92116ce4529fe32c46c5822d1af6092e6b283cf195508b61c1838719620e14126852b0496006414b94ff0dca1b4c1168cb91b7632cc66480bb1b4617a46d880ed2a0932e665894ff1b1632e47278cdf1cff0f3473f4cb999723326658822d070e0e141c1824d0a56092c00c829719770c1c1534cb9996208b4a7094ff1b161b9436980bb053e17a4a838cc3197a32e465d83f9067e333c66484030ee9541ea838dc12a0a03b46f8550787060ff46e38e0504d20cfc5b9550584d2283a722ce451961540e3029336aa03154c23c83aca9ff32c41c2838704de4cc2722cd8b29fe32c46c583c907a63912a7fccc3078a333aa7ec6770b2d532e2a986b9299508b61c283870496003c1c28387045a093268fc383070a0e1c1488d1f051d53ee16b8b46a9f3043c38254f787060e1408a82f4a9eb053ca3894f3a5360592a78c1b1028953be25f844aa9c30e0c1c283870496093400d94e0a9db024414b54eb80fe029aa74c383070e539e2dc809d052d1fbe3f78812a9cb00cc10f54e38b5e0f92a70c52d05e9367608485f50871364e27c80cb0391362e1c283871aab15fc03282529a3f14ac00c825299e701042a883a70f721d8c95e4cb19a3e35546588d9307fa3674679854b1b16537e9bd8d9b8eba20742df4cb19b360f4c65854dda832066aa69c08129a5536e04585af07cd536604092c8a9af0dac2e154d58f6e0e9a3c8c7910e7e0592a69c76129a31c8405554cf8ebe205431154cd87fa06d2a65c6772993181431f54c7a4fa4cd2a62c383070a530e090861105e94de602593789b3320742e14d8b8b5636646c554c1843249dea5a80a69b3f0004001828124ee0b926c8c383070e52c26c7c04d1b1b15741d64d1f9b1e078c0e881d9060e0c346c88d1f1b3e33cc0da81951b1a32c4a5fc0f701ce27aa6cfc307061e363ca6082711b3e364436d86e50da652faa60c045061e367c1838d911b1e1b6c37286d325f252fe2f48d9d297b1aec3568be49b1f1b6c1c186d3070e088c11594bd25e60a7c6c68d8b1b3a364418782f91b3e1aec6c786ad067e2ddc1698bfea97b36341868d1f19e607440ec8307061e36440da81950446367c6c886db0da60e1c6ce86bb0d5a2c741698af6a97714fc2df54b980fe02aa6ccc383070e168c2d48297013a3662a5bc33f264716ac99154b58e3a1d72241c04b090552ce2aa83aca963024414754af8eb61c243ae881d0a8a16fc28d858aa95b00f409a92a504394cee246933aa9571234a54c5730781529e2ff810f0871120e2ac8482a94b4af431394a3902a1d7aa50c04b0759527e2fb8626a93b18149a1549b8d16203aa4cc78d0f45525e29683bf0891183e109821105951126224849e8c17183c30554958d161acaa17c02b26c650baa49c03d043152460f6819ca91f) (ReplayFast.packedGroup 6 0xfdc77c8ef70b520f9428f840304123bd42bf8eea9cdf116c2fa804d001e121c73788290f760fdc7414e6f8a8e01347374e839df23bdc1f2840108060ef477a4e6f890e189c3308e82904f158422d85f5021200b41cd82070a9e39bc9bd87590ec21d7c3ed87570e66205421c843b0b4a16a42d392af0c52189c27b88270d52191c3d088129b0f382c0268d871dfe39be103854f1cde1d7c4044e6f88b617d408488150fbe189c21c8661090e12bc7c24d879c16116c2a38e6f1b0e4dec3ae881d07ee4afc7b54e6f809a3be4026800f07ee39ba741c4af1df539be2a38ef71cde39fe1f287bb10324afa737c40108060efc77a4e458f7620642df4e31905638ae40e85c09c17012c7058ee68f131f843c44e0b80963ba4026804b1d9e17d42a782070736382c70085a907ee3b72705c54f0a36537a701c76326f5380696285be9bf706549574df581d63cb2676cced05c937c613490a0814b01a40524dbf81d202b26dec6a30b8136ee15282ab06de0a5a6dac081014d36c62598db10dfa1b9a0c0c181099136c6259865309550f9604085a907c936be6828195105e1ccc9574dad86560942698cd310439369e39a81349b0f17d4084820710121d643af87db102a35ce21c8627090e19842574d6d8c7a1aea6b2c09b013a0d7a6adc65d28e9355e04085a925020f926a8c03900663af26a6c10f05ca33b495e4d3f807a0cfc08382810ee64a1c3c3875905ca146495e4769847a0b6c3be87689a6b095c10e4d31a4f61d6a673c4bf2685333e3b087b7151f01042a883a6908f0abc6ef40878106211c547808699871bcc1c687470cc92a3e22a8cf2908f021c22a8083010a34ac6618ccf19ce00f40428def020e33f45478da9257a1d843998137026a07ac3af88150eb204041b185f7108e18a2667c54f19cd330e18d84751c55021e0438ccf198634aa68bc2e319db04043ac4cc3810633f46618ce7045a2a3c6d4820910121d64943878107f6386a661c22d19fa2a3c6614ce7861638f2667c087010602146738ced1a2e1544020822d199e391410e4d29a7f634863a187a29a2f11741858d1699cf33cc6738d2908ba0c2c7014cf5a73e0872673ccf319ea348422e810719ea15440208395045a0824698821d0eb20c2c67380550e0a022c1fd8e6e9a6308b412b830b1bd53486116830b1aa2348412b8d249a43350c22b8d3f0aa20104116821d1a421d6428d85610ada1eec698848d07760f04200801b089a12d425f8d3501160fa2690c55100820e5411682090bee08743ac87570b5e0fec69a4d1b83de506a67aca8f1a4211741858dbe8f3320dc3cc4a8f853a3642423c2e506860674a0c93128eef20dc3a542df821e0b7a3b8c55100824af216fc5ff0875021e04180871c0a33ec70a80410aa20b7c3ae881d0ee2369c5478cf48ee301042a882df0eb24a1c116820907f6382c73f87808e2b364c40942df845a087412b8dc2810f020c042808719fa33e467680410aa24af43ac875d103a0b7c6898101020e0b942fdc51d0b7d0b7e19f8cc91a260d9c948427b80f20a5a043c083010a09ec695803d1bde3274116831b0ee238dc2a592bd0eb21d843af875d0eb64a1c0808733103a1c240438da919ea148c2998dc70c7e095c33086791c62159c2c54087820e08b419f85ab0f160b9416f827d05021aac35385fb063e0abc15c82b7010e204c6b681c903d61c523b8cd2b0d4638dc01e854b257a1d7440e878b1b52359467a427b8082154418d92bd0eba207413d8d290ee21ddc22c8df51bee181433d8d1b108e18fa68dc5531bf60f446f8477784ea08b41c38dc105460abc5cf47718082154495e87610f6e1dc41d3427b8082154495e875d103a1d64080928719e61ddc13d8d2119ea3534547c5a30b7d09ee19f8a8f04fa09ec28e8ca380160b92547cd1b04591c5619f81f50dde0e443d587a30392203c08580870d121c523bbc0410aa24af43ae881d0ebe1e7c3b087330eb20404943822d0706041c3b8833f05be4c74172831f064214742f985fd04fa0a0411882af05720adc0438d57151e1ddc31f85531ab61aac6b681f507221e9c3d5873b039205a41ea8ca29adb0dac0994d5b86da04bc5634a8f87060ce431b867b16ee2a3c65086ab03ea4c626abc3fb1cd11dc60208551257a1d7440e877119ea168c2df8e9d0cf633d4291852b1aae36b47544d5787a23a0a3b8c4590aa236d46db86050cf6355c31f86a31b7a170c2d487709aaf154c6dd83d11b61346e1578d24908f1a8c700878b8b56170a3b8c3fb1b5d1d1e3d6883e810702146af8cf10e8e35746ad87711a360c446c3854d0bee211c0418d5719ea36042d192b281070c446c388470bee15346ae833f0f16000c0878d7301060e0c0d8846d06d62c8a3c5c33f0bee0b9408088290f15211e02184551d2d1e2e31486ad1b011dc66ad81250ee20c6a3aac2e50f161d523b8c77108aa11646b98d750cf612bc24688471ad9362e3798390992b0dac5df4771820e35741168383070e32546ab833f0ee217fc6b98d59055e11ac5fa47719aba041c64a8d57067e0b943c28771263a0fec6b44c9599ea36042d185491b151d1e0428d5f0e8e356a3bbc6a30b851d1ea70838306120c2c68d8d87020e00fc2fb87470eee20bc3998137031e53541c047778a9a00fc1c186290d460e040c781370e62))) (q (q (ReplayFast.packedGroup 6 0x24414a40fd840603f26eec1731ba707c40ce4dcf83de4ff26e5c6f128e136962fb82e29b431bc40fb94132905365e3ed84389b1b00f4953821c9b131f9c4194d85840e202498687809af306d435d84ee9ae311546c74d6b89fe14046cb4d4f877a003c1d64d2788b6189a691c10705c532dea51821c98cb13fc28083ba9337099ca7247af84160abc3c0476981220a4a240c1e503a603fa003c5a90ead001600282df000e0fdc97d443188d64cfa003c007061a266c6bc41b3855e1da2003c00505be001c6a795051caa0f1c75092c11c75001e0038d2703660014a8b800705be085c04f86e30da217a415284311bba54846f04431840e151421895051b9d10c62d58565073613fc27e8e0117ae10c45ec41b3800a545c6d2800785be00b43ae881d0a8a0014a8b80071a464aec6a740078dc61b442f482df005a1d843db80390a8a4d0424083f726ce001a002c2df1a7a001401c87af005a1d8439081b31cda020405380eb1d0d06ce16f82070a8a00e40168c6503665442632c7610f6e12069a0847f090211dc72147af9a7a001401c82df0a8a081c6e98de926f606ce2d480812682548c22a847f0902537a003c0071c5100b601c87ae800b34f400281b2800f372c04f81e503a6388c07e80eb1ae1001616f86e30da217a44cd802f007600b49a08d6b19ae027c0f281d3000a11fc07e8cb71cf9001629f803b000e000400284ff1c3e395c2d485bf10321eec3ab83e70bea10c42178e410902319265bc02f1ae203ac65b4d7189fe13f4a844d6b9b0a38ec23f8d8c836734f40d98ea1133711dca85498b821e0b92219d36705bd06ce69e82df0dc61b442f48d710366115423f84811ce64c2c72041b3a68235ac0d985a90a7e37742df88210e4236d40758e788367027c27f84fd086636240d982ab179e2f5c2168bd8886710cc18c8dec886716a404083990a7e13ec27f84fd0b7e2064410881d0f761c841f283e71b6a02ac075818f09de1a8c4cd898b18ca10c42198e9b25861c2c2b08051260e39224cdc53f09fe10b4217899b2586159c2b283191b4135ae6b583191ce535c637186d10bd234f49a08e591ae2397c6e9809f03ca13fc0e984fd1cba03f407595089ae30b7c29f93411cca3a9c02593411b1a35c2753c5a901020e6430a86e30da217a416f853f09fe3a9c7148e570bea16fc40c87bb0eae0f9c4c5842d133539962d4808109f613f43dc87b30e46547a72ccd3d08ee39642d48e649cb334f423f845505be14fc9a094ff1cbe387c1cd8e59263d53fe69e847708fe11549858e2ea9bf0e643ac87610f6e0e9c7148e411cae17d43ab4d7185be1b8c3688d710bce53fca6f552389f613f43b0875d0e42547e40e80ab0b86544e0c786a309dd5446a858e64aa1b159c02a82610479542652f8a6b085a299aa7fc0810a7e4afca0492c8a9bf14fc27d84ff199a335c66980810b524afc40c88210f761c841f283e71b6a1094636842d18f506ce0d984fb09fa1204a8953f38c92203a9b3c3d507a2334a9a0c46d29bd3a9e36884fb09fe1b7c75384ab0d053a9e1d384552682390a747c1fd0dea0e4497093609c8738bc7538e431d1d4bee69783d5195134f616f8d3d07ae32a2960c47b2a153ac639b81689d3710cc1d987049caf13fc28085670aca365e6cb93671c31368627f85011b424d9c72b4e3589f613fc258463b8a8a4b0216fc2df2a1a3a6c27d84ff0c7612c26bfc8371021352e2fa936b255d0b7e16f8e351d36352ca85470d8fbe1c326a5c4731d350b7e75882df08aa542216fc2df007e01046a5830d1afd1e766cc882a85bf3ac42a683a70f6a205416f85f50f3a189a749c1f70de24df46ffd3510cd11e7627d84ff0cc253fa16fc2df1d6215341d387b5102a1ec408087b92a2213fc27884fd1d260e8c97d8dff0f3a352ca908e9a8f3b17dc39a854d072a1fe408386290c4e07ac0b985fd05ca0b8c25d8369029a1fdc3fd878f0f3a1d44a3b805927e50b7e758854d074e0b7ca8f8e92aa43119ca6f551f9d621ed440a87b90e6a1534a8f86a32a42118474d552189fe13f41d192fb1bfe13eca6f84ef1a96063c3fc551f9d6213fc27e83a325f637fca8ec5f70c51546e23b934085bf3ac42a683a70f621f6c2fa843b0212352c16f82fb1bfd546602a8704aa13117422b95091a951c3e38787b4aa2f13f42809515813a16e41fa55138d7213baa88ce9b2a1a115423b847308c211d46a58e351d263ac40848da7807e369c958550f80320302a86ce9b2a1713ec27f84aaaa13537c7495507906e19a2a82c4ff09fa14041dd83bd0a5600641fa536ba6d618a2a7fc4b11d35369e6d387b8857f032c15f54f7a7ce1ac2a78ce9b19ba0f5c73e54e1855e08f2a6fc4ff09fa535299fc605267d535608b844ca8eb191c0a786f307221e9c39d87eb106e05a4a0dc48b079e19a29f5c69f03160d7a9d3c6ef0d124faa985c5a91ceb152473a45fd8bfa1a2c17252d189e6187428493510cc94b161b99338a5671be49685281820e17dc09a930b05c949ee0e593a68a3f0eac28f4f6f80b608f2754c59b0b3a175c9824e978d021672741c5751b5939be2d48d9a8e3f04dc398871e8a3f147c1fb8f6f009a3c047c68e0b8a96361e2d494de904f081c3b188088a3f382c22d85f5021201341cd8d870ac2209c77f85471cde10e43ee87df0f8a) (ReplayFast.packedGroup 6 0x1b3ca9b554f83ea1084857554b9f42039c77c55438de2543e0fb850c858f003ca874229858e08a41b1954b2a85553607d83f90831552e19c833317c62ec4aa4caab2a8b1bcc32481f5071a1e9c3c7883728ee08bc13985810cd1550e16395432a8a167aaa3d38f26fa2f72aa2cb570d022aac03a8efaaa8708a45ab82c706c6550c5f18aab00ea162477e5543866a2ec4555807503ea053477e816904be1cdc39d878d0f4e0ca435e838ca56b4ad44165541865a0942a9fc4a1077554f64ff807513a554ee1e490c0a7070ec49c1848b0fce1ef2a4cd47729320e329f1d3e30a194e3e10185230a424ba49c7553980623bca9e9c1f527a554de1018514aa6b0d3c14a553383ea42baa98c091059154869b9850caa0f07f485754bb83ba03da9c7c0ff01a6179298dd36125c34b8493350af8dea4e3c9334dff9fbe039c7bb42c7860e08a61638229215d156e6ff850c845308a42ad85532a4242b2853c7211b691f2622a84ee84531b5c36786bb0452429c5f286ad21c21f2478083d321a902b6324866881531924a834001815a000405450a78452429c856528da6364ac2853c555214e3bc41e990a89f8f10945e342298dae1b3c35d8229061a155c2ae85230dae52ec7e350df82fe0d727e3d1e3238a40fc01f845d16ae4c2c5e782d905a647445d285e307f63f1c98f87b909a61c8c1fa8079014d42be16390af0aa6156c86f4d7f9afe19a2857c2c7215e08a477f928d217a0f4c869552f81a20b22857c2c7215e54bc86f859f0d02436aa97c6d70d9e1aeca5dcbe5220a0be4a5d50afa3c2155c857546985ae2e92a22cb5b06ce2d2a88ac0d11acb07fc07f481b83fe06d21d4cb5b06ce2d2c0bf8642858f0b1c40d82290dae1b3c6b2855907521aec5e78be507ae41fc7804d658b02157ca908d64a0ff1874800c33917c5206e16386d70d9e400440d911516ae097c134907f0ab21aec5f286ad1e0141fe2c085230abe18f4a3483d120fd44565ab82691de135961e890a690371b5c367855d0ab61aec40d8b57220a2f9412f8d650d5a0f4488a51c78d16511240dcb5704d2206c07d8ebb01d6288a40dc30d0ab6157440d51258e9a373a40dcf4d1dae3cf401f845d07f6206a800d00116ae09a477f5001a002471a87fd32b07fd400636b86cf0ab61aec186855d16ae441412f833d1aca4494889900125620be43d890ff020254b62fb810705c935962918d64a38f15741e891c6aa57178c86255218c7a1b5c8828be505fa52ee1ae836b02fe2c22a34d10505fa54a2851c5230a4251a26d6c2f906b9359617c952890374c2c7a046a7820e3692321cb5b06d62baa163c2c71ada190ca908dad0a462f9488286ad2a5643542ac83ff05fa3592321cdad04aa14f42e38d6d2146548448b891317ca1a9c35686ab2a5635bc841856707f643242d494bb1032206c3ab87090b16190c40788330cc954ae2ae855b2a4f481c1ea8f78aa43434c2ae920507aa3dda851c26b21a63be45f286ad21aa15641ea90b49b5b42a42ae91c107aa3d0a163c2c7214636b26b2c6d71aca0d6c1ae82930316178c9535469858a093c00c8292a147148c36b86cf16ae09a4a93952b2a5251a435d85590ab60ffc851932b2a42422aa95c2f91df154a636b835b06ba0b14a91c099052551a65ab9527220b2f941b38bba858f0b1c6d6cd6d16ae097c8909083220a156c5f286ad224535b636b86cf1ad90b1e2c085230a420b1c12785e500ba019420c83f91cd90b1e29086d7058a0b1ca91835b06be51a46d681cb011e003c07f80c0aa472d5c1349522aa4f09a47a15523aa4a0b14a918f42aa4b1494290832b1b5a006c17a55239e263cc4a90c33f1775352e22d8d4a8497152c1254d4d8bfe3532a17c60f285d523e992948ea8cf1b5ca33540f842a503aa8fc54b257d4b4637592d09b5f151c6d74dbf805e36faa57c265295d1afe21186bea8931bb4a24546583e651929e5c1f927954f7e21393dea9cb5394437551180720872a85c03d04394ace1c192b29bf700dc6fd550980760e9aa82c5492521527629f92bea7eb0dd49fa538783e64e1a284c4f30a1135460208d508893195c224434786d20d1a99dc46726754fee0f793faa7f307c49fc531f872a4c7a3c0c20b0f012026103880888e311c4a4e54ffa9fe259c1b288daa9ff0d9c1b588c6a9cb0b5446f54df85a6237aa51c015002e4d52a4bc07f0b5609fa052c3990102029438254478cba511aa09c56f0ae21b9a9fec649064d4d9e14193eaa0af3b8c1e69056a6831b7436b861326a914be29785270b2d4cfe03183bca60f4c1c1e983cd23d54c1e7b083c51ead4bee00d8155292d489e91392fb0846315a97dd22714dd4a9e2d883f4a44f109c2108a54a18b15dc1df4f6380be079a73cce791ebf3d7c07480ed1f653d7e76380eb1e4d39e68bf8e739ee6039c7ed4e6d9ebe39b473c83cf1ce539b67af8e6d1ea60f2c7ac4f5f9ec639e47af8e729ec739b47a74f5f9cf20f5c8f34ea7a1a20f348624e739ce6480a73cc3d31cf13a860838d8c9d0f159c11e4e7987aa0f249134e7387ae0f348f64e6d9cda3dd41e38f5e9cdb0f441e28f628e2f1c5c03b4e65845a096412b8cb49cbf140406981e69cb307d40b24e5783de07e40fa89ce98fb13cc27b8c7c9c93176c29d4e438dae49f2700c6f50a1537b6303863e9bd3)) (q (ReplayFast.packedGroup 6 0x54436b86dd0fd61e3c33555f983ee04bc9b9934eabef018c19855f5829e3684a38845b2a4157ce32387e7106619a2af8cd5b0746110499255ef888212ca86cc26321b157b610982112a5d57ae0ab849c8cd71224a1e842b05ba184a333c66b0d7a199aaf4c2d3173d579eae58b54abcb289416b8ba6ab7f56fc51055e386ce1a2caf0c61d0d61575e28182d32bad571e2108afe9437108450d416b82d602bc2ec946d2b2d05ae057946d02d5568624e95a1092d2e7604a829282d705ac2708b9d02d61b5c36795c70aa61aec1b182d326362d525cec0af173a05aaae3c5eb015d2e762eb85d909c22e745d195c72a9d05ae0b580af0bb251b4aefcba905a62d6aaeed11f055e451aaedcbe108422f2aaecc4c903aa127aaebcb9d08422e8a9f0c15127c1575635893c1a782066a9f0c3b10c9a4f820b5c0af28da02bc0b585d92ba616442f555d396b20b4c5d355d1829a5742787c26504ae3c3aae8c6ed27b957261b5956c9b1b04246c6543988c6127a1d4c36b160d05aeae480af0bb217ac2c083a92872138c26d86eb2b2e0b4c03a8af9173e04bc30e816aa8731a8c27184cd09b6190ca1c43a9815e175c2ec95972ba20b4c5ce83a9174557462eb85d9169a2d541d4c421075150e63758a8b15d62d3c5a981eb025e55ec0b994391079572e1698ba2ab2f2a2c1698a9a875307f435186d72b7654cc401836306ce1e3cae582d316960ea4acb835cab9f10845a655cd96aa51245a7508784d209741319086a89307dc968861d0d865122ae5d53306c60d9c1b58b9b15f205fc1ae82dd05ce56545cc55c9a8da02baae3c3631ad9571616b8b9ca59701c496555c385ae2ea2ae0c2d7153556fe16b8ba2ab7b53cc33255bb8de21432a7dd4fb2b760b4c50a55bb93fe53ee16c94faab73056c19855b7a4ae099486a553182a212229ebd53127ad56d65d895b128de2f8aad9c14d0e7620dc0b48269015956c67e38a22ab5f3b0c7ee83d51f9156b66b28b08ab570b9c18d55a997ba10843938147029a053c5d88bd7288e0cd436e9570a7c34f8420755a7829a1c9a965c14f2b3e4b2c0b455a597ca2c24ad1c36b263556860aa8450ab3f053cac6559d85ce4b12acdd0bb04c63d627bacf7504d2099477c559983aa0cc2acbc2dd05ce2d24acac14d27f9564e0978e58ab230b749fe4f75a1a2098c7ba558f80e20534a3b81f3289d56361d8958b8c8e122aac4c7a324cd20d64128834ab0f07dc3c95321829a0592385d3210e15560ea348a22aacf2d5c1698ba4aa8f3be485a83d521a153ae2109506a86b0d4c0f3538fa86a0592393c6f527b908a6324814d253d069e94d8168815f02bc19c8229042e1c9c057852117c64e3c5ee81a704e6551c2108bc70bc653aaaa3c22f0de207f4286880306661e3caa341a781f602e40d38b08a71f4e3c3935547976251dc55541a783fa1bd42c0954710161eb40d3838caa9b121c25843b58ada0ed2a75d56701a65534736507f82d237fe94d86649aa31d947b747278e4e288c2f194688e4f560c2aa8553178e148c29085e5045202bca758a230846095429e8dff1aa208743b0875d0f6e207439380e71ef23d4c416907f0b8156162d4824aab0753acac18a23178e108c29185210bca0ab405782550452085c29e8273058a1c9ca8880e70eb23c4c9439496ab07288c5e384231bfd560639d9464aaff0f4c7c4557d80820872658ccb10eb155ee30e866aaa5354a47bb52299eee49541e79228aaf316ac2df881910464a1c3b19285043954a690283c9245149d60fd850d24ea03c27b7c56d1edd53ae0578a2305ae2e94511809f0e4f178c5e38aab0846031c0fc807101e21c9c39d94652ab152d639b86bd0f1a0ca20d3c36306d6069c5f250a383de33b61b59312815f08a45ab826304ca02bcaba82d3174a178c06880fd19da2f72782c7f50f4933b65e38aab08421bd40fe85230dba4f74aa78147029a0d8c5d881a7220a0b9ca9483308c3318643ab4855807218d4a7547ed8072000431ad4b5043906de2fb8cec833f13845f240af815e1384057809f17ca06dc58481ef06d64c4c3d5874d09b6067c5e7812f155506de05c957483431a042cf40af84522d5c132809f2aea06845ee82d303fa1bd45d281a706c602bc1c68b090f561d346e783731775069e36b86cf0d76185431a8be30fda14220d0c22916ae098c12b957517ba2f9416981fd0dea2e942f18bc703420d8c1c687ab100e02bc584842127f102be29080ae83431bd40fe8be5013e1b5c05c8b0906d60e343d5874d1b9e374c5dd816d06be428c782419f833e06dc0d040af81a207fc05781a706e221549eb52e18d1220420dcd2e127f105ae335883d0e7e059e0b581b902cd55060df819a90ab1b5c37186cf0dba550442a557788ba33caabacb5705b2288aab9c3bf01b20b22a95d56500ca54aaab8c4b30962118424f556f87fe134c04e83f4aadb1bcc9e9425180c20942ab5c339096555a677d90cf07a642e2ab3c0650666094aab2c065049d3bae775825f1df955060309540a10b3bec12e9084aac71d1c1c655618c924a74a32553181aa54c2a4cc6f303ea5262aafc1f524df49bc1c6553b9df254ec85a526f8e8e19a2385cf8324de3d5a0bec17d0e15557603184930781556e27384b2aab30ccc5d8555781d63e8aaaac6eb2aa719240a69318aaa3) (q (ReplayFast.packedGroup 6 0x19241998bae82df13e42f981f50de62f845d1890b121e171c583836b071a1e9c3d587a30f1e20dc1998baf029a1924a4c93fd1b26526c407823502de1a1c3aa861b0cc9111632184e90ef6190c044816b2b4a175c2228bb5161a2ea45e5814d0196576c0c944458de213cc2e395a315f622fc45e814d0c924d5422282dd05da4ff48e38afc888b22f445f93550c66171cb0593411606111433592e116091dee32184e90ef5246647a833329bd1dee32180892b4a1dec19995de8ef7175c0b586d70dba568c45f88bd26aa0ba4319960b0c262c0c21595c71b411af61ad952306b9190e378808902d6171c48c85d30bae190c3bd8bd705221af45da8ba9179612cc2109147055e561a35ec1f70d7a3924968864906ce2eaa35ec6f109e61af4a248649176e526cac44bd782fe0dc43c9477b8de207dc3bd8bd725a21924ad18afa8c87022436b86430bfa0ccc6ff4e4986ce2eda6ffc1f72bbe3924a2295e90c3a37fa724d5cd289257a2321c089066607dcaef8bd7289218743218dff8a12200c41b85890ccd2f5ead18b00943f174c36b82e7124b1e4c1ad8187052524660fb86d717ca2f3cad1944925a22c2488286490bfa2ec248bc1dd01fd1dee3bd8b0c91f723ec47c935490e32484492853a8f9f57bc24e41a7811257940d395c113a5069e04495bf29f605ac3e78a2310e221bc2eb93550666285c0a68649122e287450d814d03ee56ec0d38803143e1e3cac8960a83271bc40fb84f32b76541ca9087ff03261d0a48bc6f103ee1b5c36795f925a227ac513837d122718c435d47cf811256fca3485d72b8a10943e782d703ee56ec401873b28ca2e623e7c089066653ea3cfc2d715f11e4e2e986d706ba0d7c10a82ed052600949aa476b979e1dac5d8477b976a2f4c3b5c14d2bf11d1619c95668e234dc49be46bf83ee4b4235ecbaf175a51245da462d825e56f22fec17f06e21786173835c8bbb16cc3b44507a6a2199a206d54102c90ece2be85b30a750db6199956685e70d1c1b48171286d04a62b785968217177c7244089855a0bcc12a808901c20b6c3bd876502520ce42ec810b066f136c5ee410b8bb22aac0fb85d917c61bc42f18bc7055a042a094c2f3011204a497485d9155617645ee86f5179e0cdc5eb80d1029e0db219bc5d9179e034419b8aab176205341d984a52aa10ece5558bdd0dea0db6afc95ac834f07f40d341298bb22aac2ec8be305e60954156808901c20b6c3bd87650bc60db45ee833317620ecc09481eb09c62c221d9c6f317c504a62ec82f301122f3c12a82ad01c20b6c3bd81010bc62f1c27c85c7033e0534324817d107a20cc39f878d101e05949fe81290bf90db65f18bc7055a07dc378810b866610845d8879328de1924a86855a811317640b582f30112042c55541a78dea1434b09880282171764511891512324c942f18bc70bc21b3c36e810b17ba0db45f184a70c5a069c3418bd7066e16040a78bb10c9a108c038938286db17640858bdd1446178c5e3891512324c941b68bd703e64b2a1b6c5e30bc21b741a0c4a12c0d042e2ec8a2303e6245448c93250bc62f1c2f085c72b62042c0d38bd7029e031c1d886bf081e122c3e686bd2821069e36e960c821717642f195b1144607cc48a8919264a2f8c37895bb1006042c5eb83332c262ec2085c5e30bb22f1cad88a23018e171c0f98be32b761ffc3e6840f075e2454af895b4811317645118bcf0a0e0bcc19c85d9155617645f185e3178e031c27c816b122a246499282f303e6042c5eb814f01120ccc5f28bb109ca2c2437996130e8a05cc2ee410b8bb2042c2f1816b122a246499282f30bc21b740d3432796120dac5f241a7ac222ec40a681f3178e031c27c8dff28ca58145f28737088e13943a18bd902e62c220bec6eb0c3a1992085c5e30bb22f1c06382f30b8e2aac08584a517ae108c9f09558821717640858be28113053c0f9816b0bb2245448c932505e61bac30e808928e203b40d340898c3a1bac323814f03e6178c2ec8bc7018e13e448b89130b8e0ccc5d8961329ea1f3c3a28811020a04bc098840f081a0224344868b076605f2085c1f30bc617645e380c709f2245c48982f304aa0ab42e3842300e237fc1998bb10c920534a3287370e7a1e343e687430e520ca4193840f081a02240788f6f00b6042c3b6876b0e221e7c05186f32ada203c1a0836c9bff1bac30e8333176219246ff94648a0f176455585d917ba2f3c0b582f32bea288c2f195b1066e2ec42ec81fb029a01c42838b092ba213b45f24507825e141c9b88162aba301c4ae855f58bb22f745e7891512324c942598aab0bc61764ad88a2317c607ec378850d100620dc36e96152bea2f5ab0aca232c2256d603895b4abe74a6c72c559fabe6567ab09c8370cd61854a3856118482056c95586110661583e36b86cf06c60dac35d8aaeac1b128cb03560b8dae1b7422086330c2536b61838dacac13010c0a247678ece0b92b03c4412c0b126c24b8159077d580e1d1839f092d58062fe8628abff08541d186110a7557f604f83feabf7227c450853aab532434488853aaa5f240c482853a85e717640b582f32ae917762668bd885e7176455595ed12324c9497485d916ae01d42f18bc717ba108437a93dd028e05345d895a90bba17842f186dd2a560efca97833100320bcc14a466b8c9a) (ReplayFast.packedGroup 6 0xa8c0488e590dae1b3c6d086bb17561b9437194130962441419e82270a4a14f412a86e50dc63924ab483c1082a086c00d80630eb2040410281e706a6062c277845308aa33cc8ce9209242a262e2fb898aa83f088c1b78b49054a006472c541b86f204e40da54118dae1b74aec4a9b96362a6c61253f386d64f4a9f1c36f0ed51f3e3e788d311aa4f8a3e7c5d727e61f3c9f181472b92270a9f9c9c106d655b40a6894d2a9e250a9f1c1570f9d4f863798c31029a4f8459f95c9191d4f860a681f70e2251ca9eec22327b70de4155530384064c0a9dac0991cb14e2623984b287bb4f8c1ee5383808200f48255371878210629a8c6f307194b8605d808887671b9436b86e30d9e09cc1518211076530c66198b1f2b4630c2968c0d3083149be379926ea597033c03352c58dae0a741ae8e58a4630abc7b751c78de6557a7b0c05700aa445a6ffcdff238e0f5c1e58f60a38f3e0c1e69230a20b2ecc0444c298c8e192461450af991a2d0cad18c909e17476c8e183d51e8d39662d982969c934c1c7b99201079248926ffcf73249e0f3c91245e59ee648041ea924e803f1b5c367822306f617941518d6d0d76084c09486311692007c0854da18aa604a2690c55502510896008822527692f6e2bb83ba97af0734a5d4bd388d611425a4c22304e60ccc5a445e584460dec2f285b305452f460f781f515092f261bd863126912f06b0195ea977b1f3c2584917839a245a3e7c6dd093e1f3c1d19354976f0a941558375052d2a963038aa4975b084c10782a48bcb17945d58bac976702ec07d4bad8af209ca5d5c6e50dae1b8c36794130252148c2f24b498dca1b5c37186cf1691023e36b847526910236047808d03cd2e9e5068421140d2e8602f83be973302640f34b498afa094a582c1cb28492a9e176960a954b57fc2424aa38042051254ec38d0f4e20dc183833317de52649ed80ac95371a1c6084845908a525250fc14706612496323814f123b53cc33449198dd607ac09789138c3a069a3e7c7cf093d2386022866c914318c43a2c6d70d9e1aea0b7c37105da437a0b5c21304220854a2b408981120ce40b7408982d6244c3a2816f0112579c438d48d0ef71a042f5416b81121decacb86dd02d605bc3a285d30bae17540fb80890b8e2384438960d1142053c48c80750e4d24665a38b4d0dea242a3bdc0892b2e1d142ea85d70ba602240b5891d124a2384438877b00ea0b4cad38b988ef707dc5a490af029a0d8c48c877b09da5112492cb4f173e2f045d6823100ea10840a693dd296a51ca48ec33502dd246657586f52bf1244e04494fa92233c2c13190828e8b02243a2816e921710841d8890b0a19243e2b7859a921751349e848ff884e286a47dd35511ef00741df48e1abae573a450cb5105a62e82438c8710a76537c47a487191ee0b4c470479f888e184a3a3c4250a19067e1318f0c82df05bc26d819f02de0224acb874709c629ea3a3caad15460ccc54e8649099e138455744cf83de0dac989874702f9067e0b784db0112067c5d38be30bae2f24065816f2ba6133c2718b0a899f07d45e884f9025e0ccc5d98687029a2f9c0b284cf0e6e2f6c0b98742833f05bc271819e8f271eb40fa838c833f05bc26d819e888b053c32381f50de60dac98993d30f4e1fac41b941a833f067c270816e881b07ac206838c833f1b5c044816f033e174c2eb85c7088a1e7c57c8aff161a2c044f586f303ea0b4c06584f90c3a080c575945d06662bec0a686490cca20f441981c90f1a526c0b693fd15fa0b741b044458dae05ac044816f033e174c3c9820328ba2284222838105ee50941b044458baa175c2e98445025e54bc5e9836b0ef623ea222c5d50ba611144388bb50ef605345df8e5927124d72222c1eb0bae11143bd86871c9223ee0f58b9f17822eb45db9313019613e445fc14d02e23482450c0890666577c34395e9169d1e4e3c98687173e0b5c50e4793ab86289a3bdc5d30dae0bb4492419f96122f3c0cf8687825e07d41b59313081b1e9c3d5873b0e9a1032275d0c5093d11162ea85d32a5e18742ea85d310e223ec37581a7829a1924ade416f811205ac2e3816f15562a6c44f88a1155a2aa42eb935503fa2a840d3844514f613ac37884f3155e108428687ff0f9a4f441d783b1154a110426a8d5b154e2a7434493f2888b568c2738aae834f2aa45568aa3034e11142768aae888b07f4378850910022094af18bd7153d069e554889f11424d5453d95a3155e4c6c318960f14f505be0d3808902d605bc5f1844516162f7c2768be717ae2ef4321c367263511162228be709ce246c48e93550ba62f7c5e892ed177a0dcc176879326b21da493d4445ab462f7a1b6c1cd093505be044816f06da2f74af38ba3088a13b458344458bae2f1406581f509ce175c5e284f9179a04bc1998baf029a059439b878d0e864ff40b6817105ba4b145dc436d82de13b40b7816b06da190c27386f10dae1b3c3438631088a4c6a3b5c2ed283d1a1e2ea85d32a5e23ec0a695f9117e22f49aa46438de22c24273876a86db02240b5891906da139c321466ba5e203ea321c6d70d9e4c6c1b18a1f122617542e9952f26aa22fc97688fe86db02241b6444586c61aea0b7c08902d6171c2228bdd121a2444af38be10bae1bcc0fa9355178a13e40b78bd717720d9c1c687a32936))))) (q (q (q (ReplayFast.packedGroup 6 0x3c400f8891175622ac375833324620534324822301da07cc49d81690e6e1cfc3c687e7107a56540be82dd13e622842508a670796122a4f9c0b3044607cc367851503964b1454e82a292774f6494a40f1811202fc1d9910501e224de2708a6e81e3441482b80f1112122ae16b8c2281e3027c5d5833301e1228616b8c0e81e348c40a681f300e2519439e872901e2031458c95c91845224688283b314de2eac26d8a7713f21a1c52f43b38766220600f85ea8767022405f8089220a007c44088ab11220dec11188a1076a0eca455cbab16920ccc2818223186222ac07693e091571bc49ec9586912b22ac44a48a785ae2c6a440d105228e220488290570bae027c45348fb85ae3092453d44303ee516c03880f10e522014a444881a20a415c04488951126226405f888091331b5c5e483b526a922064fd95a314f121ae09084508e4f481c91583c91ef1199e2c082d703f229f45588c15157d156e0b9817114990ed61bd8d6c82bb016c1da401f811202fc00f408f83f61bc4213855a803f05742c0809f220a022404788810942007c1b1833306f6199c39381f90de60b5c9a8926f0f4e192441b8bf32af62faa393c86b1579199e1b1833306de0dec3338e572249199e4f289fb14f21a1c530401f811e057444084a1003e164c1388581220a022436e82a304260ccc393889911f6528c9aa83a3073e00a4270849f028a18fc0a3831b05ba229c0f9807102d21cdc39f878d107a565433389550c3a251a47dc5d329da02442eb809f0dae1b745e492fb05da4b140b680bd028a0c6c30a8667107a20fc3a6873f0f5a23ec16b81f926a229f41b58abe91f707cc16b935111f6519458748fb86d606640978c129133084c55e889926aa22ae16b893a9133022436b8bc910d70b5c54d472784260ccc3939355110a21e444a886b10ce138448c88988e4f0ccc2e994ed0122175c04f86d70dba2f2497d82ed258a05b405e8145063618543938667107a20fc3d688ab139e279c72b836b26a122ae0fa9351115623ec6c9814d13de0dac52248fb93e60dac52c48ab93da0dac51a472793ca07d43934881811e05743e7c4db095d1c9e4fd8a3317a2295a047c01f0bae164c0ae856f013e441404484b30962023c1b1833305ee0dec440960b0e4e0e7c47d472789621c9c3e788b311624d523e7cc1d294622ac9aa80250f9d22ae01187ce8e4f175c39388ab114e4d52455d4eb11551c9e2eb8937177a051c6c28726926f361416b893691030d8c2eb82f706f6582c9da8aa726aa2204aa78866a76b222c4469354954f225cad1886883274c6c538408f803e057425884b30bae164c138809f220a022436e808f0546024455383a3073e005c6ad849f0326051c39387cf114f0b5c45347cf9b0a01c43e74727957a3074a2d80710e4d2a9e2e994ed0426164c55393548327174ca7680910426175c2c98bbd028e075496282ed26aa22344408875112a21ac43380cb0842064a54ec36305ae2a72918c2d717dd007e04480bf003d445e1dc80669b0b1bc4038842727be071493a4b4994ee568c4fc415d811202fc0ae41e9840214520aec15d003e07a4367851503960fec044827104de2d2414e8309061648240768f0d1df63dac7c38ee31e2a0abc6c241e982ba1b3c00f8515039607a48828089222e27942c083331692275c1b18f5ea22f1b3c0ae801f0a2a072c0f491050112445c2c0809f06662d241b1836f224b49bc9a886490f5628dc89289ee9693174c2c982710546084c04894ed258a0bb49aa839f1691445e367815d003e14540f485d70b26027c88280890dae224c4fd8a33112a295c9aa8bd186662f245218a79029a0dac98987ab0e9a364c6e78173149b29349f18a6c803f2f44882833317560b5c88290570112007c5f78b1918461bcc038814d27e52f462c0910520ae0224199801f148227e453b8bd1182b19241b5926e94cf30545334a6fa22e29ba60ac2d718292ae616b8ab8a28f2af44f24c1d85ae307255ec2d71579445e16b8c1aa0af29d416b8c209ce7191c51e4bab93c60b5c55d42278b524b0a0aec15d1756022412a856f04e2164c2eb80bd0dba5814b01826f222e0fe41d6844108de4d54109801d044e0efc82b8e730eb2524c8a1cefb079a430a88bc0890ba6175c36e96052bfe580c36b8e49077e00749aa960b088e2f242774bab82ba44140448205016602f436e96030ade1b943718bab0b2e14a40ab8bc109360ee420a947a9ebf19249374e73a50e1d9473983cd1e2a48c47864e73a22e487c3d7914298533d7c7394227a4a2433c8a382258b56092a0aec0890446089c2eb8bdb0ba612c488286e50dae1b8c36e941f175a30a415582a50b260dbc7248205044a39649da839d075a0064010809526aa079c319846902ba0ba4309541f844e175c5ed84b126e30ff47245209a19e57748a3923b20ce36149294b498dae1b742c98e49073a011c1d693550c660bb418d846f0c25089e11384b10112088c5a4827300ca37fa614c223283e0aaa113cc2901121b9436b86e30d9e504c0948bab044e0aac152836f29ce396400c809526e130a60448c291a4212c46ff9429215f088c1394c2989620224904829f185209cca148e4898534824044837b220a16041b18333215e30a472b926ea41312c4904808904462d2413980651c9148260448129044e) (ReplayFast.packedGroup 6 0x22948c54bf985a6303a5fbc37b26912fce39188230b812d062bc824c939f2d044e74bf18ade155c2cd4bed85fa0cc25f4c12f08192f467958267213d2f26a838b54977b07d4a3a4bb98116538a057c0af01f52d26109820f05452d068438f0f1dd52c9619d8b1b86560c6a58bc54524c9093e2bc824e9627465c22e90209623119ca6b4b0f8bea17dc7994abf957e3b6477084571dd12afe55f845d08b23e0255fcf5d08b63d5255ed19108ba407255cc04308da535a4e7cab91e52273c7774ab995724c9c83d4ab984ce096487a4ab1a316116c22e9162939f099c12d8f0291f717d43144817885a04bc83240af91f62ac405789cf01122ac405788fb102e273e2b786d706f60ed49a486370b39205e55880af0bb2175c2b788fb0bba139c05c80b525f22af42ce83ad0c6e0fec40b893b9276458455c8f1c927724ec55c83c51e3d24ee4e78f22902f28e42b793352a560eec246801b1276051455f8f1d1092205a55fc3d31e563bbc7968f211da600f422e930a902f45a4849881704952af655884e709c202bc2aa8591096628e255cc3cd07a64572057cab111f615bc2cd859f015e155455ac68114712ace79390f304b2426a558d2e1156102be1da80ae95630ff453e4aa796e60d945794a7d94fa2a76791918115070f548b04a7d94fa0f441eb8f1c94fb3ca41e9916694e30cc419d4a57922e2c1407f8e5f1741294e793909b04ce4632526c6d70d9e1aec6b6863126a9291e19d82f72b71290e82683d31dc928fe51f8f491e7a0f447a14a3f947a0f5c1ea91c0947b47141e991d691f723ec07d49fba2fe3c9c1eb918c91f70ff44fd88fb1477022451cd17f1e4e0f4c8b24a37a4c6115c92e49fb817608fa4f9c5a9274127be17e86ba90d7184443549df80fe53024edc03d1db127662a5821c93af152498049cf879245ba49dd161230a425c8be845719e5228e49d88a322ce0f148b9493ba2c245bc1e39180927312cca1c84b09127224c58449378dba15dcb028bda926b0e7c73648fb867222fe270955a914f46348bf83d122c9229695b901a91470f2c1e8915c912b04540a2489191222c1a449c365177522461b28bb891031b0c1a4487d88ee12ca43cc1fd03ea07bc541487590ea0d9c1b58b2490eb310c1b28b4090cf12cc22184b0824304842424865850605fc1ba835e8d671a2c0b886b28ed70dec14182ed26b11d1e344942a8d674f0435940fd817603f2333c28306de0a8a1a3d3f925524fc21a0d46119190ba605d82aa804b187499e401f811229c400f8089004a08fe111819386f60aaa012ca4d004a064c55e83330cce17aa0c9d105004a273c4f3836b1cae0ccc8828a4d0bae276c27c89e50dd6219443380890b8e275c32493510f46203ca4d868913b2277c2ea85d30dae51b41b7876a804b0224111801f05560ccc1b180250326229c0f982d713e62c3a0c9c0250112441400f89fb03ea088c1558363066627cc4f740258112007c5268193047e0d1c3a381eb05ae1a1c1b593130f4e1e8c0128bad05d10096111802505560a941b78e5885d31e54375946d04460aac1b782e927664fc2174c5d50ba614ec41b87eb0bae1b745fa834117ee2244b0982e917d11d1e11181eb0bae0b5c60384f9018e1d1c9a887ab05560dbc5ff8171126a07222adc2130767083c150434781124414526823f28da21d41b581eb0baa174c00f93130f4621e427c8a3f06de156c1d9853b066607ac98987a30f2a1a1c37591050b8e21f41a38a3690fb07ac4f9808890f307ac98987a30446175c51582ab06de291c5298333147121d60448223047e07ac00f91050e8e0ccc04489f314890d1ea4d83471476191c16e960b1479156e439887b14a60ccc43b43b390ea21f4529833310f108fe882855b047e02241118a4d0bae510c88283b309f2007c440889306de0ccc37782d703d62ff45f888bf0719224e1558088910302243a3c3630555156e8828a4d0bae0ecc51980cb047e0dac377889309f222540f58089071a1eaca36935503d61b5c2ad81c9029a0ccc52143b394ae0b5c602423f91f629e202dc05b047d064e1d9819315720ecc0c98937149a175c044801f127207cc44082d7162e2fe4601836b02e213e498987ab039205341998bec8327022400f8a4d03260ecc49c85d70de207f454e893b05ae29f445188a515662ad43258746953b022400f8a4d076624e42eb8a9c926b05341998934953b0b5c55395a316222c4c1b38a9c954f2c745ff8c0706ca2a7621295329273088c54e493785ae307a3b5c76b0a7524d616b8bf28767064c52685d7220a171c55383b313c20ccc49b43b3954e29342eb91050766273cad189e687670ecc078931a8767293c4fe8a5906ca553a0c9d105076607f40c988a711f61bb4553937d05ae24e449a864b17f92a9e0448223003e2a720c9d10514f227ec1b58192953b0dbc1554a9b81da513a538c01f27b929361998a4c94c304940b24a538f1a1e54a3b82af27e1211642293f0949b44140448a3f06c62eac0fa905713e627c251fc01f0b4202224f9c64924de1604a4c822f215d27c69188a4092770b5c55f49378de6294c5398a3f149207d427c864906ce526c3d193509123520ca38842b0c2a4d02440c0c7018a300a1d9cc1d14e103c61b3836b13e1007e4408089017e44141d98937220a0ecc537808920ae)) (q (ReplayFast.packedGroup 6 0x329c6a083cd091a34ca685ce332942352266ac07125390bfe27a84f709e60bfc66a8c730a1e33fe63a84f509ee13e494c8c4c99ab13e427b84f3099a0fac627482788ae3a5217fc3f719aa0bfc27a84f319fe32046568e330a7a1294413859699ff335465683f71c660fec17f853d19fe1294413859d1a16176400f8dc89a17143c2f648278ae6209a67fc4f509e633fc6e480eb01f629a266ac2ff1b0632b429e8e391a16075c04d83f51d4a12941e28cd5083a4b4c7284cd589ea33a417f8ea5094212941e98cad091a3354568929d18d5335622b8cd49d4b0f4c752848d198b0f146624ea589ea13cc17f8ad91b0638e4685809b07ea075c0ea83a1195a14f46748ea5083a12441db8eb309464a7a759c4f309ea26940ec84f118ce3acc22e8457034a350271cc2ff074214f467484f909ea13c427981cd039e074428889a518a238e4752841d09220edc9848c6708ba115c6a081ad1d654c2627982ff0a2213d41e98cad09462b6494fcc83253b1b1c0de81c70d824a7a759c4ef261212ca752c6dd0822127a685cd0b1c7312341e283d31989342e71c82ff1b060e84656853d19d213e427a84f109e60fec75984571d22327c6858ea5134a3144735929d093e2f5c66a80e914d13a9623b83a1094a138c5518ea507ea39ac94e849f03ba1074969c5d702514a76249841303cd3ace23b81250d8e13d40de81c70d8213cc63384a515a231ac1e9929d02c538e6674854d07f638e422b84350fbe1ed495883a7007633ba71cc3d319a9383e27c84f509e631442508c4685ff360c656853d19d20bfc71c467d87a63382262cea51cd6055c0a2849f022a15cc75942ff898a12fc1d084f909e213cc26684d707d6134c4b98c4918b6117422b861d1d223a5464f8d4118b239ac356867d1c1e504c17f8eb38c2614ea71cc4c5097e360c1d08cad0a7a33a427c84f109e60fdc26684d707d6134c7198c9d1c4e38e44b98c4918b6116c3568e6b0c3a34b47038c5905fe19f430994130a753a9600a802702892a8e0088aa29cd715c432b853a9b070fc46c14de78df217b26c1cce909f213d427983ed18a2128425284e1188e35f6629861d18a932b66568cbf87a232fa656cd7d0aba33a42a0853d08e60eb41fb804b009a0f5c6658ca7195a39bc4044d7d87ae336a237c04b08de0eb268ac045018134461e58e1699c7011c1d6455d87ae338a1f4c4f909ea022c2d783e88a7b14f4688855d1b06155475583fd07ee34547358ce70f961d8c0168de69a2315742aa8ea51afa0fdc7338d530f961d8c1fe937b1a213a961eb83f71d493abe0c787ec9d4b15746568ccb1aa61eec40c951e9ce30eec66d848d19a9365600d81449a33104c5d0453d8a7a33a2673c4f909ea3462236c46d19cd10d627a84f70bea10d229ec53d1b2a0f4c1e88ce09b2b14f47198cbf87ae32fa29ecea50a7a209e70b83cd197d14f675285571ac239c4713853d1a5a116c21b88270fc514f67528e711c4e38e42ab8d610a7a32fc0198eb319fe3abc0328d9504b24b4c3dd8d5307f63872759c0330bea13d427b80e926f61d643b087db0e4210f400580a69d5f00cc2fa853d00864ffc294852709ea13dc3dd87db1aa610f470e8103012600aa738cea51c5a14942908e709d4b0f4c1e28ce319b6155c2928521195a33140208e3f19aa39c624683c10036118499b4e3f89ea13dc22b85f5105a4da421a4d5389f213d42d483e09a3302041f14ce99a3238fc1e98ce89a33510c6a984f919d20f5c0188eaf1d4a1554a2680471a3203a41fb8eb3264e39c2a26c473075910de27a84f7021210daa24c70125fd510e67483d707a63abc71f93791d4950e62ff82e29a6b154469a4655870a1954373543780ca50da2c6c5910b1a14ea936d26d04a550de2bf83bea61b4c3495e542b8cb212721a8c35128a1035606a82caa84b14ac291859ca83f153ca52541b82e250dc9f853f38c1a182437340d581aa0a529f1d3350ae62e840329296a7c3180c30086e6a7b309bc9ab53a985b207e421193a8a7a31bf496a53c198fe0d9c61d53b58ba208c499746518ca2193c29d53b3872207143d3873b25514e660fc942328c94bee0fc92faa70b191c334533d83ba1072993cdb525460f9297dd39901e94b8638085eea56f053cac552a983e6514a952c653093949767248dff2463011ca59518d8a5614cc228801b077d2d9e5b382d7141d22864508a5ea31715ec3735173a826165a8aed429059e178c5ed42d184220b428a3c1f9071d449601e821d254a04ca55ecabd22c923de29888f6a20b14b45d050f58782017c93e5087839e075c05b881b283604fc0664f33842e0aaa285c6f30a153ca62c8858d25d53c7e2c7859325d53c3e37f85149dd71654770c6fd0bdd3aa62b9859a9d3709bc0d04e5f84c630c2722c56f29f92bbe1b38aee980b0e7c6024daf86ce2d12682c5471a09361601b8dae957306c455c4d6d8ba24f42621c65725f530c62a5951082df1a640b744498afe55920aac155089130962a58e44814b00bc0524c1f872e3a6a3aac20d0ea930762808ea8829305340a44c15807e4c2a2bcc5792a55301e24f84b0980b15dc29d49af87fa0aaa4cfc99f135e10b44c7435381320d4c08e818c8ed71dac9924c0382d24e141c444c78136131c0c64bfd97ea0d9458a4ab196ba0d9457648a59562) (q (ReplayFast.packedGroup 6 0x1f4424d4441823611040ee9270888301b4100811b09361b5493883db83ae104c26442018932125c0ee86dd0839046e0368ce90a7a046c10084f509e60f6c65684411906144c036811b090a0fdc262451389ea13cc092891d15b1131610084f509e61104641811b00da13dc63992ab185613e46288cad0d82131424d86dd24fa034c534956115b1131622084f3040213d427c8c510a7a077493e92d30a25110610084f509e6046c03684f718e6194c24d866108aa269427c8c51134e33a474685f5086a1f743ed87c510521104716854d0c4d110627c84f50756055c03c83ef07c6398a1edc4f509e6319c746845708b638b4a508d44840301b427a81c3037a071c27b84e107b631e42208c771e1e080c10084db15aa29945998c61025e01c41b593ab2735110627b84f509c20f6c63c8ce90c3a136c63043db89c2046c0368cad0a7a33a4220845507b60e7c1b68d7d076e195462085972916175c0e6820124fa126c1f683ef07ee1b547358a6d002a13121b6cf0f0ca60db2220c4410c41209e9f4838c8c4301b408d849b039a14543808f0f092e138429e8ce909b618841db85970a25110603684f909ea1b3436e8515039e110493e84db188d1106036811b0d9a14540e68499073e1964329865709c214f467484db08811cf6a0c838c888313d4310898302c50f6e27c84f5088207340e78201093a4a9436e841d188e314c56483db1651110678785150d9a1b3c37d849d267a188208dc44109b6046a289c06d195a3a6208dc4410caa01b4656853d09e2144ca9b948d04061b4c37f811b08a214b439e451388821954036853d09f213d427885130a2a074453588271592294460bc07119b5209e2eb882694d701b427a8cdb14d601c456d482787464fcc20e927d089611441db83ed004e14ea289c44109c219540368cad0a7a33a427886cf0da61bfc28987010c42046c20e844d076e1cf62cb8e988cab01b467484f5039e3c3c28a87010df6136c6349309190d188627c84f51afa311a220c06d09f213d42798c510882034c53484f509e6336c0388ad8888313e427a84f318a21cf493e84f718e6188424a83b7134a0e8c0368cad0a7a33a427883ed0a76183474c87c90882320c37e85950dce19545c38387045a30ac1188c16888313d427984f718e6110463384f10c3a321465086f927e51f2627984f519011cf627a84f3104d188603682ff9c960f3466d416387da14ea036c4f909ea13dc27982ff02c601b46398c510e7a123431084168e7b0bfc0b184f909ea13cc0368c51134a13dc63989a70e7a14f467484f105e612441db8c3524fa078c6408c5b0f924bac74a4c5b89f213d42798c5109da321430e8c8318af1bf494c4a6d94da389c22e8d4094db115c5364c4188aa3a4422b845b1a1530d6279806d02c613d4413c4f918a218862eb8c8085e7105c20c86dd03ba127a036c62102c60bfc29e84f709e601b461a83a305e6135c63f89c1104d0bce27b84f3082e12341794c3580da18840b182ff0a7a13cc255929d073e30d493e929f03ae270434984c8986b18842eb816300da13cc26b8c8e94db116c69644ab89ee13cc179c4d718fd01b639e845502c612ac17f8a6d033614f40b1873d0c421154279929d073e0bcc94f801512be0eb4458806d09b2234a179c53d02c61cf431082ff14da066c94e839f09221b5c0c085d70dae06f427989b918822cfc0858ae10c2604bc1794a6d8a7a0bfc0b1873d0c42115427983a30956123422384170bae26e408546b3882e175c63d462189f213cc0b184f7189e1cf426b8c5b159625d44b9845505fe14f42788621088e130435984d9165601b461a838318ae4d546d8406d825e01b2359c621085613e4279816309ee313c39e8acb08aa32b429e83ad00961364595812f1b063522310c4f909e6058c674873d09ae316c565862108aa0bfc29e81bd0d821364595812f033630d41b486b300da0ff41d6804b009a33bc69b8d871a39066e0c593ce80db070c0de81c70d820da4359819b00da4eaa39ec16305fe32b429e84f909ea13cc39e8a6d18a2319c2518ad9190638e45c38cd5083212346454cd589e613d427c8c5101a633545344c8b89e613d44d284f918a2269c360841924fa124436b810b0666184c61582dd167b02b4949959494db058c27c84f314da134c6244a6d8a7a0bfc0b1873d09e629b420b839f253e2cee269898694db134c2eb816309e631b2413c44702151cf60b184f709e6318c27b84f302c6106a39cc4f709e6106e27a84d318e5058e266816280db0f4c03680751c3a34b47038d5306261f2c6b0876313b1058e20d86ff02c613d427b8cfe8837058c67484cd09ea13dc63b84db09c2318430e8c7882c74da46748cad05fe129475984e109ea13342718d7d0836105c1d7848d02c6187456f8b3d07b704bc48e4163995a33a427a81c3037a071c6458add167629b4097807102c61ce439e87490f7e4e6c1ed86ad104d4da667484a51d66138427a84cd1afa175c6438ce909ea4c2630e8c889afb13e427a8d7c85e70b74179529f882e49f424683b703ae1a5c264529da822105a34bc6970d3614ea759c4a5195a133452d4ea58bae49f274ac6f90dcd247636381bd038e1b0448e4a5b894213d47078c6b15a24a7403893bf14b5394672883c51c6538e603a929c9b9311542594d83a6f2) (ReplayFast.packedGroup 6 0x13cc4d38c67134a11ac23e847504020edc2898655021614ec20a86d50dc2194c29e4415893607740ef927d0b6a1b9a0b1c13109ee13cc08d841b18c504c626d8131023613d427b84cd18c104c608d806d02c611d40984163899a145426d81cd023601b427a84f118d2175c270849908be105431f4131899a13d42528c6b15a201b430a86c7037a071c3608a5b07ae41fa08dc11b09c2058a08dc4f70262046c0b184f5099a31e2098c13102c6046c27185db0d8e133a2edc4f509ee13345994163823613dc279806d02c6154c97f8c7a82c704c4330845500da176c08d84f709e631fc27a8c730c2a1b140e181bd0d8218fc30283eb09b2066c59a8c3b06d2058c56b45db89ea13cc27b811b09ae31ca249c18b0d3e0d72098c11b026231f403684f709e6265c4cc86150d8a06f436086390c6e18bc63f810b09261ac442687ad2625124e27b84f3132e266427a8c7306c64f045ea93eb0512194496b4131899a04c21f1c36b02c504c608d84f509ee31dc56a84932a6e305c532411b88aa01b427a84f10236073c0ee81e302620f8c2ed8515094a138464385d727c2117c31f45db80da13d427884f3190632042eb93e1082a19dc2f344158ca601b424d845100264fbc25543e382620f8c20a445f8aa6179a20ac4f509e64a6464043e38cc2115403683e3082a15641fb84e129920bca20ac3e3023619840f181dd00da185436386c1082a1604331883d0fca124466285530c2a13c422f842b093e1b5429ed29922e512461e983cd1c2d10561f483e38236073c28a866103c6115403684f1082a12449f086e70d6a18fc13bc5590aa61572119c6d5092a0f6a098c1310236135c26681e309e201b49f08455046618fc259853c846704c41f584170236135c0f184f100da4f8436281c3037a1b04279865325ae1b9c34d83b7073e133430a84d907c609da098c11b03ba115403686dd0bbe176c20a849d093e0e8c30281310cee19f41f441318dba046c0ee8415093e01b4302845509ae18fc2ac82328237046c0988dc90926046a1f1c9c11162234c1f1895e892719ec0364131899a04c21f1c36902c750cc9cd413187c6046c22a806d0262058c93e84190bb6175c1cf84930c0e19f62ac83ad002a14ea303c06d094a36842aeccbf0ab9124e2eb87c88467154c1f4416380da115409883e302c608ca208c5530c7d0f8e2ef83b7083908ce08d81310466104420e83b707c5104603685d7082236841f4ce5107a234421f1c11b026208cc03683e907c6124c2aec67d1c65124e2a983330b390f8e08d841d092213c41c286e70b6a124c1f1813100da13d42c085110d6a179c350946b15b62ce43438c8887d3046c1f1813104660fa4288811b083a124427883d1193a1b9c2da8581092604c403684f50d6a179c350946b15b6321c59c8c2d123232221f4c11b07c61154098823300da15741f48e328abb046c1f18455026208cc03683d307d2338221ec1a502890fa62a984e10c7d0f8e22a811b026212cc119c3a100da13d427984a5134a08cc20e83b707da09de31c853a846726941d08639021504c608d806d07c618bc27a806d0c0a181c2f984f109ee0fa44d889b315ba1acc9f08387070a0e0c11694e9193e326c64b855d183230bc61f8233021e10f409882770e191ace27a85d7190d0fa636081c7037a13d4363806d0c2a13c41f4855d27c2175cade8ada8abb0c4464943e988aa12cc1f4806d0d8e13d42718a810c62133c56f43e9825e01b430a86c709ea071c3608665107a1cfc95484e313ee0fec98143e3823649f42eb806d0a4a39141f184f509e632044d489ad094a321c1eb85870b060fa42f98ccb0b521c4c6a943e980da1494722855d07c701b430286070be613d427b8e671bfa3a44087843d0fba1f146a98eaa823701b427c84f509ee046c35986dd0bb6178c39c85f30c0e1814100849b082207547318e8d1bf2043c21e87dd0f8a0fa41f18ce71b7201e468792c50ed11ce636e85db08aa01b4ad084ab0ab20eb400a8c048d67115403684f124fa107424c83b70956058e1d08559075a00540b1411b823649c224cd3e10c0a18040ef849a8237195403684990c0a1b74b0185db0bbe046c29d465580da14f62ac85530a2738b41e88e9889331b7424c82008237175c27984cd137101b608d84cd00d90f862968531076e11020c2c185005501b603683e105fd10fe223851287c310fc1f045138cae581221fc06d195a15cc74c43e189e613e41f084f7189e046c036853d19d20efc007843f09a613cc27c8c49075a3a3422b8e2c887f0efc007811b00da14f4215843f075a39c41e98e2c8883042c20b841d07e60774a15853a87c3110408d8513088e10fc1d1806d0a7a0f8431083ad07d6005408584168c4338b41e28e4a87c3046c1f58513076e110408d8447087e0e8c036853d09f213d431083ad002a013429d85a31cc635dc74f8c2507c1188603684aa8a2701b4255811b07d618840368cad0a7a3a642b985128c4313dc27986b28a270f0400787390759110608d83eb088112ae71683d319b5110627b84f30882046c656853d19d212ac28984c903ae49f42eb873918c618746208c7d0672243a289c11b09ee13cc2208997133232b429e8ce90dae1a5c20b85731882134c63144c583aa077472184c88883046c036820108821b7424cc6d70822)))) (q (q (ReplayFast.packedGroup 6 0x19f234dc7b3103a19f62d591370626384211bc5ab0a920e941ca822d04120c04a6280851a863a2c01d807f263e04242fa87b10e0a4a1c3ab8237292d0d1e1a38ae48ce713fca034347a82a0d1a317c52d0a4a16721a3cae90cfa2b8c34d89e505b22ab454c86c5150e0dac33980dd159e10941a393f910021d24111862f013e0a92339c673059a109c1a346c58d36279416c8a99155a1ace05f93dc8d371a6c88a8a868d372ba433e8ae30ce603441668275155a4f1c56293f10f36201c9b0460b8c160bd233ec67315ca19d638085ec8ce7176457240fd81a203f21dac3b50ed519569fc880b0f5a07c4676434784ea0a0c1a38ac48c7302dc9ee46338446199a317cdcf1bba2b1456e836f26cd18b62a895088c4305343a84607845a32ac12e8d588bbf07541ae45db8dde05cc68d45998a1a507425e455da86e511a29ecb41266217ba04ac28f012a2e62289c2d925bd0b862fb833f05c1059e0b381f5284513c60879438899f16542f544c58a92150c2a69264895b14ac29185988957494c22b92468387070c8f5445f8a56148c2cb42d184260b421f4c3870e02176437343e38dae0d721f0c6f3029e57cc9c24299845a0e0c1c38dc707d20a646d483e108be33f40428def07c632f412e84ab053e381419f827116b90f8e22f80851bde33f46e3829907c236a41f483830dca1b4c1c385e917f60cfc702829f07c512ae1f4829905460f8c22fc29907d2027c20dccbb0549105607380a68533371c20a8cfd0532039c65e42998956105467e83870706539c70d83e91c6e106c702829908bd106e255841b082a0fa41b182ab061a0d8c1c181d103b20e1c0da8223156112ae20d841519fa0fa471b8dc7045a1b6c36981d103b20e1c12b8d5f05320c347028d2b036a0c3c0ca8e3d0d761ab458e441b9b8e0b4c6e382d70835126601b8195015512462a58d9b1861106e20a8cfd070e0e0ca738e1b1c6e106c22fcd5f186200e4220d0a70ec1106e71b841519fa0fa414c8e050882106c6f7444187060e14a6183030602389471e8d851a55106e20d83e9053238141c3838329ce386c71b85a9073208b410486db0da60e1422083191c7a1aec2fb86ad2586088c11a8b6e88830e1c1c194e71c3638dc20a8cfd0b5234ac01b8db50e46208c2df441b9c6e151c1878e3c882b371c11683e90536357c12b8e37070e0e0ca7395851c350fa61f48d91070643fa1f4cdc71b520f841f48e0506120fa47028e37060e357c987808687d30e1c1c18b9b0db61b4c1b18367067e2ea44f78dee87c70c2404343e1845a0abc6d443b78dfa17b217fc677271509de0fa81f913c1082e105807f0e0908ce27f8501030908062a78cb711f5070e91a845724590626084845b0bea10ea0b1ccb10439046e22480dd286d042e3fa87e880db13dc36081c7037a13d427c86c700da1854085811b02c606246268e0f094a2b2462981c30c5a2ca20e1c11b02c613dc27a810b09f2062462684a500da314c564896f12e2185436381bd038e1b0483f807107ae294493783631786421c9944189899a046a0c2c5730775058e08d84cd00da12ac08d810b0d8a13e427a81c3037a1b0423e8c470c2a13842718c5516520f8c56441318312061208dc06d023612ac23a811b095601b40988677096504c62ae811b846604c41d6804701f6042c08d823302620eb400783bf0a5a4cd4862806d244e09dc2f3413188fa01b208dc2ff09e6042c27c806d0c2a1b1c0de81c70d822b2c08d8c59096611e4248907e823713cc08584f902362cac11984f7189e01b4251867718920fa409783ad009634cc1e68ca68237042c27c84f509e61364628410b823619540858163040204c4367806d09e60fac26c86b709a649f413b81d718da323c279816302162cfc365806d0c2a1b140e181bd0d820edc0928305062e57541ae8874876f13cc0b18b3f15c2046c0978d4484ef1bf437c863e8237058c100810b0d9e1b2c036867307d611d420b811b091a12b2100c277021613d42798201190a1be4640420184020f8441f87ad10661e3413b810b0d9613d40de81c709e60edc9a843e180da185436386c10cc90ede1b1836b06ce2cdc61e89330bfa0b749fe8c2a84ef042c27a84f70e0231d408586fb0e020804330813100da08cc31f84a108fa188428983b70b2d08ce13b806c8403058c085806d09ea13cc33a8c8282c704c4085806d0dfe1bec0b1865509b618fa0b1c50f021504c608581630a1e042c0b187010262080411943db8d624f9c9a8423389ee13d463a42018216058c38086ff00da1814292852d0d9e1b3424d859703ba49f41fb851282c704c4036860502161b3c36684f509ee13cc63981630936077456c927d19b613d42798071095629a41fc8bd682c7042c036867300da18cc259413180da181408586cf0d960fac08dc41707b649f2085c06d09e6046c09881630216180c302860104660bcc10084c507b6126c93e84750bae31b2100c06d09ea13cc100423380da042c098811b09ea13cc1f582018c66319a085c1630262046c03684f304020f841198475130e105408583eb253d10562798131023601b411984750aa64bfc63642338caa058c10083e10262046c27884f3167608ca1f0c3a307420e7c94e423382160f8422086970a760fcc93e81e304661b9a100c1630262046c03684f509e2) (ReplayFast.packedGroup 6 0x7dc4e686f126fa200c41b878f0e762dbc22a839d073e0e8c5678125024e4d2c5e184871ab62554aca89b1015a161c5d185f7079e0f5431491e91b2e20a25e1c50309612b3e0fb86f126fa200c39d8165073e0e8c0a7814d159d2e8e378839f074619946e58b998c922b3a468c39f0746191c32488d08e2b174438a4b6f88ea2b62331c3c70cc52cee12b8f0896730ec46b64b37934e066c4b04b35818e2212599c4e909ce2372595d4dd228d2ca6271889a964f1a2437786b09643076c3734b1d8aa255f2574c6610b392b962a1876e83870e741cf83a303860f1c92d845724c12b8e103803901025002570c2070a9616a4a4092bc95bf154466f4add8066152c6cd821c95b715b40b14ad9873a0e7c724419fa10a095c0cf405b8ada016a56bd06f242a41cc22c925e95ab1b5435d4acf92aa356c4d14acb873e0e845404ac981760a82562c09f046d2ac61cf83a3029a053c556c94f1333356c4cc4a878de21412468c8c51ab6234220fc5e3073e0e8406e841e9503175c20b4a6d873e0e8c0a6814f1303251c6ad898094d749cca1f4a6597ce568c5854a5b85b227aa012c36700491e5e9f887972145294619a927293ef133422849f385ce0cc24f7d20124a6117483349e5a0da116492643dd8b120f724d9caf92b462e8a04dc09b07e926c60a69472935b568c4f449a990da0b5c47249a5811212da4c3d557219d260e16c8a76865f0cbca1a47e58fca2a5a4b7cb2f18da568c638491d8d96184a423c4bf09dd20f65aa8aeb2b462d6a3fac7f5164e0dac62247f586ca36ba3f7ca231f8e2f723f4c9f905ae2c623b7d2bb0ede1e020f4c6ff03d11f9616c89e28fa3181422847c997260b6453a47c594be0b645bf476b888612123a8d07108ba498a39cc5b706b91c6e98f803b23bd1c4e075819500011c3616982d914591b1e16982d914611b162fb82e48d4b1be42f7467d81764bc200fc5d9003d15ae1558091054515a614d876885030cfc6518280896f034416744998dfe1294a9b447183f656ea1dcc6f926dd0c5ea9e807300e22a2a18ac65d2b710c1625f886a860714b4292859685c30904167427d8b861dbc98e423782e20da40ce42358bae0ee420e41758a96095c157957880b30abca4b400d80b237dc11a800d05320ff46868e9d02ea3a8c02c8df7298a3a2c00682990d5a151c6c28d43060235d41fb89f31cc105d602c8df7001a0a641fe83031a1a35d41fb8e9d1c16398202cc1751aea0c34006829907fa350c02c8e1103c607440ec8d0d036a065411b827d1bbe52fc66c427d82ea35d402c82231d46384411686db0da60e141c38e9d0d761ab457b8b2104622c7211bc23702eb01640ba827d042e003414c83fd055109f6006829904fa00e41fe8d0c84fb0e1c1c194e71cc23a742d480591c22152c95e87610eba1c8440e827d226e3a8a13ec54b001a0a641fe8d0d0102126425b8d4282eb0e0c1c381751b6e539c6c88e9d1cc2382c686417580b238441168383070e0cfc4238b9a80b30c2474e82e104fa34341838d751a8600f41168383070e4dec2a58759060a36dca738291051e39842d18079073205d402c4305860e35d413e8d0d045a211c98742e184fa34341838d751a8600f474e937b0a961d64152822d07060e1ca73830b1cc23a8c1cc85a9010205d213ec00d07fa0a62006c00d1d3908d617b8e10801b003475182351bee0c0ca6283051aea3a2c6a1845919e508d60068ea3046a08de1878d74846b08d494387590ee108d611b8db7001a3a8c11a8d7504fa0c54708427d8b5608b419f884704f908d611b8db70a92010411a809f074a085c043800d1d460c5c708833f1a9a4c747458e61097e11c211ac2371b6e34341708d750ad208d47084569a96e4a1c3ac937a85c3343401d82371b6e003475182e1062a38440ca83191a850b8611694b90e364a1c4239496846f08dc01d80411a1a367c6ba4237846a38441c3838329ce39840068ea30a9208dc1708d0d096e0c646ba44b7810216a49bd93a10eb21d843dd872107ce02ac25a836908e2353474542e1870e0e0ca738e610b5208b46cf8d751bbe095c1254237846a38441c3838329ce39841d28d43020e08dc04f82399b3e021a11bc395045a08246868081032a02ac38d870500aa336211ac00d00b30c2c751400d80b23844006845d0612350a02cc0591aea010400684571d1653146fb85f70c2a15241ca822d04121b6c1c186d3070e0d8c35682210d761d643ae8101103a541473094e91b6e16ac19f82e10eae08d45ff4059801a11741868d42801b15241ca8383070e01646db94e71cc216a411b8d0d00764c7c04087b10f721ed43dd8735102a0f9c1f2800d1a861f6c2d4822d041232840ba8df7298a3a2c2fa8109087223ec25b8c1f0eae189c09a8647256e1aa42b487ee82eb040410485f7020e1d5c38282391b4900363b1822d041232849bd8d75060237dc2fb87570ad615a466c8055001a043c0ba86270c521bac35293e5102508de6cf8cf31ae9016633e85ab0a9232841168d430d8a4c7c67980591aea08dc6fb46c59a8616ac2a483a5194208b40428df72562016608385f7007e0e5410487b10f721ed408087570e6a016440a8da505ca15a43fc81350c4e18a40b8834503d6555234dc53308a119f66798d750a9208b434d83a71bbe0abc94292871032)) (q (ReplayFast.packedGroup 6 0x16b6029858713260e7c1d083a30b5a356c179894712d622bc0a686bf09c6233a35fc05307460e84093895b0336261434488590dd622d4036817303d61c54358c92b282e263a2d6c0530b0e16b430fc41f12d516b60298423131e2214257948c8b0f14dc29380530c7e1ac42c3861f0b5a0f1422c80530052005c1cf814520b516b6358839f0c3e14dc29380530c7e16b230fc5870d62014c0148017073e0e8c22b845d078a051482a45878d62216427185870c3a117430f4509a6e614222d6c3a30b59161e358839f0a6e149c029863f0746161c2d6c3c5245d161e26c84e30d62161c29b852700a618fc42c84590d7e212c21685ac8d7f0e741cf83a10806416c0d883fe8d631afc26c86bf0b0e21641ce839f07461c4430e86b1102247a2358c61d08b61ac2388c5370a4e014c31f839d0746483c35f83a1073e4ccc425842d10b2138c2d6c711159625fc03589750b5a22b2388c05310261c444ba4813873e0e841d188129097014c1cf83a1074625c4565881385e6267a35fc5870a6e149c029863f10b20e741cf83a30d7e483c8f4861d1023100c36446bf8a6e149c029863f024e0e741cf83a107461afc999881109de066c4ac8acb12c920461ce85370a4e014c31f86bf07420e7c9998859099a1db4409842d102225c2409c39d07420e7c999896d10232b2c4cf476d873e0e841d1848705e601ac4bf88cd123222b235fc5870a6e149c029863f024e21640148017073e0e841d1861d08b625a40cd89b7085a268c179897f028a1db22c3c5370a4e014c31f885900520e7400b83a10746161c8fa91fd0c3a116c82281450d63138c30fc9c3159e22e22d6c6490d7d161e1cf83a10746161c22b83c52439161e29b852700a618fc1cf83a1078a488226ac69506ee4d2225dc6490cc9101605785ec8303490435691ce824f049c2718404824f21640c086eb024e014c46788d106ce226c0fa956302f91016202812710b2060446a8053004a233a202c18100a610143218988880b136442c8181004a1012217c6b1085e212a012c68b03fa0092202c18110b2187429b852700a6236431f839f0576269c27a817b09764e944dd8acb12ea1354203840524551356375868b085e204225dc2bb0fee10be41b817c821723240858840883f2b2c4c7418191b2049c46e8181047b138c4e1418191b2049c46e818110b2161c029899309e61bc440989b702f608f43ff87f3101e4edc25d842f12fe107c26a442f885e16b411e8803106e218c1c9839d073e17342038ba30c3e115c96191ee9027236409384d911b91356409893e847b1bc426a850483030e841d186850d1a06044db412791b2049c11e89c300a6264c97688b890271744364423d90b2236409388130de608f2409c68d099a26da11ec8d9024e08f4364c97f1596272211ec85911b2049c02989930b0e272426689b7047a505c49f423d89f205c41cf83a30ba2032c36488130f4221044d18d5b12aa22e40f58620824f213402988af109a22d41b488590dd61a2c0b8805303d629b4482892f125624d44b58127047a03144424127873e0e841d18851131213341798417024e171c98c493589f21c52497c05314da07ac20f896b2636428c27c89890f56072407e8b34920b21340298904909b0da442c86eb0d161874358884d0f5a428a485c6f317d122d642c8053073e0e8c45a48d989c222ca464c42d2a6122d63238649130122ce02984b315b1216642c8ad88edb100c3b6485990b2223602984b290bb41b422b904690b3014c29b852709c218fc4e284e311b22b2c4bd8053132200a41ce8017074222d40a2812f0e5a1db442c90470806411242cc457078a41b23b6c39d073e416c22b90428e5b0e7c1d083a320be41942019054811f16240474711884225e22fcc7ff0f9a200c3f5958d07620714205405389ce014a2c3c39f0746191c5cc44d589aa27222b1c3a10746203ca4d8689166d0b8606882e089ab1084565897e820b1744485405380a6136c08284e911a90aee1cf83a30c8e19245564177873a24d2093c4f709ea2652082c053020a136c4e1410580a6136c45989bf024e22340bb892f047a25d406585d1020908f61cf83a125a105de093888d03d6428c3d587a30e9a1e544dd836b07420e8c9c0827501f64fc404f896103364e4c4d3412795620dac038956c820b041426989a6820b1bac0f58ab1073e0e8c27a868902e60724aa98813129e191c4cc4053824e568c029406b873e0e8c4a28d5b12d9014e02984e91135014e02984e911b1014e0fb81270dda1c44093839f0746014c6ad850309622b62029c1f70dda4df4401883700a626c4082405383ee1bb427983930f1e014c0358105029a1924aca80ad28ee0594332820d020e1504130856700aa00c4957872d0eca04043ab937d1d0e08f43ff85cb2935041627488c480d717e430b866480a71e3c0fb839d073e0e8c0298165029a23140a0904907924152029c1f70dda13cc22a839300624df43ff880b00a6041409b872d020205dc2c3817b02f208f442e806b0e0908f632495950d8a19920bbc39307420e8c0cd84d51192216446281772a3251da029c7f3006211541d083a326b6161c0cd84d511922344462949b0cd2565431094770576158c083805304c208f409b87330ed9161e1ce839f0746252c05683cf07aa47a2093cb331172) (q (ReplayFast.packedGroup 6 0x246c377820f03ea0c8c989438bab021e9a191c3930f4d0aa600e82150422084c898914b055e43ea0b6c06d1c19042e08583a3003a0aa4169816d0a7214a429a8531124223f425c86ef1b8a0e2c3d587a3083e07d4afd410b803a0aa4169816d0216248447e886f09721bbc0fc91471b8a12f2085c01d05a6156c08580bf29fd0aa60b6801d055a0854108821311e6237c47582a90dde0e8c4d4886d21da3714894914b018a07e40b582b906861eac3d181c92936051c1918641066223a225ec7ab0f46107e00e82150422084c8769129229608c415c82b7068623e4a4d81c90767190450f42a991e60d9c47541c389ee512a0b6c01d042a084c093835b06b2107c342816d039605fc0e188f312a626d446d82d303de08c415484bd0fee1fec3c787ad290a4b7c1c889a113821bcc4e3948b094a272a154c1c311e6107c4a9833d003a08c41698215041e0844109853721d9070e10a821306b205fc20f833d003a083c10881c30552133c11882d3076614bc29bd07b21ca43ac98e85af011634fc3b992871ff21e1c3ac83110a6e43e2297c01d04620fec093833d0a720854013820f0422084c88d908121d243f4356854b0b5644742758bd322310ece10a821306b205fc29783b3117914de94187fc8a5f0dac0e144eb8bfe32e46a644cf86d6230a154c36b1175070e00e82a9038608c45a488de85530854109835902fe107c093801d041e23e44a488e911860b4c15485da83870844107833d024e0854109835b0d0a0d640bf90e720fa0a8c00e94df121222f40f785db03864e9c01c854f261a4c8a20fc2150422084c1ad83590daa5662154c09f0551042e1078211212243b412c8f1a803b107c00e84eb2bda042c21284cf111d13ae00e84eb083d149e18f833311f113ae1078213099e541c1b182a31229042e085821104264ab44bb401d803a107c26789b886430d1418f83212631133e1088213255912e61b388fc891322f41b288fc85a30c54257416b86ce451a085c0dd0bc60b4200ec4e3083e57b43078211287e084c95682c90dba05ac26d821503ae1b5c1b081dd0a72009c00e820f0046005426684510912133c25c809f01820a8c1b1899d083e183c1088213255a0b2410a81d70dae0d844b184db083e084c10892ad131a107c30786dd02d6084410992ad13562104085817b0ff6230c3a79490899f21dc43d88891106042c44344b98972258c5d6890911f2240c085c64d021512e65d6890689131b74275442f884e4e4220fc8f5041e084c151841f06f624f220fc363076a23041b7892702e210bc4968bad013e107c6e9442f86de249c498870125322eb433a8929013e02ec43980c7085e108c079442f85b22394216c4cf003d107e3a487a524cd102e3a487a507110ed61bc83b488130dec5a44407813e2eb21dac20f042602fc15443a3841e084c56441278316049a1d0c21504260dcc9ac439f8de64bea1cec01707690e4e324814d0e761e3c41b81652b2a1994092947e86a31234a1442f386ba0d642db876885774e146c492b6847b1b74367868283871bbca7b838a8337005c34c869d0b1905de5878f3b0bfe3e02093c21504261a7c1b0410d8d8e2d9a035c15b0cba55c4a23401795b2005c340817680a70a741a8402982e634a200bc8b309c2049c0cd88dd00d6043420f85370a4e014c31f8029073a005c45c8145025e2174396419b838608f4093c10d10b218741798393021a216430e86eb0386049c1d083a312c20aec0cd89a70d1210ba179c10d10b2187437581c300d613e420f85370a4e014c31f839f07420bcc15d817d1066490491584070ac50bce56c82f306d62164086861d0dd6107c29b852700a618fc1ce83a3240e4934594845903ea069c27188c485e70e7c1d18d5b00a612ba0e1c05315b2140c259406b821a2164035861d0d9101ae03582f3021a14dc29380530c7e0e74565888d0a5e070c90a406b85e6043420f812710b20e841d1897f12b225d40cd8a8712e2200c3ff87eb106e1fcc204806b0c8e10b424481bf26b51026324817c85e70e7c1d083a308160bcc204440b821a107c29b852700a618fc093885907420e8c4bf89590c3a066c9268971085a25b4271876c8813043420f812710b2014c014801707420e8c1c9861d12d2268c45c819b09c626dc0a2881711b90e4e086841f0a6e149c029863f00520e7400b83a3240e493422c885d09c60512086c0530c3e014c4c9810d09c6233c1c985d10d610e4e02983a30742049c4ad819b130a1a2427a88590dd622d440787a3214504361d0841f073a10248f98409083e2164029899307460e84093895b033626144c48a870ffe1f343f993a50382102c34484b9021a13d437588b5101e17342e48803106e21841c985870c36185c3a987e10bf210e22c3c85900a6264c37588b50cc5102602989890b0e233c42c841f13260e8c1d0812712b6066c4c28a8709ea1bac3ff8689116a203c2e8892b0b9a1724400882510c214dc293863f07260e7c20384090d5e16b435f905b10fa48d235fc8590dd6014c43083930c36185c3ab87b1074e542401a9275222a2212357c39d073e479a2d6c6890dd600fc2d6930b0d5d16b630d86172519161e02983a30742049c4ad819b031e13ba20fc12700a60e841d1858712b6066c2d68989083e25ac27783a1073a109444280b907fd) (ReplayFast.packedGroup 6 0x14a429a8531085e56a2160c0f30802042c1b184e3099a22f448481f90dde0e3c2ed86890f561e949f687a1104a4b8c112c8571cfd06e646f886d02160dbc475837911760dec47981b927f61e8c0b881ef003a0314160806d044a1d0a160c10b06f222ec1bd88f303724fec3d5880727f223c426682c111dd06e600e82ad064105ae0fd81ed11a503ce0b588af01e505ae085816b06f624040dc842301e505ae085816b06f2240427180f303721094486416b837203cc0b58423119505ae0dc80f302d6108c4be416b837203cc21181b903da007406280f300da042c1b182d7064624043d5836f12ae05c40e4814702d6109c33a897282d705ac3d186ef003a085410886dd0b8e0cc4a4d841f12850b0620385da837322d4437832510fe223c079810b06de21a444b86ef003a174443d81b9056e10b4160432581e621fc27082c18842222a0dcc171003a032c27c810b06c6085410881ef071e1eac3d18d930ef2526c0a382c10c820c94198887681e7042c079837503721a741bf836f12bd0dfe0858363003a0b5c9c8412791fa049c484437581e6042c1b187d306fe0dd434e801d02160d8c37a840727950dd634e80f302160dd41bd89c086eb03cc3e9897306ea234c0b8801d0ba213e4085836306461afc37787a3083e526a3e9c01d05ae06e634e837501e6042c44581b906f6225a0dcc86902160d8c0dc469d8d3a0e8c437469d81e61a74486437591722274079810b06c60dd41bfd39111150dd608583750d3a27041bf890c86eb0dd434e86bf82160d8c00e8215042225cc4a686ef062a451c4cb87ab0fa62ce21bac10b06c6007434e89730dde13e42e891470f461de435f88f11182257c1ba890c9183083c108949b0c9226f42ca82729173007416b88b5821622ce1bc886e913b03cc4dc83930d3b042c1b1939081e7138c07989770d3a0e4c4e388d7113a26ac09389630d1605c444788d703da00742e884f902160d8c10a82110dde0c8c3d587a31b26203c0a38641083e0cc44a8489d91ae176c04f8bad12291a760798409122903ce27080f286430b4c4d4422586422272079c20f042203cc112886d25ce0ade15b886c844b10b411240f3803a0b5c079442d885a19d2079c0f3044b09541078213225a425c112918281e7042c10782110d3a0dbc45992e7003a031447588f3080e03ca459c01d055a0b544d4469d8d3a083c10892e711bd22be447842312ed17860318f628317062c34f836f0bc122b604e85b90525226e36586d70336179a44cc0db005522361b081e705864dd2444c17326b63c14851488788924a24a1b459982e607c42cc444181ce00cc2208e5e8877042421d48858a6214a42ce48839f0a484c1e9925090e7447c78683d3221d218e29885750ae6019c0154861a1723bec01a90db2616432a42ec6930d7515de2bb918a84f71d947438705055a09ea00bc01728811a5e00b869690b3005c7354131802e04c2427c0171e3d213600b8f288ca3005c328458d802e1632425c0171499210600b8898902f005c9a04813802e50ba066c0170199204600b948e8fff005c96e47fd802e4c923fdc017281d1fde00b93548fe7005c42747eb802e4baa0a9c01702a5055e00b81568057005c015453b802e14ea3f0c1070bee345a0e1c10b06c6007410a821106f60de44a9896711b6225c0fa831502e203141c489a103861eaa3c3c10b0ee60dec45b47738a7214a429a85312bf51db67538efc8eab041c2fb87548ea707d4601448989120ffa3a7c6d70bdd1cb60ec8b208a6f149429b42a983f20aa20b5c6ef02d51c561b58b26811f1924047471186ee4cb22edc36b0bb510fe296843e8d93010469a46c7818e4ea235fc2d527691ac62a98e4489e7024427945058dea1412303ce650c0d08d606d823484ef07f413b43e989f60fa21b6c4a506d91abea72801c8d3b537c00e40538122014a342c06d1a7519960368dd68cc701b4710464780da334230fc06d1d01186e0368df28c2f01b46d945f980da35ba2eec06d1a0d17360368e848b9301b472d45af80da39da2d6c06d1d11161e0368e468ac701b473d455b802e0ab400e93628a6f14b45524149841a0522297c03913bd149e0f5939a89e74b142ee44cf8dde578a25ec6eb2af512e637980ac891313641fa43b38616042a1c9c01d05ae223a1a2c0d324f90c8610a8211029a053c474831511d90aa616b839082170aa4276810a8573550c1c98802856f0b4c00e42b3842a084415988f9062a241c0a7889e8567053444f42a98552138408542a996920acc10a821302164d6400e8211097223f445e890d02e207c424482a921da0d1415c82b706420ecc47c4321803a0adc15c84f30dea0c82244c2150426042c9ac8488876713cc10a82110dea4e543d587a303920ecc40744b9821602246f3891487470b5c00e42b385660854109810b26b200745a494df09710ace107821305660a8c48642b3899e0e8c25e84f3042a084c0859359003a084445e848903fa1bd40b890e7226244a4159852703921eac1c644cf842a084c0859359003a2d24437848905ae44a225ec2150426042c9ac8b4911f912e62449128883f1e8c3bc87ab018a07e4997832503910c8e377914727f621a2085c21504262d24490810b09720dac1ac817f1179042e5a48921021614e429485350a6257ec19988f90672)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c62a5821a800b0014446441f800a1782204c0050aed0cbe002832e876700142f84095800a02521d1c0050c150236002808c86fb00149f94343800a4f82192c00524d90c8e002941285bf001495942c1800a36c213cc0050ffd09860028852846700143484229800a15f20f3c0052609079600292da8223001408841e1800a1b9a0edc00503cd074e37595e0834f04bc0d3413383de0d9439e935c81f300142f083be8007002c00180a681ef49dc31d4069a6f600e493b400581ee00140e980691ac60ecc16f83a31ace0f3c657406981ee001465783d506860b7a002c1d303b6001471a86810451001607c81d300d20b040028d3d25823402034c0f903a6076c0348d0107660e8c16f8d0307963422034c0691c760ecc1d182df079e3952034c03326f61d84399872100d2063c00080ab001601c4099406989f613f403483b308e60fdc16f84ef0d460f5c9d185a91cb901a69bd87610e421ccc2a5803309f613f40f086a309de11542308e29073604240f28e1f15c636d4034813483cb545c6d593111c4507869bd875d103a152c3c593a31b5616a4a8b8e1e83b703e465281db19820fdc6668e0b19c9076e0ed80f9194a078431687b90ec61dc20edc0f9194a074c65480050d02546a07cc0f903b6334a0f0c45d08b233ac2188cd683b7074c07c83fd05820b7c1ea8e2281f31b8c36884fb0a02120407c85ef244d03e61fe823301f20c9470c40f984660ff41e980f883a753c4119832281f30c9466340f781f203dc138843281f30c3c07c81d3061a37841fe81da83a703dc138826b03ca1b8c16786d103a617a411180ff2b0503e607b8271061e0c1c1118e091c821b8c36c86d10bd252f471d40f7861e03dc13080f9061a076e18381db08e6118413c8e4081ef098407b82df0dc61b64368850107fa0c1c1878e3b1c12330435d8e410d5a0fec2f38e231c3e2e540f08c5e84c303dc21941db8db21b4427d81d303b613f46bc41e184c2100c6b540f981f203dc16f8cdd07aa38ba07cc0f707fa074c37181e50da213ec28085e701f2489c73e40f781ee0be42ab81e084f338246978d011c76361471441e183c21b7c19d93d9066103de340837d07fa155c0f281d301ee1b8c0f286d10bda166c13c8575059d0df6119837d1c99101e34093d8876b11cc6c743b388e613ec27f868109510e8e27f850118ca11cc2908d4e872709bc741438f80420a52191c3231c9909e627d850104f10dfe1318adc86fb33741e48e2e86eb15d42cd4371867e13aa1a1c2330792359a192c3251c460f246694325878a0f34660432399ba0f3473e43218a9e5472160c4fb09fe1a0425842b784361d7c3ae8815103a0ace314851d226d09e608692271bb108c60078d9484530f5416f41c38c9a50f40af848b0bfe1d9c7b741b98dda4f7a0b5c36b06ce29fa0afc64d2a61052637c88410bd9049e0fa86f3045103d616b82d916c903ce2fb85470d5a16ac3148829250e040414040a384e24c5a036c10908b210e2014c2f505ee4faa011c15f003a03d416a802302160854107821100da00a41b7837912ce217c46386ef27f61e8c3bc80a3128208c41d9830921d641ec99790f91ff2153c2e785cb0ea9028e0858363042a084418a895d1152053c03793d2805301b40af801d01ea0b54062802301e610040858363042a084c42d892111fa049c1b884f5117a07e42ed81730dde0c8c01480a101462cac3d587a50f422094971935b0e2a1dd422d85f5224e0524940406d82be03d40b5806d00de1dca036c15f003a03d416a82111e06057c00e80f505aa083c777815f003a03d40fc816b05aa042c1b1821504260e243d58f111e320d0c036416b975a03d4085837903f2057c00e82d5004603cc1b181b9138e17ac94c85810dfa272c7af816a8373027c0af801d01ea0b54062810b06c60c8c3d5872b00e603ba07ac02302be09540858363056e225c437836f06f20c8c43d88690f5607bc3a68ac51759008e204802302160df445e402382160dec1d081ef004605c447e402382160dec43786a302160dec1d081c30e56008c0c780150182057c12a86af003a083c10880c511fa0acc07a877300de3bba07ac10b06f61a8c0dc87a30ef20074062821100da0af413c93a321ed01b600e80c50e560854108823104b21dcc47c80f5062a01b4a25890685673e749dc8fa48387057c3d5886f0373042c1b193870f0d057e085815f0372225c1bd886e837306e408581f907460d8c0e187ab0711070e39f889f05664aa20dcc15f0746007406281b901e6042c1b1837906de0dec4b388db03f205c44e385d70cca3bac4e586f3228e1eac0e4816b029a22da0b5c10b06de070c3c3415f803a057c16b810b116621a4079810b10de0dbc5d681ef072621ec04f85d71b9e19d43a4888b10024b1a0afc15f111e21bc07985d702160d8c1bc836f064621a443d8675175a1eac0b8888b013e1d346e9415f81e60b0419085d70cca4a6433a83b5175a1ba404f816b003a03140858363071e4f2c3d5872b01de0c940af836f084e257a192c42711a5057e3a6810b06c605c46e981970392057c4584321858203cc200810b06c60de41b788d712c607e4377838f0f56201c19089ab099a4d844dc43218dde0e3c3d288250f561e8434585db25c64fb442b92bf24fe2ee41f2884485830b0408583630a72) (ReplayFast.packedGroup 6 0x4161788a8b01a608bc11695a315d607fc9de8b4d2a9e10841b38e01169602240bf805d020a15d42e2839328ce0012082c74f0bde17f437e833a81a710142f5858101a60cd419982f116b62d643758a8b020a523410193bd169a567c5a8815b0cba12844f98b4f169612f441a84ce820b0bc454581f516b62d64375935f168e2d5441e81ff277a2d34aa7810506ce2d4446d8b4a81a74d7c2f588cd0b1e09c407d8b05108a518c069820307fa13fc044867481a70ce443c87fb10e2034c335891a81a702c4069929928421b2c1b0835f11211fee3fd8aa8923724aca83850514ca0d8c40582b90f5a2bec8518bb4919b0bc45ad833b0d0252345aa95a328c62baa459c14d02e224ac324868b1269224653288912b462ed45df83652a89224657d8b0d15fa0d9caa247fb955e568c53d466b8ff619ac438cbdf175e04fcaa247fb95421084554453d8bb22d02178c4050a7a0e1417885d501121fec10180fb07fa13fa3fdc91710e20bc4044853d04aa17ac48d87fb110b15e449d47fb8a7a21c448b82f1011217ac48d80fb04aa22cc2eb86dd033e27cc43792e70966115405c8941112219ae2108bcb2b462bfa178c8710a7a09542f580fb160a245c05c80b1016a19d4a1288851236519c335938126be091c6f4802b05e21fec1b183091152219c724942908862412335c53d10e217ac12a89170cea246c33584490d3b01ac724466b8bd6095407d86750a7a21c434e891728ce1b4448d80b9070a21bc4f9833105fa0bec466892d0cd6224248dc255262e15549b693571236067e0cf8ab2928742ac67991c2919b23344a08e8f10e925068488cf322a924fe13482651df524b698d95ca920b4c6c4824871866a14f23a9d09719e6458229ec40504aa14f419d466b85a60954aef95a315f114f643882550cd61bf49e8853c8cd70954a31935f0bd61644335875305a626ccaef47538d0243cc84d8259125a1d4a49ecb0b06d62f9a498c365192924be34a9348925b3a3c09f43a9955e0d9c54f413f87522f8209cc139027e00aa495c6f30dde2f9a1e5c3cb1ecd24a67a391db07ae4752493d1d51e8e0f348e54921879a42c248dc4b10cba24e207bc03901ed2436117824d045308b41144909889215ccafb83c08ea73a3c3a98aa9029a2eba483c39915c124165f08aa9179a1a1c58347539d1e1d4c55447fb86ba0a2c3fd4903879e3be2480c111028923fe1a1863e8f9f1f3c25848fd90923c7238bc0330e2d01ae03584b091f3054c19d48f58a4214b431f48f387ae3bd2478c3cb079a3bf2477d22911de48dc1eb8f6491df0f2c1e68f8891db450c86748eb9f1a115c7bf48e9879a3caa472cf1507a644f246fd3350776003c25183ac911f223c919455d8aba0c5246ed09122b6099c78d48db82b619744f948d980324cd246bc16b1511235677783d3212523468ab88d11e35234e7959183079a45d2468c3d322a922368119011111a406a467c03f1fd9233622a82c11579232e243916522d64534246888d22c523268479099111a4282463cf27079a45c2202c6f908092316b0281dd24f91e460a6879128ed230e0ee85c5059d230604c9534917b01c450848bba8aa4a5a45cc4cd278522de2318d8e916b11746d345bb8b7614ea32dd3570cb522ce2ab92f0916315342a889d721c522be1a1837d090922a617b83090245227e82c83c91dcd22762b9942a912f04f4015488f879a3e12446c98b0f131e24a53486790ce048a445d0b9078a430a43fc3ef24f90d861c082f706c11d3e365874e90f71514892487780e2283a437c2f7066121b602592788ca31764156801d070e1bf432881e08ce7081419d832d03b5196633986590a751e7e4fa8a5d2b46298a34bc6970f3d21a625f951490bf517ca8a4847908e0ffa204c409077d1d463a8921290b715a429192f090a72e8416746e38dc6214c79f83c51e79214e1e683d3237d21160e881e301fd206e9b581368fff055c99f47d390ce301a3c3c7871e921f4c7a147878f0e47341e691d68f0f1e1c3e9c3cb07ae3cfa3c3c3cf2391098693e82608eeb49ec40d473f8e7e3f0a3b9c6950e3d1d9e04882f3051d1cfe07580e71e851cf608586f9109617a238fc6370dee1aea38ac14d03f62a6ca3b4279aa8e09e477983d7217509e61e883d31df90986a1b8e6c80c30244a18809104c206ac03082788dcf09941318f488dc747247a183c923811b7e08a802a8d3b19ac2ab85ea811b0e0c175808d00551a4634e86908db3006c22946d18d9a1b742f646bfa2b23ecc8c8918f1b0a461a357c2d3145d0d3e152834f05551a7647f842317891a4650d8a208ca719e42ce833b0ae22fb2326c54f2a1518d62a587ec8c5b152c95f92cd0439145e31a85170c5918ee2a5854f20f118d607580390c6a182a316c0eb010232cc305c0391b6917fe32996048be316a424845e78b9e14ea2f0c0890bd9173e2e985ec8b970b5c5b1457d806e1c7c000427d8b5609f21abc357052d15de1c1819b03c101a604080688a6b100c993453185ee0be41554187830e060e0c1802a8a53175c4874501974e108c2138b78882b00bc20a44ff94ae24ea27ec4271c0113ee9f5886a87bb1bc40fd807307b913ae1dd843f2a2912a69a383fe8903085c240826304ca3e2a02ec06100ba076a245c4791b1d1206850919504ce3cb2219c2c51cb1)) (q (ReplayFast.packedGroup 6 0x2b3e0449583070e0782565cf1d01d23eaa50ccf43032a3b0a012ca191442289c0128a24959328744f58a17144e289448c89d2958f0e541cb91e4958b3de47f080e7230926764ce91649243039c7cc4111954604440a241b384ba06ca15bc6ad056d20d6490953a8517151441a411382260a2a4a9c94f12a524562a787fe8dbf085436f41c38046034c48a415182a2070a13dc20904f5194e2a98652800b0e0c00248df8ae6237a046c21501190ade2a382b69117222c8674ab3817e58221aac35503c12ac604482cb2b05293e22b88fa820b1b3408249fd9d7a3b1422b8ecc81e303c4527836513f9036e944844901b522262158888955b3b4c80f83cf202d2a965528037007a3e82552cff300723e624c1c9831729094e4098252954306547ee4a9fa3d63dbc8874a9b91321072544d161150f2b7c84b4a7fa3822b7c8544945928a433a43fc02b113221fa537c5f7299e086a03bc03300ed29b61648d5494d73fb4679901494cb09bc1ba42d585aa2e5236ec6dd137726ec1e883d31f15298e4de90ae915722ac53b42c9a6fe0b221ded15d01b203741de4a5da08e41a41ea8ede85930b24a1b85212ae5295e13989bd1cd929360748854943f428487c82591e59286e07680eb1d7906ae1b28c36827706ac09d49b584e2167a39fc73f136927d612e82571df127ce7c384571ef5277e5379057175627c415cc6f30571120624090e11be23c02192c32504e5275e76980eb1d69273616484489397112c56b49c984d2099477949c79cae4d424e2c2fb09250e761ce8710938700d401f8ece9383424c8b382671e3926fe0d28230937b26f42244419a06a40fc1ea8ed681b7106420b80db049d1a66246844e85934dfca1b8699220a0b224dec3331aa9090612082728ab73dd484b918104ce3c8a166c55b059926ee7ae83d72431226606b88988dbb549c92b41ada1ae115c86e41a5835a06940ed44fba16a442c12c8f52898f298c1b589f48663480c924845724ad0b46168833a82a7054c198415782ae0634015849f00be076a08fc11f098d0e8e01d8fa0820b1b5436e86e102090e3e27d94c286ab16dc1aa838f07451a7ea61869f10d51fae3f586ba9373107c0ed80f901ae00aa39fc73f01d603b475d49b78df2212c2f649b59f52455c0748f1a93670a646ea83d3196926c695a85c0935b17049668430924326b44908ef2935b0f141e98ef491af235c1ff49ab988603e41df8019031926a60fc8f5e934f0f1476d4995960e27ac2128afe82b305644ca416b8cd601d40b549a58b520dfa4d1c3c51ecd26862d58990933f3b8c22e8f86933b3d5c0738fca8cb3034c011865893333e440749018857307dc15c4997941a26b4509499581b6445a4c9c03b1ce9068e2d58e74827704ec0d1841f005526264c489d0919b136c1d64859913a14ec42c88cc9323152c6cd92bc931f0d0c208498d8aaa4d5a489c5d91225262616b8a8c930b0b5c5b44981817a013a128d44704a125fe2aa94a092fb16a456e497ba1ea061246bc3eb09dd044606f811082d705ac46b8365158d147e75c851f1e4925e6380936e8c97192c4a84977883a036c9d84975864614ea2f2c5e512ea3e0c1e88f5692eb0f5c1e992108c5715541ba425184a21272312c1112c11146631585190c49225e0a18896887b1554754428b88ee10f20c1c35b06ba0a2c0c1497387221bcc64646838c6e1a0c44845c586d617124b8c45d21a925564aa836b06ca30e24b6c36f2b5520d612d821a8bbf153c93241af85ce177c4f941a9835e06a40ed45b597ba10845e344c9826213222d8c0d3134a559a08cc119106912b62d885b503ce12b234dc2a505560ddca7343f58d360fd24b5c089272e559a4b4c4bf0899048608a812092c701044b1496794d6517a124c287049112a62958523095125965fc8b7e92c700e401e8f968d071b54365868292bb2574a734961a0ce3f6c0ca91d492bf1ab4967495d892654522ddc5bb054921a643483fe92b7075c1664959a8f22cfa4abc08101ed2556591836716610b5653b82d51845254e3fe82ce92274f5440948f785ce0d7436a89f284531334287931504510926124853a907b17f441e481186160aaa275c52d09d5018668f80608fff00cc72945778dfa15da0d3c1eb034d183e375891287bb109c1ee44bb91ee1ffa1d0c6f309750e761d0839c802f183c00b45378a6614da3f9c94f10211a664a787f28cbb1a6432e48e1853623824a8c1f1258d216e14d885a929f57b40114229845e08a24a6c39915c51dbe2a4876e865f0e14197436986d2506a425c10b1095252e23294c892930b6450e40f3a2b2463c8a8919101e644ba267c0d30046133a4a3c70d128d16ee2dd82aa895314cc254494794120b5c5b0494595be480249ac2631ee524b686c8f828cb7196c2ce492b854a0a5c48dc2a506960aaa1edc6eb07b5236e00d9334919b0df424d489186f61c7a438c377052d20d608e81da904f36d4a0492be836701542b381b28cd719ac1b5836516ed19ae5778af68cbb0bb41ad45c583de171232cd60b0fed171637788268b770dbca7383fe89ff055c24d44cf8fee16ea202c84d2691034e5d980d286bf0d8caa242f1a7924cd2082c65903c10176117822d160a0172069c0d3020a09bc2f5410581a60bc41af8b55020a10145ad435f8406505c9bb85750bd5) (ReplayFast.packedGroup 6 0x18dc20247878dee18dc4208bf7109a17a2055d37b0ec21c843ac87bb007216a404083e7274602ac25a95128eeb0f3479343758ae625ec462885884db09b41ba476784de18aa392c5730dbf154ca7e4627832a02ba15dc5f502121cc440a88fb026a189c37582ba880f46cc20391bd07ae3cea203cf3b23661c9420393792371101e79d91b30e4a101c88086df214a096481991b307ee46a41fe8fc101d2182c390876129251b362a58e6f0d91101e79d84070d9a46f239cc2ad05b5101e39c91a30aaa101c8dc47399e760f4c8d9472587a6468a381c55704e215cc74b46dfa3661b7c8de82711e760f4c8d183cd234a46e4340936c8dbf3cec366c3d72365197e2d894fa8c4b1be4aba45c78aa619dc23a83c508211426040950528125012283c7fd1cb114163a286a4898f141caa144bd84ee0e4224ac6cd15a90f1635b86b5068625d21a2d5a113950d0601c94d32a210aa6a5c94090f1507862a981e1109e23fa12bd43f27c506e612b812707a60f1441a8b3b1275049e39c92e6819b06c431240af94f62c240938b0705522c3406989eb092a0334575806f015e058637681b9038a0582066c0cd16160d1477540cd824e2c1c33080d313d60d041cf80cd066602ba247c5f7020e206a154cb09091e12f40938b070a0a202c3d686f513d60aa4a0a8af8897b049c24ac341160d0f8e0a792a8824f2c240938b0b068a1bfc2f641279612034c4f580710e020f8c1a285ef0b0202bc093833315f5103e7bc845d1dbd0f8e2708b0d07c6136c58043e38de607d41c887a7106e0d1425e858125c22c221cfc1f300e21bcc9d992fa868b02241f18b0b068a2c2406985d713d62bfc0638a7b00e20e7a1f1c3e3068b0d1457f85d716110d16211834487c72c241f18b070112171c06985d70bb227ac57f8af9018e29ec03881f325b21c943e68b39081e2c0c1d784a5254a073478743e38a060f8c584448f81a62c221f1cb0701a6175c4ca80891c010d06584842706810d16584834181a627aa179c6f10dda2f9a178c1f70a110a3e8b58adf2141099e2a38d990f0908a630e8507258d0186161806084230c244e2420393de25120d9c4c705ae304c1b58b14819f454c78c8267211d033653d8b0715f62c2c038946e815f296c5754095962645a2046cbbd1709014e19c808d00a603ec5828bb304de0c34199830905f6025417980ae81731b3448e40af81f602e45d980af019a08c44bf84b324ba28e499a808907f60d12066c0d3176603ec08580b90162010c48b8455027a225c27380cd10c612543fd85970aaa0d044fa8942815f042c07d80b90162245c0698203277e0bc4965889712fe123a04ac0d1096e0f8c9eb408d81f60234029830d05f60c2404a83fd2ad6179204ac27302162c1405c80b10176010c09e88970422090c17981b2811b014c02180b1040603fc06786df122e2c1497493bf09c202e405d8333061202541ac80d3161222cc304405d85260a3c2db90de80a70ce407d805304e2017404682e904de034c22f822907fa28ec25b87691472220cab4887307f602bc904422981a602e417484b309ce08a224ac0d3064d0d0612a8a7f068225645ee95452b4630ca046c271277e080c17882e9122e0c6c05a80ff019e02341fe80b901a6123e44986e280bb0ce402e80fa815f05d4472405d976601741b180ae80bb2ecc05c836309b624440698be30c12242c584405381f6014c19c84e109ce0ff425985e480a7014c17b805d01721dd202ec0fb00ba0ff42f2432588e60ffa02ec05d1766034c114c327015d06ce06988930f0d017607d80b5036609cc48b80530666080c974832500ba023411443cb87963f7220ccae323350f2e8688b0f24a90df61be83d707950df691c83cd1f1509867bc9257079e48aa029c053036609cc07d89bd07fa39b2057c0d326362f72029cbb303660c6c19c833301a2253c13980fb160a245c122824307fa02c41fd80b5005622a402980af04c10d8679182c5879e45ba029c0fb00a64ba488a8b0501a60d8438182c503c20df432f84950886123c92e40538dae014c9cb41b381f60c1c11182f9160a10640d983fd0ecd22ce0f58ba517622f8c5dd8be511662f1a3b3c4e9160a0bcc0698893147d06ce07d830704460be458284190ece363c0d94419844609ac06884b727ae1b5c6d641b385f2088c18380fb04d602e4582835914fa034c070891111261064577845d220e3d3489a81b323c527d60ac84b09223034c5e746d9aa2a0d62304c0d3155515ee0ca8fce87871b641e14495892a15ec304865e864b2c1419241ad835a42e239cc9f5122102565ce8739012927062a5939f18611cb634a86fb0d7502661dd8bdb0af602621abc9c91381026604c872d0b6e0d5a587c069247904c6098931492d7034c4b54afdaafe485a458c8b126010846108806500550416082849e898b131457e92190a8e485a57ec53f0a82486a32ed28f0cb92bde1e4905295df471479e9103036644ca571cae31e6e0f447974ae387ae0f4c8cf4ae1a116420c157909694a7485c49fc3d71eb51c3e2a6870e925b294c49f892c86e316ac1b8465d8cba14ea2efc21d13b2177a47ec6491ce51b0e0ee812311310f6e36183da9093285c512864913a628847498a2484af23f44248ef304ae3c1a03fd14100fe3f3a4e4c9c92b352b66010844309fd))) (q (q (ReplayFast.packedGroup 6 0x3dca29cc55704e2083c42f882d0c5e1fdc33a82710aae0be441693571c9212c418a833a87e30fc429c853a86bb066c1ae485f936a20b63408e48901b1ab490a46218c4220fc056478b9fce1ab47f2465b8cb60cea3c0c2d9154d1a967e48195238119b60f78d8a85671ab42a382b28b87040c01545ab9d7a0f4476445198a3201cc0784585832a370a2c1c84500a515a61e99068805f0c340178ee7011641d41eb906a850329745218a5d07ae2652045c30d005e41c4381802f061a022a115c6811369022e8359059079a3b9a017c30f061a18ec2a3802f0d5a022c11585c1103e20543118661050209c42ab859d0ae6112e22583d315ed112e4d38ede85030c3411583a50b0908ae11583f7061a0a04826904707ae3b62140c30d05023b643819043079a411a1f3d32b115a124c42f4281861a412c1fb822a811708ac045830f061a18ec01786ad0a8e0be428e85f71f26170c41087b705024c7c1fb902485030c3c186863b05f217dc22a82811b1e4092140c455061e0c3431d82f90bee17d481685f3045640bc2b494ee8457022c187830d0c7600bc356854705f208ac140851d0be617dc2fa85c31f2640a4812902d10322084040803b0f761edc1f3882d096a1154225902f0ad312342b44281861a160c140905d07a63b72140c583072a0c34187863b005e1ab411585470b52541440f881d102a188c33082810b0b29741e989948b070c34187863b005e1ab4045822b0a8e3e5c82290472522208439094d91db10a0617c830d04e2155c2ce93570ac22034104820d1ff5052e138814a84570c3c186863b005e0a042fb86ad0a8e38c4115428181160c3c186863b005e1ab42a382f91f2640a42d480810b8620843909011082a3b52115cd710c51022e1fe83fb061e0c3431d802f0d5a0be404582710aae0a041159029204a4014808950510324a1c3c087af055a3fec22485699daa0f24813422b8d5a151c10685f704fe402c80483990b525414961881f0ac22054574862281170c3448f830f061a18ec01783fb011609fc2fb820d060e08ac27687450d4a011435685470ad20a648229009073216a414d866d293a4b0c029881f16ae20542c286228ad30c3c186863b005e0fec045856907a241722b4c3950bee083435685470b52541496182d5903e20542c1862281170c3417c808b206108ae1fd830f061a18ec01786ad0a8e0be41158223053602ec2f585690b5609fc814902520222b9415682d48b5740241ea8ed084ff1ab42a385ab0f162064943810104fd15a68189061201a09f619f827c84570fec187830d0c7600bc356830705f215a4115891f948641a2115c30f061a18ec01786ad05f208ac2fb808a8457151c2e1881f102a248c48f92c30c4616141158b5a8ad3168c2d485ab201602442b48de917ca034c9b789331a290a0613892f484ff17dc140422b84e217ac5f2408ba04a0f44815402f805e0c1c186808b07f640e2045c30d060e00bc187863b0a8e16a44f5822304560a6c8099007011640ec2df8819250e1eec13f8bb9055e100c7fe89cd206d27ae18683071dae00bc02289eb262e4be481a83d5207d27ae183830d04e240fc1eb903a805f0c1c1868ed7005e40d4186830712370f4c81d402f861e0c3431d83071dae3e54017901301ce1a341fb903890b7216c07d48ff92363fcc0188ef886fb164c1e2837c8d1b151c4134519844619aa1b8c54b06e1141e356851882f71a340bd439b873623fa109c2130a0d26ae2a492be8caf004c56c45398a72195a46fc55511bd25ee380929892e70e64563415182a25212481c52d135523ce96f89728277010c09d48f18a9e29ba32bc52d0cad1fae2b9897a86fb042c3f541838216060a124c213049109861be82608edb1db448188f111e5240e48190c0878712341e149cb88ee2a8a4cacee507a23b6248dc033007a3b7a43ac0f1084e21d2438c2ab10e20a922bfd43f0afe517a31dc63b20d909b62ab826c8c7718ec4e590508c7741cc836891b1dd2155431d86810b2e15cc1e6905a92372654774463b8bd63ba431d89f520a118ee774902313d63e6c073802f20f228ec7fb82630c76397c3ac87610eba0404390877d05b60ab41bf88550006029c28e85a3201e01e414b8293067a246c172840694773ba481189eb1f36039c0179079147615cc6c786d107ee11a41da9063264e1004b02818494773ba482d83cd20d927ae1fe8a3b1fee17ac2ab907913d6418c8118ee920a209c42a492bf25e6206480792870f760f245dc905b0f5e1004a1b900294773ba481182630c7600cc10e875d103a41e44f592bf20c527ae4f583f920a127d61e9906c932b265483b49eba0da272e1e98ee8938b36ec149499587ae41b24bac4a5254925662eb82c0847b08f4770494fa33e4864a96904c8d2f1b4c37285ee8caf195c34b49459a4a11646ed491d861228fa47fc20d29f123ee1ea8f7087532a8ca1841df875201c45134083813e0ff40ef830d0105077e0ef833907fa23ec0f181d1070e03fc08689b283bf2ae41c2833b042e08b41178273001a077c37281e30dc206c423b84af04620feca63849e91f71b9436985ec82f705eca1648c5817e4f6a459c479246122a66d085530c0a1fda244c0bf0911218e1de945e90b31534314457b8af6413a41cd3c51071213e2fa8d269037027c15544058216) (ReplayFast.packedGroup 6 0x259a003c0f1009a0114017830701e63cf47a986ad0b82208439080070b561c4c78e4007809a019c2a080f101e60c1c79e86ad05f2170440c8f2f0bee083404f83fb01223d442b38399000d03ce18783071b1e11540338541008a00bc17c83fd076a11a40bb80a30c5220bc49487331d8e37ec7bd40f1860e0c3c07880f302a60ed4051415381e6019c1eb83b524a103ce033804d01e503c6033804d01e203ce49f920481e3019c2a08053008a00bc18382f91b1e115427380f301e23ce47a58f170bee123c314928b250503ce6c784550a8200bc17c85eb01e23ce4247803717ca0a6c76540f18a8200c424783d72361019e0268053008a00bc18382f900ce495490b91bb23c23e246c781070062115409b872f0e3a464c38983fd1fd1019e0268045060e0be42a380671eb23cdc7a48d8f0bee1ab422a86291056207495c40678a8e01140268053060e0be403384551b1e47148cf92030d5a17dc0788fcd07f647e42d480f30f3a188a079c06708aa363c022804d061a0c3c17c8053060e471490180f11f9a151c8cf86ad07f647e413e913f0536484433083fb23f216a42de88190202253c19e94b1096625e427184e1168903c6356809997e636fa033c02f0062151c0268053008a0c1c17c8067091e1ab48e283b50131019e0188547233e46643568d4b236a22dc8db404d80a6011401782f900ce4ac43dc87350ff2013479b83d3235d013617c802f00ce014c95887b90e6a1fe402680f1005e019c95887b3103a1ed440a845d056503c602283a501e1019e1878045074a1b72029c045061e019c36e8153061a0c3c17c8307005e0114033805301e6027c262845d25621ed43d98815103a05ac8cc82b3237505ae95887b5102a1ec4080845d020e17dc353952d293e22d442c86eb03d602b43bb823682a70c3c17c8307005e019c029815307a23d0c7bc8f311eee1ab422e92b10bee1c3a0a9c06707aa014a079c0f307a20f5450c40f3a69a0f4c55091d680cf0114017806707fa0ed404c81951fc5026618391da80cf363c03383f7060e0c341fe832512c1019e1fb809900ce0c1c07983d71e8103ce29f80671b1e115401782f9061e06540a980f307fa3f5a0a9c3fd1f7503ce35685f71c6218a2033c3fd00ce02642d485411b1e1154022802f060e0be419284691252065435685bd103e205468286290bee3efa04ccd8f005e0c1c1fe832523ba06547f24067861e363c022802f060e0ff41928fe7032a24a2029c045061e1b7402282f9083202640798045061a08342fb80530122054c90b857b22260fec135888700cd054e04c80f300a601140a98fcd22220fec13588871cd9054e07986ad0bee0c3c02284c502a6146c16a913682a7026407986ad005e08342fb805301220c1c0a983d70d49054e1878045098a0fec0b58153073225cc884826b110d05ae2d483d723e5054e10692c281230c3c02284c51eb63d6475e8f0707f61ab413588871ea23d3c4b985a90aca4b0a029c5f7041a0c3c02284c500a63d6c7ac8ebd07f61ab42b381531ea1014e0228053240a0f5c90b4053805e0a641878045098a063c18382f9061a1ab40b58fcd07f647e41cc85a904fa44fc14d809111c2014c33e885b0a42148c2929289052a0cf4249894f0eaa04042b69211105247b468283c3241505ae35685f7041a159c1eb86a507f647cc0a9c399044d03ce02280f1860e28fa04cc045005e0c1c0ca8a3e80cf0f3c8f7404d87aa3ce2022c045060e03cc1388557009a15cc2ce84050cde1bf4069870305f20c3c186820f00ce03c427484db02d60e0c44d835d0aee19740f28651183a196404c40f18aae15cc2ce840501a6083c1ba933506b6003c1ff92f925e602fc32e895501e219ac16c815286eb155c62b859c808b0114033cd8f04e2155c02685730b3a03cc37e870305f20c3c10785e70a6615cc2ce866f0dfa00341fb8469102e0dd2022c04d04e2155c2b9859d066a49cc0798703060e0c3c186903d008a019a1adc573266a061400c801b0bfe0fc41fa406781a6456412b8946808b011402682710aae15cc2ce80f30dfa1c0c187830d090a019c94c886880cf011402682710aae15cc2ce833524e603cc38180d3060e456415392ad29f501161868307061e0134381903d04e2155c2b9859d066a49cc07986fd01a60be4107804525e64bc4059915900ce4a64956865d09764cd44a3800d0036134c26d818d040a26e2079c04d0ae6155c138859a80cf02fc20d404d80ce09c42ab804d25e202ec979830705f20c3c186859f17e209b434082cb021a03cc0a9c4551b1e2af2033c2710aae013497880b3008a0be410780670d0216749ab857102a60cea033c04d04e2155c97892f305f20c1ca33835b136e0c3c05d80bf00ce146449341318f163f12051cf471f0e1ab47c240679e8e3cd47c38f8504fe3c52026c5390aae09c417c8d8f09ce13a405181d50cb60c1c09880d303ae0754026855704e2083c19a88cd0d0219bc493816b030e15dc29e8066826307640eb81d5009a155c138820f0c56167c2cd8bf100ce079c0c3813081470c1c29c8d8f09d20c3c27380a30aae09c401782f909a6136c1da8469123e167c2cd8bf110be0d6414180fb021a1afa42fd315001a079a0b5c16b10bd247e051830f0aae0be4107881701a60c1c49385ed0d9636b428c885f90ea)) (q (ReplayFast.packedGroup 6 0x171a0f0c00903c104460048110863300241aa413b801204ea187c009137d069600481a482af00240ab43078012240a180c009131d04660048118835300240d442f9801212b216ac009115d0b0600486728577002420440f9801203e2159c009083d0a9e00483b2854300241a1429980120c8a14ac009058108ce004823283b700240ed429180121be4349832284fb001c093427b98d231c42ed8b2e84d718bc208426789de0fec264425f88f24fba06ac0d512a5097616c8a2701a62f9212dc1f52819092e49880ae83cf00240f3423983d64c82116d59507420b7430a81d8844f0b74aca420b8f4e1e8c3c7879511020ca20f2c0090b1e034c01186f904660df20f1c007139d0766003831a83a3175ca2f8976811741040458fef03a240e42d48ed706fe404a0e8c1d907ee40d2045c1d1011640fa0e8c1d12075076648d8ed683a30f5c76b41798bee170c171416b81a610b44a341538846312a09bc5d70fd62a0207bc5f508b604246b940a186ee1cb2042c28306b2075c41c408380e2282202cd4a10a4a4cea006c0a10e09002602c800908e6003202cc05903c607441c38085010603fc0864083845a08bc04180c9800e09ca042c6970107003404180850d0212ca042c6e50ce9020e0048555000e01640f181d1070e0eb407f8ce30022560c006868108be36ea02cc0070c0e021402c8661045a08bc1c282730675016600680831bd60024459830b19ee016400481d103b25334155816a810b01640418deb00120e0c0e881d9010a19e41858dc3299a4d1400688b3055502161168de30ace35642a280591a4a00f410f875b0e12162a041cd5900b2349401e8009045a020c6f185670192376ca6280851b8103261168d590106378c12d80591a4a00f410f875f102a1d643ed800d0a9e00242fa810908b6213c21c8661090e021e23984ae8107356402c8d250a9e00f411685810c0e19343ac875f0eca1f6c40a80831b8253146ed85f50212116c100884f087252b437582bb167a016a041cd5900b23494303864d0ebe20543b087330eb21f6c0808765045a32d402a85810a9e00f464c81070bee1a9c0418ddb08b608041cd843b294e4abc42794ad0dd605e415d81eb0c4203247b74083845a003465a80551ab2016469286070c9a1d6400485550a9e00f41c1838708c648c41d68cf7001e2534a558dd11b9a539c1cb820b1b4501666ac822d00b2378c2b3808319ee00e417d8dc10012120c6f580858bee379448383f71ba101660049379001900264d98087000e0e1c1c1808529ce04dc004958305560c241334009870e0e0c04294e704ea016414c822d01c2054c0048cf10d9a3322004c059070e0e0ca73822d04be0a642a183950076209c6b486c901ee092c3ac80090016168c13d41539a2636044ab8e68810b001c36d86d30dc204dc1528084826f01642c08696810b4bbc567405982a601640428137036a027c0418238836b001c1554137810a021c00382a0810f027c09b4085908a089a02cc05902a60a641c181d103b20e1c6e18da329ce37440428d910522379467b85a30a92021c0da816b84ba02ba043c30d0c0e35641a0836b138102160428083061a0aaa042c0071036021a02cc007010a016413a8153045a0e0c0e881d9070e021c04f81b5054202bc12e82af17360d9470a408580b209d40a98083000e0a846f2822d07060e1c1578b9b1c2a0d941b380af09da2ea202cc27502a61b6c369826b01060a9c02c831906021aec0428dc31bd609fc6e0408582a608b41c18387055e2e6c5d4836703c901660a9827504d6020c1538299045a0e0c1c3860704fa0abc5cd8059010a33ec19f8cf880b30e0c1c3822d055e2e6c2a4803b02d601646ae8367055109f614c8d5902d633da135c27502a60a640e881d9000e0a8c043809f036a02bc02c825d8b0a349202cc22d07060e1c157805917364a1c1b287590d9235720f2c1e51c25054e1848153000e0974043809f07060e1c15294e704cf57f4043425d810e027c97782278dca1b4c1c385ed2b050796116822f070e09c432f41538612054c6928299000e3564abb8cf31bd611544a294cb001905ae2a8803b043a1d7440e92ba82a70c2414c80071af6351c18595771d5904de0418007010d03ce246950281e33edc07491828133039c0768fde812319246bf406781a62a5a029c5eb141d013602b856d04ba5382022c2bb087100be1fb8f40800f0c3c029804d000e01147ae8f791b1e115401783fd1d9900be187802f05f2101c0838df50af9011601782f9061e001c2038107009a014c022803100ce495c90392591b1e115409b872f103a02447f08ac50af902461fc949d2481019e017803105f20c3c0038407020e01340298045060e0f5c90c91e31b1e115409b872f0e3a465438983fd1fd5001e029802f05f2019c2a080f1000e00c40488d8f08aa02643568d4b091e0f5c8d588b723590266183804501220ed44944091808a0c1c51f802f000e00c407880670a82013402982f9061e0c3435680910132466c247845513de0fec8f985a904fa099c89c952d05360cf46f4852325e6160cab584e311c1026603383d7000d0246078802f000e019c026805305f202441eb8fc881230ffc01885410d5a352c1548099233647fc89c84a910d20244715878481230274a9686a7067a0c7414b82950446) (q (ReplayFast.packedGroup 6 0xfdc1da83ad001e4cd420281fb081203b4073954b134a3f4a204c40901d245dc4be909688133ebc4be8f9c83f710242d4841103f63ae42488eee88233b0c2488ef883f703ac0fd8eb688133b047b480eb1e4110167c78255080a10242d484111dea124475f44098b2a102479044118c5a3adc29a8ef8880b3e3c2ca825508121012203c5a906fe3e7c34690c6880b101484a8fad22da152c4134405880a0f348bb44058b520f347d88491212d07862c9859501a6008c0f086f92991100e9bc859507fa101c2018411080a118c25984af078a1234469441188e612cc07883c51e55100e201902088130f142594407a6f216542398271096613841e2919706ba427a202c25501a61014795918908e60ed4018845b13ba080484f44058b2a100e1e2938881e3026407843f58b2a12ca1f8c99901da24821f2ce6f2a150806326875f102a1d8439987590fb6153c08485f5040210e49578445109d0f8e08485f52a9a10e2004c97b28ce11cc00443dd915a4d1c2dc892b0c250f1e49d83c58e0205aa1e1c47707510ece4479250872b0fe472443719ed626ac7ab435d8b2a104430080d3004601b40f0870106ba1654259901c86bb165406980230822180403681e10e020d74ab58a3886bb00f412a82190b2a104430080d3004601b40f0870106ba12cc8c7435d8a961d7440e92bf07ee12cc8bc424b87ee45da036c5950822180c2f98553299237b4138825501a61b3c00f85d70bb20e54199830b062255ac257848704960d74468893b057600641cd8371163a0ecc3ac917d00da40621b8d169229a458c2a583711a9a44ac19e8e5887672c741e987591e4a3b4c036c7db00d90e6e46a9096849710443018e4f0aa637b445982ab09c61af4564824b0e7d0e562eb8595003e154ca64893722e21dd48bf43898aa64f621c3c6770d62117c181831a870b0b644c2415d81a6008c3fb401d855a00743fe409182ba02421c1c15d271d0df60ae955281cb057407241c982ba07221bbc15d0e850dd60ae880e86bb0d74467909286bb010401e901483cb1d1424a81e50a090c4e35f901c860b288416c8b5485e3274c0a6931b26c20bc41b18803024a1e3c41b822c85e7567444942a181a62ec213fc553054214ea0deca2700e22aba0b6cbb517c2289c5f38aaf05e655820aec15d02da09fc0de85631166198a0dec16d0b9a0d740de427f8c3e191c2b1827f07aa198a079c46501e509fe13f816c8553119424684ae84ff011c12f815c82db05b4342831102b905b62b1816d0c3e0aa42c3815d060a16bc235827f0c0a0e9424694ef07fd0aa61e3827e82db057418285af08d6177413f85cd0a92181401d85530ac619dca6486a30d6a1adc35c8299021605b429d81950552142430b85b90b910c162ee827f08b210dc3ef87b5263e173213fc66307ee17742e483770cc9083e27084b2838f095456f415d82ba16b42ee81c7041e16bc13f866308ba2ae4342427f82ba0ff42ee420f88ae083a0e3c15d0bba071c107c3fd0cc5071e2d685cd0a8e05742ee820f0bf201040e383a6841f05742ee85ad0b9a0c3434292b1038f1ec43dd8d53037b0fec2e4415d8b5a17340de85af0ac611840e385f9041e198c0ae8685022e0e0c2e48969091a161c1e48646841f0fdc1c185c8838f16b42e681bd0b5e158c23081c702ba363c331415d837a16bc2b184610a8e027c27a84f7074a4ac422e83750f621ed425f83050e0e040440a8c610c361234353949f0b0e057456841c7841e16b42e681bd0b5e158c2308547013e13e427a8685022e0c4c024816d0d5a355c2e483f7097e0c144b4861b091a09fc30b88691536175c3a28c88837b06f433181c707ee17220e3c1bd0cc613e41f287c70fbe10d422a837d1b1e17e20dec03b1c7d05760de81c70d82057494a9477079e513a1c1c4f906fb0f9470187ca82bb13e427b815c86eb17742e486630a9a11741ba43778c8e020467392a308290dd667387c32a110d766a9927f13550ba6131821c83f7152c07680eb1d823afc2d484030b7e206441187bb0ec61e0c10e41b384460a8a068c96501a21f12047c1b3128e0ce404741e9928e165445041b381fa28b455b81f303660e243d387ab0e761e840fd83e31812023c25281e909c2133458a836d1826302c215874683f703f40fd8a2c83672e7c60780fd145a06cc0fdc4fd181906ce047837703660ba460941b38c6e13520b5c01f0bd9023e607808f182203f451681b31802108c55b816b073d023e6088ab701fa28b403881b31802108c606808f28de0d745b041b398220dd460681b301fa28b4378948710161eb445092de811f304460680fd145a0f741d7808f17d6162403981fb0de22adc25992a1288e30220d9c375181a03f45168427036654cc55b41b381fa28b460886f1290e202c3d6851316c2175c401878f06c603f451684270a1617b46f38c1303660d9c5fa833312662fac1138ab686ef2fd45fe836709ca304a1bac97b181d0ba61b584e3162903f61ba80d1922203f4068424984920cea07ec37b000e0ba2068c91101a24ca406980fd12dd0dd60698c0e86bb0ccc5f5435b81a6160c2cf4359800e064a0fec1fd26a50d562a58cf48687087c2ef40d5848a03520a9c15314bd0d060f780ae867f26f4139400980122562194c0091201033600480cc864700241e2431b8012) (ReplayFast.packedGroup 6 0x34c4c38fa3006e017434882a5014e4d1c2759142814f3e8c86d90cb08fa209c2a390dc80bb00247fa8fa3006e076c4c390db0076100499383f7219500ee0ed859502d61ba401284550b26163c004825504e2035c26983ff016601744c38fa321724c7c01d8e750f72068c2d1877f211a0b6c04e82ad1389017622a80d30046258c56f854b24023f2c825805d01d6124442a87590ec21fb428e85a3227a040439087d7032214eca8a8003014e14dc200807b233a10a442894ad029a0b8a06bc271004a002412a845507f602cc0eb80d72b0a47da06bc1d7217102ce86d8adf242501b67fa845d21b901767e58c3121710096138859503b6007c2c9858f0012095436880b3004a338c02e813700da078445882032ad2220c9c1821d0eba20741b892bf07a647da02ec3fb004b076c0048c2903b616540b586f9078a034c0128a1d0d661e7a012c0b303b616540b586f904e20f1400f800900ba009493e405d84aa0fac07c805d24a2433c06b8fda81f33b1c77d8f8501af152c75784ee80bb0f4c02e83f709de220c7e5818f0c6901761fb90b8804b00242ca81db003e1b44059805d01f209c47c7840102d61be41e285930b1e034c12a81dd01ae346406e849b004a168c10081fb02de3e8c86d9327219505be56e8fe50a2e490a012c0230a76111c2778bb702de009207cc41d03ba127202ec0b303b616540b586f904e20f142c9858f001204dc1f783eb07da218c02e83f71c91017612a83c12852003c00d83ad089a55a44418873051e2b5c277817511ca37b41858bb700b902ce16381db04aa00242ca801f0b1e02cc1dd827111da0ecc2a580f91f1e08743ae881d257e0fdc0ab42c78b1e02cc1dd80091c910a3e8339201248e116456f40f980124972059c1db0b2a05ac37c86d104e20f1400f85930b1e0024069802304aa58140f0828f19c60b1c29d82030d2202fc05980bd040a2f048c684c301f10b1e21f82c70d22080a163c0bf09dd0a3e3689605051e10fc308855d0b02034c614884905560de4277428f81a6008c29d85a304021a4415284a9268e0eb47c78c2903f6003c1e683bf243e101c447428981a6008cb0284ff07de01b2100d251219e12447ed41fb9d8e3bec2488f8483b709c40ed8009231e095484d81fb1f6612442d483f722f107ee8c7909b0a9640741fc83e522f1076e004901d231e09c48b2909b0aa2002412a950b15be1d7422a8abd103a36f41ae41d795be432c86d8c151fe907564308adf23ee484c4d28f5682af48ec3f5921f079a3daa08ec0d3004621fa036c49700da126a05cc0091472025e23f897e80db07540e681dd1d4a03e2022ca25142e0bc45104009801209c403684751162118423b8455023a01147f890b7217e42f42fa81090172121c21c87dd103a025c95f90b2812f025c0048271023a011477990b501da095403684771fe2118485b810908aa11d485f85f50172121c21c87e30efe0b6c15687dd103a42f42c794670da222c42c992bb07f6076c84440b9812e16540b587010961011608e806d08ee002402280518066276a022c11d0b2a025c0b58701001209c403684751162118423b845504aa08743ac875d0fb62074022921b0c76483c08484b1090e17ec21c40458b2a0024036845508ee118423a809702d61c0408e825504e222c410e87590fb6075c2c78157075e164c02290472092413c2fa80ed043a1d8439087590fb61604ac2941f208a02e424383e12952014438b40b98872002c96483fb1f2d011612a821d0eba1df43ac87db0ebe160402291ff241a03b4ac282db23ea0ab4137910d055e44ec9a394e705da02e2022c5f5021201120ebced91eaa0f8c7ae411d80da115412a8adf03ae025ca3386d100da11d4230847708aa09c42c9858f023a0f4c7808ecf1dfe00fc958930b0f723bdc39183fb03f5047603684e90b1e055caae8595012e05ac380801f08ea118423b800904e2164c069802327c60ef406e8235040a04720fdc3d31dfe3adc0d180eb014e3bb403c83dc83af163c04b800928ce1b44138806d08ea22c4230847708aa164c12a88ff21a64c2c86481a303ae0fec84582ad03b702741ee41d7874e0fec3dc954b0efe0b6a0abc00904e201b423a846108ee115412a883515be03040ab81d723d23d3c8218831006608020abc8ff208e055c8ff41d7879a3b647aa803d02af080441840c1a40e47c41e68f5c812f002449d806d09ce163c004806d03f609c42c985950b02055c25884e901a61184a33955d03f6175c94c8235090e11d423b845504aa008c1028a89023a104c1928097130203041c0833d03ae232456f88ca83af0d2c17684ce8183234409f8333084e212204bc09703ae095454480d30bae519c011887f0d860304177853b099e0a7414488751281047693e81db07f60fb4027853b10fe047405c41578b1e002403681fb0da211d4230847708aa09c4069933509d2134c00d8019001e09540118a89040a1a441dd8157067a121c14782c7111a2324abb88ca858f0eec07c834d02ad07ee4bd953e80db002413885930b2a163c069802307ea1c044bd851102d617b436894670ba61fdc26684e309c201b40fd83c7266a0eec24680f9060e0b1c309834d86a60d3415143c78b2a00241e383f4880713cc1768e5883f70ffc04d80f912750026004840326f2164c12a83fd08e6))))) (q (q (q (ReplayFast.packedGroup 6 0x5148ab84ed17061ab48c14083806240649bc80a50d0224ec317933a806302940818681006215cc24683bb096225ec2cf4031800e3c8c01881030d02029449d84632462263407d81270105040e7919181000e0b14081914f014a12348c090970212151440a8a9d08c612bc330867b293e4612081c0a5091a113c2318a9c80633c8c01880a502d61cc409a8107229e040c8c08a9d079e118c34c916e820706f40528f23006205ac3988007026a041c8a78611042a040c09b81c31526184410a81270aea0cac17b853b05ea4cc4146838e83870294231893a826f15cc2468ea90a76114c0c283f3026d06f6791803102d61cc409a8107229e02940de848d08c2113a0decf2322de0f3c8c08555127505ae00381098ebe0294791909702124614232860503b615644cd91810cee54042cf863f0026030414887d08213425c3af80a50c9a156c0938681131a0d4449d40a5800e0294084918508f211540b5855b038505ae0528109230a11e40eb4109814a0424003909702d611ec80c864d04aa156c09381958d0226320b5c615014a11dc0de90188213029423987610f6e029422a8f2322c200d42a683a6814b45f40529185000e425c2a78109203205ac3ac875f0fb6205407b416b821240640039097014a461432682550ab6049c340898d037904267918007212e04248c0899b021246047918759150604048be80a5000e04248c282fb229e262c19e82fb229e156c84b8f230612460c8ab86ad11e219841fe84b301f60aac27081de8213001c052917d230a4de48b084570ea502960b5917d1e460c4480c8459021245840f283fd05fa46047d88007032a453c84b855b1336083443d87590ec21c84052824a82d70784003812702d6156a0f0c1e12032120c0ed41e58cee030410788f483c345f433d81e122c207948c095010182046400a852d0ade0c6a0f2c1e122c2363c84b85451b1a0ff40ca41e1874a076e54e81d781ae24ea0eac5732ab9070e8b08007150d06567d881950616455a0ded17d230a001c8b081bd22c2116454441bd82123c8c03a88b4830f15cc0144175a56246120b7c09d1b7505b6275934682d715d4060413d8082270a095c03f007a54e208cc52b0a4600a2053c0a70e4d00de98a8298801b00dc095800c81bf0a7400240d580364cda014c59d0012165a010c3fd036a05b41fe802100124c5c00283171e5a3cac7778f1b1d72257c9bd402182da0ff42aa8d210b3e165c01080290aea15cc2b8804b059e0b2c0ec833303ba0c6406a850f127100a61fe816d001215542cb85a10042012c19981d9002600442b9830308be348414995830052012c199801307560fdc22884170a3e0c4cab584e109c606f456480f10e7e05ac3568ac4804300241fe816d00424de406ace79144500860048d210aaa165c2ba83fd02da117c18185730042008c54d83ad09b60eb42749227015e11cc4b04021875a008400d813d03b205bc29880d501be046427484db040905be1fb841681ab035400b813d05d607620b6c3fd01f505ae2118bc682af155469093ad0b2d04ee3b393d9102e519c0f341318dba085cadb8fe10072495c10f92590eba2074a4e83f7248104763c484f081ff4284679916a81f305c40e4879b069103d600393da81af15cc060c6df00120bfa059c54b0ffd00ee1bb8eb0800b001406985b112d6559c16182ad0076030406b80b317ba03d45dd8d65015e224c976950701fa128c43185b481eb03d488a80ae81eb034cad18be506e61dca06bc00501a602cc5ee80c103ee2d5c5f186f301ae2ec4ad9880326c1035e00280d301662f74ab385b112d60b0c07f931b01a6072c0ff82f3064d030630480048167001406992e92acd00ee00280070076034c4968b568077001406985b1007618ac5288e488077001406985b10aea4b941ad4005a9f655d401d85eb0bc21c04060862528ce1b4405981c301121674348862f0aae1554a2f8967287650fc9bf80dd2512218c03283eb000a17f4277400587f613a400292ab0cae11b4027811c800b056c23b8205009e0cbc0c38004818315fc34840b3aaea4f44a7d403baaea53ec9e8957529f64b54aba86cb0c4a1c0405995750e0209dc01d8625000e160409382d904ba0c144e98a250caa08a4a8384c7015e25241b1861502822c92059cb5516b619540578a8b01660cea05cc935219d02cea9985fd288900eea7d95750772022477089790e9e0cec0038f75107a00ea053c0c107a6268a051c0f50d5e2832049c5a9073215042b382090eae1d6414540458b520e6410e83550c321d6201dd445179100962f5800984e2029c0498009007600942ca858101a628e4184833306220f140f2816d014604c40738044814f00ec012809786120aaa049c097004900ee01280b90b2a007c6f3803b004a002412a809308aa11fc18680b32ad20c441848adf128620344d64093804a010c05f94d7046216541e280d30046519c133403b804a034c0048255017200ec02ec1b1075100ee069830d0046115423f81d501260e5409d9430804b09c42c781db04aa00242ca801f004a00ec02e83fd01ae1b441d583f7014d035e3688f8f01ae0ecc23496050775035e1d586d10a9608743ae881d257e0fdc0ab84690511029e069802324fa04dc32b889880bb00ec1fe80091fea433c01d80250b2a076c1e285930b1e) (ReplayFast.packedGroup 6 0xc5c795868102320504030815b26f20f0c4e5887d12f622e20adcf1b000e3bbc7698627007a3ae44d087691e21050600480050286003427180d30d221a04030800709660cec25883170282056c11a8eef1da64ec432980211e5a55dc78e41438012001406983171e4d01860308009000a0632030c5d90bda1be4a3386d107d201849e8800928be50fca1d936d25ee0194499818311ae050c0d3406180120014030937f03190186004800500c250fc0c6c0d3001a1b44a3383e90d210186069806127a200240c68393034f07649e88388831b091c19d417d815604620afc54b162d02be0c682b281032aac0409463144602bc5ee806909f902be2718081815e057c5f280810d0e2f3a040c081066d057e270808117b901a60348333000901a6002833901022f7403484e5015e05f437d8bb117c61bcc0af8695155613745e781a70c2a1aea0afc08117ba01a4272889302bd05f61b1815f9762001419c80072a922f8a034caab03ea2f940408bdd00d2137c5e78bb1000a022419c800717c61924307817d2a8a0494419836303ee1e34a3b9595045e0b7413981d912660c02034caab17ca2ec40408bdd000a02bc193815f0dde428c51187a300d22e9419c8be30c921a1ca4c8bcf056a132c1ba868917b1057e0578bb115562f941c590a28103140c7479361100620dc0404151a87a057c08781508103001404083332b062ec42c18615074240020fbc893177613b41b38be483e300341528004811b034c046806683cb3c1497141e183ca2d5c0f08b55000a10bc057836306ca2d2c4258695125e0b7c38f86150c8204e40fe85810e7907865a980af16b607840f2c9ff01a62d5a0f0c68916aa1bb40f080c5018e2d1c5a6928907be109c2cc41e196aa038437681f1000a109c2868805062e4e320efcbb30009076e5e8826904ca3bfa0ebc0d300ce2bcc3438b9483a34b549d841c393e63d5a00bc02b0486005a04dc09b0db1045e1b78116837f00240e841bd8a964aea0ccc03305d10146020805081fb07d49a8408f81fa023a0bfc45506890446118811082c3109c0b041558aa60c8a0a2ca1b159504fe1f580da82732e4c09f8b8f0272138c57a4139831e034c508813f171e505c1c28139027f2d6409f819916e904fe0aa817f172e2bd40a28b9301a628441c2813e828b05fc5cb815515ea0a0c5c9836b01a628449bf8b7d084a05149c8417f82fe2e4a0ccc15515ea0d9498d417f81a628440aa8af51532139c5c0816b8dea4d3c40587ad025e07c4281940b097a039c0b2415596b22e4c0b580d314220e142768b9702aa4fd43218b7482eb02fc07a41659006200439d874902ca06fc0cc413982722e3a0b5ce0101a6109c508413f81a628441b5842e827304e409f84e1172d04fe57a813f1531055627184ed172e1bbc0698a1101ba2df421180c3171e055404f9275117a2a620aac0f50009051600280e10f9217643888b9301a628441c294171726034c5088b9715ea0dac5c784272a0d04fe0b9813509b62e0209cc4cd171504de43b8a96826b4fec1b594190a4d045e0bf82e7108504262a7854b24b1040e89091490f5e48fa02dd10b00b6479a079c23310e102ae2d985b703cd005600a80498092010c04b401f9aaa1c2a00ac143000a0054008800f024a0ccc09c8339015e007c2c0800917c62aac5d886f3015a4a6c11c401f800a003c00a801102720c240448049008609cc11780ab0bde007c37c8701120902ae0028339066602ac5f1401f815e001419c8333011217bc37c8701127a04fc00f95a3176902ae5d880150022003c092813915560d043c840a5814a010401c8fc8814b0e8c85a40838d5a4b3c1104081800a40040348bdd000a0ccc0038aab17620bc41af806901020ae4117943f0fdd01a600285830c2a02943048089010612dc11780d300d22f8a052c3390009020e044800505c20a82034d4770f1a20cc1d0401f8672007c06980090bde1c040348aa92b1e2882034c339003e034c00485ef0df21c0400382f100d21fec040c715057101a606982f109d20ce400f80090bde1c0436582951851017e5468d6d15210166002800c80af154c014400d801a45fa025c06507250036025800d00ae4de449d40578106012e052800d08c2016453e802788c24cec296955d2956017c187400d8096001c00680a5004e02941fb9177212e1184006800924621a04a5983031f62460c00989f70155012e80c8007212e003412a9161153a2c743b087b702ea0034018c0090616042c1c3402784e60d44041400d9e46029401884550096024c8b78057072e009c079918502064de491888b720323ec455283f7212e460c4049177040e01a43ac876101020034a684103814a00c422a804b012624ea079c677018209ac3e882910b3d009e05281030062115402580930026009c08b8155203203cc08c94b322c211748c288a90635040e0188455095e03ce340804a812715cc24694ab0776006c99b85250c1a18bc29482a6809700c422a80a52302012c80c8083091a113c8a78103212e03cc8c2845d0bee45841a883f721e2460c049917681e70294079801304be2a72025c109009629f2084c0a5022e00c422a81450106123426c94d48207029445b8a7c81070d848c04031814a020c54e88b70106156c018901901062a7402580a508ce045c1888309230a)) (q (ReplayFast.packedGroup 6 0x479c00690b50a9606641e79203016a481c15682630eb21d947b7910b020203cc011882d06760c7419582470612466c2b58178825b3d4c90291e7001a42d42a58199079e480c05a9207055a098c3ac87651ede442c0808e490d020cec095c31d06561a9c8cd412389e247fa079cbb301b303cc006800504de003400282550112442c0798271216a048c156943f059e036405a92fd1ea6015401981630ada4cd48f34123801a001407980092b0602d42c140f3801a17ac03440ef83ea0534530822c81c3014495e40c18556018205ac0b50cf2154c01485730062392205ac6790616042c2a980290ade04640aa847d11e902c60958ff0806300c433b80c1023202c4011856f0c5e0c6a058c30b02160c4417e80d30e4a19dc2a980c114ca15c407d8917160a02d405892cb00561f4c09184e11295031e6f380c701a6008c42040c78012001405b86f901c24d5c2aa80c70bd903860048005016e034c0118591109a079c2ec824f018e003c27383ac818f002444240b7816e1a0445f40b781a6008c00480b70c5e379c0ae85551472052400240b781a6008c05b800907fa2ad43c38004816f1be400484ed25324b542f684e109ce135c05b83ff254e006400393350d3606e40f040b78df21b4496a929901a652cc6c7801101e617840a0408d88ba112a037c08d016e019c0378ad2816f020419c8c6f01c21e9c3c787ab15a6023452f80b7165e07b40b68333184e053406381c881c31bcc0468a5f016e2cbc0f6866d21460e3445080ef18e102de56984ed18e21bbc0468a5f01c201c40378067025a31b4a8788030e76096c05b412d811a01bc0338339011a038452f8c6f073e2f3c09688a082c301c40b0412d811a01bc03384e518e21bbc52f81f306f218cc0d98c3704ea0d9c1c687a30f2a4eec2688c6881c3023452f84e302cd02de1998c26811b2b4c0fa80810176023463884e118da1bd42768b2f269e202c3d68391047e0342046c16518d21a2437786a315a607d4070808d01a20e443d28825025a2cbc13d836b03064e9c05b840c825b138c7478c6c811b0594634808101761a243778ad303ea03842d0863906c62cbc98981730f561e942e2840d0e9a1e84412812d033a0234971416589b2135c266896e81df0e740d5406f94be0b640b2806f165e062c0c7818d0e521ea4851406f94be01bc16c81f909ca31c437783910f4e1eac39d872b02d20714077818f09c62cba0c7ca5f05b207e40c686ef06d6428c3d288250d8e133463481830d1208949d3418b94be069c16c818f09c2062a0d3c2d902c9063652f82d918e213840b2418b899a09ea063c1bb0382297c062808f018e312ca138c37287e08bc9bf827503162cbc1b2820b26a20ce4637418b89da31c4377836704160e320b6c17102e630dc634836f0316124c1138c2682cf109c636416589fa31b20a8c4491275053e2aa818680af09fc3388056826f123405341358ae605b2099c2a51561045e92c8fe121aa17c492040e5829a0e0a033c08100ce04dc98d8b8c80cf04cc57980e500ce0d9c5b98135022e04342718e8f171904de09984e315e504d654b8b6d029a03941b38b730dde04cc579813702ca019c50792a927321cdc08682d70f1a1f9c04293f5050621940a8869f03ba0b2436a849f170904ce072836b026e2a5c0b28b7f025e022c0c780e500ce04cc5b9814f026a05cc1088b88829f043400a8895010904ce0728a9702ca04cc5bf413781ca2a5c0b28b7f01020de41b78af316e604ce377812f026503965ca80e506f62d5a072cb9509da2bcc0b28b7f026e2a5c0978067141e0cd45b6814d02ce0014086818d029e03945b94167972a04dc3b98a9702ca2dfc5ca84ed15e604bc0338a0f03e62dcc553840b26b904de5ca8a9700ce05945bf84ed15e604e4379812f026e2a5c033816516fe2e542768af3027204340a7890a826f04dc0b3418d873a04320b2c16509ce2e5426d95a3171905962748af2829f063c0028067141e0e743c040b7825a023642b882680cf077c05b8af300ce2dfc0c6814f02720cec04684dd099612845ca8b8911124aaa05bc06709d22dfa033c067171a138c0338b8d09c2075a033c06703ea4d84747800501f6027c05b8af3025e05920a7c1df029e2e1424c818d971a1bd496f8e010f5610844038b7b273a4d3c579414f80ce053c0c687f1034e4f3419a8b6c834f0ebc0d387a70e76019c0fa83b1275e2dec1e68e01171a1bfc981953707fa1a0473641a780ce07d41c892df0dde2e342708b94831b019c0fa87ad0e820e4496f86ef171a2e5426e84e516fe564c579418383ca4fea0adc64f0c25052e5fd82d71495035624680d52955050e1518060823f002422481be817b050c9e885d900c20024a3380bd10c650fc9bf89670afe08d4142814b023e2c6c0698023112e0a5208fc0bd287e01849e8857f02960aac00492d527ee218c06d80dd0da2176446180d3093602fc08f82c0817b00240a182ad01a64f8c05e815b000e067c2809253219e3dcc88f922524a2151c0198f6115b5056e05e93e327a24f642aa8e48817b4f8c03092d527ee1b440a185d911864f4400480bd27b254943e981d90092244c69c40bda7c6018436893d10bb2230c94b80d9000e0aac05e87d31025050e17e85530bb2230c9e880090cb50506348800c80c3050c004800501a6) (q (ReplayFast.packedGroup 6 0x15442f581990eba207402a92590062220a005c5eb0022001c05a800b1eee434c92c8045101200b43b083f70e4248fc078860a8017001c93485eb016a002c0088059010600b402483f7022e017c2488c310b4616a43b08f690e42003420a80791b75017e2a3800724d2004477c90c900be209a041c5eb016a001c005801100b20e9402283ff21aa11744c981a30b4605bc8454055a57e06f48a240458bd602440048083000e002c02295770896112402a40458012024400383a5008a020c0088139014a55dc83540a58aa254443ae881d15be18742e04091816a002404183a5000e002c31d8f79014e0114317844924a6448c12c8adf08aa116406a924c81070e94003800b0022020c2f58581001202d47bc9259014e0114224912304b202cc24881390eb21d7428d85a70b4a1d9440e830928b217048ec86ab0121020e01285eb074a001c022862f0aa20e94008803919e64af422a84570eba20741848083257254a444180d52495020e8ea86e32676474a031c61d1359002e003800a80b301642f5400b80c601241d2800b0bd5018ea0b85eb00121764069800d000a03040f88de706c609d41418063141a2e445b881f926261e8c3ca93f127762bc426c8b8680c70d8ca83400b800e0164a0a92d527b61c0401680b5001201143178063001a0f2400880e725fa02940418cf3074e20d4ab490d30f62095c1a8942913261c6c3ed90cd090e14740058438810700b405a8455108e235c9f180f280c702940168f771df23de44c88cf32aee16a422b8edf1ed211b47b840458d02164437e8009253207c41ff81351c91004600880451fc100467618011000e3e8404180a9199e00440038fa10aa2018a054c01108ba0c247cc40839fbe00441d28007014a3e840418fc2808b3f6c00883a5006256ba008cfdb008a004401880b6808b3f2424580118022001c7d040119fc200440a48fdc80233f247f0854f042e081c0249379154a3f7c34080290ac200441fb80451fa500460508f991fc20524024864d0eb2153c3af881502023f7c0088fbd020e3a84a9686a70642527ca5681eb046e1aa4054874a802301240508f990c9a1d643ed8fc90282153c3af881501ee3f640a48fdd1fbe0adc7e194b3001e52ac00980110aaa1eec4358155096a1844a6d8fa7099a13041a582f504260a9c035415587ee3f4a0a4c0a11f323f247ef80490c9a0fdc7e9875d103a52720a0c4731f9102de18580b682771a2c0e9412d80124dba02cc00900b103ee2a7815e817702ec07d412b874a0282064c9bd019102ee05d80d3010101b6036812304c62af2091c99f1ead023604680a680db01b485c410f874a39b2085c48501a103ce911845724550366003819e81af50fc6dd40b983b651f2050c02d00920c24050847b1b1e4de41fe80b7801a17ac1558068814311fc4bf89290906363c92990cf24a21ab44d6407789b652ca038c55527b100a62aa802880c70664006405f81ce0032024c04906120124016827d00be042c17d80b50aaa11bc09d405f800e156a024c0070091016e2a592bc8093016c12a802d0ab6049c2aa85750091016e016800700b6003413182550ab6049c76f80b526623de418e832b10121f84798405b801a095402d90d1024e065405c405b8b02156a02acedf1fe609647ff402d805a4802024c59b27a200a2016c05b00920ef402a802d01ae12348ff805f12ce50fc18e8063216a155c13693d1030d018e903800d00923d4c016803304c6153c10e87590202012c90385f52336043c171405f8092016c02a802d27c6068202ac05b055a0124016857301b2003412a80091ea609c405a826f216a481c97e910b287e066402a87590eca1f6c11d831d00be121c1df82c91742006c031828324021a04246830323fe0bd48cd94a708aa116c187904680bf016c016826f009250fc0c2405b800e42d4016858100920ebc079800d016a4bf402d8255001209bc7a9910b03321d643b292010d02415c1ec86f30f7e20ec05686690c8a516202dc05b000e00b405a80491ea6112427d9207240a0ebc07992010342160403883d9016e284c3e086ad0dde1e4a02dc007216a003401680b525fa01247a981990ec21c64224910b00aa13ec2c083af00ee48041ec81a10d021ef43df81390f9a2014238805f12f62a52016c5eb0246028490180d900b6088c006805b04aa3f2415690b5005a1d743be82db01ce3d4a091c0d902460a748e0829b216a02841419203001a016c12a92050a7e0ab47a981990eba1df416d807115860d941b38a8509da2b9a091c0490592028202dc05b0019028609180a1067e0122091c12d01430124224804d83c6019a024c00d009a012490185eb00b7019c1348f52809339247a98681016a4bf4903804d009203640068007067642d418e826303321d643b2810100b64ec4095832b208e466c462823108ce048a026c0d90446012406c804d013e16ea026c255240a42d42a5800d1ea600cc10e87590eca39b48f380d91f92028414e9139009a09bc88540a184aa481485a854b001a3d4c019821d0eb21d947368009009203cc06c91c1054615ac13780b500b6481c18e86ad02fa0a5c45583390142277a024c007009104b611180d88093012485a82ad04aa479c00692050a963d4c0cc87590eca3dbc1e7910b04de480a024c0d9025a411c0248f53240a) (ReplayFast.packedGroup 6 0x1341bd80ab11ce238c049864b00a5024e051800506f202b2029c0a3000a0dbc049404d85ae028c002837906f606e40518005021a25ec09380cb0ba2014c2c08379015a0dbc049817106f602ac34581ef009204e4379836301e206f4343837d0f4e1eac3d180f302da20dc6c980c7270a051c320804d10de1284224857504a1028e16c82d3000a0dec1b7837906c601240a4813502f202dc85187ab0f4a201c412813b011e136c4a880a2818f1a2c3ca837505624fc2056caed05ae059a055cb6b05ae02aa049cb5d05ae057a026c5cb02e50126056810d000a05d400280930092001c408404981a202b402480c7066a013438540d181ee031c02480ad01a2001c036806681a302b40698049018e03dc06884850cfe024c07b80c7009202b400283ff05f212fc07e85e326fe079c16a82830d4103f6434841a81a7024c1ac8004812703dc04980fd015a001c0028667066a031c02480d3016a3c2a07ec0c70092001414e82c91c91034e0ec903d2986042a049c007000a199c19a80f7018e012405683630fea1bdc31b8683112212543a2885d0d1e0764069817f01264d9207bc0c7009202b400a8007062203dc06894d7038606b4131806681ef001c0248005015a0c2433380c708aa139c3fa894281a749cc2b9943f10a5031e05680670d0201240f1833524e639b2024c33501a6155402480ad121d012605680d30aaa2994069867f015a0ab41d28007018e068405a945f059e073c28a818311da012405088ff021208743ac92251aa2447a069c0d3018e37fa069c0c7000a001c05681990cf61984130876d11de153c06983fd1f1e0fdc02d875d295e207403392bf00ea3db2069c309135d031e056843d009b49cc0264035806a00b2056c6fd00164b542f59299018e02b416982d9026a045c210812b09c6136c06981490d0e0672056c00b0dfa4a642f581a709b6138c06392d5015a06d40ee80ab0d0e059a056c6fd05ae02a6005842325aa4a645af409382420342020c02f04d20102004c30d00120c2406040098d0200240d8804308ee12cc44a870105a2002411881d080b303dc04980a9027a0d8c3ea883f01fa1e9c39d814d03ea1bcc056806302d216042c483cf07ae02aca8380590e025124096811f1ada04d209ec09306c61eb407e80f681630b0c3f94051827a0144058414b963e2a14a4c8b428177458c4528d9c808b02ec022405d8176017202bc0bb0295008e0118056826702ec09940178046005a0b5c0bb02d5028e05d80a283bb02ec0f441538176054a0edc0bb1cad014e05d805283af02ec3f441d38176260a082c0230209071605d88fc822302ec08841c1817622aa0dfc02310fd06f605d89c68377008c44b41b98176265a0dac0bb131106ce01188f88357008c2bb41a7817614020cdc0230335068e05d87c8833f02ecac1419d81761c320ccc0bb0fc9043605d810c832b02ec4f8418f817622820c6c0bb14cd062e05d8baa830f02ec82b41838176489a0c0c0bb18b905f605d89e282f302ec514402b804600aa0b9c0bb141505be05d8a0082db02ec5014167817627a20b2c0bb1495058e05d8a4882bf02ec5024155804614ea0a4c0bb13d9050605d8a14826b02ec51a412b817628ba093c0bb140d047e05d8a58822f02ec51541038176295207bc0bb13cd03ce05d8a0881e302ec4e840d38176275205bc0bb146502ce05d89e0815702ec50940a981762912049c0bb14f1024605d89f8811702ec53a408381762902031c0bb14ed017e05d8a3080b302ec5394055817629a2011c0bb004501164f1812f13f100be01780071de100be022802f1e7a02d47a69577011633cc22b86e31e8e009c7a2402f9e96011405a8f4d0a96015404588091cde00ba02ac04526f23d1a022c04507fa28fa022cf330bd601a478d4041a3c2001c020827300a901062f58045008217ac7a48007215a456c040837f24d616a41fc91d080ab17ac022c067000e42b4373915a808328f47a4403593ca115c22e90648017001c020803500920e9400585eb00b20094a3386d10556049c151803f0aea4ec4126811f00360cac4ae81d91566115423b8cf310c100fe1f480bc8073034c01180ab0b1900d601c85eb016a00b401a8adf08aa17ac022802513de00fcabb89e50126029a01fc0250bd600b4022803515be27bc340813920d6018c31d4035806a001c8694035808200b4022805500be020c35689b1007e00d476f40838016001c854405f800e435202ac02d008a001c4b88ff2808b002c02c81b500aa04ac2f5804500624bf4012802d061a002c02f8823103e1d8c40a8b1d2152435423b86ad149e20d404990cc80bf002c4d585c107f6060202ac0250bd60114018812b005a0c34869925908ee2b7ca9484570126492a022c12b110604ac01683fb061a48ec4d588230ec62c74ab4403987fa00e2020c0b50bd500e602c80070556002e005803900b2002c006829d00be154402081990eb21d74943881d07f615441d2802500aa54a444381028083017c020800b00b20a74041403987fa00b2005c05f001617ac00880b5008a00e4084802d00920c2410e906b0eba207495f83f720b9017e005800706123fca005c12500b20094005829f053a23fc00683fd07f600b402f90d32192422c3b782ad15c2112441a405f805a55dc02f80839eee2684789405f805a)))) (q (q (ReplayFast.packedGroup 6 0xe608d81190142026c319810b2a89005e30e8687068d0036006801714fa0ff401f800700723ae400c8e0b07ee3c8201fc01714fa00fc1da801714fa0ff400683d71f6a006401c8e0b012900fe4fd8017801a03fc006801701e604d4340803f07ee04a200bc019016a00340928017026a1a0408e8047127602ac06a88a500dd02ae25087ce808f04740a7804708e652ca023c013008e0eac09c83cd13ee02aa09cd0951f5a382c1fb916c824b003407fca39118e053c51c800d118e0ce4092403f801a006453e8a3912760e6c00b854b01c21d643ed803e81773cb476992b11e3900fe0188681012655ac01f84b108aa0f4c243848d14d602ec07f40098012052a09ac00904550116004804480af002402b406f801201ba099c009026501a60048068825b0024555412b80122ec2094c00902ad049e0048152824b002421e41218012075a08fc00903a504760048302823700240e041198012324208bc00911e502b600480ac822b00245f1411380120652088c009031d0436004818a821700243fa410980123682081c0091a4103f6004818681ef002409440f38012060a078c0090301037e004817c81b700240b240d980122aea068c0090205024600480908183002456040bd80123082045c0090115020e004808280c70024031405f8012017a059c009183502be0048b18815300245f740a180122b9a04dc0091865025e0048c22812b0fdc8bd408d80120232049c00903410226004859e8103001c151402b815e00aa03bc06500cf002416c809080cb00240334027861a005c01380650eda09e423d83f910da02fc2908231077e4a24531804c80cb019418880a1074a009c18680171eea010c0d88b1101522b7a032c027002e01941eb83d104ca0ff4529806bab0a0fec7a840658622005c1fe8afd13760194356891c80cb0c3400b802707fa2bf42e088230ec626b43b889c8804f0c3400b800d004e00e684e83d71ddd005e003801726f2009c1cd4017800e005c04b8309007101760048acd0d0e2cb201cc009009e06c423b8007002e15ac151801526f208c474d956b0a22138401c8111266a0a0c3fa86e2807300240ed943f00720702027c009012500e6004818b0b02049434082fb030e1bac492818d062a05640ca81bb0c1e01ba00bc01708ee017200bc007061200249bc83ff0112001400a819f00720454166809d002d00e6004937907fe005401c8e9b026500e6089847726f20f9c254932b0ae6075468c809b26720694194851111ad009e01c806507fa009a01cc31100ca3cb41fe804f22d5009e0138f1d0072019610b8061812e01560048080807300cc00c83fb22be16a44c84027801a33cc22b893b14fa0f4c0138f2480333cac01c804f22d2463c9bc8018809f0f4c0064039801200948b48039232602d40038095213e463c0e381a0804b00948c9803980163caa012d18f001a1a040a788e922e900668c9800b87ae0032004c02500720cec0278007007200640048025001617ac36880c105ee291c45d84b112120134463404f863a001c01c801900120094195832d0bd604640608071016a0d8c184804f00c211242bc943700ca50a408d82c901b604fc0df8487035209d40058de707be13bc221876b10ce1154460834f00d601dc02a8a1b01d633cc75b4055a636058c0bd805480ef03b40dc931b00ea02ca035c03f07a6453408e916280c300e42f580710072006434e403f9e3a3bbc7938dc919e500e637e80390bd2315c0128019007e069c005403f80721b5c2ec80d103c500e662b83b7004a006400581a70bb21b5c34080d101b100663809299004a00642f581190e02002496a85ed009a175401488b911b224ea00cc77b0e020064007803f001600640078039079a0094024933522e1006626d800b00c200640c28077260d01862f293ef047900fe3a782bb1bfd00e601280491e4d00663808515039a133426d800912ea0db499a918d001e006403b88b8804715cc08c802280130ff42f580390d020464a33806b0da200fc003814329da002405a806112da009419d406b804a17ac01c8681067617ac01c8681004a02f406f83fb110e01aa06fc0250da2519c1f4804d02a102f636885eb00721a040128a470f9d00e601c80f101be02f472440df8bd64f4403840bd81e202f401c8025110e50dc1fc937f01be28e2078c039004a03c205ec039004a02f4078c44926e102f6a0b80bd0bd500e601c83fd1472009402690ef0009034e01783d3238500e62f580b50072164433780d30356066c0ae82ed02b62ae40ec40d380721bf42e780d2807300e42f58007004a046419d94670da202f40a181af29d900e62f580250e0214540e581cd0072046419d88f701a717ac003814325aa53b201cc7010a2a072c2f5800727a201840a185ed0ad6100c01c40d1804a1bf419a890c819706dc48a401187fa0042063c54d149d026e249809a816f237c0a740ad8092068a055c0470a3d010602088dc815300b436e833108ae23ea046c0630846317a029c08d00590136029804d012701242cf404d800a0134024800701520bec2b5801501261b4400481b31c92112453840a98152001405a8049009a001c15182ab29da25b419d40a980920462051cb1b2661024e002804d000e26ba029c5eb02190136051804d02de04340298b650e0202a2029c0a3000a) (ReplayFast.packedGroup 6 0x2b7c22a845d004a047401a80d5014d004612a800b042e02a412a800b067200441e98adf08aa047401a80d50895005e004830b04aa085c005805113b21d64080801b003e005c7ac8f1d1db23cbc01c8f5c803f095410b800b00a227643ac810100364844825919d242a00e48b2401784aa085c005805113b21d64080830b0012007c01d83630ec21c8402b826f00160ccc19c8217005a4b2403c801680af095410b800b00a227643ac81010616002400f803b0036459c4a780e7067a015429780628077002c00d82171f9a3f447d58fb9007309bca968133067a09d410b83ff005a4cac50d8062803f00241b1800b06660ce410b904d202a3e5c13784410266411404e8017806e01c2004c30b04aa085c005805113b21d743be83330b0209cc004801707aa024200bc581133a459416d82ad003d00261858255042e002c02889d90ec21edc01d8009002e0f442c080bb2aee04c200bc63b1da63ad405294ae801300ec10b858104e608bc185836304aa002c02889d90eba20743ac87db0202152c199833900363c7476c8f2f1eba01a4a9693dd047e106c1b792bf0072002413a801700c605ec230814503123dc201dc3d500160f5c0164025aaee0f4c92b4011801615a4826400b87fa00840058309042e0042005c3fd0042002c01d8ee7004a085c139822f06660ce402f83631f0a01549ee823f08e6002400b803880770ff402f825508621d64080800b042e0084139822f06660ce400d83630616003403493dd047e106c1b781db001200e413a803100ae005c234847302ee3dec7638f871e6a348c418819101c6053401d401783b601bc046812f068e005c04d405780ae3b7a005c3fd0016017e10b802100230044139400b8016009402a809927ba08fc20d836f009709d4018400b842e0084139800b002349ac02a400b8016008400d8217001a0fdc00880e708820f2c02591a680230954ac28fd48017002c03493dd047e106c1b782750062039c07680108097095418580210612085c7c783430ec21c8407d836307ae39bc0748a4d259236fc00180df00fa01ec079804b07ee4912025c75f102a1d6408085f70d8a36940a680e501f204bcb004005800a003200dc01b07fa085c17b801d8556015200dc05f05ee006c17e821705f6007403688b101c21d7c40a8255009e392402580bc80bf007400d825503c64bdc385401d8036095404980a30036085c12a805f003a530c33380ae803b085c00d835705ee010405c82fd09021ab417d88b101c21d7c40a80c704aa02cc13182651ef9006e032805501560bf410b88b101460074137833306720bec33394c315ae086c3b087b7014650fc156811d05ea006c99a8a8f010d02ae02a83330146085c33394c3003a09bc17e833905f6047417a943f00364cd4055800f006a2b7c01640aba87e085c055401d803a0192057c0050165007605182f7042e09cc17e82450abe02bc1768155003a0a344ad9402815f015410b82fb05fa028c120855f04e6090c12282f70ad6020421980b105de260412940a385ee085c17e82fb116203843af8815015e013405b8abd114e028c05ec019042e456404480650cc2141c50f40b7815e0134059405f8656017a059c09311464bdc02f40af86720ccc16e80af0b0202b400640af842e295a056c10d01fa044c3798b3c81530f4c10140a1812a02b204bcee72aee3e32048c12315bd023e1578048811b043408980fd0242046c48c8110806f0ffc15285b901ae00dc45c956a810f4e0c6988a9e80eb03f47af811280c7064c07a803080bf078c032405787e2275a024c049012e138403180b28093012402f84e3015d012605980570672012202fc0d900ea02a485187a70e76519402f407586660122031c05f01b213b4057816b09ce023a02bc0570282015cad181490d66012202bc0bd00ae058406c4057821a109c02484712a66200c1b1873b0f1e20dc077833301510126026800c806f12a4ab740318122036c3cb80628043015405a802100530ce40244021806e155407b8029011200c42c083fd01ea0d6420d8333004209d40068087113a230c07e811b00ae048403a8112810f0d8c2c080a1010e0d8c2c0808d038a471a050c08b011b00c473c403786de0082018c68100620ff41ac813505560dbc01484730966143c01b408781be26a40604075a7e21e6425c4031806204d40498681066600841b18071822a04b4aa2812a806f133401b405d857a0afc06280d0804f01540038309004e0aaa022c2d900c900aeab484ab15bd004e039807501bd003e00684e10056023402a800f07fa004c25384e3024e363c0ed805d054a108c13a828301b6024402283688027004c043800e80271384015808d01e2015400783fd0942049c6c7861d054a0aac143807104e602dc2aa94b3020604744618105002627da038d43700e20c2c130402b801e0fdc944400f80aa033405082c9286e0a141418287215e4cd4007801b09121444266802a8143033426d8e6d0062029c270808d024e187419c80a0819b138406e945f10c6509c250848d01fe03ac076806f019a1acc085830b005d03364fe8abf0a22033207fc40104aa0ab428182db08521dfc3ec404980920032079c1ed03d6037a055c0f3005a014c56f88348143517c078409b87b6330a04ac58900c9011e7368031111500fe92b845d20d1)) (q (ReplayFast.packedGroup 5 0x14000801b042e002400582ab017e003c0268263010a0044017400f801e085c00582ab07fa009c51c400f842e002c15580bf0012000400d81d9016a0104007804d010a004603b804506ca036a007c0090036002c0ec80b5042e033c0f180b90002003c19e866708922ab401e810700b61d6408082e50a3a2642007c00b042e002400d81d9016a01040f18081055602fc2b5843302160004004801b0016076405a821703c6020413a82ab017e138431b863d0c6221e408b87a30ef20924117804908920af402e80c30839002e1b180090002085c1bc836f06f60034033811f008a07bc98980db00621eac0b882750e9a106c04f8197007a268402780b880130004032400380260192000c2550002002456f84550006006402a86b3001602d44758097002a535a005c0090002000c7c483d11eed000e000825515be1154004800b06720f541e99255016a047400c80030ea228dc00a934309b2535a001c11d08aa009c01a925901aa55dc44f400180160024000802711050006005800f005a006c05a81d906c6002c0048f5b04de444c10b800100320ccc19c83cd23de01c414e91410592023a000c0090032002c7ad8fcf01ce00cc12a82190ec21c843ac8101003646841998339042e10543058003000214bc03e807f00f647ec079800f016a09bc90d91130196369419e831f26560724155823f0f364fc402c400f801600247ad803304aa08643ae877d00220062004c25500120c44007801d002e010c0d8802715be1154a6b89f2803b0024007800b004e3d5a007c0090622005c0d88043001e0954005821715be0f4c22a94d7004e00aa00bc21700c20022007c255006627643ae881d00120c44184800b004e00b406992b92429002600b8255042e002c02889d90ec21edc004800f016a0ce456f8455050239b42f28459095e12347b883d11ef9003e00583330672095400d81d915be115409184b309c202ec02a8379011a003c20740098016005c004825500d5005e00b8339004a007405a83d3003e41a200ec00b0672095400d81d9003a2b7c1e9845513de00d4029811d01a900961ea8016803f095456f83d3021e116492782a92491007612a830b07aa2b7c1e9803e802f006c00b80b503b20d8c10b800b06660ce4016800d01da037c0459545010500460058255042e004200bc255042e002c02889d90eba1df40058255042e0034008ce6d005a0cfc07687388013002410b801c80130c2c005833904aa005c0048011012255dc56f8455157e04dc25740119dc62b7c22a8abf095e123422540098616095400b800b00120f4c4f78ade80130c2c004801700220954005833907a6) (q (ReplayFast.packedGroup 3 0x2a001c0030011000611180050042000401380128003088c01480050042003408480230001003600680050042004a006c029000a04740108581002a09bc199800d0022006c0ec82dd005a006400b88db05e9006e0148363017e0a740ed802b00350056002802104de0a941ff809d006d00161998273001a005400f83fd02ea00945368359000a00640254005803a03b40758004805b0ab4056402b855a01d2000c001008d009615680c8803f00043b6401d8002552a00dc2c9009100663198048802f50fc0244015800209e2009c0012ad100460008834801f000484e400b80023bba004c0011df9001675b80018002) (ReplayFast.packedGroup 1 0x1540038005000200a40448002800b00040508029000202240028007001d001600380290002019404a808b00e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33524 : (runProg 6 (evenMask 217) (s33524,get4 s33524 0) p33524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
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
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h36 h44 h56 h68 h76 h88 h90 h92 h100 h102 h104 h110 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u32 Z1606 32)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s33524 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R Z7066 u118 118),(R u1 Z4 1)⟩,⟨(R u79 Z788 79),Z4769,(R (R Z7749 u44 44) u104 104),(R u79 Z788 79)⟩,⟨Z1977,Z5481,Z1977,Z1977⟩,⟨(R u113 Z2940 113),(R Z6442 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4020,Z7180,(R u1 Z201 1)⟩,⟨(R Z1048 u22 22),(R Z4916 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u110 Z2181 110),(R Z5863 u56 56),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u92 Z3117 92),(R Z6643 u104 104),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R Z4282 u22 22),Z7331,(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R u90 Z1322 90),(R Z5081 u22 22),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6064,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3298 127),(R Z6763 u68 68),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4652,(R (R Z7549 u88 88) u104 104),(R u79 Z648 79)⟩,⟨(R Z1550 u96 96),Z5296,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2647,(R Z6226 u118 118),Z2647,Z2647⟩,⟨Z3553,(R Z6873 u68 68),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3816,(R (R Z7093 u88 88) u118 118),(R u65 Z28 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4795 u22 22),Z7775,(R (R Z889 u22 22) u26 26)⟩,⟨(R u36 Z2035 36),(R Z5506 u56 56),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2982,(R Z6543 u104 104),Z2982,Z2982⟩⟩,⟨⟨Z249,(R (R Z4060 u22 22) u76 76),(R Z7214 u88 88),Z249⟩,⟨(R Z1123 u88 88),(R (R Z4944 u22 22) u76 76),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2269,(R Z5935 u44 44),Z2269,Z2269⟩,⟨Z3175,(R (R Z6684 u44 44) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z452 65),(R Z4310 u22 22),(R (R Z7381 u104 104) u118 118),(R u65 Z452 65)⟩,⟨Z1356,Z5126,Z1356,Z1356⟩,⟨(R u113 Z2525 113),Z6110,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3378,(R (R Z6798 u68 68) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R Z697 u46 46),Z4690,(R Z7595 u118 118),(R Z697 u46 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5321 u22 22),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2699 u100 100),Z6292,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3613,(R Z6910 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R Z7126 u118 118),(R u1 Z45 1)⟩,⟨Z948,(R Z4835 u56 56),(R Z7802 u104 104),Z948⟩,⟨Z2112,(R Z5702 u56 56),Z2112,Z2112⟩,⟨Z3018,Z6568,Z3018,Z3018⟩⟩,⟨⟨Z294,Z4130,(R Z7258 u104 104),Z294⟩,⟨(R Z1154 u31 31),(R (R Z4988 u56 56) u76 76),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u110 Z2327 110),(R Z5992 u68 68),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3235 63),(R Z6723 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u90 Z504 90),Z4422,(R Z7451 u118 118),(R u90 Z504 90)⟩,⟨Z1457,Z5189,Z1457,Z1457⟩,⟨(R u49 Z2543 49),Z6147,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3439,(R Z6831 u68 68),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z732 15),Z4718,(R Z7690 u104 104),(R u15 Z732 15)⟩,⟨(R Z1815 u100 100),(R Z5390 u22 22),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z6350 u88 88),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3660,Z6970,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3946,Z7149,(R u65 Z128 65)⟩,⟨Z980,Z4887,(R Z7847 u44 44),Z980⟩,⟨(R u110 Z2163 110),Z5838,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3071,(R Z6610 u44 44),Z3071,Z3071⟩⟩,⟨⟨Z353,(R Z4192 u22 22),Z7291,Z353⟩,⟨(R Z1257 u26 26),(R (R Z5051 u56 56) u76 76),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u110 (R u102 Z2388 102) 110),(R Z6019 u68 68),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨(R u127 Z3259 127),(R Z6742 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z586 u28 28),Z4500,(R (R Z7524 u88 88) u104 104),(R Z586 u28 28)⟩,⟨Z1499,Z5215,Z1499,Z1499⟩,⟨Z2594,Z6195,Z2594,Z2594⟩,⟨Z3495,(R (R Z6851 u44 44) u68 68),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z753 79),(R Z4747 u76 76),(R Z7730 u118 118),(R u79 Z753 79)⟩,⟨(R Z1892 u38 38),(R Z5414 u22 22),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2850 127),(R (R Z6384 u44 44) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3704,(R Z7021 u104 104),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3763,Z7072,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4777,(R Z7754 u44 44),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1993,Z5488,Z1993,Z1993⟩,⟨(R u113 Z2952 113),Z6496,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z212 1),Z4030,Z7192,(R u1 Z212 1)⟩,⟨Z1058,(R Z4920 u76 76),Z1058,Z1058⟩,⟨(R Z2212 u44 44),(R Z5867 u56 56),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3127 63),(R Z6651 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4294 u22 22),Z7354,(R u1 Z415 1)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R (R Z5085 u22 22) u56 56),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z6076 u104 104),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3320,(R Z6770 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z659 79),Z4660,(R (R Z7555 u88 88) u118 118),(R u79 Z659 79)⟩,⟨(R u32 (R (R Z1627 u28 28) u31 31) 32),(R Z5304 u56 56),(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u32 (R (R Z1627 u28 28) u31 31) 32)⟩,⟨(R u36 Z2667 36),Z6232,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3560,(R (R Z6881 u68 68) u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3842,Z7099,(R u65 Z32 65)⟩,⟨(R u90 Z905 90),Z4801,(R (R Z7780 u104 104) u118 118),(R u90 Z905 90)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5640 u56 56),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R Z2990 u26 26),Z6548,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4074 u76 76),(R Z7241 u104 104),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1127 u118 118),(R (R Z4948 u22 22) u76 76),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2289 u100 100),(R Z5960 u68 68),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3188,(R Z6702 u118 118),Z3188,Z3188⟩⟩,⟨⟨Z463,Z4338,(R Z7400 u88 88),Z463⟩,⟨(R (R Z1366 u28 28) u31 31),Z5167,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u113 Z2529 113),Z6118,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3395,(R (R Z6803 u68 68) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u110 Z707 110),(R Z4697 u56 56),Z7611,(R u110 Z707 110)⟩,⟨(R u102 Z1755 102),(R Z5326 u22 22),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2706 49),Z6310,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3617,(R Z6948 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,Z7131,(R u65 Z69 65)⟩,⟨Z961,Z4845,(R Z7820 u104 104),Z961⟩,⟨Z2125,Z5819,Z2125,Z2125⟩,⟨(R u63 Z3025 63),(R Z6576 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z314 15),Z4144,(R Z7265 u104 104),(R u15 Z314 15)⟩,⟨(R Z1176 u88 88),(R Z5031 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2347,(R Z5998 u68 68),Z2347,Z2347⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6728 u68 68),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4450,(R (R Z7472 u104 104) u118 118),(R u15 Z513 15)⟩,⟨(R Z1471 u31 31),(R Z5195 u22 22),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2547 49),Z6159,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,(R Z6836 u68 68),Z3452,Z3452⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4728 u56 56),(R Z7698 u104 104),(R (R u15 Z741 15) u31 31)⟩,⟨(R u36 Z1822 36),(R Z5395 u22 22),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2820 63),(R Z6363 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3668,(R Z6994 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z146,Z3978,(R Z7155 u104 104),Z146⟩,⟨Z989,Z4894,Z989,Z989⟩,⟨(R u110 Z2167 110),(R Z5844 u56 56),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6622 u118 118),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨Z366,Z4202,Z7299,Z366⟩,⟨(R u90 Z1265 90),(R Z5056 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u110 (R u102 Z2392 102) 110),(R Z6027 u68 68),(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨Z3264,(R Z6747 u68 68),Z3264,Z3264⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4512,(R (R Z7529 u88 88) u118 118),(R (R Z590 u28 28) u44 44)⟩,⟨Z1510,Z5220,Z1510,Z1510⟩,⟨(R u49 Z2607 49),Z6202,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3501,(R (R Z6856 u68 68) u104 104),Z3501,Z3501⟩⟩,⟨⟨Z758,Z4751,Z7735,Z758⟩,⟨Z1897,Z5431,Z1897,Z1897⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z6396 u88 88) u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3718,(R Z7034 u118 118),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3771,(R Z7082 u88 88),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4782,(R Z7760 u44 44),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2015,Z5492,Z2015,Z2015⟩,⟨(R u113 Z2958 113),(R Z6514 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4040 u56 56),(R Z7204 u88 88),(R u65 Z226 65)⟩,⟨Z1071,(R Z4929 u76 76),Z1071,Z1071⟩,⟨Z2223,(R Z5872 u56 56),Z2223,Z2223⟩,⟨(R u127 Z3152 127),Z6663,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4300 u22 22),Z7359,(R u65 Z434 65)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5090,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u110 Z2493 110),Z6091,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3325,(R (R Z6779 u68 68) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z676,Z4668,(R (R Z7560 u44 44) u88 88),Z676⟩,⟨(R u32 (R (R Z1631 u28 28) u31 31) 32),Z5309,(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u32 (R (R Z1631 u28 28) u31 31) 32)⟩,⟨Z2684,Z6250,Z2684,Z2684⟩,⟨Z3578,(R Z6887 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,Z7104,(R u1 Z37 1)⟩,⟨Z922,(R Z4810 u56 56),(R Z7788 u44 44),Z922⟩,⟨Z2095,(R Z5647 u56 56),Z2095,Z2095⟩,⟨(R u90 Z2998 90),Z6558,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4106 u76 76),Z7248,(R u102 Z277 102)⟩,⟨Z1133,(R Z4953 u76 76),Z1133,Z1133⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5966 u68 68),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R Z3200 u46 46),Z6708,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z474,(R Z4358 u56 56),Z7412,Z474⟩,⟨Z1393,Z5177,Z1393,Z1393⟩,⟨(R u113 Z2533 113),Z6134,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3417,(R (R Z6811 u68 68) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u110 Z715 110),Z4701,(R (R Z7616 u104 104) u118 118),(R u110 Z715 110)⟩,⟨(R u36 Z1770 36),(R (R Z5349 u22 22) u56 56),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2738 113),(R Z6322 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3632,(R (R Z6952 u88 88) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z7136,Z88⟩,⟨Z967,Z4878,(R (R (R Z7825 u44 44) u104 104) u118 118),Z967⟩,⟨Z2134,Z5828,Z2134,Z2134⟩,⟨(R u127 Z3049 127),Z6591,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4168,(R Z7275 u104 104),(R u79 Z334 79)⟩,⟨Z1181,(R Z5037 u76 76),Z1181,Z1181⟩,⟨(R u110 Z2378 110),(R (R Z6003 u68 68) u104 104),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3251 127),(R Z6733 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4458 u56 56),(R (R Z7496 u44 44) u88 88),(R u15 Z531 15)⟩,⟨Z1482,(R Z5202 u22 22),Z1482,Z1482⟩,⟨(R u49 Z2551 49),Z6166,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,(R Z6840 u68 68),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z745 79),(R Z4734 u76 76),Z7709,(R u79 Z745 79)⟩,⟨(R u36 Z1830 36),(R Z5401 u22 22),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u63 Z2826 63),(R Z6370 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3684,Z7000,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z3988 u22 22),(R (R Z7165 u44 44) u118 118),(R u36 Z159 36)⟩,⟨(R u92 Z1011 92),Z4899,(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2172,(R Z5851 u56 56),Z2172,Z2172⟩,⟨Z3108,Z6627,Z3108,Z3108⟩⟩,⟨⟨Z375,Z4238,(R (R Z7313 u88 88) u104 104),Z375⟩,⟨Z1273,Z5069,Z1273,Z1273⟩,⟨Z2401,Z6034,Z2401,Z2401⟩,⟨(R u63 Z3270 63),(R Z6753 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4632,(R (R Z7534 u44 44) u88 88),(R u15 Z621 15)⟩,⟨(R u90 Z1532 90),Z5254,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2622 113),(R Z6208 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3521,(R (R Z6863 u68 68) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z762 15),Z4756,Z7740,(R u15 Z762 15)⟩,⟨(R u102 Z1905 102),Z5441,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R Z6422 u104 104),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩,⟨Z3724,Z7043,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R (R Z7088 u88 88) u104 104),(R u65 Z24 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4787 u22 22),Z7767,(R (R Z885 u22 22) u26 26)⟩,⟨(R Z2025 u104 104),Z5501,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2971,Z6536,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z237 65),Z4048,(R Z7209 u88 88),(R u65 Z237 65)⟩,⟨Z1107,(R Z4935 u76 76),Z1107,Z1107⟩,⟨Z2237,(R Z5899 u88 88),Z2237,Z2237⟩,⟨(R u127 Z3163 127),(R Z6679 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4304 u22 22) u56 56),Z7371,(R u65 Z446 65)⟩,⟨(R u90 Z1334 90),(R Z5099 u56 56),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u49 Z2511 49),Z6099,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3357,(R (R Z6793 u68 68) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R Z693 u46 46),Z4680,Z7585,(R Z693 u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5314 u22 22),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2695,Z6262,Z2695,Z2695⟩,⟨Z3593,(R Z6894 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,Z7120,(R u1 Z41 1)⟩,⟨Z937,Z4830,Z7795,Z937⟩,⟨Z2107,Z5692,Z2107,Z2107⟩,⟨(R u90 Z3006 90),(R Z6563 u118 118),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4120 u76 76),(R Z7252 u44 44),(R u102 Z288 102)⟩,⟨Z1142,(R Z4962 u76 76),Z1142,Z1142⟩,⟨(R Z2316 u46 46),(R Z5978 u68 68),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u110 Z3222 110),(R (R Z6717 u68 68) u88 88),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u90 Z491 90),Z4363,(R Z7446 u104 104),(R u90 Z491 90)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z5184 u56 56),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u113 Z2538 113),(R Z6142 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3433,(R (R Z6816 u68 68) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z727 15),(R Z4710 u56 56),(R Z7626 u44 44),(R u15 Z727 15)⟩,⟨Z1809,(R Z5359 u22 22),Z1809,Z1809⟩,⟨(R u113 Z2745 113),(R Z6331 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3641,Z6961,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3902,(R Z7143 u118 118),(R u1 Z100 1)⟩,⟨Z973,Z4882,(R (R Z7832 u104 104) u118 118),Z973⟩,⟨Z2145,Z5833,Z2145,Z2145⟩,⟨(R u127 Z3061 127),(R Z6602 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4184,(R Z7284 u44 44),(R u79 Z343 79)⟩,⟨(R u32 Z1199 32),(R Z5047 u76 76),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u110 (R u102 Z2383 102) 110),(R (R Z6010 u44 44) u68 68),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u127 Z3255 127),(R Z6738 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4484,(R (R Z7517 u44 44) u88 88),(R u79 Z556 79)⟩,⟨Z1494,(R Z5206 u22 22),Z1494,Z1494⟩,⟨(R u113 Z2575 113),(R Z6178 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3488,(R Z6845 u68 68),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z749 79),(R Z4739 u76 76),(R Z7717 u104 104),(R u79 Z749 79)⟩,⟨(R (R u36 Z1839 36) u44 44),(R (R Z5409 u22 22) u56 56),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R u127 Z2841 127),(R (R Z6376 u88 88) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3696,(R Z7016 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z194,Z4000,(R Z7172 u118 118),Z194⟩,⟨Z1038,Z4903,Z1038,Z1038⟩,⟨Z2176,Z5856,Z2176,Z2176⟩,⟨(R u92 Z3112 92),(R Z6632 u104 104),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4262 u22 22),(R Z7319 u88 88),(R (R Z401 u68 68) u104 104)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R Z5073 u22 22),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6050,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),(R (R Z6757 u68 68) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4640 u56 56),(R (R Z7541 u44 44) u88 88),(R u15 Z633 15)⟩,⟨(R u90 Z1543 90),Z5288,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2633 113),(R Z6216 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3536,(R (R Z6868 u68 68) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4765 u56 56),Z7745,(R u32 (R u15 Z766 15) 32)⟩,⟨(R u102 Z1957 102),Z5450,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2926 49),(R Z6431 u44 44),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3739,(R Z7054 u88 88),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,Z7067,(R u1 Z5 1)⟩,⟨(R u79 Z793 79),Z4771,(R Z7751 u104 104),(R u79 Z793 79)⟩,⟨Z1978,Z5484,Z1978,Z1978⟩,⟨(R u113 Z2943 113),Z6446,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4022,(R Z7181 u104 104),(R u1 Z206 1)⟩,⟨Z1051,(R Z4917 u76 76),Z1051,Z1051⟩,⟨Z2182,Z5864,Z2182,Z2182⟩,⟨Z3118,(R (R Z6646 u104 104) u118 118),Z3118,Z3118⟩⟩,⟨⟨Z406,(R Z4286 u22 22),Z7343,Z406⟩,⟨(R u90 Z1323 90),(R Z5082 u22 22),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2454,Z6068,Z2454,Z2454⟩,⟨(R Z3316 u96 96),(R (R Z6765 u68 68) u88 88),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z656 79),Z4654,(R (R (R Z7550 u88 88) u104 104) u118 118),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5297,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2655 36),(R Z6227 u118 118),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3555,(R (R Z6875 u44 44) u68 68),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3817,(R Z7094 u88 88),(R u65 Z29 65)⟩,⟨(R u90 Z901 90),(R (R Z4796 u22 22) u56 56),(R Z7776 u104 104),(R u90 Z901 90)⟩,⟨(R u36 Z2037 36),(R Z5507 u56 56),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2987 u26 26),(R Z6544 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z258,(R Z4061 u76 76),(R Z7220 u104 104),Z258⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z4945 u22 22) u76 76),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2271,Z5943,Z2271,Z2271⟩,⟨Z3177,(R Z6686 u44 44),Z3177,Z3177⟩⟩,⟨⟨Z455,(R Z4311 u22 22),(R Z7382 u104 104),Z455⟩,⟨Z1357,Z5131,Z1357,Z1357⟩,⟨(R u113 Z2526 113),Z6112,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,(R (R (R Z6799 u68 68) u88 88) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z702,Z4692,Z7596,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5323 u22 22),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,(R Z6294 u88 88),Z2700,Z2700⟩,⟨Z3614,(R Z6912 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,Z7128,(R u65 Z66 65)⟩,⟨Z949,Z4836,(R (R Z7810 u44 44) u118 118),Z949⟩,⟨Z2113,Z5704,Z2113,Z2113⟩,⟨(R u63 Z3019 63),Z6570,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z300,Z4138,(R Z7260 u44 44),Z300⟩,⟨Z1167,(R (R Z4999 u56 56) u76 76),Z1167,Z1167⟩,⟨(R u110 Z2328 110),(R Z5994 u68 68),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3237 63),(R (R Z6724 u68 68) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4438,(R Z7456 u44 44),(R u90 Z505 90)⟩,⟨Z1464,(R Z5190 u56 56),Z1464,Z1464⟩,⟨(R u49 Z2544 49),(R Z6150 u44 44),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3445,(R (R Z6832 u68 68) u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u15 Z734 15),Z4720,(R Z7692 u44 44),(R u15 Z734 15)⟩,⟨Z1817,(R Z5392 u22 22),Z1817,Z1817⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6358 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3661,(R Z6985 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3970,Z7151,(R u65 Z129 65)⟩,⟨Z982,Z4888,(R (R Z7848 u44 44) u118 118),Z982⟩,⟨Z2164,Z5839,Z2164,Z2164⟩,⟨(R Z3092 u44 44),(R Z6611 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z356,Z4193,(R Z7292 u118 118),Z356⟩,⟨(R Z1259 u26 26),(R Z5052 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u110 (R u102 Z2389 102) 110),(R (R Z6023 u68 68) u118 118),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨(R u127 Z3260 127),(R (R Z6743 u44 44) u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4502 u56 56),(R Z7525 u88 88),(R Z587 u44 44)⟩,⟨Z1500,Z5216,Z1500,Z1500⟩,⟨(R u49 Z2595 49),Z6196,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3496,(R Z6853 u68 68),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4748 u56 56) u76 76),Z7731,(R u79 Z754 79)⟩,⟨(R Z1893 u38 38),(R (R Z5415 u22 22) u56 56),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2852 127),(R Z6390 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3706,(R Z7028 u44 44),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3764,Z7074,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4778,Z7756,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1999,Z5489,Z1999,Z1999⟩,⟨(R u113 Z2953 113),Z6502,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4034,(R Z7195 u104 104),(R u1 Z213 1)⟩,⟨Z1063,(R (R Z4921 u22 22) u76 76),Z1063,Z1063⟩,⟨(R Z2214 u44 44),Z5868,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3128 63),(R Z6654 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4297 u22 22),(R Z7355 u104 104),(R u1 Z423 1)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z5086 u22 22),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R Z2478 u46 46),Z6079,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3321,(R (R Z6772 u68 68) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z660 79),(R Z4661 u56 56),(R Z7556 u88 88),(R u79 Z660 79)⟩,⟨(R u32 (R (R Z1628 u28 28) u31 31) 32),Z5305,(R u32 (R (R Z1628 u28 28) u31 31) 32),(R u32 (R (R Z1628 u28 28) u31 31) 32)⟩,⟨(R Z2669 u56 56),Z6234,(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3561,(R Z6882 u68 68),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3845,(R Z7100 u104 104),(R u65 Z34 65)⟩,⟨(R u90 Z908 90),Z4805,(R Z7781 u104 104),(R u90 Z908 90)⟩,⟨Z2083,Z5643,Z2083,Z2083⟩,⟨(R Z2991 u26 26),(R Z6550 u44 44),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4090 u76 76),(R Z7243 u44 44),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R (R Z4949 u22 22) u56 56) u76 76),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5962 u68 68),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3192,(R Z6703 u118 118),Z3192,Z3192⟩⟩,⟨⟨Z466,Z4344,(R Z7401 u88 88),Z466⟩,⟨(R u92 Z1369 92),Z5168,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u113 Z2530 113),Z6130,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,(R (R (R Z6804 u68 68) u88 88) u118 118),Z3397,Z3397⟩⟩,⟨⟨Z708,(R Z4698 u56 56),(R Z7612 u104 104),Z708⟩,⟨(R u102 Z1756 102),(R Z5340 u22 22),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2707 49),Z6312,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3618,(R Z6949 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R Z7132 u44 44),(R u65 Z70 65)⟩,⟨Z964,(R Z4846 u56 56),(R (R Z7821 u104 104) u118 118),Z964⟩,⟨Z2130,(R Z5820 u56 56),Z2130,Z2130⟩,⟨(R u63 Z3036 63),(R Z6583 u44 44),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4158,(R Z7267 u44 44),(R u15 Z320 15)⟩,⟨(R Z1177 u88 88),(R Z5032 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u110 Z2375 110),(R Z5999 u68 68),(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨(R u127 Z3248 127),(R (R Z6729 u68 68) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4452,(R Z7490 u88 88),(R u15 Z517 15)⟩,⟨Z1478,(R Z5196 u22 22),Z1478,Z1478⟩,⟨(R u49 Z2548 49),Z6160,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3454,(R (R Z6837 u68 68) u118 118),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z742 79),Z4730,(R Z7700 u44 44),(R u79 Z742 79)⟩,⟨(R u36 Z1824 36),(R Z5396 u22 22),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u63 Z2821 63),(R Z6364 u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3670,(R Z6996 u44 44),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3980,(R (R Z7156 u104 104) u118 118),(R u36 Z150 36)⟩,⟨(R u92 Z998 92),(R Z4895 u56 56),(R u92 Z998 92),(R u92 Z998 92)⟩,⟨(R u110 Z2168 110),Z5845,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6623 u118 118),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨Z369,Z4206,(R Z7307 u88 88),Z369⟩,⟨(R u90 Z1267 90),(R Z5057 u22 22),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u110 Z2393 110),(R Z6028 u68 68),(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨(R u63 Z3265 63),(R Z6748 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4624,(R Z7530 u88 88),(R (R Z591 u28 28) u44 44)⟩,⟨(R u32 Z1516 32),Z5221,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2609 49),Z6204,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3503,(R (R Z6858 u44 44) u68 68),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z759 15),(R Z4752 u22 22),(R Z7736 u44 44),(R u15 Z759 15)⟩,⟨(R u102 Z1899 102),Z5436,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R Z6398 u88 88),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩,⟨Z3719,Z7035,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R Z7084 u88 88),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4783,(R (R Z7761 u44 44) u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2016,Z5493,Z2016,Z2016⟩,⟨Z2961,Z6522,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z227 65),Z4042,(R Z7205 u88 88),(R u65 Z227 65)⟩,⟨Z1072,(R Z4930 u76 76),Z1072,Z1072⟩,⟨Z2224,Z5883,Z2224,Z2224⟩,⟨(R u127 Z3153 127),Z6664,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4301 u22 22) u56 56),(R Z7360 u118 118),(R u65 Z437 65)⟩,⟨(R u90 Z1331 90),Z5094,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u110 Z2496 110),(R Z6094 u118 118),(R u110 Z2496 110),(R u110 Z2496 110)⟩,⟨Z3326,(R (R Z6786 u68 68) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z677,Z4672,(R (R Z7564 u88 88) u118 118),Z677⟩,⟨Z1659,(R Z5310 u56 56),Z1659,Z1659⟩,⟨Z2686,Z6254,Z2686,Z2686⟩,⟨Z3579,Z6888,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,Z7106,(R u1 Z38 1)⟩,⟨Z934,Z4811,(R (R Z7789 u44 44) u118 118),Z934⟩,⟨Z2096,(R Z5651 u56 56),Z2096,Z2096⟩,⟨(R u90 Z3001 90),Z6559,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4108 u76 76),Z7249,(R u102 Z283 102)⟩,⟨Z1135,(R Z4954 u76 76),Z1135,Z1135⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5970 u68 68),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R Z3201 u46 46),(R Z6711 u118 118),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4360 u56 56),Z7434,(R Z480 u26 26)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5178,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u113 Z2534 113),Z6135,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,(R Z6812 u68 68),Z3418,Z3418⟩⟩,⟨⟨(R u110 Z716 110),Z4703,(R Z7617 u104 104),(R u110 Z716 110)⟩,⟨Z1783,(R Z5350 u22 22),Z1783,Z1783⟩,⟨(R u113 Z2739 113),(R Z6323 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3635,(R (R Z6954 u44 44) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R Z7138 u104 104),(R u1 Z89 1)⟩,⟨Z969,Z4879,(R (R Z7826 u44 44) u104 104),Z969⟩,⟨Z2135,Z5830,Z2135,Z2135⟩,⟨(R u127 Z3050 127),(R Z6594 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4174,(R (R Z7276 u104 104) u118 118),(R u79 Z335 79)⟩,⟨(R u32 Z1187 32),(R (R Z5039 u56 56) u76 76),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u110 (R u102 Z2379 102) 110),(R (R Z6004 u68 68) u104 104),(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R u127 Z3252 127),(R (R Z6734 u68 68) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4466,(R Z7498 u88 88),(R u79 Z550 79)⟩,⟨Z1490,(R Z5203 u22 22),Z1490,Z1490⟩,⟨(R u113 Z2569 113),Z6167,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3463,(R (R Z6841 u68 68) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4735 u22 22) u76 76),(R Z7712 u104 104),(R u79 Z746 79)⟩,⟨(R u36 Z1831 36),(R Z5402 u22 22),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z2834 127),(R Z6372 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3686,(R Z7009 u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3990,(R Z7166 u44 44),(R u36 Z160 36)⟩,⟨(R (R Z1019 u68 68) u88 88),Z4900,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R u110 Z2173 110),Z5853,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3109,Z6628,Z3109,Z3109⟩⟩,⟨⟨Z377,Z4250,(R (R Z7315 u44 44) u88 88),Z377⟩,⟨Z1274,(R Z5070 u56 56),Z1274,Z1274⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6038,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6754 u68 68),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4634,(R Z7536 u88 88),(R u15 Z622 15)⟩,⟨(R u90 Z1533 90),(R Z5255 u56 56),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2623 113),Z6210,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3522,(R (R (R Z6864 u44 44) u68 68) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z763 15),Z4760,(R Z7741 u104 104),(R u15 Z763 15)⟩,⟨Z1911,Z5442,Z1911,Z1911⟩,⟨Z2912,(R Z6423 u104 104),Z2912,Z2912⟩,⟨Z3733,(R Z7046 u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R Z7089 u88 88),(R u65 Z25 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4791 u22 22),(R Z7768 u118 118),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z2027 u104 104),(R Z5503 u56 56),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2976,Z6538,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z238 65),(R Z4052 u76 76),(R (R Z7210 u44 44) u88 88),(R u65 Z238 65)⟩,⟨Z1108,(R (R Z4937 u22 22) u76 76),Z1108,Z1108⟩,⟨Z2238,Z5903,Z2238,Z2238⟩,⟨(R u127 Z3164 127),(R Z6680 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4306 u22 22),(R Z7375 u118 118),(R u65 Z447 65)⟩,⟨(R u90 Z1339 90),Z5100,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u49 Z2514 49),Z6102,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3372,(R (R Z6795 u68 68) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R Z694 u46 46),(R Z4681 u56 56),(R Z7590 u104 104),(R Z694 u46 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5315 u22 22),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2696 u100 100),(R Z6266 u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3595,Z6900,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R Z7121 u104 104),(R u1 Z42 1)⟩,⟨Z938,Z4831,(R (R Z7798 u44 44) u104 104),Z938⟩,⟨Z2108,Z5694,Z2108,Z2108⟩,⟨(R u90 Z3007 90),(R Z6564 u118 118),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u102 Z289 102),Z4122,Z7254,(R u102 Z289 102)⟩,⟨Z1148,(R (R Z4963 u56 56) u76 76),Z1148,Z1148⟩,⟨(R Z2318 u46 46),(R Z5986 u68 68),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3225 u118 118),(R Z6720 u68 68),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z492,Z4364,Z7447,Z492⟩,⟨(R (R u92 (R Z1445 u76 76) 92) u96 96),Z5185,(R (R u92 (R Z1445 u76 76) 92) u96 96),(R (R u92 (R Z1445 u76 76) 92) u96 96)⟩,⟨(R u113 Z2540 113),(R Z6143 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3434,(R Z6817 u68 68),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z728 15),(R Z4712 u56 56),(R Z7630 u118 118),(R u15 Z728 15)⟩,⟨(R Z1812 u100 100),(R (R Z5360 u22 22) u56 56),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2750 u118 118),Z6338,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3642,Z6963,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3911 u22 22),Z7144,(R u1 Z104 1)⟩,⟨Z974,Z4884,(R Z7834 u44 44),Z974⟩,⟨Z2146,Z5834,Z2146,Z2146⟩,⟨(R u127 Z3062 127),(R Z6603 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4186,(R (R Z7285 u44 44) u118 118),(R u79 Z344 79)⟩,⟨(R (R Z1205 u22 22) u56 56),(R (R Z5048 u56 56) u76 76),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨(R u110 (R u102 Z2385 102) 110),(R (R Z6011 u44 44) u68 68),(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨(R u127 Z3256 127),(R Z6739 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4488,(R Z7519 u88 88),(R u79 Z557 79)⟩,⟨Z1495,(R Z5207 u22 22),Z1495,Z1495⟩,⟨(R u113 Z2576 113),Z6182,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3489,(R (R Z6846 u68 68) u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z750 79),(R Z4743 u76 76),(R Z7724 u44 44),(R u79 Z750 79)⟩,⟨(R (R u36 Z1842 36) u44 44),(R Z5410 u22 22),(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,⟨(R u127 Z2846 127),(R Z6378 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3697,(R (R Z7017 u44 44) u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4002,(R Z7174 u88 88),(R u1 Z195 1)⟩,⟨(R Z1044 u22 22),(R (R Z4905 u22 22) u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2177,(R Z5857 u56 56),Z2177,Z2177⟩,⟨(R u92 Z3113 92),(R (R Z6635 u44 44) u104 104),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R Z4264 u22 22),Z7321,(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z5075 u22 22),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6058,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),(R (R Z6759 u44 44) u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4644,(R Z7543 u88 88),(R u15 Z634 15)⟩,⟨(R u90 Z1544 90),(R Z5289 u56 56),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2634 113),Z6222,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3545,(R (R Z6869 u44 44) u68 68),Z3545,Z3545⟩⟩,⟨⟨(R u15 Z767 15),Z4766,(R Z7746 u118 118),(R u15 Z767 15)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z5451 u56 56),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u49 Z2927 49),Z6438,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3741,Z7055,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3761,Z7069,(R u1 Z6 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z4772,(R (R Z7752 u104 104) u118 118),(R (R Z810 u76 76) u96 96)⟩,⟨Z1980,Z5486,Z1980,Z1980⟩,⟨(R u113 Z2946 113),Z6494,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4024,(R Z7183 u44 44),(R u1 Z207 1)⟩,⟨Z1052,(R (R Z4918 u56 56) u76 76),Z1052,Z1052⟩,⟨Z2186,Z5865,Z2186,Z2186⟩,⟨Z3124,(R (R Z6647 u104 104) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z411 1),(R Z4288 u22 22),(R Z7346 u104 104),(R u1 Z411 1)⟩,⟨(R u90 Z1324 90),(R Z5083 u22 22),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R Z2475 u44 44) u46 46),Z6070,(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨Z3317,(R Z6768 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z657 79),Z4656,(R (R Z7551 u88 88) u104 104),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5300 u56 56),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2656,(R Z6228 u118 118),Z2656,Z2656⟩,⟨Z3557,(R (R (R Z6876 u44 44) u68 68) u118 118),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,Z7097,(R u65 Z30 65)⟩,⟨Z902,(R Z4797 u22 22),(R (R Z7777 u44 44) u104 104),Z902⟩,⟨Z2039,Z5508,Z2039,Z2039⟩,⟨(R Z2988 u26 26),Z6546,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4063 u76 76),Z7226,(R Z268 u22 22)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z4946 u22 22) u76 76),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2274,(R Z5956 u68 68),Z2274,Z2274⟩,⟨Z3182,(R Z6687 u44 44),Z3182,Z3182⟩⟩,⟨⟨Z459,(R Z4312 u22 22),(R Z7397 u118 118),Z459⟩,⟨Z1361,Z5134,Z1361,Z1361⟩,⟨(R u113 Z2527 113),(R Z6114 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3392,(R (R Z6800 u68 68) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u110 Z704 110),Z4694,Z7604,(R u110 Z704 110)⟩,⟨Z1712,(R (R Z5324 u22 22) u56 56),Z1712,Z1712⟩,⟨(R u49 Z2701 49),(R Z6296 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3615,(R Z6918 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,Z7129,(R u65 Z67 65)⟩,⟨Z950,Z4837,Z7816,Z950⟩,⟨Z2115,(R Z5706 u56 56),Z2115,Z2115⟩,⟨(R u63 Z3023 63),(R Z6574 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4140,Z7262,(R u15 Z308 15)⟩,⟨Z1168,(R Z5000 u76 76),Z1168,Z1168⟩,⟨(R u110 Z2329 110),(R Z5995 u68 68),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3239 63),(R Z6725 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z507 u76 76),Z4440,(R Z7461 u104 104),(R Z507 u76 76)⟩,⟨Z1465,(R Z5191 u56 56),Z1465,Z1465⟩,⟨(R u49 Z2545 49),(R Z6151 u44 44),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3446,(R Z6833 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R u15 Z735 15),(R Z4724 u56 56),Z7694,(R u15 Z735 15)⟩,⟨(R u36 Z1819 36),(R Z5393 u22 22),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6359 u88 88),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3665,(R Z6987 u44 44),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3974 u76 76),(R Z7152 u104 104),(R u65 Z130 65)⟩,⟨Z983,Z4889,(R Z7852 u118 118),Z983⟩,⟨Z2165,(R Z5840 u56 56),Z2165,Z2165⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z6612 u44 44),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z359,Z4194,(R Z7293 u88 88),Z359⟩,⟨(R Z1260 u26 26),(R (R Z5054 u56 56) u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u110 Z2390 110),(R (R Z6024 u68 68) u118 118),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3261 127),(R Z6745 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4504 u56 56),(R (R Z7526 u44 44) u88 88),(R (R Z588 u28 28) u44 44)⟩,⟨(R u32 Z1503 32),Z5218,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2597 49),Z6198,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,(R (R Z6854 u68 68) u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z755 79),(R Z4749 u76 76),Z7733,(R u79 Z755 79)⟩,⟨(R Z1894 u38 38),(R (R Z5416 u22 22) u56 56),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2855,(R (R Z6394 u88 88) u118 118),Z2855,Z2855⟩,⟨Z3713,(R (R Z7029 u44 44) u118 118),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,Z7079,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4780,(R Z7757 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2001,Z5490,Z2001,Z2001⟩,⟨(R u113 Z2955 113),(R Z6507 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4036,(R Z7197 u44 44),(R u65 Z221 65)⟩,⟨Z1064,(R Z4922 u76 76),Z1064,Z1064⟩,⟨Z2217,(R Z5869 u56 56),Z2217,Z2217⟩,⟨(R u63 Z3140 63),(R Z6655 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4298 u22 22),Z7356,(R u1 Z424 1)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R Z5087 u22 22),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R Z2479 u44 44),(R Z6082 u44 44),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3323,(R (R Z6774 u44 44) u68 68),Z3323,Z3323⟩⟩,⟨⟨Z669,(R Z4662 u56 56),(R (R Z7558 u44 44) u88 88),Z669⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),(R Z5307 u56 56),(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,⟨Z2678,(R Z6238 u88 88),Z2678,Z2678⟩,⟨Z3572,(R (R Z6883 u68 68) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3847,Z7101,Z35⟩,⟨Z913,Z4806,(R Z7782 u44 44),Z913⟩,⟨Z2084,(R Z5644 u56 56),Z2084,Z2084⟩,⟨Z2994,(R Z6551 u44 44),Z2994,Z2994⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4092 u76 76),Z7245,(R (R Z273 u22 22) u38 38)⟩,⟨Z1129,(R (R Z4950 u22 22) u76 76),Z1129,Z1129⟩,⟨(R Z2291 u76 76),(R Z5963 u68 68),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3195,Z6706,Z3195,Z3195⟩⟩,⟨⟨Z470,Z4354,(R (R Z7404 u88 88) u104 104),Z470⟩,⟨(R u92 Z1375 92),(R Z5169 u56 56),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u113 Z2531 113),Z6131,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,(R (R Z6805 u68 68) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u110 Z710 110),(R Z4699 u56 56),(R (R Z7613 u44 44) u104 104),(R u110 Z710 110)⟩,⟨(R Z1762 u100 100),(R Z5345 u22 22),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2712 49),Z6314,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3619,(R Z6950 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,Z7134,(R u65 Z71 65)⟩,⟨Z965,Z4847,(R Z7822 u104 104),Z965⟩,⟨Z2131,Z5823,Z2131,Z2131⟩,⟨(R u63 Z3037 63),(R Z6584 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4160,(R Z7272 u104 104),(R u79 Z328 79)⟩,⟨(R Z1179 u88 88),(R (R Z5033 u56 56) u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u110 (R u102 Z2376 102) 110),(R Z6000 u68 68),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u127 Z3249 127),(R Z6730 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4454,(R Z7491 u88 88),(R u15 Z518 15)⟩,⟨Z1479,(R Z5200 u22 22),Z1479,Z1479⟩,⟨(R u49 Z2549 49),(R Z6162 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,(R Z6838 u68 68),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z743 79),Z4732,Z7702,(R u79 Z743 79)⟩,⟨(R u36 Z1825 36),(R Z5399 u22 22),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u63 Z2823 63),(R Z6366 u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3680,Z6998,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3982,(R Z7157 u104 104),(R u36 Z156 36)⟩,⟨Z1000,Z4896,Z1000,Z1000⟩,⟨(R u110 Z2169 110),(R Z5847 u56 56),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3105,(R Z6624 u118 118),Z3105,Z3105⟩⟩,⟨⟨Z372,Z4230,(R Z7309 u88 88),Z372⟩,⟨(R u90 Z1268 90),Z5058,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u110 (R u102 Z2394 102) 110),Z6030,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R u63 Z3267 63),(R Z6749 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z618,Z4628,(R Z7531 u88 88),Z618⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5244 u56 56),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2610 49),(R Z6206 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,(R Z6860 u68 68),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z760 15),Z4753,Z7738,(R u15 Z760 15)⟩,⟨(R u102 Z1900 102),Z5439,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R Z6400 u88 88),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩,⟨Z3721,(R Z7039 u88 88),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,(R Z7085 u88 88),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4784 u22 22),(R Z7762 u44 44),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2022,(R Z5496 u56 56),Z2022,Z2022⟩,⟨Z2965,(R Z6526 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z232 65),Z4044,(R Z7206 u88 88),(R u65 Z232 65)⟩,⟨Z1074,(R Z4933 u76 76),Z1074,Z1074⟩,⟨Z2229,Z5887,Z2229,Z2229⟩,⟨(R u127 Z3154 127),(R Z6667 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4302 u22 22) u56 56),Z7361,(R u65 Z440 65)⟩,⟨(R u90 Z1332 90),Z5095,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R Z2505 u104 104),(R Z6095 u118 118),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3327,(R (R Z6788 u44 44) u68 68),Z3327,Z3327⟩⟩,⟨⟨Z688,Z4676,(R Z7565 u88 88),Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5311 u56 56),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2691,Z6255,Z2691,Z2691⟩,⟨Z3589,Z6890,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,Z7118,(R u1 Z39 1)⟩,⟨Z935,Z4812,(R Z7790 u44 44),Z935⟩,⟨Z2104,Z5683,Z2104,Z2104⟩,⟨Z3002,Z6560,Z3002,Z3002⟩⟩,⟨⟨(R u102 Z286 102),(R Z4116 u76 76),(R Z7250 u104 104),(R u102 Z286 102)⟩,⟨Z1136,(R Z4958 u76 76),Z1136,Z1136⟩,⟨Z2295,(R (R Z5974 u68 68) u88 88),Z2295,Z2295⟩,⟨(R u110 Z3209 110),(R Z6713 u68 68),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R Z483 u26 26),Z4361,Z7443,(R Z483 u26 26)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5179,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u113 Z2536 113),Z6138,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3420,(R (R Z6813 u44 44) u68 68),Z3420,Z3420⟩⟩,⟨⟨Z718,Z4706,Z7620,Z718⟩,⟨Z1791,(R Z5351 u22 22),Z1791,Z1791⟩,⟨(R u113 Z2743 113),Z6326,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3637,(R Z6956 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,Z7139,(R u1 Z91 1)⟩,⟨Z970,(R Z4880 u56 56),(R (R Z7830 u104 104) u118 118),Z970⟩,⟨Z2136,Z5831,Z2136,Z2136⟩,⟨(R u127 Z3051 127),(R Z6596 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4176,(R Z7277 u104 104),(R u79 Z340 79)⟩,⟨Z1188,(R Z5042 u76 76),Z1188,Z1188⟩,⟨(R u110 Z2381 110),(R Z6007 u68 68),(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u127 Z3253 127),(R Z6735 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4468,(R Z7512 u88 88),(R u79 Z551 79)⟩,⟨Z1491,(R Z5204 u22 22),Z1491,Z1491⟩,⟨(R u113 Z2570 113),Z6170,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3465,(R Z6842 u68 68),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z747 79),(R Z4736 u76 76),(R (R Z7713 u44 44) u104 104),(R u79 Z747 79)⟩,⟨(R u36 Z1834 36),(R Z5404 u22 22),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2837 127),(R (R Z6374 u88 88) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3688,Z7013,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3992,(R Z7170 u118 118),(R u36 Z161 36)⟩,⟨Z1023,(R Z4901 u56 56),Z1023,Z1023⟩,⟨(R u110 Z2174 110),(R Z5854 u56 56),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u92 Z3110 92),(R Z6630 u104 104),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z378,(R Z4254 u22 22),(R Z7317 u88 88),Z378⟩,⟨Z1287,Z5071,Z1287,Z1287⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6042,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z6755 u68 68),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4636,(R (R Z7537 u88 88) u118 118),(R u15 Z631 15)⟩,⟨Z1534,Z5256,Z1534,Z1534⟩,⟨(R u113 Z2624 113),(R Z6214 u44 44),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3524,(R (R Z6866 u68 68) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4761,Z7742,(R u32 (R u15 Z764 15) 32)⟩,⟨Z1923,Z5447,Z1923,Z1923⟩,⟨(R u49 Z2920 49),Z6426,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3735,(R Z7048 u44 44),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R (R Z7090 u44 44) u88 88),(R u65 Z26 65)⟩,⟨(R Z887 u22 22),(R Z4792 u22 22),Z7770,(R Z887 u22 22)⟩,⟨(R Z2028 u104 104),Z5504,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2977,Z6539,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z239 65),(R Z4054 u76 76),(R Z7212 u88 88),(R u65 Z239 65)⟩,⟨Z1110,(R (R Z4939 u22 22) u76 76),Z1110,Z1110⟩,⟨Z2240,Z5915,Z2240,Z2240⟩,⟨(R u127 Z3165 127),(R (R Z6682 u44 44) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4308 u22 22),Z7376,(R u65 Z449 65)⟩,⟨Z1341,Z5101,Z1341,Z1341⟩,⟨(R u49 Z2518 49),Z6103,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,(R (R Z6796 u68 68) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R Z695 u46 46),(R Z4682 u56 56),(R Z7592 u44 44),(R Z695 u46 46)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5319 u22 22),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2697 u100 100),(R Z6286 u118 118),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3596,(R Z6903 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R Z7123 u44 44),(R u1 Z43 1)⟩,⟨Z940,Z4832,(R Z7800 u104 104),Z940⟩,⟨Z2109,Z5698,Z2109,Z2109⟩,⟨(R u90 Z3009 90),Z6566,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4126 u22 22),(R Z7255 u118 118),(R u102 Z292 102)⟩,⟨(R Z1150 u31 31),(R Z4964 u76 76),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R Z2319 u46 46),(R Z5990 u68 68),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3233 63),(R Z6721 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u90 Z495 90),Z4366,(R Z7448 u44 44),(R u90 Z495 90)⟩,⟨Z1447,Z5186,Z1447,Z1447⟩,⟨Z2541,(R Z6144 u104 104),Z2541,Z2541⟩,⟨Z3436,(R Z6829 u68 68),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z730 15),Z4714,Z7631,(R u15 Z730 15)⟩,⟨(R Z1813 u100 100),(R Z5361 u22 22),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6342 u118 118),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3652,(R Z6964 u104 104),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3922,(R Z7145 u104 104),(R u65 Z126 65)⟩,⟨Z976,Z4885,(R (R Z7835 u44 44) u118 118),Z976⟩,⟨Z2156,(R Z5835 u56 56),Z2156,Z2156⟩,⟨(R u127 Z3063 127),(R Z6604 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4188,(R Z7286 u44 44),(R u79 Z346 79)⟩,⟨Z1235,(R Z5049 u76 76),Z1235,Z1235⟩,⟨(R u110 Z2386 110),(R (R Z6012 u44 44) u68 68),(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨(R u127 Z3257 127),(R Z6740 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4490,(R Z7522 u88 88),(R Z562 u76 76)⟩,⟨Z1496,Z5210,Z1496,Z1496⟩,⟨(R u113 Z2577 113),Z6190,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3491,(R Z6847 u68 68),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z751 79),(R Z4744 u76 76),(R (R Z7725 u44 44) u118 118),(R u79 Z751 79)⟩,⟨(R (R u36 Z1843 36) u44 44),(R (R Z5412 u22 22) u56 56),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u127 Z2847 127),(R Z6380 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3701,(R Z7019 u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4004,Z7177,(R u1 Z199 1)⟩,⟨(R Z1045 u22 22),(R Z4906 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u110 Z2179 110),Z5858,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨Z3114,(R (R Z6636 u44 44) u104 104),Z3114,Z3114⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4266 u22 22),Z7324,(R (R Z403 u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z5076 u22 22),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6062,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3295 127),(R Z6761 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z643,Z4646,(R (R Z7546 u88 88) u104 104),Z643⟩,⟨(R u90 Z1545 90),Z5290,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2635 113),Z6223,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3547,(R Z6871 u68 68),Z3547,Z3547⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4767,Z7747,(R u32 (R u15 Z768 15) 32)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z5452,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u49 Z2930 49),Z6439,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3756,Z7057,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,Z7071,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4776,(R Z7753 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1989,Z5487,Z1989,Z1989⟩,⟨(R u113 Z2947 113),Z6495,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z211 1),Z4026,Z7185,(R u1 Z211 1)⟩,⟨Z1053,(R Z4919 u76 76),Z1053,Z1053⟩,⟨Z2189,(R Z5866 u56 56),Z2189,Z2189⟩,⟨(R u63 Z3126 63),(R (R Z6648 u104 104) u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4290 u22 22),Z7352,(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1325 90) 92),(R Z5084 u22 22),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z6075 u104 104),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3318,(R Z6769 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z658 79),Z4658,(R (R Z7552 u44 44) u88 88),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5303,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u36 Z2661 36),Z6230,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3559,(R (R Z6877 u44 44) u68 68),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,Z7098,(R u65 Z31 65)⟩,⟨Z903,(R Z4798 u22 22),(R Z7779 u104 104),Z903⟩,⟨(R u36 Z2048 36),(R Z5635 u56 56),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z2989 u26 26),Z6547,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4064 u76 76),Z7238,(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z4947 u22 22) u76 76),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2280,(R Z5959 u68 68),Z2280,Z2280⟩,⟨Z3186,(R Z6688 u44 44),Z3186,Z3186⟩⟩,⟨⟨Z460,Z4322,(R Z7398 u88 88),Z460⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5135 u56 56),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u113 Z2528 113),(R Z6116 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3394,(R (R (R Z6801 u44 44) u68 68) u88 88),Z3394,Z3394⟩⟩,⟨⟨Z705,Z4696,Z7609,Z705⟩,⟨(R Z1737 u38 38),(R Z5325 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2705 49),Z6306,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3616,(R Z6939 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R Z7130 u104 104),(R u65 Z68 65)⟩,⟨Z960,Z4841,(R (R Z7818 u44 44) u104 104),Z960⟩,⟨Z2121,Z5818,Z2121,Z2121⟩,⟨(R u63 Z3024 63),(R Z6575 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4142,Z7264,(R u15 Z309 15)⟩,⟨Z1174,(R Z5001 u76 76),Z1174,Z1174⟩,⟨Z2339,(R Z5996 u68 68),Z2339,Z2339⟩,⟨(R u63 Z3242 63),(R (R Z6726 u44 44) u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z512,Z4444,(R (R Z7469 u44 44) u104 104),Z512⟩,⟨(R Z1470 u31 31),(R Z5193 u22 22),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2546 49),Z6158,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3451,(R (R Z6834 u44 44) u68 68),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z737 15),(R Z4726 u56 56),(R Z7695 u118 118),(R u15 Z737 15)⟩,⟨(R u36 Z1821 36),(R (R Z5394 u22 22) u56 56),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2806,(R Z6362 u88 88),Z2806,Z2806⟩,⟨Z3666,Z6989,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z3976 u76 76),(R (R Z7153 u44 44) u104 104),(R Z139 u68 68)⟩,⟨Z986,(R Z4891 u56 56),Z986,Z986⟩,⟨Z2166,Z5843,Z2166,Z2166⟩,⟨(R (R Z3095 u28 28) u44 44),Z6619,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨Z365,Z4195,Z7296,Z365⟩,⟨(R u90 Z1262 90),(R (R Z5055 u56 56) u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u110 (R u102 Z2391 102) 110),(R Z6026 u68 68),(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨(R u127 Z3263 127),(R (R Z6746 u68 68) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4510,(R Z7528 u88 88),(R (R Z589 u28 28) u44 44)⟩,⟨(R u32 Z1504 32),(R Z5219 u56 56),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2598 49),Z6200,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,(R Z6855 u68 68),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z757 79),(R Z4750 u76 76),(R Z7734 u104 104),(R u79 Z757 79)⟩,⟨(R Z1896 u38 38),(R Z5417 u22 22),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6395 u88 88) u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3716,(R Z7030 u44 44),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3769,Z7081,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4781 u56 56),Z7758,(R u113 (R u65 Z847 65) 113)⟩,⟨Z2002,(R Z5491 u56 56),Z2002,Z2002⟩,⟨(R u113 Z2956 113),Z6511,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4038 u56 56),(R Z7202 u88 88),(R u65 Z225 65)⟩,⟨Z1070,(R Z4925 u76 76),Z1070,Z1070⟩,⟨Z2218,(R Z5870 u56 56),Z2218,Z2218⟩,⟨(R u127 Z3151 127),(R Z6656 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4299 u22 22),(R Z7357 u44 44),(R u1 Z426 1)⟩,⟨(R u92 (R u90 Z1329 90) 92),Z5089,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u110 Z2492 110),(R Z6083 u44 44),(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨Z3324,(R Z6776 u68 68),Z3324,Z3324⟩⟩,⟨⟨Z671,(R Z4664 u56 56),(R (R (R Z7559 u44 44) u88 88) u118 118),Z671⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5308,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2680,Z6242,Z2680,Z2680⟩,⟨Z3575,Z6884,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3848,(R Z7102 u44 44),(R u1 Z36 1)⟩,⟨Z917,Z4809,Z7786,Z917⟩,⟨Z2089,Z5645,Z2089,Z2089⟩,⟨(R u90 Z2995 90),(R Z6552 u44 44),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z275,(R Z4096 u76 76),(R Z7246 u118 118),Z275⟩,⟨Z1130,(R (R Z4951 u22 22) u76 76),Z1130,Z1130⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5964 u68 68),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R Z3198 u46 46),Z6707,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z472,Z4356,(R (R Z7406 u44 44) u88 88),Z472⟩,⟨Z1381,(R Z5175 u56 56),Z1381,Z1381⟩,⟨(R u113 Z2532 113),Z6132,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3415,(R Z6808 u68 68),Z3415,Z3415⟩⟩,⟨⟨(R u110 Z713 110),(R Z4700 u56 56),(R Z7615 u104 104),(R u110 Z713 110)⟩,⟨Z1765,(R Z5348 u22 22),Z1765,Z1765⟩,⟨(R u49 Z2719 49),Z6318,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,(R Z6951 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3880,(R Z7135 u118 118),(R Z87 u68 68)⟩,⟨Z966,Z4848,(R (R Z7824 u44 44) u104 104),Z966⟩,⟨Z2133,Z5824,Z2133,Z2133⟩,⟨(R u127 Z3045 127),Z6590,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4164,(R (R Z7273 u44 44) u104 104),(R u79 Z331 79)⟩,⟨(R Z1180 u88 88),(R Z5034 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u110 Z2377 110),(R (R Z6002 u68 68) u104 104),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3250 127),(R Z6731 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4456,(R (R Z7494 u88 88) u104 104),(R u15 Z519 15)⟩,⟨Z1481,(R Z5201 u22 22),Z1481,Z1481⟩,⟨(R u49 Z2550 49),(R Z6164 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,(R Z6839 u68 68),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z744 79),(R Z4733 u76 76),(R Z7705 u104 104),(R u79 Z744 79)⟩,⟨(R u36 Z1828 36),(R (R Z5400 u22 22) u56 56),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u63 Z2824 63),(R Z6368 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3683,(R Z6999 u118 118),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z158,(R Z3986 u22 22),(R Z7158 u44 44),Z158⟩,⟨(R u92 Z1005 92),(R Z4898 u56 56),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2171,(R Z5850 u56 56),Z2171,Z2171⟩,⟨(R u92 Z3106 92),Z6626,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z374,Z4234,(R Z7310 u88 88),Z374⟩,⟨(R u90 Z1271 90),Z5061,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u110 Z2397 110),Z6031,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z6750 u68 68) u88 88),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4630,(R (R Z7532 u88 88) u104 104),(R u15 Z619 15)⟩,⟨(R u90 Z1531 90),Z5246,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2621 113),(R Z6207 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3517,(R Z6862 u68 68),Z3517,Z3517⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4755,(R Z7739 u118 118),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u102 Z1901 102),(R Z5440 u56 56),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6410,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3722,Z7042,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R Z7086 u88 88),(R u65 Z23 65)⟩,⟨Z864,(R Z4786 u22 22),(R Z7766 u118 118),Z864⟩,⟨(R Z2024 u104 104),Z5499,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2966,Z6535,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z233 65),Z4046,(R (R Z7208 u88 88) u104 104),(R u65 Z233 65)⟩,⟨Z1075,(R (R Z4934 u56 56) u76 76),Z1075,Z1075⟩,⟨Z2236,Z5895,Z2236,Z2236⟩,⟨(R u127 Z3162 127),Z6670,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4303 u22 22) u56 56),(R Z7365 u44 44),(R u65 Z441 65)⟩,⟨(R u90 Z1333 90),Z5098,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u49 Z2510 49),Z6098,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3352,(R (R Z6791 u68 68) u118 118),Z3352,Z3352⟩⟩,⟨⟨Z692,Z4678,(R (R Z7566 u88 88) u118 118),Z692⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5312,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2694 u100 100),Z6256,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3591,Z6891,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,Z7119,(R u1 Z40 1)⟩,⟨Z936,Z4826,(R Z7794 u118 118),Z936⟩,⟨Z2105,(R Z5690 u56 56),Z2105,Z2105⟩,⟨(R u90 Z3004 90),(R Z6562 u118 118),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z287,(R Z4118 u76 76),Z7251,Z287⟩,⟨Z1141,(R Z4959 u76 76),Z1141,Z1141⟩,⟨Z2312,(R (R Z5976 u68 68) u88 88),Z2312,Z2312⟩,⟨(R u110 Z3215 110),(R Z6714 u68 68),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R Z484 u26 26),Z4362,Z7445,(R Z484 u26 26)⟩,⟨(R u92 Z1429 92),Z5183,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u113 Z2537 113),Z6139,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3432,(R Z6815 u68 68),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z726 15),Z4708,(R Z7624 u44 44),(R u15 Z726 15)⟩,⟨Z1808,(R Z5356 u22 22),Z1808,Z1808⟩,⟨(R u113 Z2744 113),(R Z6330 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3639,(R (R Z6957 u88 88) u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R Z7140 u44 44),(R u1 Z92 1)⟩,⟨Z971,Z4881,(R Z7831 u104 104),Z971⟩,⟨Z2144,(R Z5832 u56 56),Z2144,Z2144⟩,⟨(R u127 Z3056 127),Z6600,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4178 u56 56),(R Z7278 u44 44),(R u79 Z341 79)⟩,⟨(R u32 Z1190 32),(R Z5043 u76 76),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u110 (R u102 Z2382 102) 110),(R Z6008 u68 68),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u127 Z3254 127),(R Z6737 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4482,(R (R Z7515 u88 88) u104 104),(R u79 Z555 79)⟩,⟨Z1493,(R (R Z5205 u22 22) u56 56),Z1493,Z1493⟩,⟨(R u113 Z2571 113),Z6174,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3467,(R (R Z6843 u44 44) u68 68),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z748 79),(R Z4738 u76 76),(R Z7715 u104 104),(R u79 Z748 79)⟩,⟨(R u36 Z1837 36),(R (R Z5405 u22 22) u56 56),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u127 Z2840 127),(R (R Z6375 u88 88) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3694,Z7015,Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z162,Z3998,Z7171,Z162⟩,⟨Z1037,(R Z4902 u56 56),Z1037,Z1037⟩,⟨(R u110 Z2175 110),Z5855,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3111,(R Z6631 u104 104),Z3111,Z3111⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4256 u22 22),(R (R Z7318 u88 88) u118 118),(R (R Z400 u68 68) u88 88)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z5072,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6046 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),(R Z6756 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4638 u56 56),(R (R Z7539 u88 88) u104 104),(R u15 Z632 15)⟩,⟨Z1535,Z5257,Z1535,Z1535⟩,⟨(R u113 Z2632 113),(R Z6215 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3525,(R (R (R Z6867 u68 68) u104 104) u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z765 15),Z4763,(R Z7743 u44 44),(R u15 Z765 15)⟩,⟨(R u110 (R u102 Z1955 102) 110),Z5448,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u49 Z2921 49),(R Z6430 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3737,Z7052,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3814,(R Z7092 u88 88),(R u65 Z27 65)⟩,⟨(R Z888 u26 26),(R Z4793 u22 22),(R Z7771 u44 44),(R Z888 u26 26)⟩,⟨Z2029,Z5505,Z2029,Z2029⟩,⟨Z2979,Z6540,Z2979,Z2979⟩⟩,⟨⟨Z247,(R (R Z4058 u22 22) u76 76),(R (R Z7213 u88 88) u118 118),Z247⟩,⟨Z1119,(R (R Z4940 u22 22) u76 76),Z1119,Z1119⟩,⟨Z2241,Z5931,Z2241,Z2241⟩,⟨(R u127 Z3166 127),(R (R Z6683 u44 44) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4309 u22 22),(R (R Z7378 u44 44) u104 104),(R u65 Z450 65)⟩,⟨Z1355,(R Z5124 u56 56),Z1355,Z1355⟩,⟨(R u49 Z2524 49),Z6106,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3376,(R (R Z6797 u68 68) u88 88),Z3376,Z3376⟩⟩,⟨⟨(R Z696 u46 46),(R Z4684 u56 56),Z7594,(R Z696 u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5320 u22 22),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2698 u100 100),Z6290,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3602,Z6908,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,Z7125,(R u1 Z44 1)⟩,⟨Z941,Z4834,(R (R Z7801 u104 104) u118 118),Z941⟩,⟨Z2110,Z5700,Z2110,Z2110⟩,⟨Z3012,Z6567,Z3012,Z3012⟩⟩,⟨⟨(R u102 Z293 102),(R Z4128 u22 22),Z7256,(R u102 Z293 102)⟩,⟨(R Z1153 u31 31),(R Z4965 u76 76),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u110 Z2326 110),(R Z5991 u68 68),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3234 63),(R Z6722 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4368,Z7450,(R u90 Z502 90)⟩,⟨Z1452,(R Z5187 u56 56),Z1452,Z1452⟩,⟨(R u49 Z2542 49),Z6146,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3437,(R Z6830 u68 68),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z731 15),Z4716,Z7688,(R u15 Z731 15)⟩,⟨(R Z1814 u100 100),(R Z5362 u22 22),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6346,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3656,Z6965,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3927,Z7146,(R u65 Z127 65)⟩,⟨Z977,(R Z4886 u56 56),(R Z7836 u44 44),Z977⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5836 u56 56),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3068,Z6608,Z3068,Z3068⟩⟩,⟨⟨Z349,(R Z4190 u22 22),(R Z7290 u118 118),Z349⟩,⟨(R Z1256 u26 26),(R Z5050 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u110 Z2387 110),(R Z6018 u68 68),(R u110 Z2387 110),(R u110 Z2387 110)⟩,⟨(R u127 Z3258 127),(R (R Z6741 u68 68) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z567,Z4498,(R Z7523 u88 88),Z567⟩,⟨Z1497,Z5214,Z1497,Z1497⟩,⟨(R Z2593 u118 118),Z6194,(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3493,(R (R Z6849 u68 68) u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z752 79),(R Z4746 u76 76),(R Z7726 u44 44),(R u79 Z752 79)⟩,⟨Z1871,(R Z5413 u22 22),Z1871,Z1871⟩,⟨(R u127 Z2849 127),(R (R Z6382 u44 44) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3703,(R (R Z7020 u104 104) u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4018,Z7178,(R u1 Z200 1)⟩,⟨(R Z1046 u22 22),(R Z4909 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u110 Z2180 110),Z5859,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u92 Z3115 92),(R Z6642 u104 104),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R Z4268 u22 22),(R Z7330 u118 118),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R u90 Z1320 90),(R Z5080 u22 22),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6063,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3296 127),(R (R Z6762 u68 68) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4648,(R (R (R Z7547 u44 44) u88 88) u104 104),(R u79 Z647 79)⟩,⟨Z1546,(R Z5295 u56 56),Z1546,Z1546⟩,⟨(R u113 Z2636 113),Z6224,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3551,(R (R Z6872 u68 68) u118 118),Z3551,Z3551⟩⟩,⟨⟨(R u79 Z786 79),(R Z4768 u22 22),(R Z7748 u104 104),(R u79 Z786 79)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5453,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u49 Z2932 49),Z6440,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3758,(R Z7061 u104 104),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33524 ok33524)
