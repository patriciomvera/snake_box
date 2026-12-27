import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s31209 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195253) (lf 57349) (lf 57349)) (node (lf 10773348927598900822020) (lf 15033172044) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 58829979639883) (lf 13288333382) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905641320629) (lf 134151828045866) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13490004101) (lf 1117010366271782998) (lf 13490004101) (lf 13490004101)) (node (lf 30240126951443) (lf 9150666047623862812768) (lf 30240126951443) (lf 30240126951443)) (node (lf 16376283332) (lf 765686709618032648) (lf 16376283332) (lf 16376283332)) (node (lf 2072701) (lf 111063962566726) (lf 2072701) (lf 2072701))) (node (node (lf 1319057) (lf 1080973869248479256) (lf 1319057) (lf 1319057)) (node (lf 135801968418983) (lf 860280997248581652) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827023) (lf 9002857861673805905932) (lf 1827023) (lf 1827023)) (lf 3178761)) (node (node (lf 33537050976269) (lf 113261375242286) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 14966669354) (lf 565315) (lf 565315)) (node (lf 15638241481) (lf 1098971775351734308) (lf 15638241481) (lf 15638241481)) (lf 3211591))) (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 1908903) (lf 136354072559706) (lf 1908903) (lf 1908903)) (node (lf 42336231399437) (lf 1044950575089516626) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 1044932977064902706) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 113259361976336) (lf 1155085) (lf 1155085)) (node (lf 8929061900174174208146) (lf 828737104602660872) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1108007568553951382) (lf 882780299929878536) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1056891)) (node (node (lf 1220629) (lf 1008926169741606936) (lf 1220629) (lf 1220629)) (node (lf 136901614297269) (lf 122605479362580) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876163) (lf 765693303332306964) (lf 1876163) (lf 1876163)) (lf 3375389)) (node (node (lf 103914386137229) (lf 117659824472116) (lf 103914386137229) (lf 103914386137229)) (node (lf 15369543813) (lf 1098983324385181746) (lf 15369543813) (lf 15369543813)) (node (lf 1957999) (lf 882808885621522468) (lf 1957999) (lf 1957999)) (lf 3490127))) (node (node (node (lf 10000343173) (lf 102259078152216) (lf 10000343173) (lf 10000343173)) (node (lf 129204361715851) (lf 9150548940839411433544) (lf 129204361715851) (lf 129204361715851)) (node (lf 8781650092016033906830) (lf 16376127604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8658034793) (lf 8560181064089500958776) (lf 8658034793) (lf 8658034793))) (node (node (lf 1171471) (lf 85767007469592) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 74773166784520) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549304248285069336) (lf 765688905285795852) (lf 1549304248285069336) (lf 1549304248285069336)) (lf 2056383)) (node (node (lf 1237015) (lf 10469605404) (lf 1237015) (lf 1237015)) (node (lf 138001260109979) (lf 108858027065380) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443580645) (lf 7231925398996240449556) (lf 16443580645) (lf 16443580645)) (lf 3211559)) (node (node (lf 1319055) (lf 102266795671606) (lf 1319055) (lf 1319055)) (node (lf 127007486173319) (lf 14966784056) (lf 127007486173319) (lf 127007486173319)) (node (lf 1974385) (lf 15570108452) (lf 1974385) (lf 1974385)) (lf 3359067))) (node (node (node (lf 11208417415) (lf 13423108168) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 1135030259721961548) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618214931) (lf 7231790284410349322248) (lf 50033618214931) (lf 50033618214931)) (node (lf 2056315) (lf 111063291478076) (lf 2056315) (lf 2056315))) (node (node (lf 7600842263877932630150) (lf 12482723864) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702859460757) (lf 860288693293219852) (lf 134702859460757) (lf 134702859460757)) (node (lf 68725718605853) (lf 93467883945996) (lf 68725718605853) (lf 68725718605853)) (lf 17249050865)) (node (node (lf 1946378251) (lf 1008892084881031196) (lf 1946378251) (lf 1946378251)) (node (lf 8389107741) (lf 882796792805621798) (lf 8389107741) (lf 8389107741)) (node (lf 15503777959) (lf 9002893894868871446548) (lf 15503777959) (lf 15503777959)) (lf 3195187)) (node (node (lf 6509830169) (lf 136351925076026) (lf 6509830169) (lf 6509830169)) (node (lf 7047028745) (lf 122608700588100) (lf 7047028745) (lf 7047028745)) (node (lf 16577896691) (lf 891803991859052582) (lf 16577896691) (lf 16577896691)) (lf 3309923)))) (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (node (lf 10847144907794593103878) (lf 117661569302606) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233316286277107722) (lf 945866985240674378) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104933028069) (lf 7231970451485188653106) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5033271307) (lf 963849490866044944) (lf 5033271307) (lf 5033271307)) (node (lf 92487031301390908245950482) (lf 860264503768612872) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134154513055892) (lf 9002812823478508863496) (lf 134154513055892) (lf 134154513055892)) (node (lf 114852675792889672658288700) (lf 134153707094086) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570453523) (lf 119852807847960) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 828743701672427540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140752589668512) (lf 9002893890470824935436) (lf 140752589668512) (lf 140752589668512)) (lf 3326217)) (node (node (lf 85835946946058649289785356) (lf 138550143057966) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1614019) (lf 882810542271004722) (lf 1614019) (lf 1614019)) (node (lf 16712016073) (lf 891810587452260388) (lf 16712016073) (lf 16712016073)) (lf 3342663))) (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (node (lf 1908921) (lf 138553498501216) (lf 1908921) (lf 1908921)) (node (lf 1495237412451287052) (lf 1098993770618060882) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712130743) (lf 9003056040948131495986) (lf 16712130743) (lf 16712130743))) (node (node (lf 42333143965709) (lf 136349106503696) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638579237) (lf 882810539452432392) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120967255) (lf 115457848393736) (lf 8120967255) (lf 8120967255)) (lf 1007727)) (node (node (lf 10182836931263069331474) (lf 1117015860944044056) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1531963) (lf 9932890132) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 882786895388770324) (lf 1892515) (lf 1892515)) (lf 3522845)) (node (node (lf 846764701413228684) (lf 136351522422836) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 47834057990151) (lf 1004410481391730744) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584210991) (lf 1098981670956531748) (lf 7584210991) (lf 7584210991)) (lf 3227987))) (node (node (node (lf 13221666949) (lf 109962102112280) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981793255562) (lf 9150593976835685220424) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16175079631) (lf 630578717038575624) (lf 16175079631) (lf 16175079631)) (node (lf 136905775554745) (lf 115461069619256) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5301739535) (lf 1116978477548142616) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299813) (lf 12818907144) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357895706) (lf 882782497342259212) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1958111)) (node (node (lf 3691175943) (lf 123155772080156) (lf 3691175943) (lf 3691175943)) (node (lf 9224227824150620029082) (lf 115461539381284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 9002812830075578630164) (lf 1892455) (lf 1892455)) (lf 3162411)) (node (node (lf 1269903) (lf 119858981978166) (lf 1269903) (lf 1269903)) (node (lf 8486466154191170060422) (lf 105015977672764) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 202318730371182) (lf 6936777503711955402790) (lf 202318730371182) (lf 202318730371182)) (lf 3178845))) (node (node (node (lf 1122313) (lf 1597516) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 9150593980134220103758) (lf 16040452267) (lf 16040452267)) (node (lf 12470512451469747699730) (lf 747672307484622856) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255332411) (lf 12617220156) (lf 8255332411) (lf 8255332411))) (node (node (lf 1224996691971784712) (lf 13825064984) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1098981675319574676) (lf 891817738975625228) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 68725718491165) (lf 801717705660317708) (lf 68725718491165) (lf 68725718491165)) (lf 17248952545)) (node (node (lf 6107389979) (lf 8265105201110486532124) (lf 6107389979) (lf 6107389979)) (node (lf 139100905971869) (lf 12819152934) (lf 139100905971869) (lf 139100905971869)) (node (lf 108807751488355205487820872) (lf 115458653700116) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3359035)) (node (node (lf 15100813457) (lf 981886979388571706) (lf 15100813457) (lf 15100813457)) (node (lf 15638012103) (lf 13154115652) (lf 15638012103) (lf 15638012103)) (node (lf 16577880275) (lf 127554489745446) (lf 16577880275) (lf 16577880275)) (lf 3309929)))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 138552290541646) (lf 15503581351) (lf 15503581351)) (node (lf 129206509461643) (lf 1044946171204460618) (lf 129206509461643) (lf 129206509461643)) (node (lf 136905641205941) (lf 9002857882564526833714) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11476770955) (lf 85771570872336) (lf 11476770955) (lf 11476770955)) (node (lf 133602945179827) (lf 74773166325768) (lf 133602945179827) (lf 133602945179827)) (node (lf 5839052823) (lf 828737104401334280) (lf 5839052823) (lf 5839052823)) (node (lf 139105067245757) (lf 14093615186) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12013707411) (lf 963883575726948376) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 891817739512496148) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 115458116829196) (lf 876647) (lf 876647)) (lf 3490065)) (node (node (lf 85837127663780156267462668) (lf 9150593962542034059310) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 1004411580500721714) (lf 1613893) (lf 1613893)) (node (lf 8255266891) (lf 1098976173398310948) (lf 8255266891) (lf 8255266891)) (lf 3293515))) (node (node (node (lf 4630585349) (lf 10939924496) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 963880277192048712) (lf 1400875) (lf 1400875)) (node (lf 12322848423038629232654) (lf 778332) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577781943) (lf 846777891189915704) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321394720907) (lf 963849490866470928) (lf 86321394720907) (lf 86321394720907)) (node (lf 33538661834773) (lf 891787499385962504) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120885273) (lf 134149546344456) (lf 8120885273) (lf 8120885273)) (lf 2105595)) (node (node (lf 99516339626131) (lf 95667980976156) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916399648939) (lf 122606686879780) (lf 103916399648939) (lf 103916399648939)) (node (lf 8929278100447367282850) (lf 1098959680723779604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490079)) (node (node (lf 270351) (lf 963869282075770932) (lf 270351) (lf 270351)) (node (lf 98531217821732469624815622) (lf 1004413779926663224) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194319) (lf 108857825738788) (lf 16175194319) (lf 16175194319)) (lf 3359063))) (node (node (node (lf 4764803079) (lf 136350381572120) (lf 4764803079) (lf 4764803079)) (node (lf 2885984269) (lf 981902372551442508) (lf 2885984269) (lf 2885984269)) (node (lf 16174882961) (lf 6936606350433440595976) (lf 16174882961) (lf 16174882961)) (node (lf 136905641238713) (lf 7305793462074738245692) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9731956875) (lf 1008901980485435416) (lf 9731956875) (lf 9731956875)) (node (lf 101716973740181) (lf 1099000913752653832) (lf 101716973740181) (lf 101716973740181)) (node (lf 1126021967331868826) (lf 9395535884) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 2105473)) (node (node (lf 12282159239) (lf 7600959364060951412764) (lf 12282159239) (lf 12282159239)) (node (lf 4094124085) (lf 14966030372) (lf 4094124085) (lf 4094124085)) (node (lf 16040927463) (lf 9002839851673342902292) (lf 16040927463) (lf 16040927463)) (lf 3457325)) (node (node (lf 1564823) (lf 138550679928886) (lf 1564823) (lf 1564823)) (node (lf 57729259987013) (lf 1098983325056270396) (lf 57729259987013) (lf 57729259987013)) (node (lf 1974511) (lf 7305739406784581795878) (lf 1974511) (lf 1974511)) (lf 3408225))) (node (node (node (lf 79791760533807327459983364) (lf 15033720928) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218744414351) (lf 8855446079352376918102) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 882780298319003656) (lf 14430134419) (lf 14430134419)) (node (lf 16980599003) (lf 134153036005436) (lf 16980599003) (lf 16980599003))) (node (node (lf 1187983) (lf 16107044888) (lf 1187983) (lf 1187983)) (node (lf 30239992635415) (lf 1044940126306500620) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 8560117989505461846028) (lf 1826911) (lf 1826911)) (lf 3195139)) (node (node (lf 14698127515) (lf 9298140883638609985564) (lf 14698127515) (lf 14698127515)) (node (lf 138551150198940) (lf 860285396771553322) (lf 138551150198940) (lf 138551150198940)) (node (lf 13282196226605860044872) (lf 134150351650836) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3350935)) (node (node (lf 319523) (lf 119860189937736) (lf 319523) (lf 319523)) (node (lf 13490495625) (lf 1004413780866187334) (lf 13490495625) (lf 13490495625)) (node (lf 16309182643) (lf 101166478721066) (lf 16309182643) (lf 16309182643)) (lf 3408241)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 127005338427527) (lf 136353804124246) (lf 127005338427527) (lf 127005338427527)) (node (lf 1053955576127045770) (lf 1099000918181838922) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16980549813) (lf 891810588928819250) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476885643) (lf 810727102864588816) (lf 11476885643) (lf 11476885643)) (node (lf 133603213631667) (lf 860285394489851912) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164759) (lf 7305757404690416893960) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153060609606975676) (lf 1099005860212703324) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12013756563) (lf 1008923970718318616) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119897) (lf 945860935041040404) (lf 66524279119897) (lf 66524279119897)) (node (lf 106994141370981130044981282) (lf 127552744914956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195157)) (node (node (lf 103914386186381) (lf 102266661453876) (lf 103914386186381) (lf 103914386186381)) (node (lf 11953940559313576148996) (lf 1044940128856637490) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846250187) (lf 101161244229668) (lf 16846250187) (lf 16846250187)) (lf 3490125))) (node (node (node (lf 2483200005) (lf 981874338628845584) (lf 2483200005) (lf 2483200005)) (node (lf 32438747488267) (lf 8265069196502723313736) (lf 32438747488267) (lf 32438747488267)) (node (lf 16040714443) (lf 15570821224) (lf 16040714443) (lf 16040714443)) (node (lf 8121147497) (lf 7305793459875714990136) (lf 8121147497) (lf 8121147497))) (node (node (lf 79174300680324) (lf 9150593946049359642640) (lf 79174300680324) (lf 79174300680324)) (node (lf 64324987412501) (lf 945860934235734024) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120770585) (lf 6936642381429482881036) (lf 8120770585) (lf 8120770585)) (lf 2105535)) (node (node (lf 10537312389) (lf 9297969746852769595420) (lf 10537312389) (lf 10537312389)) (node (lf 138001394393259) (lf 105015977410596) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047258149) (lf 93468420816916) (lf 7047258149) (lf 7047258149)) (lf 3260709)) (node (node (lf 778255) (lf 8265105214304626065460) (lf 778255) (lf 778255)) (node (lf 127008023060679) (lf 1044940129259290680) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911055) (lf 14093533220) (lf 16040911055) (lf 16040911055)) (lf 3178841))) (node (node (node (lf 11208302727) (lf 12080021539) (lf 11208302727) (lf 11208302727)) (node (lf 164930771042316) (lf 1008926169741606988) (lf 164930771042316) (lf 164930771042316)) (node (lf 131956429406352) (lf 76974940848136) (lf 131956429406352) (lf 131956429406352)) (node (lf 1153058410315284664) (lf 891816086486958140) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13892706443) (lf 98961147199512) (lf 13892706443) (lf 13892706443)) (node (lf 134702322573461) (lf 860280996711710732) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725987057755) (lf 7231871351402665394188) (lf 68725987057755) (lf 68725987057755)) (lf 8658034801)) (node (node (lf 31337759285257) (lf 9150485866255372320796) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860061) (lf 778276) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 9002857866071852417044) (lf 16040911047) (lf 16040911047)) (lf 3457327)) (node (node (lf 2214830105) (lf 109963645616186) (lf 2214830105) (lf 2214830105)) (node (lf 57729259986953) (lf 1004413780731969604) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852679251) (lf 103365233573926) (lf 7852679251) (lf 7852679251)) (lf 3514795))) (node (node (node (lf 9740205143287027277828) (lf 109962102145096) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1974417) (lf 9298276023513268551766) (lf 1974417) (lf 1974417)) (node (lf 16443400389) (lf 1098953083654012936) (lf 16443400389) (lf 16443400389)) (node (lf 16846250203) (lf 13154091076) (lf 16846250203) (lf 16846250203))) (node (node (lf 10805715085) (lf 927851479636181016) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669491) (lf 1098983321835044876) (lf 135802102669491) (lf 135802102669491)) (node (lf 778319) (lf 7305757406889440149516) (lf 778319) (lf 778319)) (lf 3293443)) (node (node (lf 14698111115) (lf 98967723868206) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 891817740988891178) (lf 516143) (lf 516143)) (node (lf 16712016103) (lf 91265639432228) (lf 16712016103) (lf 16712016103)) (lf 3260741)) (node (node (lf 1400995) (lf 138551887888456) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 122608834805830) (lf 1663051) (lf 1663051)) (node (lf 13724918087124272316468) (lf 111062083518506) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3506545))))) (node (node (node (node (node (lf 155653) (lf 3277173) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 16107044940) (lf 1368103) (lf 1368103)) (node (lf 50033081278475) (lf 14966898758) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980549875) (lf 6936804531906789441586) (lf 16980549875) (lf 16980549875))) (node (node (lf 13490069641) (lf 1117015863829921888) (lf 13490069641) (lf 13490069641)) (node (lf 63225610018867) (lf 9298276029010826690656) (lf 63225610018867) (lf 63225610018867)) (node (lf 14094467220) (lf 93467615510536) (lf 14094467220) (lf 14094467220)) (node (lf 68727329235005) (lf 13288308806) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1204243) (lf 1117002666804314136) (lf 1204243) (lf 1204243)) (node (lf 135801968418967) (lf 860285395295158292) (lf 135801968418967) (lf 135801968418967)) (node (lf 1843297) (lf 882782498953134092) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 51129237020685) (lf 119858445107246) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 860288695843356722) (lf 581699) (lf 581699)) (node (lf 136905372803273) (lf 828760191729549348) (lf 136905372803273) (lf 136905372803273)) (lf 3227975))) (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 12416508041) (lf 138553095848026) (lf 12416508041) (lf 12416508041)) (node (lf 51132458688525) (lf 1044950569250971730) (lf 51132458688525) (lf 51132458688525)) (node (lf 16712130803) (lf 11946131506) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944059559947) (lf 119856431841296) (lf 15944059559947) (lf 15944059559947)) (node (lf 8929061901273685835922) (lf 1004403881100640264) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553853078) (lf 107761266884616) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1056879)) (node (node (lf 29139004497941) (lf 1117012562409111576) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622839) (lf 1044940126843371540) (lf 16711622839) (lf 16711622839)) (node (lf 1876131) (lf 801722100888141844) (lf 1876131) (lf 1876131)) (lf 3391773)) (node (node (lf 6936696433977169445004) (lf 119858847760436) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1026930679425286276) (lf 1099000916571226162) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584211051) (lf 103360267517988) (lf 7584211051) (lf 7584211051)) (lf 3539279))) (node (node (node (lf 13221568645) (lf 286744) (lf 13221568645) (lf 13221568645)) (node (lf 129205167022219) (lf 8265123239698251857992) (lf 129205167022219) (lf 129205167022219)) (node (lf 15101190345) (lf 16375513183) (lf 15101190345) (lf 15101190345)) (node (lf 8121032761) (lf 108863999754296) (lf 8121032761) (lf 8121032761))) (node (node (lf 1140973579) (lf 963856087935844376) (lf 1140973579) (lf 1140973579)) (node (lf 64325255864357) (lf 122604674056200) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133398278219) (lf 801717702841630732) (lf 51133398278219) (lf 51133398278219)) (lf 2023663)) (node (node (lf 3691192343) (lf 113260167282716) (lf 3691192343) (lf 3691192343)) (node (lf 138001260044443) (lf 122608834625572) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638241477) (lf 7305712375291212873748) (lf 15638241477) (lf 15638241477)) (lf 3227943)) (node (node (lf 1564833) (lf 109963377180726) (lf 1564833) (lf 1564833)) (node (lf 8486466157489772093634) (lf 1098983324787834936) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1657395039200723048) (lf 1099005860212703268) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3391835))) (node (node (node (lf 13355901063) (lf 622627) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943849737030778894) (lf 1135043453861691468) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 63228026183699) (lf 666607517815701512) (lf 63228026183699) (lf 63228026183699)) (node (lf 8389615723) (lf 945859282015502396) (lf 8389615723) (lf 8389615723))) (node (node (lf 1187857) (lf 1008908577555300376) (lf 1187857) (lf 1187857)) (node (lf 846777897163571348) (lf 1004403881369075724) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 68725987057741) (lf 9002776796880513089548) (lf 68725987057741) (lf 68725987057741)) (lf 17249050849)) (node (node (lf 3959660571) (lf 1116978477548535836) (lf 3959660571) (lf 3959660571)) (node (lf 103916399665309) (lf 1004410480183771174) (lf 103916399665309) (lf 103916399665309)) (node (lf 9076870068535266164902) (lf 108861583835156) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424567)) (node (node (lf 6509830161) (lf 138550948364346) (lf 6509830161) (lf 6509830161)) (node (lf 13490512069) (lf 1044942878508122180) (lf 13490512069) (lf 13490512069)) (node (lf 16846332147) (lf 108862791794726) (lf 16846332147) (lf 16846332147)) (lf 3178857)))) (node (node (node (node (lf 155659) (lf 3408249) (lf 155659) (lf 155659)) (node (lf 10847144912192639614982) (lf 119860592590926) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291233317385788735498) (lf 1004418179181199434) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980582645) (lf 846774592655032370) (lf 16980582645) (lf 16980582645))) (node (node (lf 5033517067) (lf 1008885487810838544) (lf 5033517067) (lf 5033517067)) (node (lf 92487031319405306755432466) (lf 860268901815189512) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16376168596) (lf 6936804508817045258248) (lf 16376168596) (lf 16376168596)) (node (lf 14020102025499227422780) (lf 13556744266) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 82814444134824463330082835) (lf 123151745384472) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653869361651925142) (lf 860290892853379092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843877) (lf 891789698207891468) (lf 843877) (lf 843877)) (lf 3375377)) (node (node (lf 85837127537679366701088780) (lf 9150485876150976970798) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 882803389875388466) (lf 1630403) (lf 1630403)) (node (lf 9150666052579048063176) (lf 97862709297188) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162443))) (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 1908873) (lf 136355548954736) (lf 1908873) (lf 1908873)) (node (lf 1495245658989871116) (lf 1099000918718709842) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 16577880279) (lf 134152364916786) (lf 16577880279) (lf 16577880279))) (node (node (lf 5167521805) (lf 138548129792016) (lf 5167521805) (lf 5167521805)) (node (lf 31339638579221) (lf 882780300131205128) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510272537) (lf 9127559176) (lf 6510272537) (lf 6510272537)) (lf 974959)) (node (node (lf 10182836929063844724740) (lf 1135030259721961496) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33539064487979) (lf 14966489108) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990891) (lf 891794094777729044) (lf 1990891) (lf 1990891)) (lf 3359007)) (node (node (lf 846763051944411276) (lf 138550545711156) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217821735768226848834) (lf 891817741928415288) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449731119) (lf 107758314094628) (lf 7449731119) (lf 7449731119)) (lf 3277139))) (node (node (node (lf 882786900221427845) (lf 117658683621400) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1053944578863022218) (lf 9298167929425630068808) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101190289) (lf 6124949611188743929864) (lf 15101190289) (lf 15101190289)) (node (lf 136905775456441) (lf 12348784696) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5301723147) (lf 1134992876326060056) (lf 5301723147) (lf 5301723147)) (node (lf 64325524299797) (lf 9127583752) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003407855819) (lf 945832893064970252) (lf 138003407855819) (lf 138003407855819)) (lf 1958079)) (node (node (lf 5838921751) (lf 131951865233436) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150619963546) (lf 115455096930340) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047274567) (lf 6936804515414115024916) (lf 7047274567) (lf 7047274567)) (lf 3244331)) (node (node (lf 1564827) (lf 123157516910646) (lf 1564827) (lf 1564827)) (node (lf 8486466157489704943750) (lf 1044940129527726140) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1657395039200723048) (lf 97867675353126) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3277149))) (node (node (node (lf 13745036271621) (lf 13825761358) (lf 13745036271621) (lf 13745036271621)) (node (lf 11745419407) (lf 8265123247394833252438) (lf 11745419407) (lf 11745419407)) (node (lf 12470512453668770955282) (lf 801715503818375176) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255135803) (lf 1098981670956793916) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971768328) (lf 14362001432) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1098981675520925844) (lf 909832137485139980) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 12839492374438441861196) (lf 97865930522636) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 1157563659344281824)) (node (node (lf 10537361555) (lf 9150548916650155622428) (lf 10537361555) (lf 10537361555)) (node (lf 103916332548252) (lf 11140849702) (lf 103916332548252) (lf 103916332548252)) (node (lf 13282196226605860044900) (lf 9932865556) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3391803)) (node (node (lf 123156108116112) (lf 13422395464) (lf 123156108116112) (lf 123156108116112)) (node (lf 13490512009) (lf 14966882372) (lf 13490512009) (lf 13490512009)) (node (lf 16577880243) (lf 134151559610406) (lf 16577880243) (lf 16577880243)) (lf 3342697)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 12282290311) (lf 119861129461846) (lf 12282290311) (lf 12282290311)) (node (lf 129207314768011) (lf 13557555274) (lf 129207314768011) (lf 129207314768011)) (node (lf 16712114357) (lf 8560172053591711318066) (lf 16712114357) (lf 16712114357))) (node (node (lf 13624254603) (lf 9150287701274697891856) (lf 13624254603) (lf 13624254603)) (node (lf 102816485367955) (lf 122604673597448) (lf 102816485367955) (lf 102816485367955)) (node (lf 103367511432038389123694614) (lf 8560117987306438590472) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304224719037) (lf 127557442535506) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14161191059) (lf 1008919572671741976) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813337) (lf 891794096455729172) (lf 31339772813337) (lf 31339772813337)) (node (lf 942183) (lf 1044912086343974924) (lf 942183) (lf 942183)) (lf 3522833)) (node (node (lf 85837127663781805736230924) (lf 6863008549512073887796) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953940561512800755778) (lf 945860937054306354) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7181262891) (lf 846777889042399268) (lf 7181262891) (lf 7181262891)) (lf 3342667))) (node (node (node (lf 1409392645) (lf 900809545336029200) (lf 1409392645) (lf 1409392645)) (node (lf 3959808043) (lf 1008916274136842312) (lf 3959808043) (lf 3959808043)) (node (lf 12322920488879339945998) (lf 1826908) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577650871) (lf 8560136028093227171896) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321394720901) (lf 1116971880478769168) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325524299827) (lf 909832137216704520) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120967241) (lf 666609713080860684) (lf 8120967241) (lf 8120967241)) (lf 2105591)) (node (node (lf 10537312403) (lf 98966515908636) (lf 10537312403) (lf 10537312403)) (node (lf 103916399648923) (lf 105015306240036) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876069) (lf 6567788569145960087572) (lf 1876069) (lf 1876069)) (lf 3522847)) (node (node (lf 778273) (lf 981883680853688372) (lf 778273) (lf 778273)) (node (lf 98531217821735768159698950) (lf 945860937456959544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194287) (lf 13288128548) (lf 16175194287) (lf 16175194287)) (lf 3408215))) (node (node (node (lf 4765048839) (lf 10940022812) (lf 4765048839) (lf 4765048839)) (node (lf 4093992973) (lf 1008923970718318668) (lf 4093992973) (lf 4093992973)) (node (lf 131956429406408) (lf 7231754255613330292744) (lf 131956429406408) (lf 131956429406408)) (node (lf 141303956185273) (lf 8560172059089269456956) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9731956871) (lf 1116988373152940056) (lf 9731956871) (lf 9731956871)) (node (lf 134702591025331) (lf 860268902083624972) (lf 134702591025331) (lf 134702591025331)) (node (lf 1126021967331803290) (lf 1098955282677268492) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 8658067577)) (node (node (lf 14429642887) (lf 7896107269240841109532) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504349) (lf 127556167467044) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577798375) (lf 7231970434992514236436) (lf 16577798375) (lf 16577798375)) (lf 3506477)) (node (node (lf 1564815) (lf 963870381587398710) (lf 1564815) (lf 1564815)) (node (lf 40136939708425) (lf 891820484734795844) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974505) (lf 101166210285606) (lf 1974505) (lf 1974505)) (lf 3440993))) (node (node (node (lf 9740205138888510980100) (lf 16107462768) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8781505959233624260750) (lf 9150593984532266614870) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309248211) (lf 74772964999176) (lf 16309248211) (lf 16309248211)) (node (lf 16980598971) (lf 108864805060676) (lf 16980598971) (lf 16980598971))) (node (node (lf 88520417976457) (lf 16643981336) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407757334) (lf 12818939916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794719) (lf 101164465455116) (lf 794719) (lf 794719)) (lf 3219847)) (node (node (lf 12550627475) (lf 9150593952646429409308) (lf 12550627475) (lf 12550627475)) (node (lf 138551150149788) (lf 860288695306485802) (lf 138551150149788) (lf 138551150149788)) (node (lf 13282196226605860028488) (lf 828753594659684388) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3547567)) (node (node (lf 352291) (lf 123158724870216) (lf 352291) (lf 352291)) (node (lf 128106595131529) (lf 945864786217418822) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007157) (lf 103365502009386) (lf 2007157) (lf 2007157)) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 138552827412566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173196812426) (lf 115461539463250) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443547829) (lf 108863597101106) (lf 16443547829) (lf 16443547829))) (node (node (lf 13624369291) (lf 100065222246416) (lf 13624369291) (lf 13624369291)) (node (lf 6863008549520194945170) (lf 801715506838388744) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116066455) (lf 846751502910849032) (lf 135804116066455) (lf 135804116066455)) (node (lf 140754468946108) (lf 16375513180) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 14161240211) (lf 1080981565829988376) (lf 14161240211) (lf 14161240211)) (node (lf 11511308765289750364184) (lf 945837291984273428) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1892581) (lf 9003056020057410568204) (lf 1892581) (lf 1892581)) (lf 3277077)) (node (node (lf 88521223348365) (lf 109963242962996) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953940561512599404548) (lf 1044932977064927282) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16846250155) (lf 1044936275599491108) (lf 16846250155) (lf 16846250155)) (lf 3359055))) (node (node (node (lf 4630683653) (lf 1008895936393117712) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 9150512912042392404040) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893197967) (lf 15570108511) (lf 13893197967) (lf 13893197967)) (node (lf 8121131113) (lf 8560172056890246201400) (lf 8121131113) (lf 8121131113))) (node (node (lf 85771571798154) (lf 783712100156669976) (lf 85771571798154) (lf 85771571798154)) (node (lf 33538930286629) (lf 945830694914506760) (lf 33538930286629) (lf 33538930286629)) (node (lf 1549304248956272712) (lf 7231790286609372577804) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 2056439)) (node (node (lf 12147990677) (lf 100066027552796) (lf 12147990677) (lf 12147990677)) (node (lf 138001394393243) (lf 107764957872164) (lf 138001394393243) (lf 138001394393243)) (node (lf 7852564549) (lf 9002776801278559600660) (lf 7852564549) (lf 7852564549)) (lf 3309861)) (node (node (lf 86441664369572614215221262) (lf 8265123228703135580212) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118210990497927) (lf 1044936275599810616) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911023) (lf 127550328897572) (lf 16040911023) (lf 16040911023)) (lf 3211609))) (node (node (node (lf 13355786375) (lf 12080930868) (lf 13355786375) (lf 13355786375)) (node (lf 164930770993164) (lf 1117012562409111628) (lf 164930770993164) (lf 164930770993164)) (node (lf 1080987069697294480) (lf 666607514057605128) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1121531563521933496) (lf 8560181066288524214332) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11745222791) (lf 963869282075574296) (lf 11745222791) (lf 11745222791)) (node (lf 103916265447573) (lf 765688908842614796) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332555816989) (lf 91268860657676) (lf 53332555816989) (lf 53332555816989)) (lf 8658034785)) (node (node (lf 1677893641) (lf 9298059818845317169180) (lf 1677893641) (lf 1677893641)) (node (lf 4094074909) (lf 1826852) (lf 4094074909) (lf 4094074909)) (node (lf 16040911015) (lf 882786896999645204) (lf 16040911015) (lf 16040911015)) (lf 3506479)) (node (node (lf 2214830097) (lf 12482871354) (lf 2214830097) (lf 2214830097)) (node (lf 7047028805) (lf 945863686705791044) (lf 7047028805) (lf 7047028805)) (node (lf 7852679219) (lf 9002857875967457067046) (lf 7852679219) (lf 7852679219)) (lf 3539297))) (node (node (node (lf 9731907719) (lf 1008916278633300040) (lf 9731907719) (lf 9731907719)) (node (lf 16107552912) (lf 9150593986731289870426) (lf 16107552912) (lf 16107552912)) (node (lf 14161584277) (lf 91268592222216) (lf 14161584277) (lf 14161584277)) (node (lf 16846250171) (lf 127556503011396) (lf 16846250171) (lf 16846250171))) (node (node (lf 1187981) (lf 963880277192015896) (lf 1187981) (lf 1187981)) (node (lf 135802102669479) (lf 105013292859412) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843423) (lf 7748479264659274694668) (lf 1843423) (lf 1843423)) (lf 3318163)) (node (node (lf 14698373275) (lf 100067235512366) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 909832139498405930) (lf 1564859) (lf 1564859)) (node (lf 15638257865) (lf 11140382756) (lf 15638257865) (lf 15638257865)) (lf 3293509)) (node (node (lf 1466531) (lf 13825065036) (lf 1466531) (lf 1466531)) (node (lf 50033081294923) (lf 1044943978019749958) (lf 50033081294923) (lf 50033081294923)) (node (lf 13724936101522781798452) (lf 11409260586) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3539313))))) (node (node (node (node (node (lf 286725) (lf 3309941) (lf 286725) (lf 286725)) (node (lf 10846928735012479320070) (lf 16643981388) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99739700883462732043010058) (lf 1098987173548294214) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 139104664576181) (lf 101167015591986) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 900799099506311300) (lf 702640708586242064) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 63225475784723) (lf 122609640030271) (lf 63225475784723) (lf 63225475784723)) (node (lf 16376283284) (lf 801715506637062152) (lf 16376283284) (lf 16376283284)) (node (lf 14020102025499227619420) (lf 1098987168514932806) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 3422724115) (lf 1135017065582231576) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 801722103908155412) (lf 135801968320663) (lf 135801968320663)) (node (lf 12987084341976450695200) (lf 8560172032700990390284) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3260681)) (node (node (lf 51131384569877) (lf 123156980039726) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 1004403883919212594) (lf 614467) (lf 614467)) (node (lf 16712081641) (lf 846774590507466788) (lf 16712081641) (lf 16712081641)) (lf 3260743))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 15637733513) (lf 131956428636256) (lf 15637733513) (lf 15637733513)) (node (lf 51132458639373) (lf 14093639762) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712130791) (lf 1098976173398655026) (lf 16712130791) (lf 16712130791))) (node (node (lf 42333143932939) (lf 123154966773776) (lf 42333143932939) (lf 42333143932939)) (node (lf 1482805) (lf 860290892048072712) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 108860778528776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056863)) (node (node (lf 83417800140907063963435012) (lf 1135026961187029016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711622837) (lf 1044916484390510612) (lf 16711622837) (lf 16711622837)) (node (lf 1925351) (lf 828743699055018004) (lf 1925351) (lf 1925351)) (lf 3473693)) (node (node (lf 720662262378037388) (lf 123157382692916) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630279) (lf 860290895269298232) (lf 1630279) (lf 1630279)) (node (lf 7584211047) (lf 1044938474622779428) (lf 7584211047) (lf 7584211047)) (lf 3162451))) (node (node (node (lf 10000375941) (lf 1335320) (lf 10000375941) (lf 10000375941)) (node (lf 837765199679471754) (lf 9150566955237920948296) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16174932169) (lf 16376389748) (lf 16174932169) (lf 16174932169)) (node (lf 113643749955258445950943288) (lf 111063023042616) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1140973575) (lf 981870486713761816) (lf 1140973575) (lf 1140973575)) (node (lf 64325255864341) (lf 1044940126038065160) (lf 64325255864341) (lf 64325255864341)) (node (lf 104575551798932480008470554) (lf 828739301008506892) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 2023647)) (node (node (lf 5838675991) (lf 117658213859356) (lf 5838675991) (lf 5838675991)) (node (lf 7010609527555859234970) (lf 111063492804644) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443547845) (lf 8560090972305744085012) (lf 16443547845) (lf 16443547845)) (lf 3309863)) (node (node (lf 1826977) (lf 12214435894) (lf 1826977) (lf 1826977)) (node (lf 7896134315035445444742) (lf 1099000916973879352) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1657395039200723048) (lf 16375513124) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3490139))) (node (node (node (lf 13356032135) (lf 1335372) (lf 13356032135) (lf 13356032135)) (node (lf 11745452199) (lf 8043744299713359953998) (lf 11745452199) (lf 11745452199)) (node (lf 12470512453668972421186) (lf 81372987424776) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8389615707) (lf 8560235109484052758588) (lf 8389615707) (lf 8389615707))) (node (node (lf 1224988445433233416) (lf 13422362648) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1098981675520925874) (lf 882810539720867852) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 53332555702301) (lf 6789203536828359393292) (lf 53332555702301) (lf 53332555702301)) (lf 17249018097)) (node (node (lf 6107144219) (lf 1134992876326453276) (lf 6107144219) (lf 6107144219)) (node (lf 139100906021045) (lf 122606687322150) (lf 139100906021045) (lf 139100906021045)) (node (lf 1908841) (lf 9002902902068126203924) (lf 1908841) (lf 1908841)) (lf 3211577)) (node (node (lf 10805813393) (lf 9150485882748046737466) (lf 10805813393) (lf 10805813393)) (node (lf 128106595147973) (lf 1044942872669577284) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443662547) (lf 111061815083046) (lf 16443662547) (lf 16443662547)) (lf 3211625)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282355879) (lf 123159127523406) (lf 12282355879) (lf 12282355879)) (node (lf 129207314800843) (lf 111057050501194) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104933028021) (lf 8560136024794692288562) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9597722763) (lf 1116971880478343184) (lf 9597722763) (lf 9597722763)) (node (lf 102816619602099) (lf 666607518017028104) (lf 102816619602099) (lf 102816619602099)) (node (lf 1761367) (lf 7231952413996934955016) (lf 1761367) (lf 1761367)) (node (lf 14020088513050675216444) (lf 127556905664586) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10134659219) (lf 136347495530520) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 882810540257738772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876645) (lf 108861046964236) (lf 876645) (lf 876645)) (lf 3408145)) (node (node (lf 85837127663781805736280084) (lf 8265105211006091182126) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 1004410480989077554) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 1044932977064558628) (lf 1925227) (lf 1925227)) (lf 3244363))) (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (node (lf 15637880969) (lf 138554572243056) (lf 15637880969) (lf 15637880969)) (node (lf 1495245658989821964) (lf 127556167467100) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 16577880247) (lf 7305757431078695960632) (lf 16577880247) (lf 16577880247))) (node (node (lf 5167489029) (lf 7600959357463881646096) (lf 5167489029) (lf 5167489029)) (node (lf 64325255864371) (lf 1004410478170505224) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120885321) (lf 1098953083654471688) (lf 8120885321) (lf 8120885321)) (lf 909407)) (node (node (lf 10182836931262867980292) (lf 1117024657037197336) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 94905178124558541550665754) (lf 1098983322371915796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 1044916484390027284) (lf 1925283) (lf 1925283)) (lf 3408159)) (node (node (lf 846764701413179532) (lf 7896107282434980642868) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 98530627489893313900199942) (lf 891813887665029176) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194347) (lf 13153894436) (lf 16175194347) (lf 16175194347)) (lf 3293523))) (node (node (node (lf 1105927) (lf 117660831105048) (lf 1105927) (lf 1105927)) (node (lf 8633913991695749628042) (lf 9150666034429723279432) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16175079625) (lf 6567671468958578475016) (lf 16175079625) (lf 16175079625)) (node (lf 141303956283625) (lf 127555697705016) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5301723143) (lf 11677319192) (lf 5301723143) (lf 5301723143)) (node (lf 64324987297813) (lf 14966390792) (lf 64324987297813) (lf 64324987297813)) (node (lf 1126021967331868874) (lf 76971988254732) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1827007)) (node (node (lf 12282159251) (lf 136349911810076) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 122609640030244) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274535) (lf 828743701471100948) (lf 7047274535) (lf 7047274535)) (lf 3326251)) (node (node (lf 1826971) (lf 131953610063926) (lf 1826971) (lf 1826971)) (node (lf 1646665) (lf 12819333180) (lf 1646665) (lf 1646665)) (node (lf 202318730371176) (lf 6936804525309719674918) (lf 202318730371176) (lf 202318730371176)) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 14362632278) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040452263) (lf 9150566962934502342742) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 828737101985251336) (lf 14698602707) (lf 14698602707)) (node (lf 16980599027) (lf 127555966140476) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731956877) (lf 14630469656) (lf 9731956877) (lf 9731956877)) (node (lf 1499191) (lf 945860934504169484) (lf 1499191) (lf 1499191)) (node (lf 12839366271999406604316) (lf 6936804511016068513804) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3162371)) (node (node (lf 10537361547) (lf 8265123215508996046876) (lf 10537361547) (lf 10537361547)) (node (lf 138551150198964) (lf 14966636582) (lf 138551150198964) (lf 138551150198964)) (node (lf 13282160193960349040712) (lf 127553281785876) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3473723)) (node (node (lf 1335331) (lf 113263120072776) (lf 1335331) (lf 1335331)) (node (lf 128106595147913) (lf 1098986074036666436) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846315731) (lf 801734198334734378) (lf 16846315731) (lf 16846315731)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 15503646887) (lf 123159664394326) (lf 15503646887) (lf 15503646887)) (node (lf 1053962173398212802) (lf 13556768842) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16980549861) (lf 107764085456946) (lf 16980549861) (lf 16980549861))) (node (node (lf 11476787339) (lf 95667175669776) (lf 11476787339) (lf 11476787339)) (node (lf 133603213615283) (lf 860280996443275272) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804116164807) (lf 101164197019656) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754468946164) (lf 134154512400466) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12013723795) (lf 1117005965339246616) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136309) (lf 909808494965243924) (lf 66524279136309) (lf 66524279136309)) (node (lf 942187) (lf 9395994636) (lf 942187) (lf 942187)) (lf 3522835)) (node (node (lf 86322065875085) (lf 100067638165556) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953832472922519257092) (lf 1004418177570586674) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040943819) (lf 882806686598234148) (lf 16040943819) (lf 16040943819)) (lf 3375437))) (node (node (node (lf 2483134469) (lf 927831143100301328) (lf 2483134469) (lf 2483134469)) (node (lf 3154468875) (lf 1117002666804346952) (lf 3154468875) (lf 3154468875)) (node (lf 12322920488879339913230) (lf 134153237332060) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9150697582724241866934) (lf 103366441533496) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 702640716170477700) (lf 8265105194513416765456) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 29140480991253) (lf 909801897895477256) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510157849) (lf 6124985642184786214924) (lf 6510157849) (lf 6510157849)) (lf 2105583)) (node (node (lf 12147925139) (lf 810733699934355484) (lf 12147925139) (lf 12147925139)) (node (lf 138001394393267) (lf 122607492284452) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852597349) (lf 91269397528596) (lf 7852597349) (lf 7852597349)) (lf 3178789)) (node (node (lf 221199) (lf 1008905279020564532) (lf 221199) (lf 221199)) (node (lf 118211393167559) (lf 1004418177973239864) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943823) (lf 1098987168514752548) (lf 16040943823) (lf 16040943823)) (lf 3424599))) (node (node (node (lf 9597689991) (lf 1008895937198424092) (lf 9597689991) (lf 9597689991)) (node (lf 4093943821) (lf 1117010363385823308) (lf 4093943821) (lf 4093943821)) (node (lf 123159128375440) (lf 630578720796672008) (lf 123159128375440) (lf 123159128375440)) (node (lf 1153058410315284712) (lf 107764756545596) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 13892722831) (lf 12080021528) (lf 13892722831) (lf 13892722831)) (node (lf 103915996995733) (lf 105012755988492) (lf 103915996995733) (lf 103915996995733)) (node (lf 9224371956382669815962) (lf 6272640659568023879692) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658067569)) (node (node (lf 14429905047) (lf 8043681221830785957916) (lf 14429905047) (lf 14429905047)) (node (lf 4094124061) (lf 127550328922148) (lf 4094124061) (lf 4094124061)) (node (lf 15638257863) (lf 8560136008302017871892) (lf 15638257863) (lf 15638257863)) (lf 3359023)) (node (node (lf 8191210140627507527822) (lf 1116992771199696950) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047028807) (lf 1004411581708681284) (lf 7047028807) (lf 7047028807)) (node (lf 2105585) (lf 7305757421183091310630) (lf 2105585) (lf 2105585)) (lf 3473761))) (node (node (node (lf 9740205143286557491204) (lf 16644333688) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1433745) (lf 9298167937122211463254) (lf 1433745) (lf 1433745)) (node (lf 14698569875) (lf 1044909887320260616) (lf 14698569875) (lf 14698569875)) (node (lf 16846315739) (lf 111063828348996) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731940489) (lf 16912449560) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 9396019212) (lf 101717107957927) (lf 101717107957927)) (node (lf 778331) (lf 9002839847275296391180) (lf 778331) (lf 778331)) (lf 3260675)) (node (node (lf 14698111123) (lf 9298167905236374257692) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 882810541734133802) (lf 516155) (lf 516155)) (node (lf 136905372803303) (lf 846767993437601828) (lf 136905372803303) (lf 136905372803303)) (lf 3178821)) (node (node (lf 417827) (lf 131954818023496) (lf 417827) (lf 417827)) (node (lf 15638012041) (lf 945864779774967878) (lf 15638012041) (lf 15638012041)) (node (lf 68727597867061) (lf 107763548586026) (lf 68727597867061) (lf 68727597867061)) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (node (lf 1515687) (lf 123159932829786) (lf 1515687) (lf 1515687)) (node (lf 8634058124478159274122) (lf 115455097012306) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9298276040563618513076) (lf 9002902918560800620594) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13624500363) (lf 109960827043856) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273753084066) (lf 1004400582565707784) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108007568553951430) (lf 8560136001704948105224) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105000128700) (lf 134155988795496) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 14161436819) (lf 1117010363385823256) (lf 14161436819) (lf 14161436819)) (node (lf 1405189058262892568) (lf 105013293318164) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1925349) (lf 134149814779916) (lf 1925349) (lf 1925349)) (lf 3293461)) (node (node (lf 103914654638229) (lf 12080218164) (lf 103914654638229) (lf 103914654638229)) (node (lf 15369576645) (lf 12819251250) (lf 15369576645) (lf 15369576645)) (node (lf 15772246187) (lf 12348489764) (lf 15772246187) (lf 15772246187)) (lf 3408207))) (node (node (node (lf 4630814725) (lf 85764256006168) (lf 4630814725) (lf 4630814725)) (node (lf 102816082649227) (lf 8043744296414825070664) (lf 102816082649227) (lf 102816082649227)) (node (lf 16040714439) (lf 15571083368) (lf 16040714439) (lf 16040714439)) (node (lf 66528306077753) (lf 107764488110136) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85771370446980) (lf 10469212184) (lf 85771370446980) (lf 85771370446980)) (node (lf 33538930286613) (lf 1004418174752014344) (lf 33538930286613) (lf 33538930286613)) (node (lf 1549291054145536024) (lf 81373255860236) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 2056431)) (node (node (lf 12147925125) (lf 102265050841116) (lf 12147925125) (lf 12147925125)) (node (lf 102816351084699) (lf 122608700391460) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564517) (lf 6789203541226405904404) (lf 7852564517) (lf 7852564517)) (lf 3326245)) (node (node (lf 1319067) (lf 9298140896832749518900) (lf 1319067) (lf 1319067)) (node (lf 127007083520135) (lf 12819300408) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040714415) (lf 753700) (lf 16040714415) (lf 16040714415)) (lf 3277145))) (node (node (node (lf 11208351879) (lf 12215148598) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 1135026961187029068) (lf 1433647) (lf 1433647)) (node (lf 131956429357200) (lf 6567707497755597504520) (lf 131956429357200) (lf 131956429357200)) (node (lf 1153058410315186360) (lf 108864268189756) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 13892706439) (lf 1008905279020367896) (lf 13892706439) (lf 13892706439)) (node (lf 134702859493557) (lf 860285394758287372) (lf 134702859493557) (lf 134702859493557)) (node (lf 68725718605901) (lf 9002758782482003574796) (lf 68725718605901) (lf 68725718605901)) (lf 8657969249)) (node (node (lf 3825410069) (lf 963856087936237596) (lf 3825410069) (lf 3825410069)) (node (lf 8389107765) (lf 134153237332004) (lf 8389107765) (lf 8389107765)) (node (lf 16577781959) (lf 8560172037099036901396) (lf 16577781959) (lf 16577781959)) (lf 3522863)) (node (node (lf 6509830173) (lf 113262180548666) (lf 6509830173) (lf 6509830173)) (node (lf 4899512329) (lf 945863680263340100) (lf 4899512329) (lf 4899512329)) (node (lf 7718199347) (lf 7305793449980110340134) (lf 7718199347) (lf 7718199347)) (lf 3162467))) (node (node (node (lf 13490004103) (lf 1008919577168183374) (lf 13490004103) (lf 13490004103)) (node (lf 1466419) (lf 9298167939321234718810) (lf 1466419) (lf 1466419)) (node (lf 16443400341) (lf 7231889363602151653384) (lf 16443400341) (lf 16443400341)) (node (lf 16846119099) (lf 134153572876356) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805715081) (lf 981894675969933336) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669463) (lf 81370236092436) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827035) (lf 8560136003903971360780) (lf 1827035) (lf 1827035)) (lf 3326211)) (node (node (lf 8043618171440365453450) (lf 109962840309806) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564855) (lf 1044940128319766570) (lf 1564855) (lf 1564855)) (node (lf 136904835899593) (lf 801734195516096548) (lf 136904835899593) (lf 136904835899593)) (lf 3342661)) (node (node (lf 3557072901) (lf 14362001484) (lf 3557072901) (lf 3557072901)) (node (lf 58829174317131) (lf 1044943972181205062) (lf 58829174317131) (lf 58829174317131)) (node (lf 139104933028083) (lf 1098971775352143914) (lf 139104933028083) (lf 139104933028083)) (lf 3424627))))) (node (node (node (node (node (lf 90119) (lf 3342709) (lf 90119) (lf 90119)) (node (lf 10847144912193109418018) (lf 16912449612) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 99740291179273090748661770) (lf 1099000917913403462) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443662517) (lf 9002839868166017318962) (lf 16443662517) (lf 16443662517))) (node (node (lf 2885787659) (lf 9663873040) (lf 2885787659) (lf 2885787659)) (node (lf 63225878437907) (lf 134155384815679) (lf 63225878437907) (lf 63225878437907)) (node (lf 134154513055892) (lf 97865662087176) (lf 134154513055892) (lf 134154513055892)) (node (lf 14020102025499227619388) (lf 127556637229126) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 5570207763) (lf 117653516156952) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 860288693830090772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17248821409) (lf 107761535320076) (lf 17248821409) (lf 17248821409)) (lf 3293449)) (node (node (lf 51131384569869) (lf 136351119769646) (lf 51131384569869) (lf 51131384569869)) (node (lf 680003) (lf 860290894866645042) (lf 680003) (lf 680003)) (node (lf 16175145161) (lf 882803388063301668) (lf 16175145161) (lf 16175145161)) (lf 3293511))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1515657) (lf 136354475212896) (lf 1515657) (lf 1515657)) (node (lf 12249052438445024641036) (lf 14966997074) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16712130775) (lf 127555295051826) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946296333) (lf 131951059927056) (lf 1946296333) (lf 1946296333)) (node (lf 33538930286643) (lf 1004406080123928584) (lf 33538930286643) (lf 33538930286643)) (node (lf 6510272585) (lf 111059801817096) (lf 6510272585) (lf 6510272585)) (lf 1007735)) (node (node (lf 10182728842672787832836) (lf 1080987063388209176) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136351858475188) (lf 12819005460) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990887) (lf 846758097832935444) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 846764701413228692) (lf 131953475846196) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 47834058006599) (lf 882810542673657912) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584211023) (lf 12616957988) (lf 7584211023) (lf 7584211023)) (lf 3195219))) (node (node (node (lf 13221601413) (lf 109955994902552) (lf 13221601413) (lf 13221601413)) (node (lf 1053944579064422562) (lf 9298140907827865796680) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13893181585) (lf 5460866824533992112136) (lf 13893181585) (lf 13893181585)) (node (lf 136905775554793) (lf 945857082992246840) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3154255887) (lf 1008892084880637976) (lf 3154255887) (lf 3154255887)) (node (lf 33538661720085) (lf 1044909887320743944) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357961242) (lf 846753699786424332) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2023615)) (node (node (lf 3691175955) (lf 119857237147676) (lf 3691175955) (lf 3691175955)) (node (lf 9224227824150620029098) (lf 122609103093796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 134155989721284) (lf 97866467393556) (lf 134155989721284) (lf 134155989721284)) (lf 3326247)) (node (node (lf 1269911) (lf 113261912113206) (lf 1269911) (lf 1269911)) (node (lf 8486430125394151096454) (lf 882810542942093372) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 202317723713640) (lf 93469628776486) (lf 202317723713640) (lf 202317723713640)) (lf 3539291))) (node (node (node (lf 7305658333200028598407) (lf 622659) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452175) (lf 9150548944137946316878) (lf 11745452175) (lf 11745452175)) (node (lf 12470404365078690807826) (lf 9002677715489687502856) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389615675) (lf 1044938474623041596) (lf 8389615675) (lf 8389615675))) (node (node (lf 1224996691971784716) (lf 622616) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1098979476296319124) (lf 1004410478438940684) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057693) (lf 7231925394598193938444) (lf 68725987057693) (lf 68725987057693)) (lf 17249018081)) (node (node (lf 3959644179) (lf 8043744272225569259548) (lf 3959644179) (lf 3959644179)) (node (lf 139100906021021) (lf 1044926379995160614) (lf 139100906021021) (lf 139100906021021)) (node (lf 66528037642313) (lf 111060607123476) (lf 66528037642313) (lf 66528037642313)) (lf 3277113)) (node (node (lf 15100813469) (lf 963872580610654266) (lf 15100813469) (lf 15100813469)) (node (lf 110514274869385) (lf 13154902084) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443662515) (lf 11140825126) (lf 16443662515) (lf 16443662515)) (lf 3260777)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 11745419399) (lf 136353267253326) (lf 11745419399) (lf 11745419399)) (node (lf 120410416439435) (lf 122609103241290) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712114405) (lf 103366038880306) (lf 16712114405) (lf 16712114405))) (node (node (lf 10403029131) (lf 6641530507245635469328) (lf 10403029131) (lf 10403029131)) (node (lf 100617462112403) (lf 105012487553032) (lf 100617462112403) (lf 100617462112403)) (node (lf 5839151175) (lf 7305739390291907379208) (lf 5839151175) (lf 5839151175)) (node (lf 14020102025498824769596) (lf 134153975529546) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10403094675) (lf 138546787221528) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 882786897200971796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 111060070252556) (lf 942181) (lf 942181)) (lf 3457297)) (node (node (lf 85837127663781805736280076) (lf 9150548926545760272430) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 891817741525762098) (lf 1728707) (lf 1728707)) (node (lf 7449960523) (lf 11945787428) (lf 7449960523) (lf 7449960523)) (lf 3260747))) (node (node (node (lf 2483101701) (lf 734172510832263184) (lf 2483101701) (lf 2483101701)) (node (lf 127555698213000) (lf 138555109113976) (lf 127555698213000) (lf 127555698213000)) (node (lf 1695823) (lf 1564764) (lf 1695823) (lf 1695823)) (node (lf 16577781975) (lf 7748479288848530505784) (lf 16577781975) (lf 16577781975))) (node (node (lf 5167620109) (lf 9150485859658302554128) (lf 5167620109) (lf 5167620109)) (node (lf 33538661834789) (lf 891817738707189768) (lf 33538661834789) (lf 33538661834789)) (node (lf 5839069209) (lf 127552476479496) (lf 5839069209) (lf 5839069209)) (lf 115457138689183988937637950)) (node (node (lf 10182836931263069331460) (lf 1135043453861691416) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 94905178124558541550600218) (lf 1099000914557960212) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990819) (lf 9932406804) (lf 1990819) (lf 1990819)) (lf 3473695)) (node (node (lf 270363) (lf 8265042163909842763828) (lf 270363) (lf 270363)) (node (lf 98531217785703672605851654) (lf 909828286174543928) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194343) (lf 1098986069003108388) (lf 16175194343) (lf 16175194343)) (lf 3342675))) (node (node (node (lf 2617319431) (lf 123156241842200) (lf 2617319431) (lf 2617319431)) (node (lf 4093992997) (lf 9298276015816687157320) (lf 4093992997) (lf 4093992997)) (node (lf 15101141137) (lf 6789032397843495747592) (lf 15101141137) (lf 15101141137)) (node (lf 141303956283577) (lf 134152767569976) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5301985295) (lf 963865983540641816) (lf 5301985295) (lf 5301985295)) (node (lf 103916265447603) (lf 1098983321566609416) (lf 103916265447603) (lf 103916265447603)) (node (lf 999919527894007962) (lf 1044912086343516172) (lf 999919527894007962) (lf 999919527894007962)) (lf 9445859000902036996286)) (node (node (lf 14429642899) (lf 138548935098396) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 12818546724) (lf 1548349) (lf 1548349)) (node (lf 6912794663) (lf 101165002326036) (lf 6912794663) (lf 6912794663)) (lf 3391789)) (node (node (lf 1237135) (lf 136351656640566) (lf 1237135) (lf 1237135)) (node (lf 4899528773) (lf 12617244732) (lf 4899528773) (lf 4899528773)) (node (lf 16175194345) (lf 7231952430489609371686) (lf 16175194345) (lf 16175194345)) (lf 3375457))) (node (node (node (lf 9739988966106397196292) (lf 14631067738) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040452239) (lf 9298140915524447191126) (lf 16040452239) (lf 16040452239)) (node (lf 16309215443) (lf 846751500763168776) (lf 16309215443) (lf 16309215443)) (node (lf 16980599019) (lf 9003056046445689634876) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731956873) (lf 15033171992) (lf 9731956873) (lf 9731956873)) (node (lf 31339772796967) (lf 1004418175020449804) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492374438441861148) (lf 828739303424589836) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3187075)) (node (node (lf 12550643867) (lf 9150566931048665137180) (lf 12550643867) (lf 12550643867)) (node (lf 1135011022429913244) (lf 1099000915765919782) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 13282196222757368004680) (lf 9003056024455457079316) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3506491)) (node (node (lf 303139) (lf 117661166649416) (lf 303139) (lf 303139)) (node (lf 15638012101) (lf 1099000917779185732) (lf 15638012101) (lf 15638012101)) (node (lf 16846315699) (lf 9002812842170206535722) (lf 16846315699) (lf 16846315699)) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 131955757547606) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982089117834) (lf 14966931530) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104664461493) (lf 9002893911361545863218) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13624270987) (lf 98965710602256) (lf 13624270987) (lf 13624270987)) (node (lf 102816619585683) (lf 765686709819359240) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211661586583) (lf 7231970428395444469768) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606975676) (lf 15570108508) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14161207443) (lf 981902372551442456) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 1004413777510744084) (lf 66524279136281) (lf 66524279136281)) (node (lf 942115) (lf 1098955282677727244) (lf 942115) (lf 942115)) (lf 3178773)) (node (node (lf 103914386186389) (lf 8264961099116549947444) (lf 103914386186389) (lf 103914386186389)) (node (lf 97926681079912863791333380) (lf 105015306584114) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943787) (lf 891813885987192868) (lf 16040943787) (lf 16040943787)) (lf 3391821))) (node (node (node (lf 4630618117) (lf 963859940119330832) (lf 4630618117) (lf 4630618117)) (node (lf 7181033515) (lf 8043708267617806041160) (lf 7181033515) (lf 7181033515)) (node (lf 13893198023) (lf 134155384815708) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 9002857885863061717048) (lf 2039929) (lf 2039929))) (node (node (lf 702640716170477700) (lf 9150548910053085855760) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64324987412517) (lf 1004413776705437704) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120967193) (lf 6789068428839538032652) (lf 8120967193) (lf 8120967193)) (lf 2105567)) (node (node (lf 99516339626117) (lf 8264952078723155656732) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916399583387) (lf 105015708942372) (lf 103916399583387) (lf 103916399583387)) (node (lf 7047258181) (lf 6567806583544469602324) (lf 7047258181) (lf 7047258181)) (lf 3195173)) (node (node (lf 188431) (lf 1135006070465986612) (lf 188431) (lf 188431)) (node (lf 127007486189767) (lf 122607895281720) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943791) (lf 13556596772) (lf 16040943791) (lf 16040943791)) (lf 3473751))) (node (node (node (lf 10134560903) (lf 11678277678) (lf 10134560903) (lf 10134560903)) (node (lf 164929563033612) (lf 1135024762163740748) (lf 164929563033612) (lf 164929563033612)) (node (lf 131955221397648) (lf 8559919828922833928200) (lf 131955221397648) (lf 131955221397648)) (node (lf 9445854497302812360888) (lf 9002893916859104002108) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11745222795) (lf 900818886352863256) (lf 11745222795) (lf 11745222795)) (node (lf 134702859460787) (lf 122604942032908) (lf 134702859460787) (lf 134702859460787)) (node (lf 53332555817037) (lf 6936723446222775697420) (lf 53332555817037) (lf 53332555817037)) (lf 8658067553)) (node (node (lf 963870385950048390) (lf 8265042150715703230492) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107771) (lf 1564708) (lf 8389107771) (lf 8389107771)) (node (lf 15638257831) (lf 103364025614356) (lf 15638257831) (lf 15638257831)) (lf 3408175)) (node (node (lf 1318945) (lf 9150593966940080570422) (lf 1318945) (lf 1318945)) (node (lf 4899528713) (lf 909834883244310596) (lf 4899528713) (lf 4899528713)) (node (lf 1990771) (lf 846767995585265702) (lf 1990771) (lf 1990771)) (lf 3490145))) (node (node (node (lf 9740205143287027277830) (lf 16912769148) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1974447) (lf 9150666042126304673878) (lf 1974447) (lf 1974447)) (node (lf 8929206034056095482002) (lf 9127100424) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315707) (lf 115461874925636) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731940489) (lf 109956263641112) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957911) (lf 14966423564) (lf 101717107957911) (lf 101717107957911)) (node (lf 778327) (lf 7231970430594467725324) (lf 778327) (lf 778327)) (lf 3285391)) (node (node (lf 12550627467) (lf 9298275991627431346204) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 882798991828877354) (lf 516151) (lf 516151)) (node (lf 136904835915977) (lf 891803990382395428) (lf 136904835915977) (lf 136904835915977)) (lf 3195205)) (node (node (lf 1368227) (lf 136352864600136) (lf 1368227) (lf 1368227)) (node (lf 1044945627757707400) (lf 108864469696582) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13724936103172250681444) (lf 108863060230186) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 1368201) (lf 131956025983066) (lf 1368201) (lf 1368201)) (node (lf 51132458688581) (lf 122609640112210) (lf 51132458688581) (lf 51132458688581)) (node (lf 8121147479) (lf 111062620389426) (lf 8121147479) (lf 8121147479))) (node (node (lf 7453250302387237781643) (lf 9664299024) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 860288693024784392) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 999917328870719638) (lf 103363220307976) (lf 999917328870719638) (lf 999917328870719638)) (lf 140754468896956)) (node (node (lf 7748434236364146507923) (lf 1135024762163740696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639157) (lf 81370236551188) (lf 12416639157) (lf 12416639157)) (node (lf 1990885) (lf 747678904554389524) (lf 1990885) (lf 1990885)) (lf 3326229)) (node (node (lf 103914654638221) (lf 113261777895476) (lf 103914654638221) (lf 103914654638221)) (node (lf 13490495621) (lf 14966734898) (lf 13490495621) (lf 13490495621)) (node (lf 1126030764498567338) (lf 1098979471933243428) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3457359))) (node (node (node (lf 9463472261) (lf 100060054863896) (lf 9463472261) (lf 9463472261)) (node (lf 129205167055019) (lf 8265105225299742343240) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893165199) (lf 1099005865245966440) (lf 13893165199) (lf 13893165199)) (node (lf 8121131065) (lf 891813887463702584) (lf 8121131065) (lf 8121131065))) (node (node (lf 85771571798148) (lf 900805692213133336) (lf 85771571798148) (lf 85771571798148)) (node (lf 64325524332597) (lf 105012488011784) (lf 64325524332597) (lf 64325524332597)) (node (lf 1549304248956272664) (lf 747674506507878412) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 2056415)) (node (node (lf 810733704834072708) (lf 109961632350236) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 138001260109995) (lf 108864469516324) (lf 138001260109995) (lf 138001260109995)) (node (lf 6778560549) (lf 6936777493816350752788) (lf 6778560549) (lf 6778560549)) (lf 3162407)) (node (node (lf 1319063) (lf 9298167918430513791028) (lf 1319063) (lf 1319063)) (node (lf 127008023109831) (lf 12348809272) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855513644349823500462) (lf 134148203970596) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342681))) (node (node (node (lf 13355835527) (lf 12483584058) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 1117015860944044108) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 6936642379230459625480) (lf 1728595) (lf 1728595)) (node (lf 1153058410180968632) (lf 8560199080687033729084) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 13892968591) (lf 12214255640) (lf 13892968591) (lf 13892968591)) (node (lf 134702591025301) (lf 1004400582834143244) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398229021) (lf 6567806579146423091212) (lf 51133398229021) (lf 51133398229021)) (lf 17249050873)) (node (node (lf 3825410057) (lf 981870486714155036) (lf 3825410057) (lf 3825410057)) (node (lf 68723570810909) (lf 1004400584578973734) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577781927) (lf 107762072190996) (lf 16577781927) (lf 16577781927)) (lf 3162419)) (node (node (lf 2214797329) (lf 123157785346106) (lf 2214797329) (lf 2214797329)) (node (lf 57729259970569) (lf 1004418178778546244) (lf 57729259970569) (lf 57729259970569)) (node (lf 111830139851395719213236274) (lf 107763280150566) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3195235))) (node (node (node (lf 9731907717) (lf 1008923975214694486) (lf 9731907717) (lf 9731907717)) (node (lf 32439284441139) (lf 9298276025712291807322) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443285653) (lf 7453250292487068925960) (lf 16443285653) (lf 16443285653)) (node (lf 9298289549712696230074) (lf 8560199086184591867974) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1187977) (lf 1008916274136809496) (lf 1187977) (lf 1187977)) (node (lf 100617327796375) (lf 747678908379611156) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827031) (lf 103363488743436) (lf 1827031) (lf 1827031)) (lf 3350935)) (node (node (lf 1286173) (lf 11677564974) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 12819185706) (lf 1564847) (lf 1564847)) (node (lf 16712016101) (lf 11408850980) (lf 16712016101) (lf 16712016101)) (lf 3162439)) (node (node (lf 6778429477) (lf 14630469708) (lf 6778429477) (lf 6778429477)) (node (lf 50032947060747) (lf 13289119814) (lf 50032947060747) (lf 50032947060747)) (node (lf 16712114419) (lf 127554758180906) (lf 16712114419) (lf 16712114419)) (lf 3178869))))))
set_option maxRecDepth 524288 in
private def p31209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc0dd46fd8e5606ea085c7150215003637e800c8df31be400646f58dea0032378c6f100191bb6376800c865b0dd4196432f86ea0cba263c4f5098d124e27b8492886313e4218443589f210d2202c385080910261c2840888d70e1c2354f7b86f63dea76dc4fd1db53db60fc8f6c9ecf0dec7b34f9183c63cda792c38d1e493c9e1c68f269e5f17c47974f11871a3c427c7c1e70a11148602d85209dd707ec7754f1b871a3c6a77dc3831df53c161c48f049dbb0e2476e4f0f89fa3c3a768c37b1da109ce1bf827288831404220424583f20912124c1f90491091e0fc824687470e241d144cd89fa133220ec38d0839105e1c68416882b0e3420a430986fa0c22186c37d06190c3e1be830e869b0dec1a6434786f60d1a1a2c37b0689086e0fb821a849707e4125429b83f60a6a14fc1fb053d11de1c7847687930e2c1e444a589fe1292251c4ff0945128627f84a0860f0df4183430b86fa0c2a151c1fb05450a760fd829c854307ec150424d83f209321e5c38b07950f1e1c583c687870e2c1e143c587160f1220cc38d0831106e1c6841a893b13fc24e449f89fe127a26ac4fd09a9134627e84d0899f13f426744d389fa134a7c0c38b1f013d760fc8f5c9dcf13fc77341ad83f606b2778c37d1de11e0602387809f1b150430e472d8e5a06ea7c5c03b07313e267a183989f0f149c30e4763901e1d8a402c5f907321dec4024f858e3a20127c1c05900ca0fda7c0c0650ac20f2a7bfc1fb0ce619b415140db81b6035c013439987020e627bec1dd0fb60634394c7730e513dee33983469ef308fc1a34f778b5e16b4298480d901e2032631cf7718c606140c38c4698c7318c0c08c549eef317c628818319353dd635986bb0d293dce1c0803b02563d0c1cc4f699ed225327b8c4ff0c5e0ee42514f6f87ee10dc1e54f6d871a16742984f6b808a3b621a4c37b06911d363b8874c8abf157c2ad86ce851307d41444f6986aa27827b3c67306913c263708f089ecb152c028856f1ec701d4764c7e90e0f1f3438347559d921d521a5c37b06953d861bd867306953d7e0b781a89ebb167404e824a9eb714dc2b74f598b7616dc29844c1891e13027abc3f7087a0f2a7aac4b9147d3d4e25884ab095e29227a8c15f02b632da7a7cd151a1e107c6834f4d87be14dc1cc4f4b887210724cac3151e96265418b89a89e970c5446a4f498d761ac432e4f478846108473c4f458bca120a3bdc7cd0ef51c763e6871c9e871df438fc7710e3d3d062128c589e7f16a41bc80c704bd3cf636a866509ba1a2c2e48f3b902e20643f84f398b52172279bc4f30dba141279ac7490e691c5e3af87168ca70e2c28084ff0795192e32586530d9d3cce0ad812a8ebf204c3af4f319b5a14f473e4f2f823a11da796c7030eed3cae01883969e530e2c02f80df07953c9e04984169e4b05c40b684169e4720943aa4f218fa21c8e40c87229e3f172c78ecec90f3502fe337866d0a6102ee05d8011017d3c6e04984189e33166420c8415004219d42984f17836a039a78ac6710d353c4e0b284c89e23024c20d4f0f8cea11cc26847d78fb21f5a786c0451d5e009a785c37b0cf63c262d686ce8a1313ec2844f0789fa0dec33e86ce9e0b01241d14f038aee1952780c60b0d3106b62f8811d053d06ae0d581bd03593bfe15c810502593bf629c82009df7153c02983b09df301cc769c7370e07205438147e581f602e2379c7750731197e3bb86f30fca3b4a32dc65f0d66196a77bc6e10d293bd6377877487270e041c945218a42146c1f583c69de700fc779439b87020e6a779c0f7017103ce0cf80f301693bc6319815506151e2e3c588130ee93bbe3c588130e693bb607b80849dd717bc33e82a09dd3041c0964ee78c6605542504ee5825a3b8e39c871b8fda1c6a770c1bb0f8620643964edf8c8e19343674edd808e0e8a76dc67109a13b6604880b49dab0e3476a4ed79d5e04fa76ac59d013a106237dc5350e061c1c37986fb10021fa42fc8ed38a2615ba768c67b068d3b3e048826504913abe087810d03a91eae071806b1d5e1eac017802d005202fc05c808f01262d6c6978db708fe068423d8dc51b4e1a746de8db9099e1a0c26189248f5700c40178dac800b1534002856f0e7f1eac39f4eaf805e00ac668469f8a0216f4220469d8d3a1ac434f474783f60b6475746ff8dfe1d1a766c7450f0f1f343c34ecb8d5e172c4118ec9904a1fba3bfc8130f151bbe377877e800b0014000854d04113b1e3bf87ab90261f8a3a4c8130e911bde37b87aa9d8b152c1d74ec38ade3afe37987e48f03150c75f47618de61e023a0c741102a1d82760c8150e813afe1c483ef07451e4637d87909d7b204c39f474b90121d2a75dc54d0add3ae60758eb78faa1c3e3fb870e9d6b053c0a980269d6705440a680269d6319c40b884d0939f02ac2154315939e0c6418a88de939f273c18988f29d5f04442f3829e9d5b06fc0e381a89d57243452f84ab14a93aa672284211c793a960e081c903513a8e67f84251cd1381e7038ea31d4a36a41548e109d4f190c0af890c9c0f381c15f82a705763642752c2ad05863612751cea31c0f381c15982c91b05381e6cf82af1c0d3a8e6c98e03056e38da750c05d00c207521cac38107293a7e74f8ea1005600bc6594ea19d3e316c01a8c469d3f00b401980391891) (ReplayFast.packedGroup 6 0x17bc7f5508f8cce1a2a846c5451db9422e30186151eb1422628490278d66128a7f6c0cf1fd93f5e81386849e33136433286d703ba3f5c1af8f18a10f07940d44f5b87b63d6a842c02f0a7a0b0c841c07521033b4c100507f82f619f4268507d8dbe182c32c507b8dce196283cc0d101a6009a83bc6e71f1d05860528161031d41d6318830ea0e71b5c26c8504a0e31b9c284506f83c6402a7e9c36104663f4a7dbc4e91f6d41b629f83989f6f0d647db4a79896e12ac53c506b9d66009c147830aa0d3169c2e44f0d812207e478642f3862e050c31082f2a0cf419c726863f1d39419e31d86431c9d418e7aa892911fe12b448c4f559ea63d54539491d923a418a832c4b50966232248ec4b512393cae3328f2aa0c7418452084b711f5418625484ab1205247625984a712393a2e7a78f471d15417e25b8eaa8237046c08b81d4a0bb12a4461497189c6139426b8970919711b424e48c19196138c27388c09197243c27288caa0b704ec0d1505982de0d8c0d1505786f605bc0ea505582de0d2a829c20d04e53ed61198fb4a0a30674757504f854a40b47035017a02e0e5a800c36720013ebe3358fae9ecf05bc7b34ff98e663fe2781c1db0e221c9c781504d9fae3ade75b80e6a0971b740f190068e571cac0735049807e02d2823c46d094140e681c817505354116027820aa07306b481c829ca087166c1255041824607640c6503f83ba3f5a81ec6650d1540ee81d897309d2297a81dc4e709c6258a81cc5ef09a140de0208084a06b053418350338f3e1f52818c16b02660692817c4af13ed40b6088829aa05705542514f199e321a22814c47709113cae36b8f2aa04f3c642825025895629b2811c16f034d40860bc84d2a03f006c09f501d8daa076c0538f009e9b3d34074501b9042063a7dbc1630cce3edc0c750199d7e1462196c46d1dcd059e0b3832ca02f15bc80acebf0eed404e360869aa023117c241500f8aba0f22806c47f0d393ee612482450b3a3ee23e1c7c30fa1402e06480e6a0133f241cc50078b4e0324780500582d605b4013500383aa0bfc139472b8e1e1caa3cec7c30f3940060b78f609fff159403483f69ffb05ac09981a68f171e2c1cc4ffb8b521e6c7fcc7ef0b913fde2d487d50fea17227fac6b30d761a6a7f9c6e31fc13fc631586ce9fdf0fec7f6c5ab08653fae2f586ce9fd316ac12f4fe78ade3f9675f87369fc719ec1a54fe18ce61a6a7efc0c70b523c027eec1c91ec13f6e7a680e69fb3031c0734fd789ce3f5636b85049fa7058c333832e9fa319c47d54fcf84660cba7e6c6e30a113f2e03680e89f931cf43be4fc79e461c2a7e2c66b07f613227e1ceb306193f0606784349f7f139c7904fbd8cfa1352790c1dd014e3e4479087d5036a1c3c0734f9b8b4e3e6a7ddc045016d3e8636a84e902ca19941fd868b1f4213227dcc17b09a51cb6391872c9f6f1a2c410c72910413ed60b4866b065d3ece7878f109f63180c34a4faf82d213227d6c6d709c63cae79585049f5705c42694fa98b4e10ca7d3c56107913e9633284c89f431dc440f4f2183ba3c827bcc6d51f423e42412c667104a16a411987ef1e461da47bc825e9f4705ec33e84d28b9b1b0c25145c78b9a1a8c2e34fa18fa21f543fe87f51f3f1a2c35485c89f3b13fc2368eb09e433e44790818e9f3703242194f998fea172a7cbc163031d3e5633884d29f2702bc12d4f79836a0cba7b7c5050faf1f5c3fc4f659dfe03a27a6c79b0e153d2e2d582608e4b1c3c3924f398dee1de2799cf3b0d153cae3458f198ffa1f4278bcf911d6e03a275cc1e301563ae42824f1380aa015c0ea4f098df21cba781cf17031d1f7e0dd87de9e03039c2e48eff8e261fea402c53b10093bf633288129d9f03240744ec5823a17c415046f38a761bca416c38d1edd20ae1c68f4a90530f647b24827805a3cca412c6d51e71208e1bf8f78903300c47a648178cde3c2240ac3811e55204e27a8f12901f0e0c762480983de3bf2079c03f01e5200e1c68f188fef00ec77f47d98c4a3c0a3e6c6df1e011f160fc8ece84bf0de412f423b83e608ea205c38508151416279850487570e0c1d543b187060ec2179c37705e5082e0f8820a840f07c4103420983e20822102c1f1040909861bc8260880f0e14203426386f2098a100c1ef04010a2e0fa828a872f0e041cb477380760e52234c38708d10eb61c183ac875f0e0c1d743b387060eca232c38708c9119e1c38466898b13d426244c989ea1322219c4f908651c563b9871482171dcc085475d8ee61d72389c7730e2506ee3ec81ba8e4f1f6439347998fb21e623d0c7d90f411dc63ec87c48e231f64388400d8ee2003239ec7710e791c263b887088df31f3437c47ad8f9a1eb23fac7f70fe91e7e3fb879e8eb31fdc3ac47518fee1d422efc80f0bbd1ed640787b48ffb206440b47c390321f0a3cbc8190f2d1dae40c876a8e9f20643a74733904a1cca37ec8250df91f0641287c08f6320943d8479b904a1e6a3b4c8250ed11fb63f688028f971fb43e547bd8fda1ef23b3c7ed0ecd1e36404878c8f7720543dd4765902a1d92398c8130e611bb640986ec8f4b204c3d246af90521aba3f0c82d0d5d1f7e41586ae8fbb209c357473390461aba2efc7fd0bbd14663ef85188e631f7428c472f8fc214620ddc73103751cae39781ba8e2b)) (q (ReplayFast.packedGroup 6 0x1b0435c81c3039601445c98c0909822c8c5698b2d0a9614d431d856f0fc61bbc40783b1085e123c58c90c11606142458e81f50bb630b439884d30b1a3c6a260c051079a0df4016815b00ea1c14381871b0f7a1cdc5748c3f09820c9c5a982a50a7a0802260c15b06fa43745dc84c1062a308441390c1020a2e62574c02d02b62ba45a290c117422a545ae4fe7843a4372604c3ef17260f3435c81c308f2438c2848fe7005a01440ad80750e021bbc3d28c091842123c0838c1b8762144c2344c098a96203c1d8842f091e436460d8c0912520fec25489209fcf014436390e103a2128c1be8b231632152c24783b10f121cf450c8643160e0c9c15290ed15f52e4e02883cd06f61ae41be86c70c6e195430985ff08f20a745c98b2316322c0c2a5848f02121774771c3b108d22fde37b878497270f345c94bf38a722eae7f38808972700b4028815b00ea1c143de84c118422e4c54a8b4896f32da487086b903862fec5578b11005a2de42848bab0bfe2fca5d5d0e117ee438c0ad802d06fa24a43218bab064e181c5f9cad9167d24a649184d712512de65b490e11622056c5fd86c70d721954602863b11e517de48183a3043e0f3487086c10d72070c0e586c708fe11ec32a84d10a123b8c5bc8bfb180a2fdc5f985350c7617642fb90e1100e1cf459f837b06fa00bc40482b7054a40b45c74c2d8a6a15bc3f387ed0bef17dc27184dd14f52de60e186b90a12072c36084d10d8e195487081d1094643ac6168c21091e2de4610848f187e30b40e186b90a121b1c32a90e103a2128c360837d21ba2d4c193802f05b60b448728699179612dc3418a74a1d7014435c86c70caa43840e884a306fa152c8758c29091e0ec43c4873d1432437419382a516ba43b60178808a1d7152c29a863b0ade1f8c377880f076210bc24790d918120fec874c92321cf12ac53d4ee383861ae428481cb0d821344363865503a2128c77150e580a201d43818737168a30fc5a98b990a7a0adc1004b4580a201d438086ef0a962ba41d8848f185102965b48903074602941f8847f044211ec35c86c70caa070c28481cb0d82134487081d109462d14771caaf158a2b3c55f8ab90c76123c5bcca7309ae29b25a2c6b90d8e195487081d10946087486e8a19168a057c4794b459756123c5d948b5896212dc45a48b9916e223425588b8814b2da448183a304420f345b490e1014a2c8c58883f1151600ac599cb3302be08745834b3380a2152c03a87010dde0ec42478b1908f22cb4574c5350c7620a2052cb69043e1b1c5b490e103a2128c0528aaf108321040ae821d153d21060508b45158a070c35c81cb0d8e210455c8479034a2b3c32a8b789083070c0e5848f034a230a052c03316d20f341bd837d15d2056c420805100ea1c04382871b1dc6029408180af025e0a9414d8b32908713e406781ba814b0e0c0198127014a210c3764ee3806601d4382871b020a20fc05281269083438459f483f820a07d41bd837d00ea1c0438286ed0e3620fc420827f02552de631d88c895d30f34870837d06fe2ba410d804d0032006c5bc815b00660dec1be837f00ea2a54381873710120a94128829b048a2dc25bcc033079a0dec1be8bfb02b62de403a850b0e061cdc10082a5056a0a6c5cc4ae9879a15245748bfb16f3056c0288383006601d438086ef0762123c61090c108f243945cc4ae98a4e149401983cd06f60dfc56c838300a22ba45bc873b10120ad4128824716e12de602880330e0e2d3e0ad807495d307bc019837b06fa0a7415182a502062ba44044ad986f60df40ad8a95171e0a7415182a502063b8a54ac105056a3b8a481d0e106f60df41bf800f0022004c01480490086011c1cf821b0a4a149c2a48557049a0a8c56c890316f2094459f490386f60dfc126890315f60944580490386f60dfc1268903151e094454a4b4583062afa575c5db2189240e1c1837b06fa0a8c1bf824d00a2240c20d8aeb084602245a78b4507b230b25a2c1ef00a20e0c1bd837d05462d1437786ed0762041c082848d08ee2e4a481c6b90d8e438c32a90e721ca2d4c4818b5ca1cf1ae4363865517322e84481c3e102b618ec48150e583de0ad40828ae91012080429e8c3e95d31cd439d86ed0e3a02940964ad986f60dfc1268af115a62ba456e8a8915aa2b641ec82b500a21064404842f0e6a1bbc4074b7b8f5a1cea5a2c701015601ca575cb7b04a22d1256ccaf115a62ba456e8aeb15122b5456c838303ea0ad408280510116202437c873aa1c71b040e5847909a143861be837f21bf1584032821aa1bb4374321863f187d43765dc863b1785436e2c18654a1b30df41bf90d7882a105c2928019043543562a183ef1e09434e04290d1803202da867c73d040143360af8074a19710dc76a50c98a960eaa863c05b0791431631d85f8a17705fc85d497b92f60c5c46650c381fe0212860c37b06fa42fe08e85f1054542f602183a2a1771a041b850b994560c5c4e650b786fe42d62e9827aa1670dec1bf90a8a163179c14e50af87ba0e62856c03d2157202439d877b07b60e62854c09104893b8e0958ee31011429e1ec854b00a20ec2852c039214704ac850cee30401427e01e906ca13b15541e4509b8bba0424234509982ba04aa84bc6b90d8e197284ac7ed0e71424e1ba86670e6542460f188a09fd7) (ReplayFast.packedGroup 6 0x2ae6009801f0fc92aa61f4858a84fb2d5c13e853f17cd09f6860837b06fa2fec5ba827d007a2b3c5548aed15a6041c55c8af90bce27541518ae11786004c00d82010e761c743bd812b073205641e6808515112ae65ba8bc6955343045938ab918422b1401e8aa8958b43046108107007a0dec1be8c3f0bce27541518bb91786004c00d82010e761c743bd812b073205641e6808515892cce009801f01712ae601e90c104522ccc16682010e761c743bd8399079a02ec0bf8ee9025e2ecc0ac8ab91fcb00fc0428eed803202e2599c03d16662f0c100873b0e3a04b40bf80ba97db00fc8694be380262f6e00f80b697870dec1be82a505820a742f38bc2974f0e64583cf3908d12bc61148b06959f2dd456780fb15a52b3e5d3827d16ea2fec5788bc7014a00f407182c104021cec3838c2d0e3a2b3a599c10316652b3e160803d01ea43041bd837d15722b3c08385e7025a0a8c0bf8bfe978f17cc860848895e3029401e80e30582080439d8707185a2bc41158a88974f09f401e8b75218203ec5768ad315c22aa44ea8af8961b13dc2344ae58aaa30a2554c2cd155127561bd837d0bce0b4c14e427d96ea2fec860827d17c62b945ed8b0d00722f1c85b89d5155308042ec81070e6a1cec39c87a50e3a1fb4234812b096217e24eac0e304fa2f1c01c80a513aa2fb41698ba704021cec3838c2d01ea2aa2616c04f02b201ba5e3c2a5059a27525bacbfb06f60df4559902d0a560b546168ae5178e3bb41278b74985b0df41bd902d054a00f461690cf100d30b6616822b18713bb61bd837f13a530b61be837b205a0a9455985d70e8e30b42fc8c40985b0df41bd902d054a00f4100873b0ef60b44559851f0a4e0e641e68637014a080c1178c298ba6162a604c04f00e92fee1bd837d17ce00f45fd902d054a42aa5fdcbe7007a2fec8554c058026006c8614bff8026007c07d80b697f743041bd837d054a0a742f38488975700fc7764b9381f62e22204c4c308112e3e00f82a297130dfc13d4b7b80e63b242b64b798c8615ba5b4c54b0ad92d260af9084968b08047e48396814b2da411080a4967f270c18b89f6967714ac1264b33820e0dec1be90c10546179c6144b1d8586080258cc03107323cb40394b118dde2ba63ba8398901f1c1c55740a5814a203c56ccad90a7214dc59d4ad997c614fc5a9480f814a203c5b44ab386f60df408882a2955f014403a49e78a5618722b5cfe50ad5279601e9009040127561bd837d17da42c45c4480f901e30e24e9c0910499203e407821f1591203e8708bff101e2d5a4c5c77b0731203e5f3898b07b2203c40a498b805e152c1ec805106fe1df43bb87091d7e01cc2b680e30b8209ea407c02f0a960f64028838310321dd43be87770dde1c2475f880f00ea01cc2b6856f03be032405586d90b4e3c0211cc59d013a0932052c0a5073a08e2420cb7b08d120fe01782b7101108e65b480a50a66150c2a2837f06fa146c10d805906f6147400c851f00360a8c0268239159109fe80c856e8473438436381d1094609fc7f383d70d721b1c32a837b06fe0934520898b13ca123c4208b5318422df45cc802f08f608e4591815b107d21066208b5707ae152c2b787eb0e7a0df401788291012057c15282b713cd09fe5fd8b3f171e301401785db056e18ec2fc9095101102965b490e103a21b1c13f84a313aa02947828edd0746010c5578a8b10822a22052cb6913aa09fc05289d295331f9c529905f120d274e1f8821d158a1ae41be86c70cba2a7c32189d293ab08845b449038a720b045d5427f814a2da4481827e93a72434260c4c113a9240e48183ef0d72070c36389d308fe195428487e693a7240c1f783cd21c22a644e990c11566056c574815b0d721b1c5fd8b3f15b2179c32a8c050c762432574d0c106f60df4028848f00ea30845a48703168a1cdc2f38809054a0a72559cb19091e2c424e9c9d3153300bc0168afa93a7438448183ef13a60f345478b3316452a3e0ad88e693cf0c9c5c149d397f62c4459f8b8f005a274a481d0e106f60df41bf8f050746003c00980290436149c2ab82a312062fec5888b3f171e274e0ad8a949207070c35c83d711ee12ac2848a328fcf123475584a90962242a2fbc5250831130618b8a0484ff02945b490e103a20df4363837f094609fc2ab821b001e241c1d185890bee295213fc0a50d8e2da487081d10946241c13f815b02be13043638b6921c20744251890706f61ae41be85f714aa19542ff8325053909fe05286c716d243840e884a3120e056c0af86c716d243840e884a30982241c1be89d306f6279c35c85f714aa1954192847f136209fc58145f78d8e2da487081d109461ae40e184b70a12294a260c6b90d8e19745838a5508fe4372052cb6912060e8c10f80a507de1b1c87081d109460f341bd86b903860df42fb8b7909822a2c562854b0fce2b3c23c90e3157214242478107156618dc30985ff053a2a6454785dd0a7211a42b78ebf0f4d2ace5458107091e2afc2a58ae91532177423487a70ec20eac21790d91566130c48b8a6d15d712dc5354ae9957e2a2c1bd81c303960df42f3829d05a60b5c54f8aa5034e190c0ae818511911f9e2a585350c7615bc3f187e70f4a1fb42c68a9921822ae424781070bb211a22c6c53505722baa260c38312060e8c1f785f7079a))) (q (q (ReplayFast.packedGroup 6 0x302c200840907c20f5455b90f517e1102627d84ff14924184520440189f613fc27e83e317e2123c5368a7309ae295213fcec3100107c61c2910102121bd2066c46121fa30f435b84ff0d8a140432a840117b22fbc31d858f16c6102426180cd17be0f341ea8bf917aa149c1e140cd8a9a07c431d8535070a130c5ef8bf9019a175c13f458f97de18ec29a838509fe13f42808f8117aa152c1ea840909862f7c1c78f2f17f22e3406685d703ea09fa204c4fb09fe13f453344018d8a43f435b865508c230f4200863b166229a2200cc3d080215342a58b64880330f41ed80370a6e434c3ba877f183210243bb8ebf0efa1c2437783810d8a1adc32a84ff09fa29a432086390c862f142408bf90a4e163c1c78f2f074a2e8c0fa873108022dbc2c88f5504462abc568459184460fda200c4fb09fa3bec1d784a909621004490458f950e3af461e84ff09e214045b28c0703e21cc42c9858f0b221f843ae83c30ca60fac0268ad10ada01cc79f8208966314dc289854d0a962d94240803709fe13f4280838f1e5e434c3bc87ed0bf22cc47c08b91056e2d0a598cb5f056e2cc25b2c4ff0a022dbc7c08c0694d300dc29b838109f613fc27e8b651832434c3ba877f081212041c78f2f174607d439880cd14cf43a453640cd89f613fc280840114d2299c25580cc97f313fc27e9094881313fc27e85150bae102484a8c2a96cb00dc29b90d30ef21fb45b28480973f04441504b658a6e13fc27e838f1e5e044c23b85d70bf22d6c15b8b9e88c343f461e8c0f186e022429a91051dc611845f0842107361ddc75f863b1eb5118661e8c370a6a1adc362847b183e195431d846107c20f5456190f517f11186882838509f613fc27e8501220e123c5fc8f8121ea2d9456181f1009e15bc3f187e90dda1c1c23090e700e9441e27f84fd0a0229b453383fb14a93b8e8828001000600dc0158be1158611ec87a8c1f17f2176424783d51dc5441627f85010a9a152c5b28f8117f1440e132821aa1fb43f45955101898611aa87fc5e702220b6415050fd88fa11fc27d84ff09fa305c6198c2717d610842618a5114b212ac48450fb89fa140479350f98a8a43c21d7c0530a9e0eba87bc0fb08a91bd637b86f495d713ec27f84fd09622baa87ac4ff0a02016c1f383c4a1e710841cd50f187e242f2877c4ff09fa140420b8415003e14ac23b4a9f953e1df2875c4fd0a02107604e859d083924562f382a0819b13ec28089148197032c06686ec922b244c2548914a1cb0cc41b650a1a1420492870c4ff09fa421286ec3e309054366198836aa1a710941cd4f8582563e142fd50cf86160c3414890c5842a14c285dc13b034d3fa60678fe894af13fc27e8a5109b2295a856c6190d2942ae7a18126a13312f43dd87769eab18dc27d84ff096e3d5284ac11308ed26e625889b8a10b0e3c797505f859a080280cc05b078940263718f8e9fcf19f40bd834a9f4f0d644704ee980ca3e9a61fc6e50cb92de680a856c91730f6c29b8b78916b22d445c4c358a6a4312610c05304111026044842308112f1e1288c8297732ee415b82b918b52ee662e82cd18d52e862aa83c697330a845cbc52b04952e0e1988f5c96e32fdc2324b2d8662092a593c67109992c8e2ce841a908315340278208907f17640848841107d2c2e19882a09607152c1ec8051075d2c062a6904495f3152c1ec856e95e30bd414f4a9f8e3e04aa4cbc51d0a3610dc1e3801908311fde01a802f18a5194679c839a85172d5c13e8be7132e0a2c57986510fee0abc15a8b0a8fef194429f803d0fee2c2c10081050e761c743bd812d073205fc1e683dd158a2a923fbc03d0a7e080439d877b07321c743288b27020a04b40bf8185079a0f745cc46518a7e00f45818b87058e080439d871d0ef60e6432886130fee2c0c35c81c3039604bc0d3850920ca264e25c89728ca31fdc1be8a9f17061944193428b85d22e84579828b16e22e1a3fbc185172d0a2e29f803d05162cb45e8810504021cec38e812d030a30d2145c0a506f60df41458b0b21662c045e1832b1646264c1778af08517176c29f803d014a0df4082828b04021cd439c875f0fda0a242fc82ef0c6e0c9c5d2428b820a176c29f803d04021cd439d87390ebe1c743f6828b0fee0d642fd499797ce2d5c13e8af9132e2e84173803d13ae1cec38e86c106f61ae4593869506de05fc610812c932f14fc01e8bb9187e2c9c01e89d70e761c741bd899717062a7c0bf8acf06d52a7e0ae812e93af14fc01e8200932f041429f803d014a1cec38e877b025a04ac1cc89d705de265a4ebc17f079a0f745628a9e932f1ae40e1837d0a1212e425a89d70c26265a5dccadd15a62b8408282b504021cec38e909895f32d5c5f3827d164e2f1c5d08b9d1882041457c4ba197722c0c1668ba0978f2f1c61fcb27056a2e725e3c53f007a080439d871d164e2f1c610c10517392f1e16e837b06fa04b40bf836f0c160c9a57cc5db178d1d0657c87350402143c28582890e82081a57ccebd0ebe2be25e3c0390a7a2f1c1004bfb81f602ea5e3c37b0e761ce438e87ed025a42ec2fd4bc38a7e42b25dcc2b7056a2cb25cccac5157d11ae08485dd08d5194632883db17312dc612790b316e12ece19386370add1c5e38b828896eb1bfc3be4af9840e144c1444acf8c320dc2562c0f717d9) (ReplayFast.packedGroup 6 0x2fc600790d097c337046d983d11b592f7e0cc80b4976301145d847878e8a1e1c77d4b6f80222dba5edc05116312f660168c7097ab0cdc1254bc182220a7a408cf9910212ede1ec83df1ce52ed67648072976306845ed813e9753046c23b4ba7841a0c325cac03117290fb61f6805b17412e5603988159e5a20525c8c16f069118e63bd8638970b108467f4b81812202e25b7c01901092db673e8e8f084234725b2c115053d02f61a5905502ee02f25a8c03107be013c4208b3100e52d3621c8f1a968f016c1e34b3d96f20e5a379c099049107d61c086f283e307d40f84a698a6e29a2415c59510552cd626c8f2a952b00e454a4b078daa1a3a412c3571049102626d840895df03d48244aeb80722e42573c03721e5088e29b82229173153445c484386f2210a571c0cf1fdd2b7e0b48fc495af0d847df496782a2259a3fbc03d0fed208e33d882290330e0440c4ac389fa3ac255ec1fb03f22ade1b6837302de0d3231cc5370c712ab629d90ae954f18cc8154aa38aa2154c36744358a0a40cc21a4a9d88da2a4e0b884d0950b018c1e24a6d838e06fc0d24a518ab20f1a520c05f03a9259e109830c92bb03242184919820a2ea2488c911056e0ad46b249119a860b3470e490f921e38a41668d44921f0adc15a8d6e920b3fac15048838a0203540ea484d83ee0e2c2b080be9097212c42685308fcf18dc3f38a53096e241a440c8810956220a47fc5b50a6123f636a85c891f703242d3843491f3024412548478d6a1af434a47318dbe1952376c4d71f211646309865a881305940ee818e87fb1bbc39883fd1605088e1e88f8a819730cc2c88223019613ec27f81c5039a13f4204848f08fe069427886ed14a6137c53546ed89fe13f427284db14a113c627d84ff09fa25744b384d712d110260658479184d0e0e26c890e8447032c2c88479184e151423c847f04462cac87d848f21e213ec27f84fd07062adc0ad8907122e135c48c438389f613fc27e84c314d6294448b84e315d629bc305910684472cac87d84ff09fa140460f8c0f091e43c4561815b120e245c1fd8910819713c42b280cb165611f406689050a6e16441ea822315be2bbc56b85dd0212123c01e8ba6844713c42b280cb165611f42c883d5120a14dc5b683a507060fdc87d8b5b007a0e643ba87770f4a3afc111847d14ce3d6c3218bb517622e148808bb68707159406686ed0b220f545b683830812088c4238b35169a23e424785dd02122c1a423c537007a0e643ba877d0f4a1c245578abd153a123c84d46ed8a6e16441ea8b6d07061bb47aa84090446211c3f4877b11f200f41cc48f990322a4a423c53714ce15a42e084fb0a0203ec22d46ed8b222db41d2856517b113c62b280cb165616441ea80cd120a2db43a382f509e214dc5338ad715c600f4262c643098913c60658b2b16da1d1c17a8bc10b22159448280cb16560f5423e8b6d0e8e0bd487d86c50d6e19742788b4d168e29b42618b5089e3190c29b8a67007a13163208f5a88131b142b286b70cba0f5427f84fd0812190c5da8ae3091e43ec51e8bb109862eda201c2d3053d0ea62f2847681972db410f89050b220f5429b803b07321df438f8121074a15941fb80cb0752120c27e85e509fe11dc081838f1e5e13ec0ae815b15462a7454982b5025a06145c08aa705ba26b21d4c0cb02b62b0a065c591074a15941fb890507aa14dc01d83990efa1c7c3ba8b6d0d6e13ec27f86c509fa140447d88fd11f223fc4238a41155a032c0818107020a2e5483085e70cba184c57840cb87520e0c09380cb0dda07740b2840309e212442478a851dc21312556c4fb11fe13f447e84ff11f600ec1cc877d0e3e17cc2f2847702062d92520c12109fe13f426d8483024e17940818476920b16441ea83a509f613fc27e856515ce290455683f702b623ec47e88ff20c2182c48284d917c1290657384ff09fa2f545ef85e508ee2cf40818539007229048518b6f16d92fbe08390a497ab2b9c090901096df05745b74ae78b220f545b683a50aca03345958ae708fa2f7c2478be117aa2f6610f83f697ab13fc27e8a3d098643ec5ec4bc58bce18725d4c0391dca08025d1c1a11ed52e461608200971b11e432a4b8189563d4c0918613135d2d8e000839894830b045208b6316df088c5d44a418b220f5415a82c10d6e13fc3628565044e2e1432e90e1176a123c1f888fb1eaa29025b2cf73024e41843058f191209164627f85010b212d7e01c905e9687182c1b947198e061c62598cebd0e010826027856f0e7e0822597c09104912c863848788962f013c84149b9962e26e446e4b17895212dc46d4a6d89fe13f4321848f14d92b4604887e4950f03ec22c4a7381f63b62534c3db202d2006186902c819b2d6c06690eb1001299e27f85010a9a152c2c84a49803e04fa4b1c27b043a09ca400c25117011bd6088813e8c8340541cc463987be20522c8cc031f022db22c7c2c31351118e16d837288c31bb42318730819b02840e281cd21fa03345908b17034a108c5978c3d0d6e13ec36286550c761644200c96309b6297a066d0fd08c20334200858f08461adc362865509f613fc755459189fa296a2c7c46121fa0334200842308f630f431d84fb09fa30ac2618a5909fe13f42548a50880330f460c858f0c7610022c7c6b70d8a1952200cc3d08f6)) (q (ReplayFast.packedGroup 6 0x3d2a8e1c6250c4614c28e0c6270ca946fe2c18c3ea37b15dc2be80bea3771b7c34a4d7d99660ae46614d2b9a5635f28dcc1e5034917f62fe8730a36f125c03183c880f3189c251407780f2000403b51b586c641528d9c3c3225e46c62ae86cea35f033c3aa51ad9546162a8d5c1f704e546a67ae82728753122c1d48482a34f017c1e247558b5217243aa8260a2df1b648b7480b90161a1a850c0392141443e294910ea34b09cc13d51a393360d744fc51a183b60d840538c66a33f166420a519d8c161a728cdcef11d8a3b9a8ccc6190d39465e3058730a3073fa47f6812f8f421d6a065c0cb187904a60978003025145161fd85a70daa137433285c30ff21dc43d084c9222706d4219510b8dba1b5c51650af805a42ba616c02d1859439e29f9182a1a71b6c8a2489183be2242840c62b2215400e31690d29f8318a48734f678c5642027abc5ab1f812ab60188aac88e719d42394ee18cee444a60cc6331dc12d362ca8b4c94b70d9c7b34461870e1182440c37f20050e2e1c58f5690ff016c60c48518c320baa427c43d14a110062008a5a9097212c44088509097212c42784b110fd212e25b84a9109546562ca8414a2fb37048be8d18a327026419e811902f946462a885bea31f0ed4553518d838e13425a2c53f007a2d1250bc4ab142d462e47384ab13f945b68b68a269edf1b747b785c8a31314e41ec80511df1461e6ce8cf304a237c26bbc04f00a235da8c2c5391d39460e29b8dc0a30314e429f8e7aa2ff0b6c24545fb8bb217ea8aed15d146945f61288dfe978f31645e38c76a2f7013c77cc02f1df208028bccdad1bea093c72a4de380a2013c6f15177807231828bad08505cd44de30b8546938f0c5c4e347598eda1d647f45129a26e44a26f9ccff1be609446d3517386aa276a8b8c2331fd145be2b385caa2db285425888eea2d7128c83147d78fae171a8b4c1f7045d459e09d82eaa2cb12dc25c89f2a2c7056c6a551618c1a195a8afc54d17e5433e3068658a18b0c7c87a90cea12b0c7c87a81551dc24254862515d896e23da8adc957096e22fa1c5c38b07120fda7a7c11d090d3d1e332816509c2131a745c4e30a0939d67a78e8b1e8e109473a515980a6082a8abc13b0355445e0df8508a0c3445c5034fb1a0c23ec47bb489183b222428aacd4b1c060ad46c951538c0e0b928a3d14711c9454644b88a90632221a771c0531dc5453e01f8084a29b22a44438317113510d636b8434931f12ac4c7498d896e12c44c6514b822612028a4cec521fe120a8a3c31913353ec635e86b51f61098e0678262a28b1b4c514435386a62782538c9151d8a121a496c94913be0d64514492789b627fa48dc92d14e2246c4934a71896e12c4538491b8952246a8a1c559079545062108d5ea27f34bc15c8d8ea27b179c14f513b856e351a89cc471094144de0ee81e1117941ae4b3906aa26b44d41ed83e1192d44d672983dd193944ce5539062a263150c879512f8ab20f0a896c1e90a11449628d9124a257007400c800f04263acc0334a5f94be242a831c91d20c544a647781d912913d5e7ab855907ed449e36586bd0d921ad455190f3224b14742df4a5989d2138452c51238b2a1062047c08f011a0752890c5970491447e04c81d4a23b120c24585e50c39446e0fc81fb10de303c42f511980320f1a4d9c4e309b226ca88bc4e113fd236e25688daa22b015c0ab511386c60a545c851118d6a1b0c86d510f803a0f1a886c5270a5616fa379c3470de60d22883d107061d442e23784a090231b642fa88110c8941ee192861320f5442624e847907ed441e0e3834ca20b0ed424e50fd808a04fa87dc619108d43d60fb81fb061143ce2a8858a91ff16e447f50eb852a0d225c2ce61170a3952239c473152543a68458846a1a70c7c10690d2a1cf08341918ee0a1a70a4418450d1894212740a983c6871f07ec1c785f10a61428e2c4865ca12b0a4418550838796018c187508188de127256fc0e103a9297e51988218972297a3cecadf0d131e74571418d8cca0594344882103193f160578fc4a0c31854423505f89ca0642819c331048d40b600f801b01c1406e1468ef09efb05541874dc3921e24441ec81ae986f3df4282490f921e30dc80d8dc2a05701448538c07964201ca0d7c1af180d406e15c82cd1b1940563c38c20a02306f42684fef863e0baa7cbc0af09ca3e5a378c7030de13e5e0ee83551f2d202e3fe880a986f243c6964911922230da7e2c12303213efe0a9821a9eab42040374f53807a0e6a149c2e705260dc279fceaf02ad3cbe25a84b713ed3c661ce8ee58c36151a754cea919e53b8e2a783b29dc305541864ec380360212758cdff1bea0f446fb4eab9a32341c1e88d0c9c5300bc01a8c589c3b346462c83d91a1936d66578e7b07a63a1a610c54f184136267468d19084239ea5fcc11917f135be63282b5190d319e0b2901b20792ee65dc8ca5079e328a5dcc3dd07ae39ca0d7cbb918ce0ad4644419386620b9a0c8c191035e064a6b2c46d20fd2a0615b8cea904f04144134a77a02a0e4a496ca81125a12ac53b4d4386620dc2585c2d7161534ae15c8d20986f36d469582b91b112f7e0478bde9857010c0424c1f9b5a33442108db69833015c2524c0f82f60d32605cdb71b5a107c6de4c07977231e25fcc33305411f7e31081430fbd) (ReplayFast.packedGroup 6 0xfec43552a18dc619c473a84cd08f21a52439c873106221dc05591ab0daa21ac2d380c91e02077c42251ab81be16f48d5529f8d6a3e3a735ce6b1b460adc705529d8daa1a1a847c6d5211d4a260bd9288a53707ec0fc83651ef51db62db82728d1f079c0d2468d82de0db40d5432f8d1e1a84346416982d219ac19782590ea21db274ac47f08f63a5294cc0170c161aec8de8730a52f0d241a292958b362cba949c0931f75292e525895709c2290a948c367034d4a3e2a685390add42ae01d90aaa51b1b0c35a8654a51718942b150aba1560e62944c1fb03f219f41a6468b89ce1a2a943c53b07313f861b38fe0a50b078c7ef50db87b238e2649c6e521b5323e64783d119254a0e1e983df1c8145861158590a2271b7c8b047658eca1cda851c44d04f541be37390a28f9b19cc1b287cc9f8b18a41864815806220527d2c0ab20dd3b1e7308e55083e39a2378c6f100e937f67638af89a770d9c3708fe09a6f0d6c7e24d219a4234dc15b8d3a9bdb37b415b8dfc8ee31e843b883fb22263e92940c363204549fe229845d24fb0354220527b8b12196a1d3c3a71ead3bf61fd8efca20307343674651807a14fc20f8651220149e6314830895cf1dfc3ba8ae6a4ef05bc1a25275801a1e4c2055273a0ee1872919c28d06120c1c35d9232a43b18a490e4815902a01d28acc6bb0d621962867c6df219d3ade07d8e748a9f153c8ac438989ae1e7200bc38901f6005c1c44d4983c6039a69fc1e310d33adc282438d8b523dba1c4c389071a39d44344d179a7e3522666c1e31edd1cb60a183770e5a4102392c725081130de36e8165024630da011cccd1a2d005e0118017017149c63748f8ea4df071c0df81a6a4db39a4935cdbd049e37ea934d06f1f8e3fa234fc0df0d3d499e13b8248a4cb245476281191db5498e2c191f68327064c1754d919aae369c1668e70935f26bc1648d48935f26bc69882b31a4526be15882cb1b2123764d784b9096623724d7c9af096e235a930c6110cb5497e186855d0c66431a61bc1dd09b630da609c421182535862ae8627218d33a66748d6095bf023c56f49e78a3a279a50bc8f1142e28924e6c9cd11e20c4c4d3525d8582279292dc095012e167a89cc6272271460636186b50cb9439e8c090e71b59496635984a0a4af053c2504b79849209142cd834887270e4c2a68b78a4ab157431383caa4a7068487e4d8d9a5a0ac46c652518a6e153459e524f82aa0f2a4f2c53f13c9493631384a0a49713947b75249a41e4702105c5db055a082a7c4cf8902513df63198f7c9ac335846d7524782be2aba866c04f21992dc65b890a68ac3158410e8ef10435491600c801121854906764856e88ab115413c8452a3bf2c0c7668840932f10dc8e947af813a16741244517a3be1e12234c0970876105a1c3c5270a3e162a093c997086e0e8c00780110bee0f1a038c15b020e0e1c019805107ae123c23485170a260ec43c4871f0e12003409380a300e111a60ad810700660144247846924821eba921c437078d47fe02883d7091e47fc23352418e3e1c2409380a900e1203e407873aa47f1bbc5814e118012049a69fc2b705920b3469f4d499a920ad41638e109a9335641578d48a47b032405380e6831f058c1ac818e98cf13846334f459e8a187291dc60b0d293fc627f8ff0a4733fac151523782aa18cc106830e8363126c1e540eb86660a8a072c0e5036203aa91ac37702861c52919c1c706913d360648f4d11f543ae33b90eaa46314dc1ef8b18a45f1f5c7c8511f848a025488f522d8c1a196a915c6290cb948a64348865004d489e47389c506262672912c5790afe14c279fcf3f03a93386668824f19c1488e29485230b1535866748e17056a3582910c51b0791487e292851d0b1546ae0fc91aaa43b161437283230cb90a3e1478306a43740140d14b8f9bea36b41288d0687db10dc1f6475f8a562e3a144c37b06fa0b4414d420b8a9a0bbc2b787e31d7a1d7c1058009051148660489217834203ec7dd45c58d0e1aa42e2521582e2484e0f381a6a423189c24e520f8c1e17fc298520d86fe16ec367417985ae3bc20bac17902e9479e01f91e6a41723b418b89c8a41319d4298840d09a5481e2f185e5152548160bd867d069105d60ba8026a40711b47b388cb093e1aec31781c71d6a14c420984d4a403072426a4fbd82f63ef233ac6750cf214c28ffcbf707593ce629d8f38a3fb1cf43df51fb89f213d40458593081547e613c80baa3ef1b948e051f58dce47028f9c0931de53bbe777840aa3e3024c02280b8a3df024c05c51eda1921bbc0fa51eb859a43b28eec4f909ea477279cc3991e7247a62ec84f509ee11928f3c093004d479627b84f302b612f48ed87a50f71478e5fb91daa3c31ef43c250c989f213dc86451df8f7a12f28eec089080913b60c184eca3b713d427b810708cd1f26202877f0f91476602883aca3af0df431486ce9647027459151d380ca474a8eac3690d39473e00a802101713a86750821a99d3473c16682b71a81333666682b719d1474e2b083c6a3a318bc25148db8972236a821c3392085473e69482b91b0d47367f5829c8bdb35ac6af841f1acd17a62f685e90d9d129631586cf0bda12922f0c5e30bc21b3a8e5c1db06c2029c0c751c98ce60d328e3cf110cf616741a551c5826604e406d4f4b819e)))) (q (q (q (ReplayFast.packedGroup 6 0x18021fecc3d16b6299c1e683fd0bae0e7429843fd870a07bc29c856d07fa1f8a278c00f1dd90bc602882f0898713ec27f84fd0986123c53784e314d5073636486bf019a167c0e281cd182e107c5f541cd808e147476e84511701071657b8423182d033628e852509fa14048778f27082e1be400880190746194c0e286f915ee0fbc06681210909071637c81c5039a11fc0d28b2b184e2bdc601848f030613c237ccbeb084a2bda264c60b1ee9109e0b283fb084e1e543cd87c108661aa4264468b89ae3cda335cfa7117905e616e81788c571b541b0868a8c0344fc166913a8a4734741288e0087031844300853086f3067c76c42f1891e056c08384bd0f721bbc3d28c1a8503044492942379bfa429a0f6c2a3053e0b5c7f341dd8c56053c24f41bb82f619f47f383490f5e06b47de4141936626d426e89ba803b20c40f6885b1ef6008400a801d25360da405a823710ae031c1bc81fb03ee07e495e885310be029c11981dd15b6337c66a81bb05e20504955885c846f076c429401d803a21da0eec85704663dec1a7875b0ede009612f86a91f9d00760ee8025003a008400a8831257611249148f7b069e21c495b81e31f5908d6053904c83db07b4422831906264b020f6d2bb0df20774335852303f200548e792d1044e08a443984450746439c5c78381006220bc42b81fb046a08dc68e8a8103f607b40fb8cbf1986333c027854d050120be0fd81f919be338c15b8cc08df34acc4184519998a33d415b8ce4850b0b3469e42838c4e1962140c28516020a041418f08850b1d1476086f9050a14623b5cebd1d7e2c041768bb28eb305948204757a3821ac454e466b83ba4aec335875703ba21d422284b310c11d5e22488708cd74aec0ee8585089211143358871002a215c012801d0042078c91480ab1fb21c3c30587d510ca3f5443b466ba39e005429183a303f220cc296cb8f07b645f20eec83103ba21b4296887110a6078c42b866b014e3f6438787d5207e21dc42f867322351c9639191ca8cd7078c7bd834f10ae029c3928fd883bb21540ee449184661d647e941dd90da14b47bd834f10ae20bc41a883b03ba058c11991831fd20fe43ad87570f42210c3b58f571f9e1984335883909221334236883690ab21b4296885710d621f442a823303b6029c7f48fc71fb121ae436886b10ae08cc93480a710a521b6296883110da3dec1a7885710d621dc1b3885f0466460c7f483f90eae3f443b58fb510dd21b643c887110da217243cc87910e13ac62558efa90f3078c7bd834f10d621e442f9289166a21ba43cceb110f221d2758c8570b564adc36b84f306f218843f0875d22e121e619486811ef607ec1b6813b064a4b2a436c1fb03ee3df495a886d095221d2344c6891df914b697191cf0a5a008420c856510ae097400e85230a5207e400a827b089a0e8c1e38e7510f23aac758825117c14b8e42b825d03f2473c13d91a18ba645f2520c063148115de2be85770a61138627091a09e0702a478152e18c161b7c96452df89c63cda96ed00503494a460b792908197080c2af855701954b6e6d482b91b092ba62308ae8a5b303740134f1783c63c5a315c49d154e18ac14f40018002002409552d78a52155c2aa8067004d4b5618f8ed684c716ac131524b8daa40f28d8c1dd249545be28481bf208d3d962718f6e8f0f077c0368f6522dd15ce3c3854e8ae315cc2858570969f00b45a745598ab246c2766cecd184149261108272802f005c9245225802e4892907c017241d479e00b91e6a413005c9044675802e19d2901c017240505d600b8174a437005c90d51c5802e4712802c017200946f600b91bca387005c8e14fc3802e3f0a862c0172189425600b90949f63005c7d8512b802e44aa835c01720d523fe00b88fea1d3005c874508b802e422a83cc01720f13c3600b8f0c9eb3005c7ac4f77802e3dda05fc017017d3ace00b8eb29d6b005c75a4027802e009a298c0170a611dc626e85a70daa19943b8881f0d0926e64dc89a89afb35f4669484b802e3b7c2cd920e8a5f14bc291852d0a52212a969cdc704a2336a968c1f9230d4b3e2c192cd8c4e30fa965c61305cd44060e591009fbf1b547ef508f86ae423a77ec4dd1df926be1a789ae8ac301942b052c98ce21a5255ecabd1ef506c62ae81b081d7046407552c78a722baa147c14d051d17f631185fca58b0244821412787c6049a144c1110511036e00b825d10ae036a3efc3770fbd0636270818c83eb00f40fa502b87b240aa95cccab02b635aa432c87709c621927bdc1f91ef64ae2950c4d71edd3dee7bd835110b646649504f7b83f607e49508f7b10bd4b0e0558f00a50b1b749424f158dc63c52960c875256a217295fc2af1a654af642f816310a54aee42b825d04f54a8695081f9257337cc07d91cea54321dc0fd81f906c24a8493b8852a083138482052b78cc21994333911aa56b07ec0fb832324f121ce8e792a490af215c13a8872a56702ac43252b18c16196a957cd2f0556363a956c565045d46ae30c91d490e7215c8d5887304ee1162955c31f060d4aa68e4836aa54f04ec0d252a583f22f1a951c6bd0d354a8643b835710bd21ce42b886504ee21ca939c1cf04e5343e297852324e521ce13a852d2356008420c91cf10e64a8480492a30156343a951c82f015e343e8d58d0f10de) (ReplayFast.packedGroup 6 0x244467481af17b6244467483d3035d4bde11f8370a5eb00441d152f3851a0dc2978c0930b3d4bbe36186b50cb14bb633b867b24494bae2aa91d0a5d30dec367923990de48e2973c6c703a2128a972c135004d4b8e33b834ca27f1aec89f52db9c7a32541e98e42a15f42bc52b52d58d8e07448b552d1894e23aa965c42519e54ade2cd92b6a27f167c45a4c0f8cfa303a888c19f227d37462a6854b1ba116b62d6920f2221438600c90e0a583075495ec2fd0d9d299e0cc808f14ce4aee00780b8a56f0ce412352b3869a0dc2955d25507ed4a9e5518e74a537056c64a5297916a1b3a944c6bb066a0c2a934cd9f1b060ae4692511b81960f12889cd9d2236353a190c6290642444a493c6df124d48ee5ff90fc83bb06b40ee442789be109a35bc9a50d6e23ba914d229145148e633b85309fe33fc43178530926b139c49a522991ea12ac50d4fa79f4e28ba906c3b90ac548065988074a14f272c8538a26a3c311147c051d783c2221a8e7c5350c7a08da8e6c67b0a6145061bf85591e513d460af815d18c9311e7a8815d188d313e7a88c4e99e318ec6784d67a282359a8e0c31713890f1e2ac83c6916b18c431685308f2b22d43ca51b38cea05d426951ad8496459e29582a2a2c7097442b85bb0b6e483c946513f966602e40ab808ea23f1664367511b856a381287bc6490c9e1b3a877cd951b360f446cb50e1803e055a7e7c881033a065c7e750b9866e0daa857c33703a9210e42189f2a1573b5c0ea50a7862e23ba836c36111e9317e0af8c5e9867018c6194e6f812a0382719ce330c8618fc737506b806e2cf282bc4371e4936d66da8e5307aa39426dac3cf07b6396a5dbcdb5176e328c1e88ca497532ea471a5051995e0f546524e37814e24fa719ce370c7638ca105c63d0a6a082a826c563017d4106048929704893e9e4e8831711e932067d38cfc98bf057462f4c7fa2c6322a63ecc7f1902107c63e4ba9975239b280fc6df0d2d403e0e481c1034d3fae35d86b10cad3ed67da893e9fd3056c85790ab0efa00243848b4e9fab0b048524fd3808e2e027e7c15703a93f2671b82cd1a953f1e2a58b3c9f7b110422c4fb586c227e259ec53716792dee027854d16f536a61628da89f4f18f46804f8b811e02e22c2c5850dca3d2490e8f898abe086a7b9c111004d3d4e07c80ed03a93cfe66885391a313cb60f28f1382de069208fc1c9039e047a786c6df1e1702fc34a4b438c262d0a784c479093d3bee14b8243004d350e1b98d4305cd237646e89a89ddb05d42684edf8cea13323a0c10505de1d0276bc11502ad3b0685f82e69d7742e44784eaf9f8a0c342a9858a9d431b042694b5f8a7a2d7a20ec41d1eb937f683f82389bef3ad424f4d99a3c212ea69ec7bd097521869078860883b41fc20e4ce591160a7a671c36d254e0dc266fcdb31a1a09446fb4cd58cea134a1a1c343049933067628fa3210903be07781d498db33146cc81831a49311627384d912a930f60bb817382e6009a619c49b201d309e0f2887c9837345c96d8d26982f103433c92010881245e25484b7122d30261988ec498071b3c065884e97ef036c1394beb84ca1eba030c06100ba07525d9c11d0be22bc25d4cd571cba327c5ad87030e6e4b1c6d34b5b80a20f645ad4b878a6a3aea5adc159005a01d2595d075029a11da590c53b1f152c5e0ca81d496172f4415b8b8695ef3ad409c8a6c95bf02640ea4adb8c261614192865a959b0c7c8354aa38832105c2cc84d0953f189c32e4a419482057c0ad8d24948331b40ae8c5a8197032c5204a8781964b522acc0cb0ab1212e065884a94df032c8e64a6781962b7a52ec0cb1e7d295e065911e9377032c91c49b381964832252c0cb09492416065890492e3032c8d6408f8196023a2f4c0cb0bd1178606585e092cb032c8d9495f81963a82493c0cb23ad24260658aa29117032c7f548818196414243ec0cb20ad21e60658f0c8237032c08d48778196220243ac0cb1e25205e06588168abf032c2af464b8196192a439c0cb1dbd21be0658f0a90db032c75746cf81961b3a0eac0cb03a921ae06585e9175121961b4861922cd21868e1865890bf032c0ca8ed68bf3032c52083c684ff14d413f85f8839b25c40e6485d8f5e3e8a42dc537073121562f38b0a90a700bc5f9484393de12ac472483b805e2c5a41cc3cd13c920de59084fe906b00bc8368f2d106700bc6044831803e092a35fc3d70d7d20be1ea86be8f2b222c44484a911191dce007901e8edf010437a40cb819630ca3adc2d505011be61ef89e48d9b080c11746c980762a7c3b946c582ba3dca35fc48f09fe2fdc84d46b78626272a27ec53f055213f2329c041027d180601d8f888a0315ec29844ff891e3bea27ecf531f92275a27dc9d70a7e3f247a944c3924e2502228ca0511ce0c644ce43fd93fe136450340cb819613f41fe84510706032c2558a5688a313ec50043fd819613ec27f86bf0d6e48ec54c4383870624220e6c1c512ca13644af41c589b6139c52e40cd828226da065c0cb09fa140406684148197032c27d8501150e0712065c4fd0a02073420a8c170196140427e81cd082a13ec87b81c48197073420f8beb07c6300c1f88acd08a200742e98c3d14ce0f342e086cd0d921afc35b86c507fa158c0658695188a2d6c261863b005e309c5f9847b21c2)) (q (ReplayFast.packedGroup 6 0x4f0e07d8fd2a78303ec22e53bf8b2e166c4394df19be23672996ce35265a36729dec1a117f54eee0e48272a773045415140f981da03e44364d3d8ef218ec69e53539e4a06a253aca83096229d2972c2eb00264d4a38cc71902513c768348f1d11f5138636a84e099eb04f49724cf199e233d29dbc1a124753f6e0648fdaa76b09a489053b388fa41fa79bc4e50faf1f5c79b53b186ba23f4354929c8813029c20453af802611da7e4cfc91b254eb608a82a0a61f4c3498753ab921603f20b9c347069208f40b94def929a27841ac8a2e92170f344854005800a457a695c2b51c1134866908d2b056a0b346f753a984aa346226cc9f913e613644f853a7877e0ea22b9c48f0ae54e9669a82b51b954e8e01f821f17ed4e8606d876ca09b211c8264a819a3a2a04668479d941e261c510879d13c1385e4fe88e7096228126d7c53d1d39356e6ad899c9b0f0bdc19981d49837306c16482af1c2d306e6d782b31b0d26be4d78c1a9ab7281c1af89409a0735146d24cbb9ab6340c0c28cba9ab7061c0c08d5aa28716f48a1539f91d612a44795351838e4d429cec65b08f248429cdc1fb20094e6636386b90ca94e5e0cf819903a944fe361913e9f0f146c7c3536d854244344824115822a4db29cad20d017d35e668f81851af14e4e2d78562a723232c35d8a9ca4571b9c915538f8c5219529c6c1712371360660f82c11acd34ae6958d808b9b17349074d679ace32f29c5d11f08294e2689e85e72673046408a933905394e1e88f841aa70b3b3c77f9068a23f165488f53838d224dda9c0c8e9095628229bfc361135503f607e8a329e9f044c3294e4182223d3a2e6c59b0b2e43da252c5cd094938e671c8e3b079e390271cc3d507b638e29bcc03d26f14df62128eaa8bef10dc2fb8b46a6f70704220529786fa4a5a59dd1230832105c33c90f694a70cf459d82a2921703f4529890aa5df0e0497752f385d64bcc17353638b36410c9b1824a996700dc6595379806a00e465d53778d761ac432a53759646481411c53738a5609229b8c52708ed35563598f8e9a8b355416382af1a89355670682b51aa94dae6c38d29056236829a8c1bf03453fa61ee8fe89df707e477d524787ae491a90dcf7b2435071627281c4a497137492541ed8bce07b2924c5bd24913e4e1b08f92a12b18cc84a46778cee4daa89cc5ef26a1305e2da8c168807179c201414f829e44e20d8c0630361020e040807d01060074013455f8406157a93ac38524e91cb60ec872c9aa30b1c1648d50a6073f9c842520b84f200749814d8b85920acc6c550f5940e139c4a050d3a1a61b5c5174c4f861643d475941f7989e07dc18342639e461e6c1318fed04620fe42cf4fc3a1ea3f0a1c4c8ed11c223bc466838911d129fe9058a7ea6df12cc502536d823207529b5c295068d30be617842515e54da636985f50c894d9e47784af142925a646384af12d1294e2578a5286a70d4c4d453658c2a3dda9b1c33f05d13bf64ce89ab1dfa268a9b0c52b0b364c84367535f9d6a1282981cf7726054c36797930d11c94d760f088e6a6b731642108ca6a6b30264126411b8906046c1d4533189c613944a74fd78dae3f5a07ec0fd094e12d448340fda66223da077c0fd01dd3fc67f886cea6af470c8cb53558dc21a6a9a9c2e706ca0a8a9a8c33505394d3e04d8416a69b02c40598026a6970cd41678904984f0dcc613836ca693182c8cb86bb262d327664e83d519314aa69548372a68f0b541834a77a00a29da2afc0a50abd311653681392681292e0cc8f52948f3cb41b6495b9e4a39d22d6c5af0b59136e5258c4512b6136c523534587720eec8d9534382ea133a750c1cb1d414d060e3809f1d652e96989893296e72f9c4f28b56966f2e945b9824f166d4b461be8eb3004e075408c830ea3a343840ea50ab91ca4b44477456b8ad62022835c29f156d33168c58a0081d703ac85544a5894a47442984b3d967a41ac01e8cc48ad314dc2b44cb3807632ca99fc62f0ac54bfe0a792fea67b3d9c99dc531241b18bc906533986f6075299bc60b2375320e6418c769eab00bc7aa4ce1834233841b94dc79b8e35ea641d33719054b4e9698d7aa5670dc41b9828d069937ce16b8bc499c30b5495942539be6338412982551afd29de61e83708ad329dc2b45337849e327a99ac37306e20b3c6074df19be2093c71a4dc79b8e093c6ec5333927a37ca998c4ab14614cbe2cd8246927b4c7449e8357129d3756028804f1ba94cb612a8cf2a65709148708a56a5834384124851d0746003c00981568c970dec19888730c960b9a95ed2bd06fa4adc19b92c0a6533df48e98aa6a57b0df41238a570b364af2993c247048a147497a5325a56e44641bd855922320cdc2fc532382aa18cc146830ea643154c31a531f80322e824edc9db06ae281a98ec36106aa278a98dc0672009446612382450a4a446298cc9f906ae276298bc6e10d2d4c5659f88e4a6270d6c1ae894ea6230a5c1b6530f91de459451351c191ce13068e084c0a61b12cc4794c4f916a0c2a623cc47189d2f5604c8bd497630b6c5d8530b86620a7429588f8a61308fc1989307916a0c3a982c01f04894c0e2cf8530a603026412552ff88e2127a4c8c8d1131a264297ecbf903a94bee29d853f1b894be62a0869112e147361a68677239933a6049844097b7) (ReplayFast.packedGroup 6 0x40ec4bb84e5150524de27184e9126d382e36785630ce920be7058e631cb2399c4178dd684e309c473754598dce197208fc273023e2fdaa2bc09f093d251e4a484d7128d515646088c6a09f1c1c0048074938f271c507485f8396217a803c6d5200d234e82782ca838b071446953f79daa4fda529c09914a517de1f585f6a10f05c4843534b8d624d2aa18c62f2861397e2dc8e5e84831b9c54f40d781ae0902924c0df24913dce0fd8f72988b073c62253618b2e4d824adc19912b54be634992f8a61307e4984485f837a217a543c37d150d4d2e35e934aa47f125c1dd923f03a94cee9da833e88df11bc99d545387d2128a939c2cb1782381a148c291116a0c347ac9272813f071c0e7809e996f352c0c38185196d51468c48c9aa89f2e9c0e79052a89b08345fb544b843a4f1c13d4a4980222922a24d3b50d9d0d461a8835d13c538c609c8133004d352e6a58e31030633b2a23c35b129150566a8827aa47f026467a4fc9893607527b0cb3301764004151433f867e1b3a735c27b043a39aa34cc6e30d313ca6794827a82330a7c14e81191ec136a6106827a911f02ac4474d5984de09ea6a8c20d183134c631e8b869a4f135c4924d25a47e1dd2165c2cb1ab234946d48d269a4b0afc15e8d3085973f246a88d9f0596349253dd41522d925ce4b984df14f551161f4844092df139426b896e9ab30b0415d82c31ab1510e45a90c4a8830c2418391178d66445aa1fc6c317ed50f61fb8443079550ee8a680a921b550e61108c18a86b08541864a59822a0a6a469ca5911a550c61dc849ca0c308741874f299e523e041394a5da0c225024a7d4352862253a05bd00f016d25a64b48a5d12a612ac45f466b8cd61172a1bcbf9034950d626f84e9144550ce0ad8718a86313744a3542f87c62a9a06cc01d07c6036422c542d864e3b9c831466b87c63ef21acc66b06b150ae0898df69d8706740cb88749363004c76148d9935226c425888d8a6cf0be419a86cea2370dec14d417582ea1352709cd5d056a384a441c88322354b46240914b08ed19ae33584b91bdd354e6a9815b192d24263718fcd0ce2070c4844a7d927e137c4f84991a2564b424c7c19b26cd26364d789b891a7298426f8a7c919f26444c688cf11a526364c8898d131d50a604a805f01c1452e8a5848a8e331c6403a54278d523dbaa12c6d90b91233e25484b7119d2cae29390851655316e018803b18b503e687e80f927c94cc67748ee721bd43d699890f4a8470c7c86f4b7596ea2c02a10c9e7260e0c9aa0fc1c706660c3aa0ec4af14a94b6644480a91ccb12e425688c2911312e4256888886830bdc17c8341220207521acc9f913b20d6449f46518ca239924b4c969096a129c461479d8e8e06b424140d981b211022f8c5f109010e263ce84b70711036606c92d8a837500c09c81aaa83323fc22b5417822a26eaa0ac4d71427284c25588eca8271ad42b1539588ae44b42294e5f877e4cfa585cb0b1671027e04f8eb49caf18ec8af4e538c762f2a704cda11c120adc72b4e0d8bde41521a0c1d506824eb26d2ceb3061d0d1e35e9394868b0d1c1a286b1037a1422328ce5f1c1a394c3288da49dd73bac5494d8b8d66362aa08c141137d133e0b884cea7773dec33b83451eb24eea735d3c708b1362e35d86c31fe131e61db845898d7362c73542b398f20acc6354e2581520392667c63b199d36fe26583a89b17362c6df82af1c494ce699c829e8b33166478d540f92f2261c18c88cc9e83066c7c548319e82328a19fc59b067e20c44dd44d58cea135298dc1a91d4a0f0c98d5173a2e625027b1c04f0a9a3d8aa06c7af1ce9346e31f86431a35502e5148361129108d60f18234a813104c0135407887e17e2a02c0cb03aa17e406c8026a5070dc416a8c0e95bf025456f4fbb811e3eea836c1111209270683688bc862f0c5c4e04c5786f641fc9c54c53a506315c1ed8c52a5070f741f08d04991f09e483b80ba991b32349418c8ea8073ab40d48ea52635500630c8ef69387266c47283131385444605d80b90032444271bce371139195e2648656a7ff393c3418e4a8cff0cfc33f53d78c4a4f5a674c08d19d13b3636b8fa6875f3b341d75147814e436e49d88bd062e253271dd14713ed323671d90db19194d060e79340a7fb07048e281a4a7f726944778319144d4fe671e8cf3084a392a9fbd0551fce467a9facea31ca94fce2b192e8a7e323d418c8a2ea6cf04cc0ca80cb004d391671e8e4b083e3912855c5d3045d210e42190ab096a4d9a48fc91f125612a449753ef91ea0d5c47053ed940a4fae50084b711cd4fa60e48066a7cf3c541d44f639ec615b29f2cbe321f94f8e30186150a61495e15190bf24ad29764b48956925b24b433584b71bdd19ae33588f48ecb11a49a784170032297218ec31d0eca080233fc59b0cfd4f2e8e993caa7c3045414f53df8b7a11629eecc33088137b61288deca7b70a941b953d98aaa1102425c1f910954f5e35d862324154f561dd8066a7a70b5486c53d187d2019a120c24104e546a62de869f01be46a29e7c1a101754f3645a830ca79730641e18a850aba0c3231cc84116a21d140558638a793210439f8b86a78f16f49e352bb8792006495d53c781be09ca95dc27925760f228f0c13b091545768f083f69467457451953a1847e4e829e2c8b50611))) (q (q (ReplayFast.packedGroup 6 0x9d4078821d063e0ba408a870304a6291419e9351105a130c1fb82e9054a3dec0718f19073e3d9c9018eb50546090c99e90fb225d130e89487af04f2233c870891b1e3216a4124852519aa45b42618f6e905b094c3d782a504f2114c93e90fb10591c0e08080f105d2045415280fb089e094c52293510e0620b68288f308e071b8c7bf86968df703ec74f810104ea03c410e882d05da0c7c191912b0e061bec899891103f60bdc17c81d5283e0dac9cd839f190924461e680e3122206bc487910d00a201cc3808ebd160218ec6f546fb9d3e44cc1e68bdb05ee42bc37d4bdb9efa26e2381c2ed01f63a7c08080f101c6112c5959125122206bc4878dc300a201cc70c87010e063af439b8b01196a45fc6908bdb0896113c08080fb01e209e489093270dc63cb41b9517f84a235ea892cf7d089e236e4d488db1335448695e9121224a4bd2595c27905ee2cac3718c2696570bdc08a936d05324bf2416c0fb1d3e040413a80f101c620b4193863714a64adc85781c71655459e4d288d512f207841c64b2b834a2caa529ce2119be45f45298bc6a2974b04857510d922206bc4878dc314a7152c02880731c324902416c275043a0c9424580f101f6040452982a51d3e4c3c1e686fb03f244341b483652656091c122851d0022480c07193ed1bea130c4168948a21b3a7c15283cd0df642bc536910c8df7038c37d510d859e0a948868370a25f07146fa510da21a071442ec85d181d44360718df494a70a9408080fb01e2038c2278a530f5e42bc9938a6d1f4641446fa8a7d13d5440623b8ed1a1c24dca529ce9f01c6388437dd17d178e3b448808a530df5414682883e11c470f5c74348bf92b2254c25888be92e7038c49a8da2907f36f474d8e91195620fc71145af8b5e25ca50bc279142d19fe445867f0d9d44066f18072a09b1a547ba904c976b2ed42b74a5986622962841c6a70c893cc60718fb51e62369a83ac6e3225940b62ac83c881330f0c897855d0131149e2938bf920e90d0e9ad8ca281330264880859b0685404e31e8dc49e63327c73691891cb9399e97d8f309b47396473394511b453b466e28cb123123a226faccab1b7a3a0c8c48e9699cf1a7449c4cd999b2082c673409b813610626d0cbc7171e0f7c8be4d2b85ae473219ec099022a0cf48d64c8981320cf45cb93ac8233179c08c4ba5822a40b233bced10ced26de35c9012936b093c6fa42b385660abc1648c8892734c4c5d249379a56368249ac935126e24e249ac9b7126a26d2819c1ad090140b69f0910d19c93e8666f83cf171d36365e38b8f07a6337a681cd451b1a340a7a7cde3137d3a8e94c901e9d333fd48cb4e8f8992465a692cb8f22fa2f1c66f8d2510313a167748273278e44ba72dcd191cf6109474b4a7780ce29da710d17d178e0f6466f4e1f9dd208ba5d9c33122ce40ca529ce191766294c6f18ef89c3314e429a8dc4937f321c63b82b7196124e649c84e5137d36de7478db7056e387a266d07f1eba092c33c84cc947728ec4ac4e0994c60f846ddcdbb1d320adc7104db19c3236c415b8e849bdb008c6f68dbc8cef19dc298494586b625126d7ce6d0c7639c2667c5a9236132766d78200976718ec6584a538c763712526c37306d619cc8dd4a4583aa04545294a3b948a293c5268fa114752cae8dd837292df32741f083d71cb520b626f8a1c8b5f140c4b784008987140c26184e5128d11be70481df11490d1e416869c837706ec370848b0b0e087413b84450ba2151c23792c9003a120434e8695033a1b043368347205911be2d781bb0dc209dc245923b08de20b61b586730d2911be98b8673265e094a0ddc48b08de0a240dd85af0baa17441b69367199d11be0dd848b0b5e161c113821d07ee11142ea85d106e60db40cb819d06f61204065846f064e4954649446f87ee3df459583cb0c623c1a0ddc5af003a12042c381bb1d8a2ecc0d682f90baa174443790830a8e11ba0ddc5af0b0e452c240844509163a8c93186e519264e6494693770fb24e3c2f48f4f044e09dc23b8fab03763d7441684f104a53a8e2d7914b09021134245832706fa17542e8821d0bd23df423b920513722a6460d83511d4647c47634f4f9e9e1dcc9554651a4a219428aec42519a1420e84290831d8940b6435902d08ed420e78382f924092cae1fb8b2b0aba0f2a720c1bd2399382688d88ee9afb258451445af8ba616ba595c3f7210a457459590828b5f47842d7848b05b646622d7d17f0916151c19285d10baa04f422681eb0176111400e822704ee08741fb905d04a63b5473a8a990b5e12549a2849725d2071452b892d179116be2d7920c88e3007c238935e83bb2a9c0ee4cb59afa32d45af8cdc999f39046724c1b983638225d2d37f174931ce639836a87fb333c669414187fa138c0a0511b83c6475a672d11b19c9417624182df09013d0605d80451e8140ee0cb813e928b25344a484a91289164e2c9823a995b023407049b38c6226ca642c04b14da06949f492dc98e7303c17c8f0694c731cc65682b719090336066941092ef40ec4bb8a629cdf157c10d4a698c8629a24f4c6b3282526f6333866513d125d60ef88e692db1b4c3424961943a1374500414187fa135c51140cd819a050426b89bc838b07140e6896112ea13744b64a83918e4174464424d849a4d6404a91d092ef) (ReplayFast.packedGroup 6 0x25622f8c05501c1144602d903689870efc2514453895e25aa0e6c02d0e31062e4a78a5c829f076c054818a81f3456c4ac40ad873e012a04cc4211bbd01366ec86391ca9008e62a8d1307b2342a003c229004603ec00381e504ea26e2011c1cd0676001c0e6809920ee4ddc192836d0046065c07d8275064608740788881009a39d43d7906b0be20d32026c0f1184e4ddc9468481035a2adc3d7804d09a60fdc24b9100809b09e422993ab1cbe46dc93e4023800e026407d8275039a0c8c192937723762af423d8a9320ee01240f28637026641e407c814f079a111c1f192111f9e1d94026802314b233140718a531c5202b4668402381c6331426180231b76298c6d88e190056101e0398ec915f1053e0248abd20f211ec1d1851f178241ac3d7914b091a053c4f584c3080d053e0a78e0909872a042118db6829f053c203c83f1b75053e50084b5070503e606684c2800f02640e683250646168439880f9000e3dec75193771272053c2238a49090206b413a8407240a3ee49994407838a105c4b7414f9ef61dcc071847b00920f8c37a8eed038a26fa003c63704f2038c229842f26ee3a6449c814f226a33fc7368e551ce2327c29a8037073248c43ba8777000e013c028877f1d7e376472e8f5b132e14445c284071cc1053e7bd877301c611ec02483a3027e1bd4776851b029e07141e489bf98d6368a398c1cd064a29322d0c2790896113c373939482fb05f44d241cd845207322cdcf7b1c61093612482450b362e420e6c1cd064e1cc42d080fb013208740788275020221b44df8253119e09343d78a49049209142cd92050692071c1878ff5127207144b7cc6b12dd26fe024813f1373093412948db8b360922398c1cd064e168434e80fb03d2113c225809901c6087407888db04a6233c3988bb72346266c60d89bf1e9e48c473648db889e112c0f4821d01e23dec23d804907462a1c7738ead0a364c6a2d0c8db04ea29143d78099147603ec0788101032e07540e6832702aa0bdc17e85a1123739d454c45a1a56e1ebc7d581cd01f6168452d9327088e2a644dc8db71502108c1c4916c8b434adc1a782790dd61b3c2d08a99123645b49148f3d1425236e10e8101039a0c9c07880991476065c0ea8a4504ea1ebc17b815501f6112c227873111b639d45db88f791ee28d42588a3091b7113c3d7847b1c2e236c6db8a81084636ec6d88e91091e20fa522c1cd064e03c408080991476065c0ea82f702aa03ec5228a5714f626e454c8b8f1bda10945404a7b82aa11ec5618a99137229ec6f64a57813203ec0e680f1020228ec7e68a45864e065c0ea82fd05ee0554436836d156e4b8c60786b108ee29140aa852f20c631142238c56948b065c19381d505ee2adc3588f8e94770264078810110da07341938275043a292409f846306d600540248d870a8e3df451d90b904921ebc292852b19aa11dc2404a3b86d619cc7ba910692ef1b3c17d8f888de713a426e8954839b026409d81cc849b3ab47af8a56839b02640e682db0d390736126810104ea03c404c82db01f60b4415281cd05b60b441299375089e3dec73a83f720ba48fc54c41cd889e038c1f186f3127a502c90281cd1be91bce6d789771b450936080827501320b6c07d82d1063e4c3c09e844b049a094c9ba8e75135e27aa126c279074611ec28d851d272a1acc35890d10de6093412949af940a263625c88e692b72794651493587ae0f8473f491183420b6c91d409984520262441c5430745213e9049084905b056c65e4527a4420e8a243ca2f06c225321e2cc7502b634b219ec91918c905f60f088d481330874078827501f6040419e817d01320f141928253105a4ddc80f89391b2224d426143c584a60f141f18487131a0c9a243c31f05d229140318ed7092e121a1e2c253078a0c9c4889062878b094c13c831f05d229146198063109e0cfc34e86ea813305f419e810101f609d4227844b0a4e1b9c8fa83c50196026412945278896113c0be833d020203ec13a80f1043a149a398c3270e62244431883c28a4f094c89686b30a4e1cc61938911119e2a14187452784a60c7c17485271489130e13c9167134d05f619e817d07c6122a0bec0fb02fa0c949bb91bb09851bee1b98a6d184d05f60be930e8987291c1b9433b9eea1cc20bec33d020203ec13a80f101c6113c225910f09860c9437391f5264a0f141e18a85110625948be800f0032006c28d8c27067619c470c817d0746256a261c44b089e0cf4080827501e2087437d84c3064d1bee19e844b089e040407d827501e2087407182a50df6416488c917d178e25cc4d789f692b72f1c0258da112b62e3c802804d17291bee1528fcd0896113c1a782791656281437d933512e628ea595c44b089e038c37d917d178e25cc4d7ce190c7637148bd8dea92e745f41f08bc68df742bc293ca85092e1212261cb2b1efa0f0c542852711050cf608080fb04ea03c437d833d064a0c8c2618253105a4ddc80f8939174a26bc4b94ba5a67207747688a44905b4d4452b935110f9130e13c844f08961b9c5d291f504a64cac9bb901f0692130c0b78938867b1bec08080fb01e2087419e8327105a094c4c6c911131a233e17b88ce92df2e144ce49119efa0554467cc8903a920b62278fcd09861c0e0d58938898725bc6c8899a867b1bec7bd80fb0202)) (q (ReplayFast.packedGroup 6 0x22e41ed86408d9b1b340524b9d81fe08ba579c04f006214dc2a683df176925be145896f16ad0a2e1458af289fb2d5c82e84fd15e52dfe082812489fb13f44b7c255179913f65ab822920ba2f9c1bd837d06fe2bcc1288bbd16fe08e4122896f003e2ecc27e8b9ca0bb0284145c27d051541460169432a09f34bc1278d38a087094c07d80bb1ef613c481dc047200a069a81cccab07c23a5a0c0c1811aae32f40c38d6aa04b0f845a7501f8a56106a808d0cb16d93f2621b8f1a9f7711540dd84588bb7056c01685da8b270f7c92841818b2606140c08d148b2733fc0c18e68872714dc1c9440787b20144203408b8116164a751c60b1d453cce1188fe6924f23f436a8f3284c316a413043218642249a350c6a121053ee678282ea9f5f152c1ea856e9f3702fc34d4f8585ae24527bfc03916be4294827873a9eab42940048f549e83077466045db820a176c7c24ed38ba21172768c0f707e22fb681b8bed1c5304ec6d74021804238a206ec1c91da1035606a80dc8b2f165c7694daf84fa36ba6d8c0311b613a1613e8f4088e3004c238485f8392217a178c3d705e121e613e887891b7236c7dc4e538dc64b22704c6c31c1129661158a5897b71b0c5ed462f8c5e130a4dfc391137d11be88d846e84e301741384e2f8d824d2a687d0091a1d035e2db80d6816b011405a8b17833609f458b4e2d978a5082325cf7b28350a460fd829086730ce4325498f808a263a701d28306e5129697384a482e73dec0b94813863e2912357c3770da61884357414f819205941fd814f0e421e6c3e084330d52204a280c5810a0137be36c86d5149d352e0ec81db110d33be76b827a996f32dc6a58cef030235326dbc1f920fe08e49a1457d8c1e15f432d4969830625a2693ca030daa281a670cf492302167a645c31f05cd2f467879208972703dc5bec0431b6d20a6321815f10512dce01f91ee96a70aa471541d383a61b2c2204b39877e484259bc1c903820692585cee9278e469c7424ab3936a114206ec01d04fa07040e7808d01ba38c47dd465180621942552cf810611245e87993d90b1505460a883068ed7007471843838706138c69346bf8eea1dac3bb43899532245c1c443579c06322c6e68e2f0d7e38b213ecb930ba62a9458580a5040602841178357156609f428f90f086af2cdc1728356961742cc59b86c10d72072c34a8ce0954b089c1448b37014a0d5c15282db16162ce45e58aa516e600bc1f0915e96171ae43608b370d2e1b1c32a90b306f62c2c09d8dee9617310431d8b53049e2df21abc6b90d8e2cdc32a86c106f63dfc34b8b0b13520d5c5b9ce5317a12c2e1bd835116152cde0e886b903861b1c23e847f094214245f38b57166e0a9430989e5079a418a59bc1c30d7214240e886c708fa12847cd8b7306fa1d1c59b858910853e6e1148b7386fa1d1c5b982df1efe3e6c1e690b306f61b2c0e983270c6e11fc3058be716ae03ec84f89e512c61ddc1a885c11d7e15c45e54b739f360f341be8747212e2cdc152847f16e52cde859837d1efe265459b4f9b83a21ae40e186c708fa128428488429f1303d47f24f7fa166072c0d092a89eb7016c0424669a7fe38d20b3c669050e059a7a1c185007604b47a1839a834723e498081a29e9f0d441abc9ab06ae266252fc16f236a297a6bec1411af93cc611e827a9daf09941174a5fa7120d32519ca5f26de28ca769c26923213b460e381cb215d2e367e486ce821f043c81d421b843600646fb488b8c4e2e34908434191160d02764cc3d0691395e6ec825519b52be615b8e56869707541a58af90d9d3a6616589a89cff419c9474e6185aa0c2272ecdf5047a0a3436186bd220d38a62988f5901ad387e8708ade9c131acc17c8ce49bf3120478284849b17362c24e4df5803e004411e8bf69bdb4d0489f830c8ac315847744077a58e056403b4237891e08da6e1c3dd13c936ee0c28128963b14f40178b1c80ef3b4c03b4db780b60f9c0424db187ba4332300c15b07ba18026d7c77300aa003c42f819b10e9368e0cf9407272d368621b83f69a5b26647d789a2922f135c48b9025125134860738d4908dd05ae0e4816b25ad26d64da8ec69a270074009801b16664b72685ccb3196b2ccc1504cb3a86e06aa52bc89f12fe28145018a5711cd3216108827297ab23e45ea49b5981626d4935824f083e37e2107c20f04f531d6895832698d709ec62bc26b045d195e34a86570cde19b49124bd597aa0692622cf5904f5166e0d4816d0b3530ce7bd9402984f41841934c1b85be0c9a609cf27269e06925edc1cf27b92f066ed8d75056e37225d2d07108b52e5e8638e1e972b4eac05789689723280405789488b5f0df49cc8326880316bc2004b85834a0b6c0d44b2b81fe001a57cc303282d2a1e09b804a950b46a413d434186824ce252cc22914b129ee0d6907f207129be34e9043237506ee13c81ba94c7115493884568b0f161c1fb4a5d87f63e6a52cc22121550c86336866f244a0c8252bc0c70b521e1a529c62920dd293636a9068948b4f2c5534a3b87d22e8251ac29b053a007c5cb4a31a0865122509c28d049526fe9bc8cb293734d74500496f98262bca4b5c6192591256635a92a2929f427470f48af827206940238482907f15541f492428ecb11b48b785090d764042398c6cf05f229ba38cc8af014e) (q (ReplayFast.packedGroup 6 0x1bdc3e591e9184a11ec51b8b2897af108c6184a3789da30c2210cbd7188614ec01b8805084230ec60a83d318020fb451b8acb184a0f7479c43d39886201461d84f709e60f3c94387750ef21bbc3de83d309762b2c31f8d3d845a2efa51bc4f909ea0fb42aa843715960f0c1ee846d146d2f5e5eb83cd18862fa41f183ef180230ec86485350c761bbc3f18fae97af34f45eb8c43006e39946004d3d97ae00dc1e68c43250e1dd43778c3b18020fd41e98aca97af0fa461d8c43006e20125bbc63b1b324322573cb7723f62f5a402c4f709e634f2276c4f509e6108c276442188422b9c8ee465f8a764a1c32f88049ccb0f448f64e519dea432269ec3db1a7a4a1a70fc6e70505382e1e890c887a713e427b805107a60eb26d1c30505fa42aa3c3c6ad1b461e1c5014da389e6280427b89fd09ea27fc37487648f0f13e44fd84f3140213dc4fe844313d613d44ff81b91c16227c47387871b462812705c4f913f613cc2258a009b471b9c3b24d8b90fa2b8203acde300e92e860658ba09b0f1b547db4c07960601446034cbf9cae32fa4bbc215042602fc4bb4d4b9fea158c7cd4d2b9cca22fa65cc01d04f63d644b14c9d84da09ea64cc6e30d35322694b8ce4989f451c8a64c4d9012327257ccaf9189931061f08d6c9873300c13d4285a4d20a146b88c2f856a38aa142c2b7050930b637186950ce61a74804836a980716ec642445388a623225f3c27b063e513a407d0ed005e203a039c07327710d2e039834a971b01cc5c64bcd80e6387a5e5c0731d852f260398da295bf01cc56f4a6780e6299a5dec0731b1528c60398a308e6301cc3984bb580e640b2467c073119d0d060398340972b01cc6c3497780e625da5c4c073191119fe039867e8b9b01cc2e64b8580e64d9a5bdc07326552d76039911096af01cc7054b3b80e64cea19fc073067d263e039898e965701cc8364afb80e63e2a576c07328092b8603993ac909701cc4254add80e64efa56cc073270d0456039811495ab01cc9cb4ad380e6447a564c07327152afe0398b3a823701cc08d4a8b80e64d82077c07301dd2a260398ff094d301cc85740eb80e603aa525c0731495275603992f8938f01cc7e743c780e60f1a4ddc07321ed1616039858480c301cc03049b780e6300a4c9c0731ea521ae039886a8bf301cc2fc40cb80e6032a2acc0730ab125c603989ba920b01cc482496980e625c2047c073011d17a603985e88bc301cc2f0496580e625924afc07312bd2206039888090eb01cc43a481780e6205a439c07310e521b6039886c8d9f01cc36741d580e6075246ed04708da4632448c07304f2007477b881727c520be07d907717e11d7e1618d708deb077c7e545b78b6e4bba366c6bb24711b2e11f838e8d8f01cc59546c18cba15fc43046b99f1e1162350d0f514011a5e36f860b00e6189c59586588b67004c14b8c4e8b5f437c7738f8089b734ac1b8438987120f5c1e78c96871339441ee8c9886fb011c8f7437b8c7635c2003c073000d0a9e65c8cc7058233b213ec0490de9074e68e8e7104aa37120e8c2bb054e0af469141cb8d421a1a0e1c3f527a1041e553901b28464c8a052c5b327bd01ce1c4810704fa074c03980a5040607441bd86b90386072c1be86c70a124b5483190810942495c117847908f60b9c5be88dd01ea46e41b588d2871309f4083909684fb09f403981d30a8a3b741c48a6904fa01cc0e1847f0396069436381d108f212841c482270d72070c28481d3151625a455f438984fa01cc0e9847f03a21ae40e186c708f2438c28484a120c60c94305810703a60dec0e181cb06da3d3c5e481a717960f8426d427d9882041c61c8227159209f45ab428991520c9444b427d814a1534083837d27320f84193863b054a214a07cc0f920ca264c4634107839609f485b828923720e2408381d303a21ae40e186c70a1212845ca4389a16e09e4039854303a61ae40e186c708f2142411486590b16155496a410784fa041c1448ad2820f09f41158a89216e038c052802d020e08a45708c2d02b21c1438d812b05822b521bfc2cd1efd0a26039854303a63c12083c105020e2b748608aec84fb1e040394247938e23a20e9c37f03a608e622790a283a71b1c03983e303a2128c05282030d960fbc2b186c106f60dfc11c8047216603ec8f7801d03a6167c7508247071245b2123d20f273108e611c82470d8e01cc1f181d10946029410186cb07de158c35c837d073a465c193852f0c323c2a11cc23906f6070c0e58ce2848f01cc1f783f10d9908e67bd86c700e60f8c05282030d960fbc2b183f10d820dec35c81c303960dfc11788910b5e4e6434b875f04fa0a241298239048e147466a8509170a11ec0e2892d105d1d7e03983f107de0294101822f0b5e0dec0e1837d06fe410c17482470ebe0912448c07307e20fbc1f180a5040608bc1bd86b90386072c1bf847f13aa069c821823908f214244db8ea1127a13f60e2882e8517352c44888bc80e701cc27e8c3880e70a2c1138073159129a61138a8885172ef41458be7006e02942a68a69014230ba4b7c537202d01ce14584fd15b202940278be7006201a44b7820306fa30e41ef8b7b01c62bcc03986370e121df41178327054a0b6c16e8ef915f62c845ae4b7b97ce13f456c8c39171202941ef80310b82164c0558b7a8c83) (ReplayFast.packedGroup 6 0xecc0318ac701ee0f3a031c10901f6000c084822d079e2ac403180190126024484e8ab5152e3b9c8fd87470f1e108454d406380062ac42aa801d045a1504084804509ea13cc02f883f213a28ec0ba8eb5249a10fc48b84491241017e031805f01691016031801b008a06540cd8aec879f2fb408443b3821201140018bf515760eb607f8f5a87572d64112c4f709e6426484f41b989ee13cc25e84f509ee1ee43de87a50ef211942878398836706cc0dc8003021203dc5a083eb0a2106e61ed81b904470a944f241b9836604240228daf07b6000c08484f709e603dc04283eb213e1de43de82270976190c5d641b387b608b40d98abb1522427c3ba87a507da0eac54d41b387b614dc01883990eee3afc3ba87a50212028435684f5036606e435284f7184a119c23280090a262c64780856c80070e9400183ad044a0ecc1118bb70a2e1bbc3ba83cf1576206461143cf880a088c1d98ea1044a0eb41d28bb70a2e1bbc3ba83990a6e2c9420f8ac684470894001822d04460f3c611847d16490f3e1d98e0b0dde1dd41e7800309da427c5a544ed87660f3c70586ef0eea088c116847d213e2bf2111c3b3044a088c5aa83b304460f3c112909f0eea1bbc276878687670eb4116800317ba0ecc1d6822517ca0f5486481090f061e345738ef28a1703ec0844225875a2fa41e7850b09ee13cc37b8acb044a2dac27687850f7a101459484bd02ba34f237bc50b080a107c594450b800630921d9caab08fa107c58743ad875a08b42a28edd02110eb61f8822d000611fc23c8b1b083e2aea001c00302120eb43d3876109da142c37b8b0f16c2107c1d98aab219200fc07b805917ca0fd404246f7875a1e9c3b08109045a15143c08edd21e20f3428b450b8f4e1d84001822d08fe13b45b083b321921eec5f243b387ae0f54555822517c90eb600184f909ea13dc8ed83ed08ce119400481030a26175c1d987890f0a1e0c37f87bd0f1a0eb41ea850b021201141eb822d08fe2e2c5738aab05b21ea2285c109161e1e0459243ad821208b427b84f309760eb45878b050a8a1e0459290f10c862a34584840305a62bc4176841996022bfa1d6c22d08fe2e2c1d5c747083243fa001c4f909ea13dc1e783ab08ce11940018764875713e427b87a70dee1d843bc83ab075a142c5b147a99b5e3dca3c3c21f16cd1d96004850f16220eb2084c1090f0d11ae2ea86ce88431bdc1f643d38eca1acc1e9410982122bd42128c30883308b427c84f509ee13cc23e907f1dce29ac5328443147904265f4822d0a8a04241e690bd083230ec1f08aca883308b45f48109079a108444180150832193432385ff15a6489220cc109079a2fa457a842111060054008822d0a8a11e427b85d3024e487c5de841b083211ac831844b146e4b6450c446b89ee295425c890688432fa457a822d08fe30c4594842118290f4e35888dc830f05c4347410997d2177411684f909ea13dc279854502120f4c2358187148628e451f887b240e05c490488ff034a0efc9bd418794da08b41f1818688d7042453684f909ea13dc0f381a502e211ac1f184431f1e409c532446b845a13d427b8a3d08f249647c743d3821229b411684f509ee049c1e981e7034a3c940b884431e1228f21e9c109024e29b411681879e1213dc2798a14821308b42a28af521e211ac1f183ef030e11e40848a8d15622aec8f185168213042420f81dda3ca2fd2084c02b045a151427a84f709e62c4c5928b1f16360f4c5b881090f0a143c2eb8b050f7a1f2c41484bb09de2c2431b868105a618720c3caf508d608b42a290f115ea0f8c11684f909ea13dc279847910b62a3458f8b1b1626061c08491ff1aae2c1408182d71f0a077483f8a6b08862992235c22d0a8a43c427a84f7074611e40098015100a216c5468b1f1636061c6ab8109160a0b5c2f38f85053e41fc7738a3c821313e427a810908d647fc3d48b130f1a049c58a842323b9216e0c18ac123ca3072402c22d0a8a13e427a84f709e625444ab895312aa2f5c1df81271dbd1eee27683d316c2089455545dd97d211fc1164517a1920f4c563440588fa08b21f6c5dd02122c321cdc3db10b5088e1e88e51044508b62028af50a2e0e6c1168b2918860fb43df873d23d62d62116cc430a2e2ddc6008acb172608b228bc22d0f0230ea20fc4f709e6056c1eb851707a50e6e1168781187608b4768839b1596310c8f487a70f760fb627b84f31b310f4e27c84f723b10e6e612847b045b08b47718c4317d214ec0188ec307a62d6461891f1182a107c1cd83ed0efa1cf458e44eba3de30321f6cc430a760e6c3bc87cb09ea13cc2758bbf0d062ec45e743d397d208b46218e65165108b65f48c3118862b2c5ac803d100a30ec11683d3177e300416183ed09f6107c60a4ee381f63b0e2028af495cf024c0488ae69d4300c401d8a8c9ccb13dc2798aad02b60f7484c4d998c760f8425d4bd791961acc3b24a3783ce2a4c35885088f93127c88b849c89db13e427b8ee28843022427c84f508461f24276440588422fa4621840518022f5c5658b771876150c51b4b7789ee13cc1ea8b7697af10845f484051802310c27c84f709e60f5c02883ad0f0a1ef425d84bd0c76056c61d90d5165110162108be9024e101460a4a37884243c45f44405811210845f48c4309f213d45eb84050f1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb5c17c829f00362d945fc86930d221e74288827913aa0c9c07782751cdd0be630a85e107da0c0418182f90bce0b5c5fc85e30bf214422f1c5e10bce0b5c1f6830106060be45fc85e30bf309e44ea80ef81de08ba2f1c5e107da0b5c8a483310d261a44180830305f2126c2f1822f24be3e8471d91868bc318542fc85e703f617822fcc6930bf244b483145f985ae179c3498691154e156431983ed03f62fe430a908b112223fc2fc810104f5178e52c8968822b0a7c08080f1022913e684584f88bc33d6427c45dd8846329a2ebcc911c7e391c1788d4c8b1739247218c9505e2353a288c2d70a2209bc1b5451185ae144414b860b064e144414b858b0d261a4400d85d30b320fc44d84599845e09dc737458b8b160fb42f382d70a220a5c2a286930d22182c00990f107460f8c1f792ff0c6a157c193822e8b17179c2a281fb188914462a285e703f6144462285110bce0b5c14f83310a8a2fe4349869103f60fb494b8479060244fc76d84690eda09ea288c5e705ae0a7c28883310a8a2fe413781fb1eee0fb423c8303227e3b6c234841703aa11240f545118a8a162c17a830105fe14422c5c1fb0bce151434886930a2a004413d8f77170a0e8c1f890aa8a2b26cc010449b84de02ea14ec6930d2207ec2af830115a64f8a137c5e7077a0da41b382a116660ef41b3826f0bce0da4150801f1d8a2fe455183bd06ce43fc2f383691966070493282a1003e09bc4158f5d053a0fb4180827304f61a4c348873100263b1422289b109361504117449b8746120a137c3bd0bce0da41b382a1053a006c00f86930d22145417c8731146209bc24d86151971126e2f381fb26c909be137849b1ab114562f383bd06d20d9c1508b330a29145e13382448a2b0ef41b390ff0bce0da465981c1054207ec14e814d003e3b1480486150a221b0c89f824504ee19ac24145118bce07ec1f6830d1eee32721dec6150779126e2d880e0877b0ef4370849b1fc243fc0d5449b877a1b847f0849b233242c224dc3bd0dc23f8487f926f0bce3fd440b90c519690ef630585e71fea126c0d582d90e8e43fc23e813920023b9c28a8967035604e480085151d4a25647fa81fb043a089c11485112002402413d823f0a620ef483145159e623dca288c1fb18ea158c77d853089373fd480485e703f6126c8008fe11702004c022827b24de099411f853123320a7c5d3822913d231e422e449b9fea179c87f926f093602445c0824500260994151891505a60c3224dc9591fea179c65a85e717ce3d82058c49509360eec2418e3101623a12285c0cb24a913e67bb827a89ef097442b8f5889eb320c8bc8fe909e7413c6ab44efa2da4e7c276c4ab096e2862001c0030d5d13ae0018ff8899f000c39644cb80063b2a25fc003246912ee00187de88cf000c849446580061caa210c0030fb9107e00186fc8833000c38a440380061f821fac0030e650fb634986910d9d0f3e60585ed058e3b1a1d9c6df0cad0eae2a686be8737015c81b429385260dca116c14112c108967a78ec7226a27aa0bac48304f205d435e86e51e0e11b426580bb1f1e3d3c763913501f906e632486e504f200740dc82251dba08b40e7900f00f22f8c1cd83a8845b3b7413c822c87371af410e8b56845b120c35e80bb166649bc53180791b7e1102112c60b0bc61af4372864904f20074222844d01762ccc113859907ee44247e98479099e077457893f31209077693b8f4f1cd205044b0922883731af413c804508fe47bc0dc844103ba089c1fb41dda47609e453141b984f2073c742410984f202442788ef3220642aa07bc32506463392031c5410bc214c2005c199179100060008b4e80072d6408480f70006002c031822d09ee13cc29f81dd158e06e4550815d0ba6017c31b8aeb23fa12fa0dcc1b903bb002c03183dd02b608920dcc10901ee08a45634109801604240ad80f7159504260058063007613dc27983db21320e6a07bc10901ee000e00181dd03722ac403183db04562ff20eec00303722ac40058063168208940ae8227175906e6001800b00c60f740ad82251681018e0058003021208b40318bd30a8a3b7487883cd156211e40ee40f781ee05d2031cbe9021206e4116400b80060424116800b00c62c3c58981b98a8a06ce1f18edc80c71774005c22d001611f4594400b800604240058b130a1605d40058b1b1d422a3403183dd164a06e40af82291611018e0058a8d1d422c6c1ed81b900c6057c584417587d602d602d914e80c708b427a84f710321dd475e87a508ce0fb40818b0508060bb417a841880bf150402f400b821203ec005405f8aaa2aa2005c01d045a06cc2a08063016a057c1ee8b590212011400184f509ee13cc84f87750ef21dfc3d287bd0f9612ec31b800b17ea15541f4805f0b1620fc51d81750892290a005c003021213e427a84f708ce119400581030a2a175c20583ab175a2ebc02f883e87570424022822d09ea13cc16f90fd1f1a05fc34084ef09d506ce03180b502be0f745ac81b30212011411684f909ea13dc6118bbb05be427c42f87750efe1e94233846507da002c08185151736494c87e840b21fe3bac8e38c10816b06cc001850b075602d45fe83eb079d02d61d5850b07ea02d21d5c1b30a16000c5638ab107d202d61e78aca80bf006402f406383660eac1e683dd0212) (ReplayFast.packedGroup 6 0x72c322881d0d563e62202c6d50fe6206c2e2437f91fa0d7479d8b0686830e74785424d8c164a648dd41dd8a6a0dfa0ddc63b00720b345af8bf30e72144c3f68c3482130e9434f40b98212112c05c41b981f6094a084c22901f6115421c843d0b6a154435a8279021244c44418543002a2182084c0ff089616d42a886b50d860424360913314662ee498a8ea8821307e495291871b1a057c42440b984ea09e4893810120e2115205ac2790172042419285d3016a1b9400e85d1043a4a2c0dc860b0c920db430792e8837302e413c8b3302122ec4192921d0ba61b9432a93770c463dd48358fd30915042605c921d0ba61b9413c8c3f1e92189c2788599007e2d7205cc2770ba609e405c84f10b0a08bc13c85d30172487461f86250212196c00e8b73037502e611380b9089a0c9490e85d3016a1b9413c801d07ee011c445824d170213c405d8b3323de401467281b926ee1a7426981dc837326ec2a281b8849b09e400e85ac817302e4647845481730c9490e82770ba602d437282790b6233a477980b901762ccc023804502fe33941268732844b12042f492d083773384907417580ba09ac65640b184f202c405d412da08e0e6420b85ed0efa1c7c09640b18baa02c413c84f1088a3f240498f250e5614941e58495154502c613b83e304f208942e884f102ea111405a834101c202c456a81b10dfa0f2c28d85af063e06ea058c3eb07d20f8c22281750baa0d04202827902fe007439990a9165e02c4437440584f213c40bf83cb0a4a499c3994341844a0f8c2e88175089a02d4202851b0aba0ee41a085af063e13d21a0c091011a2b541a045af84f22ccc278815689eb49bc0ddc1bb07da3d12202c3e304f20fa42788175088a0fac1e586fd01220234873817f15aa13d2112c175088a0f8c1f483eb016a42ac7c08651011a024404991f902fe09dc2d790df092e2b5411290e70809194613c80bb088a0f8c1f590ab1f020fa47c18175016a09e40bf85d10baa09dc87385af21be038424a849715aa1cac3679295044a10160838851080a276c8bc8c830a173fa46ab44059c8a3b1c2f6815d27dd08965598df082eb11141f58279008a05d485580b904f202ec7c0819b011e125c13b85ae82eb11341f180b502ea066c0ca81a1019606ec16f82250122024c23e83271dce0d064da8a98844b09e43b5417584f24f9416f81ba816b09e405a804502ea11141128bf117c6495464991bf05be04fa112c175088a0fa41f583cd04f21b9405a8405003a066c0ca850b0e56324c8df85ad008a0b7c372819b044a11f40e7860b034209e42e08b81068249dc10e8f4f1d8e45e4641926d0ca23762112c2791d0905d62e986e504f202d40ba872b17da10140228655187e182c16f93e50336068483b8ed308aa10fc5c0834124ee08920bac01d0c4a05d2202c01d07c61e0476e847f0a3619540bac6ff080a2fc205ac5d30eb602d476e908d0a3647dc95d40b58eb617442e986e504f200743af872d02ea19548cb80b50c26183c1b680bb16664ba478393a714c505d6324848a816b174c9a4875b0dca174413c84f10dfe1b3c32a861302ea174c372875b04f213c437f86550c1e184c39580bb14c62ccc9a480b50ba2007411283a9077e4ba23afc75b0ba63ba4313821d187d1d6e2e986e5088a1d6c7c0821d153d1d6e3ad91f902fe1b942e883e3089a11141f585d304f200748558fbb0b9a192430586130c1e4ba41b687328eb747e437285d107c60fac2e98279003a146c29286250fb20ee42ac93570c261d6c599836d1e0e0ea23adc17f04ee4a54399d0e709e91cc62e886ce8e5b30fc6b090aa8e572b4c7e447158e2a0f741ed8cae8e2b39ec1f08ca28dff1aec3138bb48dfb125c24146f787c239b2366d15702760b7424246bf8a3a0e8a357c04701711ab683191331f7e45aa352c055088119d633a84b9283919d648684ad120d195e367867515b118d6444888d095e22da2fcc59f071d0c160ae929a825b04a4096815b0609178e1678c088bc300bc8bb451185ce0d8c4b844f984f200741b686cd156d03ce5b7803f229e2f7c079887487170b043af4305820a321a181c30503a90be61f7822e853b024482441c3a4923d7434f411585a6233c9c440ef992e32840c28c608037179c0fd86910d260b5c5fc801b0c160be408a81c3064e08a417b899301de0e7c23f91b906d60a5c83c8101172903be1fb855901dd070e08a82d70c2a1a4c2f381fb0a221e748a484f91709045617c860b05ae1a4c08a879d22920cc40e1830307da18cc14e4303838618542f381fb09f10a763618301215609ec82981c10a1213ba0e1c2f9022a0b5c3ce9149052e0d9c30586150036179c5fc869303f6178c2f08edb1f4611f414e838b0c6222d418180ef0826264c02590790386009a1c5c2d7022a4524349801b0c2a182c1b3879d052e179c5fc85e30bc23e8c17c827504f207ec1f6896715a623fc8c8838a8bc705547b88c19044203ba2f0d12d07521d6c524891b088e105a08ac479022a3b9c288860b0d2644b427741158bce0b5c08a851085f30b5c00d80ff0a221e748a482970662185424d826f0d261a442f382f909ee0fb4180808117ed0be607f81fb044e09ec10f808101061dbc6f68f771832322420983a881df03fc1fb810101e2111c065924f03a9006e34893370bce)) (q (ReplayFast.packedGroup 6 0x281c4ff89c5019226f40b284ba8d2f3f8c11f827a8bf33dec2d6c6070a010e561a08479089e007428486b11282140c1f583bb0b5a45cc05d848d079a318c65d8031072a1de43de84bd02b6057c6a782d3015a3b222d6c9411aae02ec5478c628673184c19c84430a121acc226829500be128c1dec55714d90ce622183d318260d0400e85090d6611c435a86b10c0e186c22682952212125c1dd83b90a62167c56f80270aae2a1a0bac29508860ce493881e720ee3e3c687844f0d661ac4238834108f217947c683f7092e0ef40ba821d1efa32cc2abc0a11406227c50389fb12ea401a0bacef1183232cc0ba8d8a877b114419383f7045e437c76b906b1be10d0686e87c886730a546ad894111ce0ce41b98d568673048c4ce42959f9a06fc7b883bd052a0d0430c833920122504266c99d0246239a19cc3bd099a3f340df8f71052a113c00e8615017e326400d86190c160f4c22183390aab26541938549a7f23c9c72244cd9f9a06fc7b883bd052a0f8c2fc43bd877a3f340df8f71089e007437186191e163dd4a298f18877b3f340df8f71089e0074226900907a6110c5248773082e0ef4266861508fa4f8c05f87c909420fac51d86c30b3e182c1938cee899b3f340df8f71089e007437184431e163dd41ce84a31476151a1ded0090ee63f340df8f71089e00743718443154e3b9ca178a3b08fa151c78543419f9a06fc7b8844f003a0a5430586150c3202fc64c801b06660ce6778863320c10cce4ca83271a9d0a56227801d0dc60d0424540eb8a4a147461440cd8ba601bc06686e707de150c11483a3002a15e4430852b052a0884075429587de150c1d1801501725062075c3ef00de0334373857901d64e5403780cd0dce0fbc2a183a304523c14141801510c214ac0099071090a06f4904847681d70fbc0378579019a1b9c425912d0ed64e52066c3ef08ba09d4037857907de117405c84550452150c1d18015001e1e0406683c924fa0ef41d1801507660e8c00783c924fa1ebc782848501d64e348ba818681d73c1424283a3002a094c1b9837105ce0a54199884e819b01bc1f7845d0452150c1d180111e0a1e0434b80eb08ba15e405c818706e624e43b6884b11b60b2c0668e68830f291c0d540eb87de150c2bc80b9045242f478287810c260b9c8ac80eb071e061c093859d178e337c30e815b07ae23920c3c5430c263ee47828339264e167a075c6131bf101be1f7854307460044614921f21e6154c2aa806f24fe106c465906280df061c11483ef0a8642f461485570aaa0e1c90f83a30022003c7828781099a09d408080f1089609243c182e71f7201bc3b2854901d642149c692f28a93204c3b7406f899a112c1f782290a8630a42ab80f1020209d407181870aaa154c2a48387243e1e042d683a3002209243c18fb91e0a0b9c85e8029001e03ac1768bc7230e337c30e805102b201bc3808ebd208a4b4a3c1c3a3002a42f412982d7278a1dbe5e3918719be0f5c98a44cd87de150c1d182290022061c6148555243e3c1422b876f216a070c34f8193083611e4266476f87de115c2a18c290aae1dae9e390b48df7295c4f5461d997a34bc1288d38830f18741f7854318521554879921f0746004478287810ed630b41f785430f02487c0c383a300223c1413a80f104921bec129476b88ba49fc13a841b0f5e4e343b5876d86e6094a3b5c69d06d641fc23690628c3b0fbc2a18c290aaa154c1c383a3002211e430e849d20c61d9690f8c2920ea24247e684570836070448b4187a16a150c3c083ef1e0a0e8c008845d08ae061c61485550aa643cc90f81c30d3e106c7838d650dc60dcc3b0c18108a734ac22988be830f30a429281870d1e106c0e489168ebf0b341c58e4e8eb7014c1eb8837169d0cd67ba837081db0a6c706829e816f1b3c19a8904811b03b404680b68e67292c0cf8afa8e5b31940c28caa8e570b1c1648d708dff02742668b228d37001c117465589ea436c75d8ccf214d19461618b528c8b46bc4c245f988f21f222f4c1c10b8b09ec110876c842b08544f0433985ce0ce42fc84848b632f8c76c8bf68b5f07249fe45ad894212740a98a3a8b37353c2cd84791c9e367407f822b1c9a06ec1ea8b7d1c85166e87c84848b330b346ce458587ae13fa2aec0930a3f011c3f243bd8c9a0ef21bcc3310509053619888f901224c2c295851705422fe45708013029a264c1bc4513817638dc1b98fb519fd0ef63238ad300c500de01b8031007a3122121ccb7128105de49e893902ee43ac29882431fc50c5e77883cb0aba2a9217fc319141d085618b88e083f7274418988f481673fac99b407f80fe182c36f83111eea196203fc5130622402403f836706d2466c277407f80fe144c18881fb04f625647fa8967016507ee00e86e10d361a747fa866f077a4f8c10a830881672e9ca2781bf039e3ab443c926e80ff46ac03f8513062207ec05983110a263bc480484ee82a3084c0a841fb8aa23fd44b340b383f607941b3801b1d8a3dd44b3939b016606948188b9f20f2120428f81d507460bfc07f82f88167292c0a6934c80ff144c1889009001e02cc09c85511e5a0da403f858500363b1424245859de2012c1cf90628aa307947fe8f7b269a166c0d54513862221944ca44f592f6261a012c16304660092202d2ed1e91072e36a8405101a) (ReplayFast.packedGroup 6 0x1a5c35986a5244e3b9c9d546a59a9e4eac92688dd15ee07145478c908d2f197431393aa8cef196c23f908d0c2641dc9158941244e2d0c65b46599c122ada320cc5918ee095464f45f9803e02445fb45ed9bbe39cc6518c21166201d2174c61902760da417445d985820aec6ab45cb858a0b0c697429d807e0a745d18e2908d1170e29b864084c316a438587111e461fe413085cb04064ab22c7cd1504a237ea10bc51b0a4a085c9e24575855a330a2abc6bb25120c2c16a8b2a8aab2f441d445498c4a15d49c94037806e1fdc638802b19911336113916089834a342da85b9241d12f61a3837280674de466480331a51009679187690049119630989c2870f1b3c7a4884b0cb10a9e3148fc284ff1b542fa82a71022170c353827e854f17d435586a910164da213fcf3b0d0d01ee1c38f8c80b3089c115805921f2196a02cc3f10976010c232847f08f608ac7198f7b0032015c02d805900aa01ec6fb82a717da09fa153c13b1352381c8318f8f03ce1acc43e880084ff3dec021846508f6016c00c8df700f608ac232847f1c6609fc2298719054e18d2232c22b00860fc41d1854508c912ee07f8c2a88e350ec26044699ef63dac048819503363dcc013904104ce21b2232c2eb1c66196c74c43ada3024a2a153c0a704ff08ac67e8ced198e14e413f847f08f2355c1538cfb02ba2fba13fccfd19da190c680865b0b1e33f429a8ced0be632041528cc704fe31440af802f063909fe1528cfd198e33b45e18cf70be60bac64083ad043e335c2a6827f0bb211ec67d43ad8be60bac0208cfd079a0f541d68cf886830d0455643bd9aae455416082ab1b090eee73693a91b810ee602d86a4872b05747ea41dd82b60f840ee438f87c22e1a1a0c77d0e1236c219ccb75103106360d58c63128105e6a258f2882eb171c77f8e2482e7007c6fa82a0824305940538464820f223c4a0409fa73a0fda045c0b107ed00a60cb819d03a9000683883bd07c60fac01480010116027c23e8d570bda05d416e81792382353a04fcee70682306c2218295089a113c0148ee7068214243688107011600041de83e30be60f4c722809f051625044ff818d140d027e1de808b088611342278ee70682142436886b30942073c08381c7077628ec1f5801d027622bc0908cef013d04869db88791be1041e8e08995027617e2045c44f077a113414a83d30886467c9a79195082a3c9c2348b8d13ce07543688155092e0d0409d82e105be4cb42fc91c080030ef41e98443024200049a7846903aa125c1a04001877a0fac00083050002041c0b983bd07c60eec2218a3b21ce0f4c281848d079a12f43df873d0a922bac6054001820e05cc1de83eb07c602b401483bb088628ec873844f003a0a54281848d079a0ce419386331dce11c47638c0b00020ad41c7815b1946321c1cc8f85172a30243ba8329195a329c63e874904ba022a1c7c4bd0f7e1ef438f87090ef20e646518373169e05fc70840018402279439d8ca30e3a1c1c0ad800086730b7476341738886113422782950aad041e1de83eb024200a41f18e7502ea041c0b982dd151e31ba0b9c1211482239a083c12106720ef41f581750776110c51d83e3020e05ca19cc3bd07d605d48e0817922ae0e520b9c2a5025b325471e86f91c99041e1de83eb02ea0a9401483e3079a0b7447389e51aa502f601e8c5a815b00ec01c8bd8805302f41a783bd07d6113c00e83b907760a5401480bb1272186c30382d305be14c405684ba805300a405e83bd07d6113c1f1829507a6110c1e68327054a04ec9408c1306724fbc2f68c0b02b6256a014c0bd069e0ef41f183bb088628ec87383eb089e007414a83d3079a05543198ee708fa041c0bf81a7182605b40b7900506a24fbc4ed8f4f005217b4169815b025a328a083cee70a121ac423e80bd069e0ef41f5844f07760a5405d8939127a02b41698173020d02f6227844d282a0d3c1de83eb089e00741f183bb052a0e3c7c786b30d6202f40e3816d02de128471890bf05c6155205ec34f0352069c022898f0276024405e8f4e871f0d3c14a838f08fa1d1c28486b30d6212840e3834912790e3e1a783bd07d6113c00e83e3077211341e984430682179424b85090d621ad42aa861b05c60e3c85f84cd0cee1a5a2aac3d3088615540ba46778c360b8c29891930b3d17e675d85f9048d1336401934f082e465492d81d4897724f40bb8677104630f45bc43bd8f9242242278aa71ece4bfc14a83d3088611e423e84990a1241c435883bd1f1a15541999109099a2504536926f007e2e0483543bd8a121b44838847d08f2113c553844d052a0f4c22183cd054a12ec1a782dd0e0247041de8941017631b44f28e3c877b2a9c838908908860f4c14a844d089e11e423e85090da212ec1a782dd077a1c062a48ebb048e169c2fc8c130bda057447a8f3d11d917e62d3914d01920a2c96144bb8c361424368907108fa11e484481cf038e113c5538f67089a0f4c22181a7051612ec2fc83f70e0208a42a445f9834e0a2c3b285f91cea4fe476a8cb88ecb1b44380cebb229a091c06485a7258517e679382271c8912ee23e9089038e069c838844f154e47044a084bb0176089c65b44bb8a121b44838829508fa42240e381a712820f4c55388e7140a1134501844313f6169c227828b08f20fdc2fc8697113e))) (q (q (ReplayFast.packedGroup 6 0x150405c85d30442018c02f900903ce070c91180eb185243cc03d8bbd25d60d8c23c81cf034605ac8d241c383ce0002060c22b017208a462384710609018e06680b90a82030488e80b90a8217842e989d50d264024227857b0a120dac031801d1c8103060608365038602e42a082290ba6488c11085e101d64f141a7822b00be2ee411585d3017217cc2b29315070e072c48041c386ca0d8c05c822b0ba6017c110844f003a42d405d804b0386136c11f85ac8387071c0e48a76818302e42a085e10ba60884114816b003a42d406089d50d261a44302850128822a2c3bc84f70b3d03061b881e702fe150405c85d30442017c0b590b50386007415285e1045215943038f8f2882120c36886b10d820f342bd85011a2611dc7d583f91eda17140608773048e200c75d4773845602e42e9805f0452325472187731a9d1b0605c85d300be42d40e1845682d708ac2e980b90a8203ec227804b185227541b8816b0d1d124624889128c9b08a42f2847d217e0b8c7c64647966613c40ab8e8489b715042bd84da839723cc0e588f48bd32f144f38804831b06ac473818d1282057c65b40b98ba6193405c801d0452191c2bc86c10bd2162485a85c5249207045d2438784520c1205cc387045608a430985e9017206e49db8829978e057c8c345e98af2191c326822903f22b7436040b9870e15e41158589045203ec05c884b0d2d0e1e2c4838704ea23c430588f5108a233441288e125da02e4439445b89c6239a1c3c5e90b12140c22d90b50af2191c3268229249216f41c348238b8e199c3f887fd253917a62f488ef20ee2d0a2f4c8ef10522b7441180e30bd241c2414cf7b045215e4323864d0d81208e326912d110d16d62da9444903703ec754481981be5112031c01d216a0dac134823f00c5205e16c8bc49027008485a4811a36611d4a044491918e238c495849111a120367bd903a9017401c7d34805a78a2652401c5a71e3e3ea2056c0ad1a51090e9fc824290033e344f38fb28fe73fd440b47eb8a7e38f23f0c0290d391f7e05582588fbb139469f47d98afe49823e5c4e31d711efe36b84e310d10dbe16e83ed06dd1ef600f8e088f77024491d468d8a9a25ba155c363055506961b981e703490f962a183e515c9194e8d4845a8677182c19d860b003a15fc2bc8f0c813b182c2e993771ded025604a809d0881069634681a488d71174769846a8c5b2f1c8c3861d0d2e163c5c788e7084a0f7492e8cd0835b06b47628c19260508d60488f6a81a7139c11a40d183ca072406880d31c620692262cd4305d50fce4d890371796194a042c0850772116a128c4c504563a7412883d51d120c7607f8b7c84a3371418e8d1d006a13141158e9d00860fcc1138e4f20ce087c6f5915f03a60944152838b0ca23804088833105420a6c316896721850c7611583f301ea37148c28bed1ae200e41138e4f20ce0b040ae831c898b37141f98e7d0f7a03d42628bed1ae249743dd44c587b613123dec22b1a3a39f474e87bd084a3a6a3dece7d07b6371401e8e67072e1ddc75f821f1bd622e43dd43f387e637123ddc2271c9d0fce1f984c584563a721f9c3f31cfa00f473382271c9e0f34262854d043e37aa1f9c2271c9e03fc1e68b7d07e6419c7448e9d230a3ebc3f187eb0dde1cf49638d71043e37ac27f8e948f73317c63f465584f219548e047a99f0e50f23a4c4e91e051c961149438855b186434c42ab9ebe02449404107820e1c943a44285850a0aac16182ac88cf119c3f747a783b602a46c347a587f20e44214434d869a2b3c95444699f6a270425c8486833737f459140d5906232aa048c21d01f606847bd81950336011409d809120ee142493886b504f614a42344091827603ec0d081950336035413d80911cd503562e887a5008a02d407d91ef088a03542208e8520c6125ca1647a581f61e9423d847d1f751e9605a83271dce13ba234c3271d661e92048c04523de02442348267276a032c7de47a5a38a07523c6d237064d1e1e22c918f08b91e1600f942a8f07152c2a68de08b0f02c42c3458f8b1e36f23bec1e311511de6295932115a50d461a7905506a11dce02890508edf275403d47599a123364682435f86be1d623b6c15327a9164e018859282d7071c0b545f99ef63a8a294c0110bf100ce4df8032842f14a410b4517812a145a2f0c01b1be5173e01e85e083b3076447345b3803e16ca06ec1bd01b9165e2e785968b9b07242e640d981b211723b5c19f14cd068e5ea81a2829f137c0a7416b82da05aa3b2c2a524e517360de8b888aeb07e42e64379851a0c1a180c37905950b166728301016d0ab615682c51a450aae6b88e2b05560a1228cc5190ca215d46694749814e2262392c0af020d1c7e05580af112508d611a903f036a1c943e8471984d2092c33786ce8e031b5c74545d78bae28ca37cc35b1e4118265cf8d0a8bfb189c93186e5253217f43048f770d9d1a9e8be83d519bd1a9603688e68baf033433b83f10bae196c2ff8047016a03ec5c0801d0cb615148c0837d04f631ac6428ce10a61175e0668591019a19dc352922b07e2196c23f83e308f2140c83b8941244e353c2eb8183188e239a352c0cd0cee0f8c1f8809f19890c161828d4e8d2f2f1c8c381590c3919de066865b0a8a11fc23c8613211a42f41d18011002a19dc32d860b1e92) (ReplayFast.packedGroup 6 0xd2c59f8e3b04263d4423f804908f6057c41490671f9a04ec6558db70de6293a1a5c0e3023b393464a8e4319e6367429c802b205612c420341159b7a33442128dac81a3113c07f827501f6112c08a8007045207a48389075225a1ac408e82dd1f0e279c1e18373157a061c068813908fe11f463a8eed176e105473a88f6854340e42118935194d0476003811d1f0e0f0c150821d0c950a86003811d13ce114c12981811492092208ec2df03561d8208ac44f01fe001c11480fb0896038c2d08115054a0b7c16e811d20ea1f240d591d308d239b46d38c9f1bb214e41f0917a823b03ec08a80ff000e0b7416f85a1089e08a423c90e720ea06ac23481811caa142c64f41158b42113c07f800701f607a422583271dce4ca42f2811d054203c45ca811504a50d268be8bc7171e2d44969429da2fa2f1c66f91892026101a07ac0f505390a6e08893d30662067428b88cf05350d160ad8b7e867f006c872431b8c7e057c18d433388f6353a17fc5d50dd50af617f899e842b252409189a4838746dc24b9370832b4abc6ce418da22605ae16082a91a8d03be1ec880e8183024487e40b984d20cfa03dc3131275019e4998063917a0c644a6405f831a0a9411480b90ba608840338c190396070c03d83ef079a018c115805f1ece065423e82e3217e030464a87eb1a9e056c725883b1b9e37340c2860081830fbc11582a5079a3dec28089e50182436c077815f02d6377a0cac18d0452150405c85d300ce072c03d80631ef6017c5de849d093e1acc35d86c3038e06fc0e781530002116460b85b508222c8c67a834b05c5063605c85d300ce018c02f8f671f1a06347fa849c831b01ec031806701720fbc1148221183226541158c9508fa11b4199815b11ce39145918df082d700bc41d853f216a09742f64067817213bc03d81950396070c1f780630456150405c82210452019c0c6944102d6085430c80bb0886385c73a93f901aa3b5486d943b1b860d1498e8cf6842b4f9446c899527f105ae15293e5062a05aa0c6c8171fe643fa033c067057a141c03d83ef0906179422181950396018c11580b904524c8410a83a915922f8c73a818c842b02e42f2932100f6110c0318f150c9a3f9c2cb8f0680cf02e42e9805f04560af40e08541044206fc033807b07de120c0ca80631ef608a49e694410a4a421410a804b10210af603d83ef0906110c0ca81cb00c608ac2a080b90ba608a47e68509223a1acc35a82e3023a421405d82e3031a39d476a8be703d908560e580ba832b01ec1f78063042a079c0ca900f242a046a0cac5410172174c110805f0456018c10a81e70c9601ec80483ef1ef608a409d8195100217a47228e16842b072c03d80631ef602e42e9805f08b209ec924869f0b3a2c8c2398500839701ec05c844f09de01ec22780f101f6040413a83ef00c608ac05c85d300be08841148c190eda072c025921b0caa4cb20e5cc190e8e11f42a8849d093e195435d8ff5038e0d5c1a4892c838701ec05c82210452070c10a8c19039609d422786550579072e0e5847d06b2004400781cb0a8202e42e9821500c63dec02f8bbd093a0e1c7fa89e6870f3dec67a4359839608a42a080b90ba6088410a8c190e8e070c03d80631ef6017c23e8785286237dc09f9153102508560e18215039601ec1f7822b017208a41ac80fb2526302c70b43599c2e31dc0af93f88387150411480b90ba6088402f822b00c601ec0e581c309de306415e813b13290af61148d9c8387402422781c3102e0af4a208646857b079c09c8c32842b018c03d83ef0396085415e8359008a47bc60588e686b3018c7bd80b90a820884114932d00fe04ec2f442bd820203ec22388e726a6307a10ac0631ef6150403d857b057a02fc64c8214857b018c4e08da6842b072c03180b90ba6017c23e8ff5093a13ba0e5c2291b3a01ec1f783cd00c608ac05c85d300be08841148da7039631c46948d77057a41440c28daa839731dc05e8a4100ea34bc38282bd0e3636ec6de41a38b520eba060c67b22ae415407d823f216901ee05c85d300c608ac02f80c10396068c03d9315132a186410a847f08d20e2210ac1a304563d4405c81a300f6265430c80c10396270406081cb034602e403d90db262a174c031822b00be085203dc0c1039602e42e985411852154c031822b00be08841148c1906123abc22981bf1f9a01ec40b923306b21ee4472821587121e040c041cb80c602e42e9805f2012079c03d813b22ae49bc90a87811ffa42241d441a3834608a411580b90ba6017c23f92db11ca27dc114822b0172174c02f847f25b603ac0318f7b0a8212c44f7847d1779068e114822b192a02e42e9805f070e23941eb8e42818302e498740638172018c98782290172174c11080c11832018c1a785f30aca068c13a810101f6072c4ca8ebb0caa0b841b490591f4e208c10a41cb80c602e49f68229034603ec1f793f88347174c03184590a8202e4060805f1ece09ec34f92490af63db2060c063017213ba031c0b90a8217842e9805f044208a403182e108fa4edca2087c9132a03041f7816ba7f2385a060c5d301721dba031c22b044208a40318c1902d6068c1f7844f088602ec06088e71cea3b5431641a38452150405c85d30442018c60c822b00be488c0758bbd08f2068c1c392db11c9068e5dc931482d7)) (q (ReplayFast.packedGroup 6 0x3444f380f90026026c13c80e3134a2894513835d0daa09fc2b389f3088e28342d385c90ff207a43d083f91daa3c6c10e8fed0691034600a80d101de058625b88d481df0344271809b04f212dc478930f06fe111c0b040d189c6005413c89a911e628ac1ae81e106fe1aa47d6407781a201dc51740d1813628a203bc4b711e900b60098358802b00b404d930f064a01dc00a81f90c1a0eca03bc01500ee18341928f75219d01de03b80fb005a026c07f80d1230e4c3485340d1800e0b741294077802a43ec03b92b5064101de07d802d01361154217801521f6004c07f80e300ee44dc18f8037045e03444cb8ee9109a167c84a40778e4a418a016c02d013601dc2b2858907d2084c07d8229230e03bc0c84213888e3b5403b83e90b120f34152809b27da004c07f80e301f6088402f8343183e378c7338ef883d3004c75b4191813644a413c90a71d76436c79b91c080ef03ec0f4821d032201dc2238ed50026026c73a93ec80ef07a410e819104ea03ec016809b0436195410993ed013600b40c88655088e0f3400980ff01c62f1c5c7917d00ee45746de407784a60a9403b91890c3a337c16a8316843707a410e821a83d3005407f86190d350646916801482c3169c474401583d2026c13c8a25013600b40f4940b22520054217894914522e4450086d518ce13a411b85c9124e1fe43f886630e4e1e643a787fd02c20644215825b065e3bbc5af42378b52071613a8984802b026c01681e9054a00541e68949145228345c88a010daa169c27485c90ff21fc43cc874f046d005604d802d03d244a44a48a2913e6283447786d50b4e17243fc87fb0f4209d400a8985038a033c7f683a704060fe450a9323139612fc0b282f99f4628720f4c02d03d20a8613c910b013644a487a85051ede1f4435485a90ffa0a74315827512610a7613a898883d307a413c802d054a252c516903f09ce1f44501874f0f2e02bc11bc42d13ca3e4a0f4c4b504f223c2016c02d01fe07a416e8006802b026c13c801483d303ec8ab4015802a2892016c1e9005a03fc09d8f50805b08dc0b681e900fe03ec0f2802d06c6416a016c27904ea00b4478423781f60794124829d04ea08dc1228dfb119a08cc470429d813623ba124c3631ebd08de0f4807f08b623d20f4c1e9043703ec8c341e984ea004c3d7881b01fe239c09d830483270b9c0c99305176503e602f8006805b233447a882511c100565148985104a277a009c0ff01c6033400983e3002a001c83380f91c9a32547218e4f0a6a08dc2038e49005a0cca07cc013019a005407f80070cb6111c04d827904ea03e4a1782471d76429c27a80cf0dba1d5410182f8838b1914506411d923e29e453a401791ce048c4a04015802a040407880fb08fe004c1f180170c1629b403f811d06d23c241cf81c504ea29a48c341c5820203c40ea809b01fe31d4297900482ef07a46ab4017802e047600980151fea0f8c066809b01fe17e488484ee802f004c00a80170c160b741f18327154e03e200bc0150d221a4c04d801307c6033407f827505f245a42af861906d64ac41cf847920fe005c077caa709dd005e08080fb00260f8c223895f21ae03e419b9456802b03ec23f801307c6033404d80ff002a005c1b982a505ba047447788c11b7a3a0c74b80ef1955047607f80e31ea2047200bc09b002a11fc00983e3019a03fc00b8ba92816270449c84b70c26121a00bc47f002603ec23c839f1ef6026c00a854507c6111c06680ff04ea087400b861305a603e46fb9203286205dc27e40f9813613ba00bc9391aae005c0e2907f01f207a60ad864081f3230424840179cc6396464d875b1bad005600a8479013603ec23f801307c629b424f84ee802b03ec23f8613030d004e06681e901f2086c84684790a8a11fc309860b0746003c0098015030e026c22a84c10c9e26ec30586490492071c14e92111672005c21b857509aa19ec0e2836f24d90a7619181568493493404d884284371b1c0f440f983d203fc00380f908f23b9c04d906281f307a404d80ff000e0c9c84682dd05be11e4366818101f107a60f4809b0bad07a606681e92562026c98741e9819a03fc13a9169045e026c0f4847f009211ec782865b0a364cc48319133043507a606680ff01f609d48b4822f0136115421780e31d3e07a40688beb24fa1b0c26085b90d5907a613c80cd01fe03ec13a822f0136115421e856126623ba424a847908da196c375867f0d2e163c833892881a3388466f8bc7180e45f204dc0d103d2026c14e80fb089603fc70e82a11daa3882068c44f0136034422591d3173907a604d829d01a2113c22580ff03d21b9c33b838683d3239c14e84b91409026e068827501f6113c22585a101d60e249e58a3b0032092404d91c1230d026e22785a101d6112c0f483891742026c0668eb68713033414e80fb089603fc1c48e751daa36321c4c0cd053a034407f92db0b420a748e087250ce90e1e1208bb71e92259214ec44f053a27aa1acc0fb27f10d5e754834b9daa461a14ec44f11ca0d2c07d8e75089e168414e80ff089603ec075805f01a23b5420a8e53230e1a5c0dc8e3b0276380a14ec34b21ce03fc07d80370b42113c068844b01c639d49fc8ed5262a38ec34b81b927960a94170829c86971684068827501f607a4227844b01fe033411791d311ca) (q (ReplayFast.packedGroup 6 0x61a102c1e716de2dec4d891150be221f20f6c1e5089a1ba40f68187243a197432d93d70c22270a0f6c44d04f23f9429641e984f211342e981e916de07b20fccb8f22fa170c96941ed8cb6487413c86e9089a112476a8fe5082e3e3c4d881ed181e094c1b8922d06d507a613c844d03f2112476a8fe503ca3e840c341e5889a112437482790ba609dc7f281e51c72016c0f483c683f32dbc2fb41e9a65a4adc8c341e586963aa44f541e185be1eea07ac0f51ed6024411741d185ae43920e5c5450bc1072625c909e838b02a480541b9800e227202ac0070062061c13d403183724c54106825d038a0c444f981c90062072c02a86c31cc1072698a820d0622072412e81c513e6215c146923302a233d402a41cb84ba07141889315037203ac0e489f3041a092c018905300aa073c9a341c9a62a083418881b904ea354412e8187003239740e5909d0ca506e698a820d062208bc188931503720744106825d038a07844f980552466092c0e441e184ea2dba0e8c20d051e09d4117839b00822e9c1bc80db0d86414c5b7824a83734c54188820d04ea06e4117839b17da0c1c16a82d903a60eec31e89f6837309740e289f300aa06e433782ac83930c4498a81c900aa06e430c8fee839308341478275045e40dc020943f12cd00c6188931504ba072c42b8d51041a03ac115805f04960b941758b0b052214cc2a182530062011435d8acc83734c54106831100aa09740e58d5111ca061c4fa8def13f20c4498a92330372355c0ac81c913da16f49e391a904963d742928c9f07720f220e4c5a713ee27bc4ec94250c3e119a02ac311262a083412e81cb04ea07240e8822f1856010c4b3815100aa1b0c14690530d7e092a0e8c20d04ba215c0758543278a284c14841c984ba072c0e8825d10ae0c4498a820d200609d411780f303c20a3416b81e50392513c77284f683931b0c82981c90d1e0cd20f2cf5d1cea27aa0f0c20d06120c1c64586c3038e073c30d86190d1e414c97b93c483a30c4498a818701d6017c173828d04964924173828d03a206fc0f38335174d074613a81d1174e1acc35d86c320a6072435c90ad256507460e381cf10ee1ad435e81d083970c4498a8e3b200609d46a8820d030e00645b781cb0d861ad435e85bd228613dc5d38533038e08bc134805f0a8600c40e8d0fb0d724aca018d31505da0c446e391790d32320c01881b91baa08144c5874483974c54106831104ea0044147944d1aa20c445b78019030e253c04a8456838b25f498a83111aa224720dcc34f24664c620c3c18713ee064647284b113dd061e98a8311148a1124987416989d23452080c9ed1fb62b8a07fc01d20c62dbc75a84a481fb152c2a68ddc81f702a403340f9851e4c4481a40f1a29a470485390d31d71034629c856a81370ef40e88d4f058e0ac46c1407b8ebe353a016c53d23090056a138fd6802708544774007813601ec477801501e208545c880d101e2026c03d8b911402005491d89a504ea00b4a238cff06d619cc4a4801301fe39d468a93370f5e137c9fd9187143a4ecc00340f1813601ec016801300fe03ec50093f91cea03c45918a1d0b1e2e3c0dc9001084a0d3c4ef816904660712068c0fb197901ee03d88e701a201ec0168015002603e403f80fb27f239d407888ed1646135c2c740f9917a48ec27280af1a29034603d827911e2034445e80f923610346016801301fe079403f80fb27f239d494891b9271a3d7482b934f085e08a4692407b80f6005407e893304f2269c4ce91b10b52034207ec279002a01ec4d381e1005a004c03f80fb133a4fe40788e7513462c8c1fc84d70d1640043e18d2c81e303ec07f8ac3271a11f400340d184ea25e203dc07b01a200b436f80150c160d1a03dc02d01a203c40f280fd00f6004c080860b00261202080c60b108e1b7c43581550fc2122a07ec0d125c200b2068c27901a212dc51540d180f6078404d8f2f096e13b4223832d141e4fb451085a7254101ee00a807b064e0c540f0801304f23cbc25b84471456281450785a71c7a3dbc07d92ca80f700b407f807b0c16001a03dc02d25c2034400a827900fe0c4c03d89cd13920d6c61b40d1805a182c36f828301f604048c38bcd14dd00b600a80d112720dcc04d802d0d4239a2068c0fb002a061c016809b03220344843836d20fe11f4236890b01fa2a64363927a832300b450340d1813600b44dc80d1032227fc7958a008323026c11640e399560f7473c40d1820203ec00a834f1ebe3d3a03bc2290e2900b600a802d135600b413a8015013605f413c89a5134e25e4271838c805b00b403b809b04f228a451688f503c20c4c4e880d109563dbc50d832d0281034613c8a2d0b520a7203bc09b04f2038c512823701a209e404d80e3144a1b5400a93fb0d6e18a403b896710e217243fc8727032225242748d36832301dc00a801301fe15441b685b3269a057c06a40e381a20d7400a809b04f2138c0f08fad166a1aa47b789cd143e0cb450b40d180ee026c13c88ef01a223c407180f98b5209d446640e391de138c1ae8f3d06fe249c47685f30c7e19844798a9d24f6210a016c02d00ef01dc31b801301fe038c07d8007039609d410e940d25a62e3c8be8af3178d03be11e8a3081a309e400a8373127203ec67f80af0542252a03bc31101fe005400385f300ee) (ReplayFast.packedGroup 6 0x1c3c34549803a17f22a3c0070e3d150e00e8554880b00742024541800e1bea0bcc00702f114f600e85ae8a63001c2d8452f800e1712296c0072169148e00386348a43001c5f640f3800e03ca28bc01d0cad09be003826e8a27001c627450f800e3272285c01d1a95141e00e904c8a03001c65c44fd803a25da27ac00728510a2600382888517001c14540a5800e0292278c0070d7113b600e930689cf001c6d444db800e40da26ac01d17a113060038c6a894b001c690449b803a3692107c007041d125e0038a84892b001c3044491800e258a23bc007289511c600e8f0a88df001c2374469800e446a233c00716b9119600e8e3088bb00749e2445b803a510a138c00704e11166003866a81b3001c06c4457803a2642229c01d1c59113e00e8cf48897001c71b4447803a4f8a21ec00709e1109600e9296882b00745444411800e1e52203c01d19a90fbe00e92dc87cf007445a43c7803a21821c0c01d07010f0e00e8576877b007491243b9803a483a1d9c01d23cd0e9e00e9202873700748e24395803a40121c9c01d23790e3600e91c28713001c8a84387800e45321bfc01d11fd0df600e90e886df00748454359800e424205fc01d017d0d5e00e8eb281c3001c07041eb800e07aa1a5c007112d009e00e8026869300742984337800e225219ac00711410cce00388ac865f001c453432d800e22ca190c00711610c5e003889a860b001c44242d9800e221a158c00711490ab600388a88543001c22b429d800e1162148c007113d0a3600388aa8507001c451401d800e007213fc939193d09ee0b9871884270ed446541958426387a0b5d11302d6065213cc8f3095e286211bce6d00b239546ec803d0b86089c71a421b800e33ba0f0c25d0367001c13d40bb813a27d205bce4f056e3812045c5231b89002e00593550ce21fcc78886730d3a1b844ac8279003a174c13b89d3017609bc0458227043a078405b85450366352a05bc5d30b82439c8bc8c831b8e49b44da85931cda35b46818f43020a389a045c279001602ec3f993550ce609dc4e9807f1be1002e37082790ba609dc05a800b279e02ec5998d3b06d200ec854822f01160df405b86910a8a157c301920a816f1b847ba8847016e419c14289a88117002c2e98279017600ec117900904363bdc2a3884d0116111404e807f1919022e04584548437002c2e980b504f202ec01d822f201213c4370827709361a44737855f1de2418c222876b1b462242005c21b0d221b842e982790176089c8048237001609d45db809c8017174c04585590332067c22a89b7001610dc5ed4275844e161a11bc27704f202ec69d90a9043a086c34885d3003a011c1be85451f62180c0d9920b07da4cfc3188b5c8437174c3708279003a211c9e780bb043a40240cf821b0d5e023c058839d2099023e0478edd08aa121428d91b719d1086e13c85d31dee02ec336900916664f3c338801d0dc2151c785904d0162115472f9028842b089c01d419183ce05c485d410183be239204ec101042a09dc4be844913da02744fb89f913d606444f8868924e224fa0c8c3d30321085604e930d13e5040604e89f711ca459413c889d11ca077c13b844913d609e48048e3713da22744be8101201627c43858f151ca63c8c00d917110ba276204ec21b042a027413c846f113a27cc4fc89eb018e08b605587be8437027456d827920ee144a10ac27712f9084e02f8240840b296c1b3826f0d3907b6003845c83d305bc34741e580be08ba0cdc2551a0d064e02a8e3a82571e04736400980122052089cfa311b64cbc81040d182b6355a01dc03b030e0f342e085d300fa034431b86e5088a30fc7a480b504ee487492a83f11cde0d5c71e8e4d1ba215a2068c03b01a2041c9f640d1830e0fc4222827906ae2dcc722403b8076041c13c807f08de09dc10f80d108a245444ca93fb281e02ac60c80c70f7e0472068c03b0ba6175410f8277030e0fc422283eb00fe196c05a921d0a92489c089801f227a04ac01981f91daa359c60f8d8102ba0342095c47d0afa39d40cd84f904a5044e0408279003a01f4802817f0106040c0958113254d04ae873803303f23b546b38c1f1b02057485040f1a746461a01dc5d303ca061c13c801d043e3064095810700d2020401d807f229a429c76683eb238203c426b87cb1e32480c53f403b830e02041e682a504f217040c98b8116e637c40d08d4f07d60fc47218e451c7a00ec5a28fc71b35064e09d8277230e1ebc726821f030e0f3415285c103260f9c71e8ea9168a0e4c6b9419384ee461c10f81e51832064c7268dd1030e0f342e08a6d1e124fe459e8e3c83cb041c277812b8ba61642068c03901a22a540828de9072a04ac177850f0e2d03462e08dcb1c4e153432180d0830f061c083930e830f174c08392cd1085041e226844904f2041c06690f10a3a14842a2865b1fca2dbc93391870d4e061a083c6e91f1e041a0c9c19305d5041e10282130ba609dc10f81e903da09e42268fe503ca11245b79267048a149428e8b471d562f84627821b042a0cc43288307020e0e6c173421583ca09e42268fe51d56085410dc2551b69085613c8eab189e1784a2042058426174c13b81e903da09e42268fe508921ba490e865d259a196c6b082051d562f8412a8b431b69084e2e9844d03ca061c90e865b08ca))))) (q (q (q (ReplayFast.packedGroup 6 0xe9488440799402280c36e829101da078c9f6918b0b1201e406985051e2e1f6c0da809e81a7189c8cb80ed1402050435088dd08da1d5c33c9431077101e6473806902b628048c5862701da16248cb8a0714060a4406981170e26027c0da8147094a0e9405083f7242201e41cf847b037e054c1f741478c4e280436e80ed05223c744fd83b5220a0fdc23d8d62822f280436e829101da078c3ed87fb20e641a44ff821313f5034e1488a0101da25040698a07049a4fb2076c1ed052228cc19d8a07140203b4069894081db0a444f586a51466085413b8a0113d602d43208bc7256e11ac253862713f9027e47381e112fe0a4450081e327da462c25a862713d603b406489fb076a1a7c4658b23278e162410e821f013d03b625f8fc1138901ae0a386f0802b0d2c035893303b6005421780ed134e26740e280a9022e15b480389aa822f01ac499834b133a02a400a80ed134e03244d286dd0fb901ae00a842f01da01ac83b829c80d7005421780ed135207140b088d51f1e1ac40c78a92802b267c0fa81170886235408b83cd0c6e005412689aa802b26741a580ab01da269c0be89a50d024b7c2a484e31eca00543e8806b1ef21f5c2d2874f17e60d3c7a78f3304ad045e0ba8565022e0d2c4cd833b135641dc499899d09d202a481c8ac51a2905d646a834b133601b425a89a5133a03b44d3834b02ea41dc499422d86920a6422e41f5933e07d44d488d5096e110c4d241f59352266c25c88d481db03b40fa899f088a045a0fac34b045a07d44d5422d81da10bc22a822d0b06467430593831ded08b6076839283eb03244ce80ed134a0d2c46a81df0459063e236856a822f15d44cd40ed869623540ef844d133601b422485d10ba6267c4ce84af1d9e2684385870d0f821c8c076833b23ea06544d589bb24e224cc0548efd09d2063c33e899881db2354226899b097226a200ac99d134e096c4d189ab09ba00547a78e68802b07144ce89a3134e26ac194897901be0d2c27089330156096c26e86650daa21640b780ed046208f4591869f022e140c0f1868b0f7e3dbc2a4922f002a07b43e787d1036a031406185a30b4a1eac29a83cd0f821d3c3cb84c708c2095c0fa842c822f268c26e8665069626940f388d503aa110c0658117133601b4072870d0f2e1ff42168685072217cc232848881db03b493b4329869602ac7ef81df11a903b69e384e701da2ae4129425b934626ac26e86d506960d3c81e8f3d103e20742d185a90e221e643a887f50b8e0db405589cf04b6096419480e507fe00bc4048f35047507164ce834b134e268c4cf8a5d0f361fbc0e28a4d135507161a589a3134e26744cf8a5d0f361f3c37689a50f461c4c80481c5126515d64d284b511a915b6338856d266e26a22b6c8d507a615ae25889a0872726a40b0c161134902ce30586df0d2a0e4c059455f8982157a2b4c03f15de29cc97841c583b6071229dc53b0bf5155e1918a528a931b5c3e54119803604622a3c5830a910e3e31d838e8a3f1ac428f41c38e662fea08bc1170385150e2de88188a5f094465845118a220baa27ec5d30a5d0d5610684fc804b0d54012451f8d7a155a15cc2b90bb5142e2ea873085eb233c17a8272884f142c1e682d907a601bc47688f124e2112447388bd11d202a4064842707222fec629851d844e061a285c06f0ba623c2037c3d300de3e3c45e82d911ce02a447684df01c72fec68a406f8a16110c1e988ed11ca1b9c47985670dc623d42e088e709ba3a5c115806f01c5142e1e988ed11d2142c37186e711ea23cc47387710c764512285cf8f117a142c47a82d911d203242d3901c8a17170414a939489f3079c43e43338b4e0cca1d6c3ad07710c5e68d8cf08527151c4a080a7065904d609a829286270d2c16c8313062d00762dd801c89e3353c2cc8e4e848b1c6412241138f5e044a269ccaf07e2362224ec27721bd02f64ac850a815b02f42e780ac82370abc6a0408f97f6046c0039009093a023c0d9821d15720664048829d08ee46a49e188f9076e0ed428e854282372fec04884d30916134c24e8229087a089c5fd819f05ba15a4114849d044e134c1fb808f03662fec048819f053a11dc06f83b51b424b147d5811a89a7023c0d9821d17f6011c28f8ad10a5211dc35a84f0893b023c0d98ab917f6066404882a108ee037c96293c315aa127421b84d30386120a24ecbfb011e06cc1508477278608c40f69009043a08a41138091069e02848d4836306622edc4fa90770f1a122c2f9849d04b21d443a7881d0fe24ec44fc449d9352235c25889ac811f023c05a800b0452089c5fd809124e2161c04e8455176e10fc56a848b05ba3e1c8db8482811f17445fd8091033e147c938849d211a023a24ecab90ad638bc35d93c30baa002c10e822901624e4c24e839d09f11276058856b0d762fec9388047001608741148227012205fc15282dd063e119c24e846d1afa0f342e08e971ad61e0c70c856d0fd21c7495c81288ad72fec0238733278617442ea800b15720244367865905fa0b742338499090915a600090770f5115860498abf13ce3c6a102ce23195d007600e85b6800f001c1024235800e08d22afc007187103fe00380fe81eb001c07a4555800e191a126c01d049911ae003846a8677001c19d4553800e1df21f9c00707e5021600380848aa3) (ReplayFast.packedGroup 6 0x37409480030156402c2ea8bfb1f1e11ba094c5d5056204a4097cf8f17f504a6226809d019609dc19b80030ba625cc118918307f6044c1414107825e097a06ec0030146140c22a8fa508de02d616c84b704ee0cdc1e6802b0b8215c43f186ef055a02d43e78f230f363d2c7588f56816b1c04126828c814709dc2e98449088a027406e81070a3a02d44b987af014600aa05ac00b016a28a42598a2e824b066c6644107888a112404e80dd11ce12d4530833b104103760018445013a00ac1f084450a3a112406e80ab18b202d498740dd88920374158410387c231da06ec4450a3a138c222809d0ba640e2009cbfb089a11141b9836b0ce609dc77b860b00362174009858f088a000c5fd8ed501ba0fc473a40138802000c00984e509ae12dc46240138562004c5068a1d029e251a06ec37300c3174c08183f704ee4adc28584c904ee4adca0083f10dc209dc95b850b01ba113422281eb00c242ac1938633089a13ba030c27100c20c0c7374103888a113413b92b701ba13d428581b103d6075207dc63b03a503de1b9827e8197089c08340b1857a23a2044d3d306620b5403f836c8077032c013402b816202240158275007502c6044803b005602c41f881408113000c01d84450ba6468476a806a80cb467449c403b8056089c2e080bb0ba632bc01d80fb00ca239c036815b097212bc6b6832d064211fc8fa40658ba600ec65785c1017600ac07d85d10baa019474680891a3202d45194089995e3704017821d1bd2013c0448a8f1ada11ec749903903e2389c168811101ee50b207dc5d30b821c5405d403b8ba632bc2e080bb00761c542e080bb0ba601961eb81271d0d00ee2e98caf0b8202ec015871500ca00ec620806b012247e2032d08d00d500ee0ad85d31b823a7401682cd16be3d5439d871d025205fc05491f91a3100ae07d85c1005602ec01d90ab0ba639346578d190e2a0f5c8468edd1d0e3a7432d90671b82146c03283c923a610fc24e82c313522fec0aa813b15aa0baa07dc5c1005602ec01d90ab0006174c0508caf07ae3a1c4cb806a815f03ec1c4402b8006174c0a18d19005602ac01d8e4d195e057c05783048057051c0a183cd029205fc2e98d19007639346578e87005601440af92470e0a370438d8b491d3a11fc6b682c1024a2dfc8be83bb02062154713414987c6051a0a1c0b10285051e0a385870077000c2e9806900762fec0c3844509a63b548be41478006174c72d414397f600ec2e985c10286081405d41438ba62fec01d83cd17f605fc1fb8dc11d0e3934657805102be2d2474e847f1ada0b040e641418ba6023c73683f7278637041278dfe8243461c01981f8822f13cc0ae8df081cf110c7c786b1022e169c35490770006283c47480ab03be039c38687110ffa1fe42e381211416137431d896c824323a483b8a0f07a612c450441178daa23f43fc87a100064b0c0ef88e9086629741fc8fab11d903b61458513070e3aec4058246806b38f464a822b1c9a087c6e9854d0b360fc423f90671b3a3b446798035063a390c1ea8bf3054a0fcc99640e99d02108c74140d387c63432051c3e1013f31642ee903880d7346474b84231d19000e03580031c2d01ae04f806b13d608e403c409f800627f403589eb00f2155c4e2814b06ee1b9c14882771406027c4fd80c90b4e239c0ef80a3140e40747c78940814701e414890090c16394c4a0812113fd027e221807880d7000c4fe84af11cd000e03c8291000601ac4f5809f06763f0490e832311ce349c4bf8a030482031c11582610de9027e502811700d7000c03c8ee708be01ac4a0829107a60a544ff818b140e05947a387c70e52472a035c07920ee01e400181552102079c035820d1aa23df418f8d8b073614f4047900e80d7000c03c8aa7074a49c45019009140e2814369897f0a82110c4fd8ffb1ead000e03c80a312fe000c8048a0700d627ac221844d13f6280c2d580d30fde23f2035c079000641dc03c8003079a028c9388540800701ac5018079089a27ac001833b135d000e03c83d313fe01ac501844d13d6028c4bf844913f616ac4a081d90522031c4e28a07013e199450280030e1e1e7c07483d71ead01ae2e080a300d601e414a833b0a8101ae4a0806b028e027e4a089ff02ca062c31380790522028c4bf80c7138a41ec00a8d5b099e239a035c079140a050c4e286210b82349c50380a312fe16a41bb80790cca132c00184030ace1c3c035809f13d5028e03c80ed0dce28140518117931a27aa051c9c500f203b43738a050dc6281c36882771406097424683cd088627ec0a185a70c420ddc1488665000610843cf876311f6405417988e680d70a44064837710c6219c0ec81651d9e039c20c84bf0056028c0a4806a81db09dc0768291022e25040ec8141247a27ea0a0c11700f2110c4f58141135d051e1e98078828301e40a0814387a627fa0a0c2910676281c4a0827709c2280a08bcf8f00f103b638580d31282239c03c83d313fe05940ec870d0e461c2c4e283770522050c20f80c913f6110c4f584b9140a189c19d907b140e0d7c00a40d380f20f4c4ff8a03138a0ddc83b900911ce28145038d270c4212e433283f513d6169c04fc44313f501e614880ed00f211144fd80c91402078c2e993eb140a09dc4bf85ab23164b3c2a392630c4e281c0698227086a)) (q (ReplayFast.packedGroup 6 0x9940df900917f6017c305801719323fd47f980bd017e2e9c12283c1077e26540088a490a4e090a00bc6e30a12070403586030c2a0dfc8048bfb0c161864348801b06d6510411f8995088e10542ac84410dfe11f423c8d4f27f2005c46c409f80d6185430c90091806414c05f8119069a3262035c6e30d2a19b4964806b052a4b4406683e3073a141c2388211028501ae3719009068e14240df92c90d3a044c09182db0916121403586950cda11c41d1862f275d01ae3719009068e048c284869d05b6122c0668113054a070434a884725920e840698155044e11049b180190a4e000c5fd806b17f6027c2258a7d1a29027e04f842700da0a242b381408247044c3719009068e14240e081bf0d2a19b4339866f108e3dd4964869d17f641f40978123028a146c0b1817d0619058e089816308f612845cb84411646106c8c392451c4201520b1cec10909051622d83a31e0a4b92091c6e320120d1c4238f75259244dc0918470825f044c5fd822b019a122c112851f094610dc73a91c1192a38f467983dd0895048e2848225037e130a054c0c1145e02a45138553025e01e427192df0fa21e5c3fe8123014210ac1fc8fa3211e2782091c0a900f20ab40608a2f144e138c0558d14818302a451382ad025e01e406080150246253427286f882473f440548a2711e612d410789f6818302a403c80a9144e0ab4097861923aa46644a6834f09ca3c82054c2ad025e05ec4f08a05018225343d38a2f0dc625ac060894d02f60d4c00a89e1055a281405481db02c60dd41e98a1911e6051409181890e42107c0648240818305ec127900902e23c3c1e981e706da12540d492151ffa050c0608555041a5102127c8f307a6286415681df025e4024517817102761a3c05090070483283c221902e82c705ec4f08163129a06d41e98a19201228bc09788f3055a039c817417b84820ab45029009129a02a45fd817b1f2a3b6c78a8e531a2a006c23c805f2392341c76a90cb08864df44fb4241940a0ab451780ab025e0ab447981df200e283c1e98443205e2862119c3f10915086e1e68069006a367484f87751d7a086c6a7839104820a940b582cd0a5e087c6e9879d05da153c11942419b3a01a441c803484730a1415283011731086e0348035079a367484f87750dde086c10f847d1ba6392427f823387d6390a10dc3cd1b3a01a401a909f0eee3afc10f822b1ba639fc7264105820a1b1210ad18705821872107c2052012083c08381f1042747cc2ae8da0841f050c1be8143040a01fc29e8161230d08160038f5c83eb01fc8c341f1a492050a0f6c6830a5d078617093b683b309740a141a38a060372076c5a70345002e00580ec838b002c10d41b38016157a0d8c00b278102160058084831f002c2a84179801605e20c5c00b0a1d061e005850082fb002c2734175801613020b4c00b041d0596005849682c3002c2484155801611da0a9c00b08b1036600580d8829f002c75d414b80163aba0a4c00b1399051e00585be8287002c0d9414180160cba097c00b145504a600588f08227002c150410780160a7206ec00b03d9034e0058b2308ee465424840cf809e4092065c1e72045031e1ab8306816b0abc71540b38cce08ea01cc0390c86240a051c38b0b96371204cc0991bc90276984836a80cb0d3c03240618566327a029cdb300e236e2015c267156d00961f0803480470f84641401387c21902005c0a304ee17542e9800300560cd44c080ab018e014c508800b00261134065900913da250c4b981db0f5e3f64385802513ba19cc030802318aa2594036842680c3137c7d18a0a802700ac0518053142209dc4c08335018e000c0558a0d1a921c2c79180131a762774119825f0d4634fc26b8a0b1f3a4e02009c003014600ac19a80ab04ee26040638a0d1a921c34391845500a628444a184e51f2e34fc4ee86db141e46743e6801280a7028c13b802b13020cd406380030156014c50683590f7d014e00180a300560cd4055927112862fec0b4402b800609dc01580dd0e161c343cd879700a60cdc05580c900c22614226809d0166260c1fd843107a210a2059c27700a601844c2844d013a032c2ea85d3022604bc4b9406184ee014c19b80c9000602ac06e870d0e461c2c3cd80a30a06078c3df84551312002c030895d07f2034c73a40618ba609dc19b80ab03c603243df898900163cfc1e6802b0b822da43f187e91d7a1c1c61080b519b6002c13b802b043a0184996919d0c86261a030c21d043e09dc0058337015601841b48cf30166503a05ac3370156094c969834f043e08745e3918716b601fc82f893080a70374385879b1e46000c05185ab019e45c412f8f4b15c63d5c7f6823104060fe4083845500a60ac423480b480a7028c101810708aa000c2e980ab0252078c3df805300162fec4f18a23042a08bc0478fe680a70f3401585d30b823cfc5b487e90ef6014c60f909f171d014e029802b0a9a0f342e085d31e7e2da43f186ef07621fa438383f1178e16142558f6310663a7c23d8cca82530be44ef41078056174c22680cb013a42ac1ec8973011e320a06ec00304ee00ac2e985c101ba04a405580c9201603940ef81411e7e233408383d901761134477410780d200ac2e985c11eae041c3d182310eba25cc66f8f4b01763d8c1f18036820f16ac0838f568283) (ReplayFast.packedGroup 6 0x1445208f511c9e353c7268025037501ce1738285002901c600d817d06e601760cf9388806f01cc064805d006e01c41708093820e00441b9407180ba2fec10f821d17d61a5c028403780e6087c5f5805d17f60314064842f006e10dc66f403780be25cc5e3917d0a962c0c3c486ef0e121f8c5ad861d08fe0b848738037002a15bc18c8aae80bb01742ca855b087201c202ec093012e09ac02e843b01c1024e064821f043a01cc02f8beb01ce024c55c87e5087a15740d08ad50332067c0be81b302121aec358869115b2145c33e861b06d9042602f8a5f02121a4c1b682a500a229047a8812c82131b3c0ab8499115d039e10f821d17d6038e41480508193087c10e8beb1906094c6f880930fca0114279815900a101ce0398beb04a6022c0628311019208848be863d028605a40be821f18ae25cc5e380e3054a039c66f854b239e214c24689c719a2112c93d829281cf2fac0718221043e03144b9917d054a022c31e808b024e00dc32f8b8e81c72fac11080c5062205f432d89948193088410f8beb22fa03141888bc70d2e196c0068ea6818b08748c34073812647cc55c87e517f62d340628045011e067c0cc814302fa088462b80c90d62038c00a928105ce42fc03984d1203d038e1528285053e29ec80f40c98a2200541628284818b024c3f28045043a02c2061c6d51e3902f61f5856281630b2c175801480df466400a405191ce003609482d9001a014445e88ef00de004447a406f8daa13a41b087490ff2207c7cf4051801a02c4477806f05b20034028800711ea23bc0738443018901460068051002223ba028c8e1001a23bc05893ef11ea0b6405580bd02fa0144061811305b2039c062c0c911d1030e0a18637278e110c118819304b2159c3a787f10b8d014605e80b100a2110c037405185b202ac9f781e7016223d40898051063e00541b685f519fe39c421e80910ac220341e740bd816202f4037c8e500de12b447540bf8886091a05ec0b106ea23d433380bd088623a205ec6d90b4e02fc2754051879a02c49f786d905b202ac0bf8e3519e6027c1b68443277a0a946a781cd00a23c7447440b1801a23bc83b88f2801b0b64055800c804f455c00a400d8286140c083800d004e068c1da869f07f2083c16c80b11f224e441c140b185b21f443ea87970e1e1fd421480e50b8e0e447ff402791d6003416c81e30346009c3d987b70f621e5c38787f50f9e03942e386ed25be01a42b280bd0f4a3682013c2d9250a412c0068503079a02c427184d7017a083c492847301860474239840f081a05c41e18213091e344423a80831a32103c6d08c59073a0e7c8ef84d5004e086466d40c3881a12a449783c3086e084c68640bd8d3e150c1db84a9017a05c47e88fab080e24bc3079376817b249474789228163412c0f186dd1f221f5c75c8d3f199a1f440db80c3018a1eac35585a50b461d3c3cb80b1085a10ac29b80bd07f20424249400d81c60b645fd80ab05b2042c2728ad71e420d6c006410b8a06037408388c50216515433893371192046422f8edb038e048c5938d07086e0e741cf83a71505048e2818107072239d421b84a9093e230a08cc5031a2211b4541410b85b24a1445d883d079a10bc0f186dd1f221f5c75c8ccd1a7e1f4c3e886ab0b4a168c0db80c3018a1eac3da8797085a10ac29b83f9017a1a7c1d283b50926230a071c2d90156135c07140e98122068417240bf8c42237a057cf4900be4562006c6dd1f22333491780ab1d721f4c3e787d10fb63fdc35586a90b4e16942d18d3f0ed21f043a78797036a06dc06180c50f5610ac216838507be14dc05880bd098e102c93a87930f2202bc397828702ce00342ef40bd95d21e2c20540b183de07cc12b400d8a6e0f7c1c280b10e7a02bc876825703e60cac00680bd08161e3c3bf87ed0eea14ec590810a817b131c23087ff0a7502c63c98807081614ec26340af8e9a1cf411d90ed04ad027e10d8c9480e309b40a3406b9082013c900405397f64fd200bc6c304d2441a008d00900d6186430586150022110c7e681d7037e005c1888451132a0e2405780b100a61a4400d944103ee0c2c101820d0d86503c131870b2015014e03586190c16005c4ca83111f9a06fc30a8c991fea50d405f4017800600447e681bd00d6186414a84432012005c029807108fa027c5ff808f27cd027e0358011052a402430c86e308863f340de807108fa182c19381bf0c2a39d404f801f075219c478a84130036111c212855b09d9027e00884430dc601ac30c8e751daa40243058327082e448c6398f14813b0ce46bd4071890648ec52492a680a701ac30580110c32005c371832704523f340de84430c2a402428183e308f23b6c029808f12b20d5405e405388f20f8c1f8847f00a608a465e8d691ada358c6328e9f091e02ac815405388f20f8c1f8861904520f340298d0d1a220bc462c405385da014c6558ca5195217742b98ac905f631ea029c15b00a602740388e91030602ac182409d9d0e03a454a8aa315921ef470d401780d60044281821b002e11fc1f184790b15005e8048bfb27f1004603586150c06182c30c86e32012044c1bf8509037a06fc0e08143013e09940088327013a050c132806b0c06182c30c86e31fea3fcc13d8c268023050c03586030c2a044c1bf86190dc614240de81c1013e))) (q (q (ReplayFast.packedGroup 6 0x7c4089403381de08fc1c64027800208ba004c0090456009c1dd8007233a00141ed8059044e196c011859108fe1c0a013c009000e47cc01f822b044e4604042882f1755008e0cd8dac8013001c00481b120ee2fea004c009000e467400280130c820eec02f82290162074c99682bf02be00dc4e04009800a327c00480232786004c7368229012e4cb2011c253004604aa004cc9f0012001200cc00103c9003e0d783e1121d002e37b8c9e80130f7472a4007800a00640198027001e002c64f8007001201ba019c0270286000408993c7001e002c64f8f6900fe325434e8ff5045209bc32080f524de0ba461340278016003c0a181130b7a037c64f8487004e00ca01bc13b002900ce64a8c9f0286000432081e50a5202c458b804519560d5c0f68fa6804f003c0058113000a08a4320814300024f1c9e18714801f044c0a1800f015200049e385bd01be2c8c220400f801e001400cc2ad00da0142007c00b000a006400785230cea02ac62c400f811e003a00cc00f0452002c0028715001e006401982290016001406e8011278632bc0d282a505ba0b3c70c8c59020631946438027052500ce0a182db05361e32013c17f123100660a18001278e044a007c00b02860004117800f0032000490c9217278e4c7a00cc00b000208bc1f281e50915003e0a1800b000208bc075801907ca00140078c9507ba38f200cc00118322c2c4a78019165a0542007c3a5029e0e1c028806d03be3d34123843706864702005c14304ba00041138027001e4914079803704d2099c005803506e60dc41528331047e010c02d831d09b600cc1498cf319b633ac66887411979010e22080a9083500d600880dc8017002c00884548017050c01b8027248a003c1158227000a00041b98371066208fc00580c7042e08b40218ee4801708ac1138069001600d201bc02701e6003c11582270286001400093c722fa461c22a801106e60dc40388cdf07a22e3c25d805706f2002a007c0270456089c0a18005000203cc01b80410086014c1b18015001e021c9e38331031a2f82043c1e908a9003e0138005006e003c020804300a60d8c00a8367248a30141138143010e2d1c52880711f0e08e4078408786c6005400093c7066205aa029c0f3248a08ac113806900a6021c01ac03507b63932043c143000201fc03893c7086e092c2928b97183239d48e04071874a4f2c0a78fa7070e030c1234053800201c201bc027248a08ac1138069000a0004861805b179600dc063805306c601c60b2811280a700544ca8035072206348774037a186009c0798227006e014c1b18331132a461a029cc05000a0a8c85f85eb10fe09e201bd0c300ae009c0a18c0501b6016c1138001061a1acc3618273066205947c78454804f089c0a18001004e148401f80b101362b145d5805b00ae00dc1868d55226500de602826f0bce44f4151816f2742484c17f861b01fd009e013803700a5016602c8e5480a700548cc848700b2014c72a84fb1b4d009e013803784a6089c9968001054a00dc18a8c1920c6079c0d485cd288100de11583bb000a002402c83db1ca900261ad894c800b00dc06e8009000a00447c4932d00e241dc0c940719f6a112c67f4005801208ac0a1825d006e037400889f901760d3c4fb8195000a406403880f30daa00048be918725a6337c2a68c2101da1d0c75e85c90e961f8c3f8928f1a6215bc3fe8cd11afe1a1c2868087016501c600280dd13ee0024118834f00d200444fc80710372029c83b893e80e302ec12c87530e9e1c443f880e5066623f2002c0dd13ee0024115814304ba00dc00880010b7a037c9e38f8928b2188c3128d6108823db483b853306e6112c1528d1919a2001466d4009806e0374070800913ee017c00880e3002a0dcc03880c5016e028a071c0e300be004483b848b098a1e0434b88e481c715fc2bc86e700be050c008800120ee04d409e83c727420dc2004c0e100be00dc00080b101c6369c71a8c9f1bb2002473840e38286037400880011f6a4c648d189f71dc204dc09893a107790386000822f006f03740088001045200dc1138caf18f631dc29c854d251e1f8c75e814304ba001410382a505da03dc83b8326806f27dc06e8325002201a40a1825d234600dc83b8372819300048be805525a503166ce85790afe00048d189c31b4e49e40a5836d21ca073c27e822c816f00540d090e5230e0b0c04540a38ca202da038c0a309e101560a1825d0a9a082201bc0011cda327c6d38dd9251e1cfc4204009809e2d22000c009043e087400080e2804b049467b400984ca050a000c0c50002009402f80091f06050c0be821f04d60fdc5fd8ad503422ae437e81568013009402f821f043a071410f821d004a017c01b800919c201540d9838080ab009402f80c5043e08740048f49256205d40388ab68013002400a802500be031410f821d02ea01c40f0816a8013031410f821d0002009417080091a9e01540c94009843e009402f821d0002439c004805580be1c52004c2a500aa325471e815b001a002436440c5843a031204dc2e301360052062c21f018900060648001043a050c132811700a100060238025006e2fec0e1908d033e073c0c5817d08ce00040a940c988fe009610e821f004a03160a182651be2320c04bc15f00a1009610f8221043a2fec0d0848b0722) (ReplayFast.packedGroup 6 0x2a410e802303a60334016801500720b2464f8e6d1cae004c04d40a98112009401180cd043a050c054804902220a6c06d8bf70d6a4a3442384bd06da06745ca83268153022402683cd0046033401680390116178c24240a780220692050c3311469024e1c78d34804b0094011809301120b4403dc04700720144568807a8127008c0668025011208740a1825d05a60a9401c82d11d3e313439a8ebd00720eec32088411cad02260118035819a0272014c0d1193d009601180cd059e0272011c143000a008c000802500be00a4114857b0b0212040d686cb1d89008e0128229004a017c0148143000a0f3417582a5027627945fd8022804b050c12e8029013a08740498089000a0f340128747064e193c32480b9007245e46e3807b106a320a012c01503fa00e401287bb0e56327c6ab8e6d059a056c01a40258072008c1dd86411cae18e4012409f84ce233a044c09d05da024c10e8029013e1eec014809d043a0bb4049809f05ee022455c8bfb14e2403c27c40898286027410e8093000a00a4176809f079a022401c8483229202840c78cc0814336849fb8bfa813f00e401183bb0c820ce472b4089802a439c01c809f0f7602241dd86410756395a04fc72b1b21024e04e82d305a2122a044c03903a61904556802380463952014c08905aa00a43a390328053050c04982f7011200a4049808905aa0a6c02683cd0452439c01c891108c6006c0454029873600a2049c09d00be022416a90330112027402f80a104420134049809e81430b546048480812716042bd8089022249240498197034206740fa813919c64e84116409385aa024a04fc52d013b00e401340898112023c24582d70112087400e822921ce00e402683cd013a427c8be8bc707564b4a04ec48b003a2e3a044c48b00be017424582d7002a007410a405d8072079400d82d706e605d40be805c810b0f340264041859a30ba01cc227009a00e400a8069013e0aec020822b043e08da02cc1730285010602683f1007202149db804100b20134034809f043e08ac087801502860c540fe80890ca20c1c0638309042e06fc06b86c3088e37d46714089811207e2042c04d00fa087c034809f007200541c5805905820aa418a808502d6026660c8143029a178400d93c70a3603e41e583b31e82120a042c015042a0cfc6a34059807201342c4805923024ac4057821f005701f4020814306e60db46fa80831ee600ac4404059809a16248c092b100720054034809f0586087c040805900e3028400a81430a520a9c189814901ca1c3438887fd0ff24ec40fd4059809a16249588039002a01a404f82c1055208548728d46807300e41f8804c8073026410f814300722fec94f8084807301340a184cd044e01a404f807d079a087c1158039054a113c09d8f1913ca035c038802300b102660a180dd00fa087c01c844f07d6041c0528095278d021e04c8cda80e30b54170875908ba144a01cc227009a0fc40268051045601a404f83cd054a087c1f589e500e203f401c8d5e810b14a4779407182ba3572018c0311aad00de01b82c7126d00de08d8d5680630ad46e44007800e00040bf8037183213ba003c04d014e00040bf80070286025c1a7803100d2089c040822b24f603943868723108e14c418b8051010e289a018c0970286001c340804d079a029c0bf8085108e00c4114807104ce02741b28f5d288a041a04ec01521b21462038c229019a01c2018cf3f011600c400a90d9150100c679f808b000208bc0a182a500620b3c04e8e9d1c4e32bc15c8d6c813b3a7c000809d189214bc57c8c4a813b3cfc0a1825d0002027402a8cda813b0ff462687351d7a210431d8cdc81172f1c045917d0c760322012c00103a6190465f802504523cfc1dd809b8c760152012c001197e1904117932d019a0d0401240978d3a001e026817f000e025c00bc2dd06d6089c0a1869100361a4c305805f000207ac193878d1366005c1f682fd01360fdc2a2847908fe4c241cf811e8137050c8a081792172075204bc0070d22006c349834f0c16017c02680a7000208bc034821b02860204072870d0e46014404390a727f6400c06386170a29021e25b840901822882042c17f17f501ee641815b09e5001e0bf8bfb014e33fc30c800680e300048c3808b25a62f1c1a08b8e80df164400a406d87ce126a02dc6e7064a41dc25e40218042050a02bcdad013a3702029c53d028501360028142808b0e2c03d403f9cda327c01f8cfe8087251400a403f8002013201bd0db070e053c7d38ad7214d00d60358dda803b006c0e84005800a007425c805080630b6c76b401d80620d3c01a91a31f6a00740c880dc803b00c40028637003a06e401a8fb523464c644fc834f006e079c1559281049219a42908018806f27e44f88665020202ec00289f309b23f5c31d922e806300d406e8031103a23944fc80bb000a12c44f783d313e2492c0014031800a06e405d86d900021d443fa906913da4f1c11887df13d500760188e3a801300043208e9f00d6395c6bd400786b60052002c0070012050c06e80110dce00fc1b98371064a00143ec8032800b000401b800701ba0044004803f06e60c94117819506e21b9c0a1800516161f6400e84050cba1a9c2b4838c807f037483b8006806f0374003907701ba001c2bf86e70022050c00483710066)) (q (ReplayFast.packedGroup 6 0x9f400d93d3005d005e00c821d002e0014152824d006b0c9c00fc2ed003d00be873808a803f000c02b8c76802f003400282a5009211fc00f400d843a00141528017001a00bc008919d03d60c9c01a814317fe027c34e8959122a3f740b040359efa13ba018c003015a0f3c3468c691aea347c6bc8fe8801b005c006821d000a0a940178011233a07ac193814304ba02a41528f7d008600fa017c017000a00b615280239272004a00bc08f002e003402583f7043a0014152801906d6050c00881eb049a211c7ba84bd064e37d4a0f8025052e00ea00cd3db000900360018005054a003423c80191b4e019449c832700223b9c4a24019801a005e00282a506e6004400b400d80060014152800d07c600141528373002207ac1b58143043a3a3c4238f75064e37d400c8267073e115a00cd3c7020d00366738da6800b089c00a821d0286003416d82d10026001401182350122466400c402382760b6c16f83250d3a121c07d83ba803324f478c93ba8027000c6d3400f800631da004c003078a056c0048d1f279235c2006c051000634bc0ad8c768013000c1e2815b06f5000e01c8019019a000c651804d079a00d2001c00300be0062001c00d0006004c0168019005e000c152800f1cce080439d877b006e00c400483e9022610dc5568b6c801300240078019005e000c1528e6704021ce43b380130442008a01bc01900be006401c800f177200bc0048003054a399c100873b0e0e1dec01b822102be01d201bce3d155a393a01ac223000500c600780190442017c0098003054a00240178e6704021ce43b384fb004738f470a8ddf1cfa0bbc18d401980120272007c0090069003600480390026006403940098072000c152800913ae1cec3bd803d0a7e003403b83988013003401c8ca3005e000c1528229043a439c73d8ddf00120802006c0030026003c011800d006200e464f80cd195e000c1528013007214e4643872d067900360098003004600c4066800f00060034736821d054a37a474b8d6d009e056c0c2808503990036001802300260034018c2df0059003610e800f00060a94876873b0e0e00c438e87351d7a0f84006815b1b7620cc6f340319aae033c6ec402d81d22fea011c00f0072190400780cd0776000c15290ed0e6e3afc007821d00460b7c01682551bb20e3c738402380060a94876873b0e3a14e401780130302008c12a818100060a940098d571232383a016cd1d071e336a011cceb068a32f2007c08f019a000c16e82db054a00e474f8c4d0e721fb40078013007214bc6578c650b1a321a004c7351d7a0022007c00305ba0a9406682db00723a7c626873b0e3a004c0078e27104e35b2007c00305ba0a9406682db00723a7c62687371d7e1cec383821d001e37ac0678d70801f0774049400d9a6a00260ec884080070054001803900320022005d2b11e922ada004c0130145000e10e8229002a0024001800b001a1eec007400d802a004c00687bb1a05003687383e10f7600bc00a8013006e00c4016400b811e000e004800b00720354001400b845200240058e5b0005002e114821d0012002c006808500721fdc873804d004600c4969847d008239d400140419b421072018c14304ba0eac02a81c900d5008e01c87f70026385423e8e771bbe050c12e884100aa01ac3a284b10f5a426a006c0150046439c00a8013001a01040188e27056a35b2020c013274900c60a1825d00721fdc03580550756056c0e48d5e801b004c1ee83e11c2500260058009001a11fc03d400d811e00260058229001a11fc00a80130072351400783e102860974004817702b60abc6a3402d802600b416392be805b004c018400d801611fc00a800d0047004c01c8d6e801b0214005854504520054009814303fe003431b860b0c9e0324019836c801b050c3c680a708222a64055882d001900760aa8106801f004c01c8c9f058e0abc62e400b80161eec00a8013011e345a005c229001600b410e8039009a0f341fb808b001e40448658d89010e026c1a1400f809a0f3401c87f7005a00540078e9d0a5e39f41cb83ab1bd5003e01c87f700260adc70a8e270c761a346e5400b802a0874114801d001600b40098041007224440d7890f1ae2003c15b863b00aa34ca00ec015004608a4016821d002600e400e83bb00c22f041f0809b03a5008e00982c90169007610e801d08f601240098143003e0674011836d0052016c2848025064d00a60a180dd020e0f8c0aa86ff0d3d009635986b51bea126a011c049003e050c11480111d1e3dd44238327184e073c829820502a5007e114813f06e604347478f75184d007600a8013008244ec6b840138046007400f847f00f6004a00fc023003a004c066808f00b9007601180cd0072007400f822f02fa02c40118013004a005446987650a5617bc3e2905504f9007e00e802300260094066821d00171eec00a80390e56327c7368d570052002c01782cd1bb60764035401d8026009400a801d0502011200ec08f00270094009802308fe005400e85d9265a004c0118545003a00940448bc50c9e1924191913d003e2cec1294089803a008c009847f004a06ac008808903d6050c054c09f04a50226009860b004a0c9a00ec013003a0224011847f004a085400a4089804a004c01181cb019a0c8c89c89bb22c6050a009c0250112) (q (ReplayFast.packedGroup 5 0x2c006804d000e0004117821b0052004c9f8801100fe025c031400d8016196c9589181015e0134003800d001e07ec009c35d0025003e10d801d038a0d44989400d82fa49e47e281e50bce00bc04083568017002c002c2290009000e011800d002e2ab43ba8ebd1842000a005c00b0035000e1f480028017002c000801500be0334004c019001e007c1a08008802b0004117800b80d2013410d80310016004400a8387029e3e9c36a805103be4e1405f400b8062013410d83cd043e01a40ec846f002a429c1c3814f0dba00649c283af07d6002a00ac04d0456087c0138015010600ac012802d00420f9c05e4031845601ba017c2a500b100b627b81428057035c0a14015851e0052014c2a50711009e0a190030029009678c80148007000c6cb40238006365200fc0031b5900760018d928037000c6ce4019800635ea00bc0031ae500360018d9e8017000c6d9400980063712003c005001a01a410d8143043e020400c80072562196c05791810be600ac0388017001243940904009a5620db432d800b047e0fac1d6400780320034002821b002e001c9db8008800f005c0068005043600641c4899500fa087c0a182330036001c033807f06da03e40418df5047a1b0c35e81210132441a00dc21f00220dcc1b681e71e260264a204019801a087c002821b079a005c00c82d505c2000c6e082511b1e082c6bd4019a1ce0a9410d83cd04660b5c0018d8f1b5a0414697401787e20032004c00908a1003600280268013000c08a4005809a089c00282a5001a0024048821d002e006400d83cd07ee041c6d083b50006439c1528483079e3304681936b0fce00c200dd07703ce3e3c1938ffd24de032c3598a71061d00660478008802f0f8c004804715a2003400282a5003a023c048907703ce0c9c0d3808d22560e52004c0030012005c0838da1183e01e200bc009001a00141529077064e087400f40098006003400282a5073e08740048da7035611ec80681331d4a005c0a18f4f20fe034c05280d8802f079c1f1864a801308741cf800d000a0a94004819d08f6050c0298029002241dc7c7836d064e1ad417a8024801308741ce800d000a0a940048b370286005c00c860b0bfe193c1b68033030d006659b8a6d073a114c107836f02a5002610e839f073a00341e68005054a050c028801704ba0074133826900320c8c0508009035d0066193810707c6054c04a859d170601b200bc39f20ee079c3478f8f064e0f8c59b816d0d66115a006c00d000a0a943dd8019002e087400282a50036467401a401b800a0a9400b80228033005c0068005201a00b200bc00d079a00141528019002e) (ReplayFast.packedGroup 0 0x140ec8001019a017c1158221009a00240018c948003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31209 : (runProg 6 (evenMask 217) (s31209,get4 s31209 0) p31209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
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
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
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
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h44 h54 h76 h82 h84 h86 h88 h96 h102 h104 h106 h110 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31209 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3843,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z888 u20 20),(R (R (R Z5721 u32 32) u96 96) u102 102),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1885,(R (R Z6595 u54 54) u118 118),Z1885,Z1885⟩,⟨Z2995,(R (R Z7488 u54 54) u118 118),Z2995,Z2995⟩⟩,⟨⟨(R u84 Z183 84),Z4686,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1238,Z5869,Z1238,Z1238⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6789 u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨Z3177,(R (R Z7774 u54 54) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z5018 u76 76),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1382,Z6110,Z1382,Z1382⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6991,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3351⟩,⟨⟨Z688,(R (R Z5456 u32 32) u96 96),Z688,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6344 u54 54) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2689 84),(R Z7201 u82 82),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5745 u32 32) u96 96),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1931,Z6662,Z1931,Z1931⟩,⟨(R u63 Z3025 63),(R Z7627 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z247,(R (R Z4851 u32 32) u96 96),Z247,Z247⟩,⟨Z1286,Z5983,Z1286,Z1286⟩,⟨(R Z2238 u108 108),(R Z6844 u110 110),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3232 63)⟩,⟨⟨Z459,(R Z5047 u76 76),Z459,Z459⟩,⟨Z1424,(R Z6156 u110 110),Z1424,Z1424⟩,⟨(R u113 Z2528 113),(R Z7038 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3451⟩,⟨⟨Z714,(R (R Z5536 u32 32) u96 96),Z714,Z714⟩,⟨(R u106 Z1758 106),Z6446,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2806,(R Z7238 u82 82),Z2806,Z2806⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4075 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1065,Z5777,Z1065,Z1065⟩,⟨Z2029,(R (R Z6710 u54 54) u118 118),Z2029,Z2029⟩,⟨(R u44 Z3088 44),Z7657,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z300,(R (R Z4912 u76 76) u102 102),Z300,Z300⟩,⟨Z1302,(R Z6015 u110 110),Z1302,Z1302⟩,⟨(R u44 (R Z2266 u42 42) 44),(R Z6902 u82 82),(R u44 (R Z2266 u42 42) 44),(R u44 (R Z2266 u42 42) 44)⟩,(R u127 Z3256 127)⟩,⟨⟨Z512,(R (R (R Z5139 u32 32) u96 96) u102 102),Z512,Z512⟩,⟨Z1492,(R Z6199 u82 82),Z1492,Z1492⟩,⟨(R u113 Z2569 113),Z7097,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3500⟩,⟨⟨(R u79 Z744 79),(R (R Z5587 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1810,(R (R Z6488 u54 54) u118 118),Z1810,Z1810⟩,⟨Z2859,(R (R (R Z7290 u54 54) u82 82) u118 118),Z2859,Z2859⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4514 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1154 u24 24),(R Z5813 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2096,Z6738,Z2096,Z2096⟩,⟨Z3124,(R (R Z7710 u54 54) u118 118),Z3124,Z3124⟩⟩,⟨⟨Z349,(R (R (R Z4991 u32 32) u76 76) u96 96),Z349,Z349⟩,⟨Z1333,Z6054,Z1333,Z1333⟩,⟨Z2358,(R (R Z6944 u54 54) u118 118),Z2358,Z2358⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z620 15),(R Z5161 u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u22 Z1520 22),Z6255,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2636 113),Z7136,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3555⟩,⟨⟨(R u15 Z765 15),(R (R Z5661 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u44 Z1838 44),(R Z6556 u110 110),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2940 113),(R Z7366 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z940 u20 20),(R (R Z5726 u32 32) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1896,Z6606,Z1896,Z1896⟩,⟨Z3002,Z7578,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z201 1),(R Z4745 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1259,Z5954,Z1259,Z1259⟩,⟨(R (R u106 Z2187 106) u110 110),Z6817,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3200,(R (R Z7796 u54 54) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5024 u76 76) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1389,Z6123,Z1389,Z1389⟩,⟨(R (R Z2503 u108 108) u110 110),Z7000,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3359⟩,⟨⟨Z692,(R (R Z5463 u32 32) u96 96),Z692,Z692⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6410,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u84 Z2693 84),(R Z7218 u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3651⟩⟩,⟨⟨⟨Z35,Z3884,Z35,Z35⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z5749 u32 32) u96 96),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R (R Z1947 u40 40) u54 54),Z6670,(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨(R u127 Z3051 127),Z7631,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z262,(R (R Z4857 u32 32) u96 96),Z262,Z262⟩,⟨Z1290,Z5990,Z1290,Z1290⟩,⟨(R u44 Z2248 44),(R (R Z6872 u54 54) u118 118),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z482 u42 42),(R Z5052 u76 76),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1447,(R (R Z6163 u54 54) u118 118),Z1447,Z1447⟩,⟨(R u113 Z2533 113),(R Z7043 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3458⟩,⟨⟨(R Z721 u110 110),(R (R Z5540 u32 32) u96 96),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1783,Z6456,Z1783,Z1783⟩,⟨(R u63 Z2815 63),(R Z7247 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4082 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1072 u86 86),Z5784,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2064 104),(R Z6714 u82 82),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3101,(R (R Z7676 u54 54) u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z309 15),(R Z4919 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1306,(R (R Z6022 u54 54) u118 118),Z1306,Z1306⟩,⟨Z2319,(R Z6907 u82 82),Z2319,Z2319⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z529 15),(R (R Z5144 u32 32) u96 96),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1496,(R Z6210 u82 82),Z1496,Z1496⟩,⟨Z2594,Z7106,Z2594,Z2594⟩,Z3517⟩,⟨⟨(R u79 Z748 79),(R (R Z5603 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1815,(R Z6518 u110 110),Z1815,Z1815⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),Z7321,(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩,Z3742⟩⟩,⟨⟨⟨Z141,(R (R (R Z4520 u32 32) u96 96) u102 102),Z141,Z141⟩,⟨(R u88 Z1159 88),Z5833,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2107 u42 42),(R Z6748 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3137 63),(R (R (R Z7728 u54 54) u110 110) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z5004 u32 32) u76 76) u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1339 u82 82),Z6066,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2368,(R Z6967 u110 110),Z2368,Z2368⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z634 15),Z5179,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1545,(R (R Z6286 u54 54) u118 118),Z1545,Z1545⟩,⟨Z2668,(R (R Z7161 u54 54) u118 118),Z2668,Z2668⟩,Z3589⟩,⟨⟨(R u79 Z793 79),(R Z5675 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z1850 104),(R (R Z6563 u54 54) u118 118),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2952 113),(R (R Z7395 u54 54) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z950 84),(R (R Z5731 u32 32) u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1913,Z6619,Z1913,Z1913⟩,⟨Z3006,Z7587,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4757 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1265,(R Z5963 u82 82),Z1265,Z1265⟩,⟨(R u44 Z2198 44),(R Z6825 u110 110),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3210,(R (R (R Z7838 u54 54) u110 110) u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z440 65),(R Z5030 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z6134,Z1394,Z1394⟩,⟨(R u49 Z2514 49),(R (R Z7025 u54 54) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3397⟩,⟨⟨Z696,Z5504,Z696,Z696⟩,⟨Z1712,Z6416,Z1712,Z1712⟩,⟨(R u49 Z2717 49),(R Z7226 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4006 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R Z5755 u102 102),Z1023,Z1023⟩,⟨(R Z1999 u40 40),(R (R (R Z6695 u54 54) u110 110) u118 118),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z3062 127),(R Z7639 u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z275,(R Z4870 u102 102),Z275,Z275⟩,⟨Z1294,Z5995,Z1294,Z1294⟩,⟨(R u44 Z2252 44),(R (R Z6883 u54 54) u118 118),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u127 Z3248 127)⟩,⟨⟨Z491,(R (R Z5091 u32 32) u96 96),Z491,Z491⟩,⟨Z1478,(R Z6172 u82 82),Z1478,Z1478⟩,⟨(R u113 Z2540 113),(R Z7052 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3465⟩,⟨⟨(R u15 Z728 15),(R Z5553 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1789,Z6464,Z1789,Z1789⟩,⟨(R u127 Z2840 127),(R (R Z7261 u82 82) u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4114 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1082 22),(R Z5802 u102 102),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u104 Z2075 104),Z6720,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3112,Z7688,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z328 79),(R Z4962 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1317,Z6028,Z1317,Z1317⟩,⟨(R Z2344 u110 110),(R (R (R Z6915 u54 54) u82 82) u118 118),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3264⟩,⟨⟨(R u79 Z555 79),Z5149,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u22 Z1505 22),(R (R Z6220 u82 82) u110 110),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2621 113),Z7117,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3531⟩,⟨⟨(R u79 Z752 79),(R (R Z5607 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1821,Z6530,Z1821,Z1821⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7334,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3759⟩⟩,⟨⟨⟨Z163,(R (R Z4538 u32 32) u96 96),Z163,Z163⟩,⟨Z1167,Z5857,Z1167,Z1167⟩,⟨(R u106 Z2113 106),(R Z6754 u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3153 127),(R (R Z7732 u54 54) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R (R Z5009 u32 32) u76 76) u96 96),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1355,Z6090,Z1355,Z1355⟩,⟨Z2401,Z6979,Z2401,Z2401⟩,Z3319⟩,⟨⟨(R u79 Z648 79),Z5186,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6298,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R Z2672 u20 20),(R (R Z7172 u54 54) u118 118),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5712 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1857 104),Z6572,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2958 113),(R (R Z7432 u54 54) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z962,(R (R Z5741 u32 32) u96 96),Z962,Z962⟩,⟨(R Z1920 u102 102),Z6628,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u106 Z3010 106),(R Z7601 u110 110),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4817 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1274,Z5978,Z1274,Z1274⟩,⟨Z2231,Z6830,Z2231,Z2231⟩,⟨(R Z3226 u110 110),(R Z7850 u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u65 Z449 65),(R Z5043 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1410,Z6146,Z1410,Z1410⟩,⟨(R u49 Z2524 49),(R (R Z7034 u54 54) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3413⟩,⟨⟨Z705,(R (R Z5521 u32 32) u96 96),Z705,Z705⟩,⟨(R Z1736 u42 42),Z6438,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2743 113),(R (R Z7234 u82 82) u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4030,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1037,Z5764,Z1037,Z1037⟩,⟨(R u104 Z2006 104),(R (R Z6702 u54 54) u118 118),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u44 Z3079 44),Z7643,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4899,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1298,Z6006,Z1298,Z1298⟩,⟨(R u44 Z2262 44),Z6890,(R u44 Z2262 44),(R u44 Z2262 44)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u106 Z503 106),Z5114,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1482,(R Z6190 u82 82),Z1482,Z1482⟩,⟨(R u49 Z2545 49),(R (R Z7080 u54 54) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3493⟩,⟨⟨(R u15 Z739 15),Z5573,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1799,Z6482,Z1799,Z1799⟩,⟨(R u127 Z2849 127),(R (R (R Z7281 u54 54) u82 82) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4377 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u54 54),(R Z5807 u102 102),(R (R (R u22 Z1100 22) u24 24) u54 54),(R (R (R u22 Z1100 22) u24 24) u54 54)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z6729 u54 54) u118 118),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R Z3120 u108 108),(R Z7701 u110 110),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4970 u76 76) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1324,Z6042,Z1324,Z1324⟩,⟨Z2351,Z6922,Z2351,Z2351⟩,(R u63 Z3269 63)⟩,⟨⟨Z579,Z5155,Z579,Z579⟩,⟨Z1510,(R (R (R Z6227 u54 54) u82 82) u118 118),Z1510,Z1510⟩,⟨(R u113 Z2632 113),Z7127,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3540⟩,⟨⟨(R u15 Z759 15),(R (R Z5653 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1828,Z6540,Z1828,Z1828⟩,⟨(R u49 Z2920 49),(R (R Z7351 u54 54) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3763⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4554 u102 102),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5862,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u106 Z2170 106),(R Z6763 u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3164 127),(R (R (R Z7764 u54 54) u110 110) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z5013 u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1371,Z6098,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6983,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3325⟩,⟨⟨(R u79 Z659 79),(R (R Z5420 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6314,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u84 Z2682 84),(R (R Z7184 u82 82) u110 110),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3637⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5716 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R Z6588 u110 110),Z1871,Z1871⟩,⟨(R Z2989 u42 42),(R (R Z7466 u54 54) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3847,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R (R (R Z5722 u32 32) u96 96) u102 102),Z917,Z917⟩,⟨Z1886,(R (R Z6596 u54 54) u118 118),Z1886,Z1886⟩,⟨(R u106 Z2997 106),Z7567,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u84 Z186 84),Z4714,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1239,Z5871,Z1239,Z1239⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R Z6791 u54 54) u118 118),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨Z3196,(R (R (R Z7792 u54 54) u110 110) u118 118),Z3196,Z3196⟩⟩,⟨⟨Z406,(R Z5019 u76 76),Z406,Z406⟩,⟨Z1383,Z6118,Z1383,Z1383⟩,⟨Z2454,(R Z6997 u110 110),Z2454,Z2454⟩,Z3352⟩,⟨⟨Z689,(R (R Z5459 u32 32) u96 96),Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6402,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2690,(R Z7215 u82 82),Z2690,Z2690⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1004 84),(R (R Z5746 u32 32) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1933,Z6663,Z1933,Z1933⟩,⟨(R u127 Z3045 127),(R (R (R Z7628 u54 54) u110 110) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z249,(R (R Z4854 u32 32) u96 96),Z249,Z249⟩,⟨Z1287,Z5984,Z1287,Z1287⟩,⟨(R Z2240 u108 108),(R (R Z6846 u54 54) u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3234 63)⟩,⟨⟨Z471,(R Z5049 u76 76),Z471,Z471⟩,⟨(R u84 Z1429 84),Z6158,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2529 113),(R Z7040 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3452⟩,⟨⟨Z718,(R (R Z5537 u32 32) u96 96),Z718,Z718⟩,⟨(R Z1761 u102 102),Z6448,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u63 Z2808 63),(R (R Z7244 u82 82) u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4077 u32 32) u76 76) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1069,Z5779,Z1069,Z1069⟩,⟨(R u104 Z2061 104),(R (R Z6711 u54 54) u118 118),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u44 Z3091 44),(R (R Z7658 u54 54) u118 118),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4915 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1303,(R Z6016 u110 110),Z1303,Z1303⟩,⟨Z2300,(R Z6904 u82 82),Z2300,Z2300⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z518 15),(R (R Z5140 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1493,(R Z6200 u82 82),Z1493,Z1493⟩,⟨(R u113 Z2570 113),Z7098,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3501⟩,⟨⟨(R u79 Z745 79),(R (R Z5598 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1812,Z6490,Z1812,Z1812⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z7291 u82 82),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4517 u32 32) u96 96) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1155,(R Z5816 u102 102),Z1155,Z1155⟩,⟨Z2102,(R Z6744 u110 110),Z2102,Z2102⟩,⟨(R u63 Z3126 63),(R Z7719 u110 110),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z353,(R Z4998 u76 76),Z353,Z353⟩,⟨(R Z1335 u82 82),Z6056,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2362,Z6945,Z2362,Z2362⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z621 15),(R Z5163 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1532,Z6256,Z1532,Z1532⟩,⟨Z2645,(R (R Z7143 u54 54) u118 118),Z2645,Z2645⟩,Z3575⟩,⟨⟨(R u15 Z767 15),(R (R Z5662 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1845 104),Z6558,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2943 113),(R (R Z7368 u54 54) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z941 u20 20),(R (R Z5727 u32 32) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1897,Z6608,Z1897,Z1897⟩,⟨(R u106 Z3003 106),(R Z7584 u110 110),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4747 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1260,Z5958,Z1260,Z1260⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6818,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R Z3201 u54 54),(R (R (R Z7813 u54 54) u110 110) u118 118),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z429,(R (R Z5025 u76 76) u102 102),Z429,Z429⟩,⟨Z1390,Z6126,Z1390,Z1390⟩,⟨(R u49 Z2509 49),(R Z7005 u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3392⟩,⟨⟨Z693,Z5471,Z693,Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6411,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2694,(R (R Z7223 u82 82) u110 110),Z2694,Z2694⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5750 u32 32) u96 96),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R (R Z1948 u40 40) u54 54),Z6672,(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u127 Z3056 127),(R (R Z7632 u54 54) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u22 Z263 22),(R (R Z4858 u32 32) u96 96),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1291,Z5991,Z1291,Z1291⟩,⟨(R u44 Z2249 44),(R (R (R Z6879 u54 54) u110 110) u118 118),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z483 u42 42),(R Z5053 u76 76),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1452,(R (R Z6164 u54 54) u118 118),Z1452,Z1452⟩,⟨(R u113 Z2534 113),(R Z7044 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3460⟩,⟨⟨(R Z722 u110 110),(R (R Z5541 u32 32) u96 96),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1786,Z6458,Z1786,Z1786⟩,⟨(R u63 Z2826 63),(R (R Z7253 u82 82) u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3703⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4098 u76 76),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1074 u86 86),Z5785,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2065 104),Z6715,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3106,(R (R (R Z7683 u54 54) u110 110) u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z315 15),(R Z4920 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1307,(R (R Z6023 u54 54) u118 118),Z1307,Z1307⟩,⟨Z2338,(R Z6911 u82 82),Z2338,Z2338⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z5145 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1497,(R Z6211 u82 82),Z1497,Z1497⟩,⟨(R u49 Z2597 49),Z7107,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3521⟩,⟨⟨(R u79 Z749 79),(R (R Z5604 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1817,Z6522,Z1817,Z1817⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7330 u54 54) u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3746⟩⟩,⟨⟨⟨Z152,(R (R Z4522 u32 32) u96 96),Z152,Z152⟩,⟨(R u88 Z1161 88),Z5853,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2108 u42 42),(R Z6751 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3140 63),(R Z7729 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z5006 u32 32) u76 76) u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1340 u82 82),Z6070,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R Z2369 u42 42),(R (R Z6969 u54 54) u118 118),(R Z2369 u42 42),(R Z2369 u42 42)⟩,(R Z3316 u96 96)⟩,⟨⟨(R u79 Z645 79),Z5181,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z6287 u54 54) u118 118),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R Z2669 u20 20),(R (R (R Z7168 u54 54) u110 110) u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3591⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R (R Z5708 u32 32) u96 96) u102 102),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u104 Z1851 104),(R (R Z6564 u54 54) u118 118),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2953 113),(R (R Z7397 u54 54) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z951 84),(R (R Z5738 u32 32) u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1917,(R (R Z6622 u54 54) u118 118),Z1917,Z1917⟩,⟨(R u106 Z3007 106),Z7594,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z227 65),Z4766,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1267,(R Z5964 u82 82),Z1267,Z1267⟩,⟨Z2215,Z6826,Z2215,Z2215⟩,⟨Z3216,(R (R Z7840 u54 54) u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u65 Z441 65),(R Z5032 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1397,Z6135,Z1397,Z1397⟩,⟨(R u49 Z2515 49),(R Z7031 u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3399⟩,⟨⟨Z697,Z5509,Z697,Z697⟩,⟨(R Z1733 u42 42),Z6426,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2719 49),(R Z7227 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4010,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1025 22),(R Z5757 u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2001 u40 40),(R (R (R Z6696 u54 54) u110 110) u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3063 127),Z7640,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z284,(R Z4874 u102 102),Z284,Z284⟩,⟨Z1295,Z5998,Z1295,Z1295⟩,⟨(R u44 Z2259 44),(R Z6884 u82 82),(R u44 Z2259 44),(R u44 Z2259 44)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u106 Z492 106),(R (R Z5104 u32 32) u96 96),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1479,(R Z6182 u82 82),Z1479,Z1479⟩,⟨Z2541,Z7055,Z2541,Z2541⟩,Z3467⟩,⟨⟨(R u15 Z730 15),(R Z5554 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1791,Z6470,Z1791,Z1791⟩,⟨(R u127 Z2841 127),(R (R (R Z7263 u54 54) u82 82) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4146 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1084 22),(R Z5803 u102 102),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6721,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z3115,Z7694,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z331 79),(R Z4964 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1318,Z6030,Z1318,Z1318⟩,⟨(R Z2345 u110 110),(R Z6916 u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z556 79),Z5151,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1506,(R Z6222 u82 82),Z1506,Z1506⟩,⟨(R u113 Z2622 113),Z7118,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3533⟩,⟨⟨(R u79 Z754 79),(R Z5619 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1822,Z6535,Z1822,Z1822⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z7341 u54 54) u118 118),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3760⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4542 u32 32) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1181,Z5858,Z1181,Z1181⟩,⟨(R u106 Z2115 106),(R (R Z6760 u82 82) u110 110),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3154 127),(R (R Z7739 u54 54) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z390,(R (R (R Z5010 u32 32) u76 76) u96 96),Z390,Z390⟩,⟨Z1366,(R (R Z6094 u54 54) u118 118),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6980 u54 54) u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3320⟩,⟨⟨(R u79 Z656 79),Z5188,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1552 u86 86) u96 96),Z6302,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R Z2673 u20 20),(R Z7176 u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5713 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1860,Z6578,Z1860,Z1860⟩,⟨Z2965,(R (R Z7442 u54 54) u118 118),Z2965,Z2965⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R (R Z5742 u32 32) u96 96),Z969,Z969⟩,⟨(R Z1922 u102 102),(R Z6658 u110 110),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u106 Z3011 106),(R (R Z7603 u54 54) u118 118),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4827 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1282,Z5979,Z1282,Z1282⟩,⟨Z2235,(R Z6835 u110 110),Z2235,Z2235⟩,⟨(R (R Z3227 u110 110) u118 118),(R (R (R Z7851 u54 54) u110 110) u118 118),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u65 Z450 65),(R Z5044 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1418 u20 20),Z6147,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2525 113),Z7035,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3417⟩,⟨⟨Z708,(R (R Z5532 u32 32) u96 96),Z708,Z708⟩,⟨(R Z1737 u42 42),Z6439,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2744 113),(R Z7235 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4034,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1049,Z5766,Z1049,Z1049⟩,⟨(R u104 Z2007 104),(R (R Z6703 u54 54) u118 118),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u44 Z3085 44),Z7649,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4906 u76 76),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1299,Z6007,Z1299,Z1299⟩,⟨(R u44 (R Z2263 u42 42) 44),Z6891,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u106 Z504 106),(R (R Z5116 u32 32) u96 96),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1483,(R Z6194 u82 82),Z1483,Z1483⟩,⟨(R u49 Z2549 49),Z7081,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3495⟩,⟨⟨(R u15 Z741 15),Z5577,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1800,Z6483,Z1800,Z1800⟩,⟨(R u127 Z2850 127),(R (R Z7287 u82 82) u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4378 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u54 54),(R Z5809 u102 102),(R (R (R u22 Z1102 22) u24 24) u54 54),(R (R (R u22 Z1102 22) u24 24) u54 54)⟩,⟨(R u104 Z2081 104),(R Z6731 u82 82),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R Z3121 u108 108),Z7702,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4973 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1326,Z6043,Z1326,Z1326⟩,⟨Z2352,(R (R Z6930 u54 54) u118 118),Z2352,Z2352⟩,(R u63 Z3270 63)⟩,⟨⟨(R u44 Z580 44),Z5156,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u22 Z1517 22),(R (R (R Z6228 u54 54) u82 82) u118 118),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2633 113),(R Z7133 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3542⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5654 u32 32) u96 96) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u44 Z1832 44),Z6546,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2921 49),Z7352,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4574,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5864,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 Z2171 106),(R (R Z6777 u54 54) u118 118),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3165 127),(R (R Z7766 u54 54) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z5015 u76 76),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1376,(R Z6102 u82 82),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6986,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3326⟩,⟨⟨(R u79 Z660 79),(R (R Z5432 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6318,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u84 Z2683 84),(R (R (R Z7186 u54 54) u82 82) u118 118),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5717 u32 32) u96 96) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1873,Z6590,Z1873,Z1873⟩,⟨(R Z2990 u42 42),(R (R (R Z7484 u54 54) u110 110) u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3848,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z938 u20 20),(R (R (R Z5723 u32 32) u96 96) u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1893,Z6598,Z1893,Z1893⟩,⟨Z2998,(R (R Z7576 u54 54) u118 118),Z2998,Z2998⟩⟩,⟨⟨(R Z189 u76 76),(R Z4733 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1245,Z5930,Z1245,Z1245⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z6814 u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R Z3198 u54 54),(R Z7793 u110 110),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u1 Z414 1),(R Z5020 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1387,Z6119,Z1387,Z1387⟩,⟨(R Z2478 u40 40),Z6998,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3355⟩,⟨⟨Z690,(R (R Z5460 u32 32) u96 96),Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6404,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u84 Z2691 84),(R Z7216 u82 82),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1006 84),(R (R Z5747 u32 32) u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1942,(R (R Z6667 u54 54) u118 118),Z1942,Z1942⟩,⟨(R u127 Z3049 127),(R Z7629 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z256,(R (R Z4855 u32 32) u96 96),Z256,Z256⟩,⟨Z1288,Z5986,Z1288,Z1288⟩,⟨Z2241,(R (R Z6854 u54 54) u118 118),Z2241,Z2241⟩,(R u63 Z3235 63)⟩,⟨⟨Z480,(R Z5050 u76 76),Z480,Z480⟩,⟨(R u84 Z1435 84),Z6159,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u113 Z2530 113),(R Z7041 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3455⟩,⟨⟨(R Z719 u110 110),(R (R Z5538 u32 32) u96 96),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1765,Z6450,Z1765,Z1765⟩,⟨(R u63 Z2811 63),(R Z7245 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4078 u32 32) u76 76) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1070 u86 86),Z5781,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2062 104),(R (R Z6712 u54 54) u118 118),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3093,(R (R Z7665 u54 54) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z305 15),(R Z4916 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1304,Z6018,Z1304,Z1304⟩,⟨Z2317,(R Z6905 u82 82),Z2317,Z2317⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z519 15),(R (R Z5142 u32 32) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1494,(R Z6202 u82 82),Z1494,Z1494⟩,⟨(R u113 Z2575 113),Z7104,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3505⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5599 u32 32) u96 96) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1813,Z6492,Z1813,Z1813⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R (R Z7292 u54 54) u82 82) u118 118),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4518 u32 32) u96 96) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1156 88),Z5823,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2104 u42 42),(R (R Z6746 u54 54) u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3127 63),Z7720,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z5002 u32 32) u76 76) u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1336 u82 82),Z6062,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2363,Z6959,Z2363,Z2363⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z622 15),(R Z5164 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1533,(R Z6280 u110 110),Z1533,Z1533⟩,⟨Z2647,Z7144,Z2647,Z2647⟩,Z3582⟩,⟨⟨(R u79 Z786 79),Z5670,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1847,Z6559,Z1847,Z1847⟩,⟨(R u113 Z2946 113),(R (R Z7375 u54 54) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z948 84),(R (R Z5728 u32 32) u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1911,(R Z6615 u110 110),Z1911,Z1911⟩,⟨Z3004,Z7585,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z221 65),(R Z4749 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1262,Z5959,Z1262,Z1262⟩,⟨Z2189,Z6819,Z2189,Z2189⟩,⟨(R Z3202 u54 54),(R (R Z7815 u54 54) u118 118),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5027 u76 76) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,Z6130,Z1392,Z1392⟩,⟨(R u49 Z2510 49),(R (R Z7007 u54 54) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3393⟩,⟨⟨Z694,Z5495,Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6412,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R Z7224 u82 82),Z2700,Z2700⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1016 84),(R (R Z5751 u32 32) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1950 u40 40) u54 54),(R Z6690 u110 110),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R u127 Z3057 127),Z7634,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u22 Z266 22),Z4860,(R u22 Z266 22),(R u22 Z266 22)⟩,⟨Z1292,Z5992,Z1292,Z1292⟩,⟨(R u44 Z2250 44),(R Z6880 u110 110),(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R u63 Z3244 63)⟩,⟨⟨(R Z484 u42 42),(R Z5054 u76 76),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1470,Z6166,Z1470,Z1470⟩,⟨(R u113 Z2536 113),(R Z7050 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3462⟩,⟨⟨(R Z723 u110 110),Z5545,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1787,Z6459,Z1787,Z1787⟩,⟨(R u127 Z2834 127),(R (R (R Z7255 u54 54) u82 82) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3704⟩⟩,⟨⟨⟨Z88,(R Z4100 u76 76),Z88,Z88⟩,⟨Z1075,Z5786,Z1075,Z1075⟩,⟨(R u104 Z2073 104),Z6718,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3108,(R (R Z7685 u54 54) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4955 u32 32) u76 76) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1308,(R (R Z6024 u54 54) u118 118),Z1308,Z1308⟩,⟨(R Z2342 u110 110),(R (R Z6913 u82 82) u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z5146 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1499,(R Z6212 u82 82),Z1499,Z1499⟩,⟨(R u49 Z2598 49),(R Z7114 u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3525⟩,⟨⟨(R u79 Z750 79),(R (R Z5605 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1818,(R (R Z6526 u54 54) u118 118),Z1818,Z1818⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z7332,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩,Z3756⟩⟩,⟨⟨⟨Z159,(R (R Z4530 u32 32) u96 96),Z159,Z159⟩,⟨(R u88 Z1162 88),Z5855,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2110 106),(R Z6752 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3151 127),(R (R Z7730 u54 54) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 Z382 88),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1341,Z6078,Z1341,Z1341⟩,⟨(R Z2370 u42 42),Z6971,(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3317⟩,⟨⟨(R u79 Z646 79),Z5183,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z6288 u54 54) u118 118),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R Z2670 u20 20),(R (R Z7170 u54 54) u118 118),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3594⟩,⟨⟨Z811,(R (R Z5709 u32 32) u96 96),Z811,Z811⟩,⟨Z1854,Z6566,Z1854,Z1854⟩,⟨(R u113 Z2955 113),(R Z7419 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z952 84),(R (R Z5739 u32 32) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1918 u102 102),(R (R Z6623 u54 54) u118 118),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u106 Z3008 106),(R (R Z7595 u54 54) u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4802 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1268,Z5970,Z1268,Z1268⟩,⟨Z2229,(R (R Z6827 u54 54) u118 118),Z2229,Z2229⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R Z7842 u54 54) u118 118),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5034 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1398,Z6139,Z1398,Z1398⟩,⟨(R u49 Z2518 49),(R (R (R Z7032 u54 54) u110 110) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3410⟩,⟨⟨Z702,(R (R Z5510 u32 32) u96 96),Z702,Z702⟩,⟨(R Z1734 u42 42),Z6428,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2738 113),(R Z7228 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4018,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1026 22),(R Z5759 u102 102),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R Z2002 u40 40),(R Z6698 u110 110),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3068,(R (R Z7641 u54 54) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R Z294 u86 86),Z4890,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1296,Z5999,Z1296,Z1296⟩,⟨(R u44 Z2260 44),Z6885,(R u44 Z2260 44),(R u44 Z2260 44)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u106 Z495 106),(R Z5106 u102 102),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1480,(R Z6184 u82 82),Z1480,Z1480⟩,⟨(R u49 Z2543 49),(R (R Z7066 u54 54) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3488⟩,⟨⟨(R u15 Z732 15),(R Z5555 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1796,Z6472,Z1796,Z1796⟩,⟨(R u127 Z2846 127),(R Z7264 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4174,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1093 22),(R Z5805 u102 102),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z6727 u110 110),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R Z3118 u108 108),(R (R Z7695 u54 54) u118 118),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4968 u32 32) u76 76) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1320,(R Z6034 u82 82),Z1320,Z1320⟩,⟨Z2347,Z6917,Z2347,Z2347⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z557 79),Z5152,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1508 22),(R Z6223 u82 82),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2623 113),Z7125,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3536⟩,⟨⟨(R u79 Z757 79),(R Z5623 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u44 Z1826 44),Z6536,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7344,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3761⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4546 u32 32) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5859,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u106 Z2116 106),(R Z6761 u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3162 127),(R (R Z7746 u54 54) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u88 Z391 88),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1369,(R (R Z6095 u54 54) u118 118),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6981,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3323⟩,⟨⟨(R u79 Z657 79),Z5189,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6310,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2678,(R Z7177 u82 82),Z2678,Z2678⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5714 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1863 104),Z6579,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2978,(R (R Z7451 u54 54) u118 118),Z2978,Z2978⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5743 u32 32) u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1923,(R Z6659 u110 110),Z1923,Z1923⟩,⟨Z3013,Z7604,Z3013,Z3013⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4849 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1283,Z5980,Z1283,Z1283⟩,⟨(R Z2236 u108 108),Z6836,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3228 u110 110) u118 118),(R (R Z7852 u54 54) u118 118),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5045 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1420 u20 20) u32 32),(R Z6154 u110 110),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u113 Z2526 113),(R (R Z7036 u54 54) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3418⟩,⟨⟨Z709,(R (R (R Z5533 u32 32) u96 96) u102 102),Z709,Z709⟩,⟨(R u106 Z1752 106),(R (R Z6442 u54 54) u118 118),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2745 113),(R (R (R Z7236 u54 54) u82 82) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4049 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1063,Z5774,Z1063,Z1063⟩,⟨(R u104 Z2009 104),(R (R Z6704 u54 54) u118 118),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3086,(R (R Z7650 u54 54) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z4910 u32 32) u76 76) u96 96),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1300,Z6008,Z1300,Z1300⟩,⟨(R u44 (R Z2264 u42 42) 44),(R (R Z6899 u54 54) u118 118),(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u106 Z505 106),(R (R Z5127 u32 32) u96 96),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1490,(R Z6196 u82 82),Z1490,Z1490⟩,⟨(R u49 Z2550 49),Z7095,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3496⟩,⟨⟨(R u79 Z742 79),Z5580,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1801,(R (R Z6486 u54 54) u118 118),Z1801,Z1801⟩,⟨(R u127 Z2852 127),(R (R (R (R Z7288 u54 54) u82 82) u110 110) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4426 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1129,(R Z5810 u102 102),Z1129,Z1129⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6735,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R Z3122 u108 108),(R (R Z7703 u54 54) u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4975 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1327,Z6050,Z1327,Z1327⟩,⟨Z2356,Z6931,Z2356,Z2356⟩,(R u63 Z3272 63)⟩,⟨⟨(R u44 Z581 44),(R Z5159 u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u22 Z1518 22),(R Z6230 u82 82),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2634 113),Z7134,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3543⟩,⟨⟨(R u15 Z762 15),(R (R Z5655 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u44 Z1833 44),Z6547,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2932 49),Z7353,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4634,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1235,Z5865,Z1235,Z1235⟩,⟨(R u106 Z2172 106),Z6783,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3166 127),(R (R Z7768 u54 54) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u104 Z397 104),(R Z5016 u76 76),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1377,(R Z6103 u82 82),Z1377,Z1377⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6989,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3327⟩,⟨⟨Z669,(R (R Z5454 u32 32) u96 96),Z669,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6338,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2687,(R Z7189 u82 82),Z2687,Z2687⟩,Z3641⟩,⟨⟨(R u22 Z881 22),(R (R (R Z5719 u32 32) u96 96) u102 102),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1874,Z6591,Z1874,Z1874⟩,⟨Z2992,(R Z7485 u110 110),Z2992,Z2992⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3849,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z939 u20 20),(R (R (R Z5724 u32 32) u96 96) u102 102),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1894,Z6600,Z1894,Z1894⟩,⟨(R u106 Z3001 106),Z7577,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1254,Z5950,Z1254,Z1254⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z6816 u54 54) u118 118),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R Z3199 u54 54),(R (R Z7794 u54 54) u118 118),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5023 u76 76) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1388,Z6122,Z1388,Z1388⟩,⟨(R u104 Z2500 104),(R (R Z6999 u54 54) u118 118),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3357⟩,⟨⟨Z691,(R (R Z5462 u32 32) u96 96),Z691,Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6406,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u84 Z2692 84),(R Z7217 u82 82),(R u84 Z2692 84),(R u84 Z2692 84)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z5748 u32 32) u96 96),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z1946 u40 40),(R (R Z6668 u54 54) u118 118),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u127 Z3050 127),(R (R Z7630 u54 54) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z4856 u32 32) u96 96),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1289,Z5988,Z1289,Z1289⟩,⟨(R u44 Z2247 44),(R (R Z6861 u54 54) u118 118),(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z481 u42 42),(R Z5051 u76 76),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z6162 u54 54) u118 118),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2531 113),(R Z7042 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3456⟩,⟨⟨(R Z720 u110 110),(R (R Z5539 u32 32) u96 96),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1770,Z6454,Z1770,Z1770⟩,⟨(R u63 Z2814 63),(R (R (R Z7246 u54 54) u82 82) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4081 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1071 u86 86),Z5782,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2063 104),Z6713,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3099,(R Z7674 u110 110),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z308 15),(R Z4917 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1305,Z6019,Z1305,Z1305⟩,⟨Z2318,(R Z6906 u82 82),Z2318,Z2318⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z524 15),(R (R Z5143 u32 32) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1495,(R Z6204 u82 82),Z1495,Z1495⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7105 u54 54) u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3506⟩,⟨⟨(R u79 Z747 79),(R (R Z5600 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1814,Z6494,Z1814,Z1814⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R Z7305 u54 54) u118 118),(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩,Z3741⟩⟩,⟨⟨⟨Z139,(R (R (R Z4519 u32 32) u96 96) u102 102),Z139,Z139⟩,⟨(R u88 Z1158 88),Z5826,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2105 u42 42),Z6747,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3128 63),(R Z7727 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R (R Z5003 u32 32) u76 76) u96 96) u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1338 u82 82),Z6064,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2364,Z6961,Z2364,Z2364⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z630 15),Z5178,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1536,Z6283,Z1536,Z1536⟩,⟨Z2664,(R (R Z7150 u54 54) u118 118),Z2664,Z2664⟩,Z3585⟩,⟨⟨(R u79 Z788 79),(R Z5674 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1848,(R (R Z6562 u54 54) u118 118),Z1848,Z1848⟩,⟨(R u113 Z2947 113),(R (R (R Z7393 u54 54) u110 110) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z949 84),(R (R Z5730 u32 32) u96 96),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1912,(R Z6616 u110 110),Z1912,Z1912⟩,⟨(R u106 Z3005 106),(R (R Z7586 u54 54) u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z225 65),Z4754,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1264,(R Z5962 u82 82),Z1264,Z1264⟩,⟨(R u44 Z2191 44),Z6820,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3203 u54 54),(R (R Z7817 u54 54) u118 118),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5028 u76 76) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,Z6131,Z1393,Z1393⟩,⟨(R u49 Z2511 49),(R (R Z7014 u54 54) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3395⟩,⟨⟨Z695,Z5497,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6414,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2712 49),(R (R (R Z7225 u54 54) u82 82) u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3978,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z5752 u32 32) u96 96),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1977,(R (R (R Z6694 u54 54) u110 110) u118 118),Z1977,Z1977⟩,⟨(R u127 Z3061 127),Z7637,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u22 Z267 22),Z4866,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1293,Z5994,Z1293,Z1293⟩,⟨(R u44 Z2251 44),(R (R Z6881 u54 54) u118 118),(R u44 Z2251 44),(R u44 Z2251 44)⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z485 u42 42),(R Z5056 u76 76),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1471,Z6168,Z1471,Z1471⟩,⟨(R u113 Z2538 113),(R (R (R Z7051 u54 54) u82 82) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3464⟩,⟨⟨(R u15 Z726 15),Z5547,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1788,Z6463,Z1788,Z1788⟩,⟨(R u127 Z2837 127),(R Z7256 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4106 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1081 22),Z5788,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u104 Z2074 104),Z6719,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3110,(R (R Z7687 u54 54) u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z320 15),(R Z4960 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1315,Z6026,Z1315,Z1315⟩,⟨(R Z2343 u110 110),(R Z6914 u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z5147 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1500,(R (R Z6218 u82 82) u110 110),Z1500,Z1500⟩,⟨(R u49 Z2610 49),(R (R Z7116 u54 54) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3528⟩,⟨⟨(R u79 Z751 79),(R (R Z5606 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u44 Z1820 44),(R (R Z6527 u54 54) u118 118),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u88 Z2892 88),Z7333,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3758⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4534 u32 32) u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 Z1165 88),Z5856,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2112 106),(R Z6753 u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3152 127),Z7731,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u88 Z385 88),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1343,Z6080,Z1343,Z1343⟩,⟨(R Z2371 u42 42),(R Z6978 u110 110),(R Z2371 u42 42),(R Z2371 u42 42)⟩,Z3318⟩,⟨⟨(R u79 Z647 79),Z5185,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1549 u96 96),Z6292,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R Z2671 u20 20),Z7171,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5711 u32 32) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1856 104),Z6568,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2956 113),Z7422,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,(R (R Z5740 u32 32) u96 96),Z961,Z961⟩,⟨(R Z1919 u102 102),(R (R Z6624 u54 54) u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3009,Z7596,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4815 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1273,Z5971,Z1273,Z1273⟩,⟨Z2230,Z6829,Z2230,Z2230⟩,⟨(R Z3225 u118 118),(R (R (R Z7849 u54 54) u110 110) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u65 Z447 65),(R Z5042 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1404,Z6140,Z1404,Z1404⟩,⟨(R u49 Z2522 49),(R Z7033 u110 110),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3412⟩,⟨⟨Z703,Z5517,Z703,Z703⟩,⟨Z1735,(R Z6434 u110 110),Z1735,Z1735⟩,⟨(R u113 Z2739 113),(R Z7229 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4026,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1027 22),Z5763,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u104 Z2004 104),(R Z6700 u110 110),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3071,Z7642,Z3071,Z3071⟩⟩,⟨⟨(R Z295 u102 102),Z4892,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1297,Z6000,Z1297,Z1297⟩,⟨(R u44 Z2261 44),Z6889,(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R u127 Z3251 127)⟩,⟨⟨Z502,Z5111,Z502,Z502⟩,⟨Z1481,(R Z6186 u82 82),Z1481,Z1481⟩,⟨(R u49 Z2544 49),Z7069,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3489⟩,⟨⟨(R u15 Z735 15),(R Z5558 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1797,(R Z6480 u110 110),Z1797,Z1797⟩,⟨(R u127 Z2847 127),(R (R (R Z7270 u54 54) u82 82) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4326 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R u22 Z1099 22) u24 24) u54 54),(R Z5806 u102 102),(R (R (R u22 Z1099 22) u24 24) u54 54),(R (R (R u22 Z1099 22) u24 24) u54 54)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6728,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z3119,Z7696,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z340 79),(R Z4969 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1321,(R Z6036 u82 82),Z1321,Z1321⟩,⟨Z2350,Z6921,Z2350,Z2350⟩,(R u63 Z3267 63)⟩,⟨⟨(R Z562 u76 76),Z5153,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u22 Z1509 22),(R (R (R Z6226 u54 54) u82 82) u118 118),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2624 113),(R (R Z7126 u54 54) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3538⟩,⟨⟨Z758,Z5648,Z758,Z758⟩,⟨(R u44 Z1827 44),Z6539,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2912,(R Z7349 u110 110),Z2912,Z2912⟩,Z3762⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4550 u32 32) u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5860,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2135,(R (R (R Z6762 u54 54) u82 82) u118 118),Z2135,Z2135⟩,⟨(R u127 Z3163 127),(R (R Z7757 u54 54) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z5012 u76 76) u102 102),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1370,(R (R Z6096 u54 54) u118 118),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6982,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3324⟩,⟨⟨(R u79 Z658 79),Z5192,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6311,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2681,(R Z7179 u82 82),Z2681,Z2681⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5715 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1868 u108 108),(R Z6586 u110 110),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2986 u42 42),(R (R Z7459 u54 54) u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5744 u32 32) u96 96),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1929,(R Z6660 u110 110),Z1929,Z1929⟩,⟨(R u63 Z3024 63),(R (R Z7610 u54 54) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z244,(R (R (R Z4850 u32 32) u96 96) u102 102),Z244,Z244⟩,⟨Z1285,Z5982,Z1285,Z1285⟩,⟨(R Z2237 u108 108),(R (R Z6837 u54 54) u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3229 u110 110) u118 118)⟩,⟨⟨Z455,(R Z5046 u76 76),Z455,Z455⟩,⟨(R u84 Z1422 84),(R Z6155 u110 110),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u113 Z2527 113),(R Z7037 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3420⟩,⟨⟨Z711,(R (R Z5534 u32 32) u96 96),Z711,Z711⟩,⟨(R u106 Z1753 106),(R (R Z6444 u54 54) u118 118),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2750 u118 118),(R Z7237 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4071 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1064,Z5775,Z1064,Z1064⟩,⟨(R u104 Z2010 104),Z6706,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u44 Z3087 44),(R Z7656 u110 110),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4911 u76 76),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1301,(R Z6014 u110 110),Z1301,Z1301⟩,⟨(R u44 (R Z2265 u42 42) 44),(R Z6901 u82 82),(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z506 u76 76),(R (R Z5138 u32 32) u96 96),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1491,(R Z6198 u82 82),Z1491,Z1491⟩,⟨(R u49 Z2551 49),Z7096,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3498⟩,⟨⟨(R u79 Z743 79),Z5583,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1808,(R (R Z6487 u54 54) u118 118),Z1808,Z1808⟩,⟨Z2855,(R (R Z7289 u82 82) u110 110),Z2855,Z2855⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4470 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),(R Z5812 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2083,Z6737,Z2083,Z2083⟩,⟨(R Z3123 u108 108),Z7709,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1330,Z6052,Z1330,Z1330⟩,⟨Z2357,Z6933,Z2357,Z2357⟩,(R u127 Z3291 127)⟩,⟨⟨(R u44 Z585 44),(R Z5160 u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1519,Z6244,Z1519,Z1519⟩,⟨(R u113 Z2635 113),(R (R Z7135 u54 54) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3553⟩,⟨⟨(R u15 Z763 15),(R (R Z5659 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1834,Z6548,Z1834,Z1834⟩,⟨Z2935,(R (R Z7360 u54 54) u118 118),Z2935,Z2935⟩,Z3767⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4678,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1236,Z5868,Z1236,Z1236⟩,⟨(R u106 Z2182 106),Z6785,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3175,Z7773,Z3175,Z3175⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z5017 u76 76),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1381,Z6107,Z1381,Z1381⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6990 u54 54) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3328⟩,⟨⟨Z671,(R (R (R Z5455 u32 32) u96 96) u102 102),Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6342 u54 54) u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u84 Z2688 84),(R (R (R Z7200 u54 54) u82 82) u118 118),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3642⟩,⟨⟨(R u22 Z882 22),(R (R (R Z5720 u32 32) u96 96) u102 102),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1880,(R (R Z6594 u54 54) u118 118),Z1880,Z1880⟩,⟨(R u106 Z2994 106),(R (R Z7486 u54 54) u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3842⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31209 ok31209)
