import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s33863 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 1098953083654111240) (lf 57349)) (node (lf 10805813393) (lf 1116999921649516590) (lf 882808886426894396) (lf 10805813393)) (node (lf 1035941177349128326) (lf 954857690277511208) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943787) (lf 1062926485121916940) (lf 16040943787) (lf 16040943787))) (node (node (lf 1677795335) (lf 3391835) (lf 118756651696140) (lf 1677795335)) (node (lf 10994736874783047434250) (lf 1135020368882270286) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 50033618231379) (lf 1116992774689718326) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577896691) (lf 860285396503117862) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 94568939913232) (lf 747687703466000420) (lf 1187857)) (node (lf 12550856883) (lf 6862945479326081286160) (lf 12550856883) (lf 12550856883)) (node (lf 123709622509781) (lf 1135012671428460598) (lf 123709622509781) (lf 123709622509781)) (node (lf 8389615675) (lf 1098983324385181746) (lf 8389615675) (lf 8389615675))) (node (node (lf 1261025489527685140) (lf 1134996726765027356) (lf 972886382303821862) (lf 1261025489527685140)) (node (lf 138001260109995) (lf 119858310889496) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 105014367084580) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 14496292944) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1204359) (lf 3359031) (lf 972885280778911752) (lf 1204359)) (node (lf 1315073083908046852) (lf 1116999922186387510) (lf 8707755023276515573828) (lf 1315073083908046852)) (node (lf 50033081278475) (lf 8264961092519480180776) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726061) (lf 1004411578487455764) (lf 15906726061) (lf 15906726061))) (node (node (lf 2885787659) (lf 3309923) (lf 8707610881700160389140) (lf 2885787659)) (node (lf 130303739125925) (lf 1080981571400237142) (lf 130303739125925) (lf 130303739125925)) (node (lf 8929206034056162730178) (lf 954876382243618894) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528306045013) (lf 1099000915765919782) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 87970662170760) (lf 981874338628845584) (lf 1062939679261065252) (lf 87970662170760)) (node (lf 16443138197) (lf 6715398548333900709904) (lf 16443138197) (lf 16443138197)) (node (lf 14698569931) (lf 1135020368680943694) (lf 14698569931) (lf 14698569931)) (node (lf 70926889492541) (lf 909834883244310596) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12550627467) (lf 1080956280485314600) (lf 9002893906963499352106) (lf 12550627467)) (node (lf 12685107373) (lf 981901273039798296) (lf 12685107373) (lf 12685107373)) (node (lf 7852630117) (lf 1004393985495842824) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 129757339123820) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 6567707499954620760076) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 1135009371618508858) (lf 118760544010310) (lf 88859811084653856798556166)) (node (lf 15906463885) (lf 1135012670488936488) (lf 15906463885) (lf 15906463885)) (node (lf 7449927727) (lf 105014366699556) (lf 7449927727) (lf 7449927727))) (node (node (lf 15944059559947) (lf 3309941) (lf 7453286327881157722132) (lf 15944059559947)) (node (lf 61026184060971) (lf 1080987066810892384) (lf 61026184060971) (lf 61026184060971)) (node (lf 14295916741) (lf 1080987067414872160) (lf 14295916741) (lf 14295916741)) (node (lf 2023543) (lf 122607492284464) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 12886237208) (lf 891802891542118436) (lf 14161436819)) (node (lf 11437512784544503480342) (lf 8855364976076177129488) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2072733) (lf 8855392031758801862734) (lf 2072733) (lf 2072733)) (node (lf 139104664527037) (lf 1099000917779185732) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12684861581) (lf 116559776604244) (lf 945863679390810160) (lf 12684861581)) (node (lf 516151) (lf 9150341751067296202780) (lf 516151) (lf 516151)) (node (lf 843847) (lf 74773166686216) (lf 843847) (lf 843847)) (node (lf 3227925) (lf 6051198663690790535176) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2617319431) (lf 3260753) (lf 76971183046668) (lf 2617319431)) (node (lf 3288670247) (lf 136352328081528) (lf 3288670247) (lf 3288670247)) (node (lf 999912930287337614) (lf 819750801236213806) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129722499121) (lf 90166329475108) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11611119757) (lf 3408255) (lf 891794095449096212) (lf 11611119757)) (node (lf 1071961176664227982) (lf 105562780139536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 1116998272382074926) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 14967046192) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 819744752848519196) (lf 91264834207782) (lf 1237015)) (node (lf 136352328237224) (lf 94568469200920) (lf 136352328237224) (lf 136352328237224)) (node (lf 12987084341976450596896) (lf 9150593983432754987092) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105535) (lf 111057050402890) (lf 2105535) (lf 2105535))) (node (node (lf 1269911) (lf 138550008840259) (lf 134154915053616) (lf 1269911)) (node (lf 1728707) (lf 9297978754052024352796) (lf 1728707) (lf 1728707)) (node (lf 991333) (lf 105012756086796) (lf 991333) (lf 991333)) (node (lf 3408159) (lf 738665111048454152) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 548869) (lf 3359023) (lf 972875385174114312) (lf 548869)) (node (lf 15101075617) (lf 878304194132918326) (lf 972886383780216892) (lf 15101075617)) (node (lf 581701) (lf 1080958479844114472) (lf 581701) (lf 581701)) (node (lf 1941613) (lf 738671709124853780) (lf 1941613) (lf 1941613))) (node (node (lf 1677860873) (lf 3539291) (lf 1098997065730392076) (lf 1677860873)) (node (lf 129204361732267) (lf 981901280086278228) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020456222141603906) (lf 1008908582655885370) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880275) (lf 1004410480183771174) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361882121) (lf 819744752043212816) (lf 765702099828031524) (lf 44531361882121)) (node (lf 16308920467) (lf 9150341744470226436112) (lf 16308920467) (lf 16308920467)) (node (lf 123159866687700) (lf 954868686601748538) (lf 123159866687700) (lf 123159866687700)) (node (lf 16980599019) (lf 1004411581171810364) (lf 16980599019) (lf 16980599019))) (node (node (lf 1946378259) (lf 94569274826792) (lf 9002956955159259398182) (lf 1946378259)) (node (lf 9224227824150620029082) (lf 138550008840216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 105015306608690) (lf 1990891) (lf 1990891)) (node (lf 17249050849) (lf 129757338239056) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335435) (lf 3359035) (lf 972886380290555912) (lf 1335435)) (node (lf 11611218085) (lf 107215270133818) (lf 9002920942854914785348) (lf 11611218085)) (node (lf 12175328519691862294538) (lf 864793394311282728) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177901) (lf 81370236452884) (lf 16175177901) (lf 16175177901))) (node (node (lf 2885902347) (lf 3195245) (lf 7453250299084138692628) (lf 2885902347)) (node (lf 103915460010125) (lf 1008926174237950042) (lf 103915460010125) (lf 103915460010125)) (node (lf 8929206034056095482002) (lf 1135020367338766414) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114419) (lf 882810541734133802) (lf 16712114419) (lf 16712114419))) (node (node (lf 3422724115) (lf 1080953530431176720) (lf 8707664933691781955620) (lf 3422724115)) (node (lf 1351829) (lf 9150368766067990708240) (lf 1351829) (lf 1351829)) (node (lf 9224371956382669815962) (lf 981902379396579414) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227553852) (lf 122608700489796) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 15944730714125) (lf 1116985074618228776) (lf 9002956957358282653738) (lf 15944730714125)) (node (lf 139100906021037) (lf 1008923970718318616) (lf 139100906021037) (lf 139100906021037)) (node (lf 7852564517) (lf 860285394489851912) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 1099008064269221996) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3195211) (lf 972858892767887372) (lf 9463472261)) (node (lf 127005338443943) (lf 116561118781524) (lf 9002956972751445442630) (lf 127005338443943)) (node (lf 1941645) (lf 9150512894450206359592) (lf 1941645) (lf 1941645)) (node (lf 16175194319) (lf 846766896274964516) (lf 16175194319) (lf 16175194319))) (node (node (lf 1206980094371930122) (lf 3449251) (lf 7231970434992514236436) (lf 1206980094371930122)) (node (lf 61026049810471) (lf 1135030262339436640) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704470319253) (lf 1135039059036438640) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986896951) (lf 107758515421232) (lf 7986896951) (lf 7986896951))) (node (node (lf 15944596496389) (lf 117658683621400) (lf 945846087204864036) (lf 15944596496389)) (node (lf 100617327796375) (lf 8265096187314162008080) (lf 100617327796375) (lf 100617327796375)) (node (lf 778331) (lf 9150566958536455831630) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 108864469598278) (lf 1056891) (lf 1056891))) (node (node (lf 778273) (lf 119858311487578) (lf 108857020432432) (lf 778273)) (node (lf 1564855) (lf 837764099160358940) (lf 1564855) (lf 1564855)) (node (lf 7986798631) (lf 118756383383560) (lf 7986798631) (lf 7986798631)) (node (lf 3375385) (lf 6936642379230459625480) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4765048839) (lf 3227987) (lf 7453286323483111211020) (lf 4765048839)) (node (lf 2751766537) (lf 954876381639639118) (lf 2751766537) (lf 2751766537)) (node (lf 6510223439) (lf 954858790057574446) (lf 6510223439) (lf 6510223439)) (node (lf 140753663541484) (lf 1004418176631062564) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3154255887) (lf 92369916026920) (lf 7748542319452104507412) (lf 3154255887)) (node (lf 62125695688721) (lf 1080943082922508304) (lf 62125695688721) (lf 62125695688721)) (node (lf 12618104422856248573974) (lf 9150539919346505515054) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775554777) (lf 134153237332016) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5838675991) (lf 107215269888028) (lf 9002812839971183280166) (lf 5838675991)) (node (lf 67624059232307) (lf 105564390883352) (lf 67624059232307) (lf 67624059232307)) (node (lf 843877) (lf 9150566962934502342742) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 118760813355082) (lf 2056383) (lf 2056383))) (node (node (lf 1237135) (lf 837765199141748782) (lf 8707746006181656166450) (lf 1237135)) (node (lf 15369674949) (lf 1116998271174115356) (lf 15369674949) (lf 15369674949)) (node (lf 991273) (lf 882782499154460684) (lf 991273) (lf 991273)) (node (lf 3522847) (lf 7231871349203642138632) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 286739) (lf 3211569) (lf 7453331357280361742344) (lf 286739)) (node (lf 319523) (lf 927848737836482614) (lf 1062952873400860732) (lf 319523)) (node (lf 581641) (lf 6862972514117985091624) (lf 581641) (lf 581641)) (node (lf 13429788193594314408036) (lf 105013292957716) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 92918464454789) (lf 3440993) (lf 738671708118220820) (lf 92918464454789)) (node (lf 129205167055019) (lf 1080980469741125716) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020456222074355730) (lf 113262583971918) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16309182643) (lf 91265841102886) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849072140) (lf 105564056190992) (lf 801730896981262372) (lf 82209907429036952849072140)) (node (lf 1548467) (lf 837764098355052560) (lf 1548467) (lf 1548467)) (node (lf 136354476007636) (lf 1116998273187381306) (lf 136354476007636) (lf 136354476007636)) (node (lf 16846315707) (lf 945860937725395004) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959644179) (lf 105564391890984) (lf 118758664699946) (lf 3959644179)) (node (lf 68723570860061) (lf 105565598990360) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 14497079391) (lf 1990819) (lf 1990819)) (node (lf 17249018049) (lf 118761349439570) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 7158066364012550996100) (lf 3244349) (lf 1062924286098538504) (lf 7158066364012550996100)) (node (lf 1368103) (lf 954870335869190202) (lf 1098986069003206724) (lf 1368103)) (node (lf 13893197963) (lf 8855274917277769089064) (lf 13893197963) (lf 13893197963)) (node (lf 16980484269) (lf 1062954525352886292) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476770955) (lf 3342701) (lf 882786895388868628) (lf 11476770955)) (node (lf 846771849111306380) (lf 1080983764853276739) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327135158293) (lf 1135023665873649748) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980582645) (lf 1004411579963850794) (lf 16980582645) (lf 16980582645))) (node (node (lf 10134659219) (lf 1135014318145765392) (lf 846766895268331556) (lf 10134659219)) (node (lf 16443220133) (lf 864793392700669968) (lf 16443220133) (lf 16443220133)) (node (lf 2072795) (lf 1080983770222166106) (lf 2072795) (lf 2072795)) (node (lf 139105067180221) (lf 118760410701892) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10478020867438799962124) (lf 100067102187574) (lf 1098976173398310960) (lf 10478020867438799962124)) (node (lf 106115557073053) (lf 1080987063388209176) (lf 106115557073053) (lf 106115557073053)) (node (lf 15906676901) (lf 1004410478170505224) (lf 15906676901) (lf 15906676901)) (node (lf 3178765) (lf 6051162634893771505672) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3342667) (lf 6936714439023520940044) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 119859653664858) (lf 1098989367538090058) (lf 8486285992611741450374)) (node (lf 61028331806795) (lf 9150539916047970631720) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040911055) (lf 891817740586237988) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731940491) (lf 3375485) (lf 8707709960891962720276) (lf 9731940491)) (node (lf 91277957943850287122137102) (lf 1135039060579942512) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704738771141) (lf 864793394713935918) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712130791) (lf 111063492804656) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182728842672787832836) (lf 123158389325848) (lf 8707809048879858073636) (lf 10182728842672787832836)) (node (lf 2039991) (lf 8265123208911926280208) (lf 2039991) (lf 2039991)) (node (lf 1827035) (lf 9298239990318203011150) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 118760544133190) (lf 1007727) (lf 1007727))) (node (node (lf 188431) (lf 131952938975267) (lf 118760812396592) (lf 188431)) (node (lf 1597507) (lf 1080958479038808092) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 1098953083654496264) (lf 16577781959) (lf 16577781959)) (node (lf 3490073) (lf 8707529810309797806088) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355786375) (lf 3424597) (lf 846753701128798220) (lf 13355786375)) (node (lf 11342766217) (lf 981897979403911246) (lf 11342766217) (lf 11342766217)) (node (lf 53331750412305) (lf 1135002775152721966) (lf 53331750412305) (lf 53331750412305)) (node (lf 17181843692) (lf 1062954526426628132) (lf 17181843692) (lf 17181843692))) (node (node (lf 9731956871) (lf 12886237251) (lf 1062930883168305172) (lf 9731956871)) (node (lf 11216124826914795094032) (lf 774704907478597648) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441649815) (lf 9150593962542034059310) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249018101) (lf 882803389875388466) (lf 17249018101) (lf 17249018101))) (node (node (lf 12282159251) (lf 954870333855924252) (lf 972880884745601062) (lf 12282159251)) (node (lf 67623924949019) (lf 1116985074618007576) (lf 67623924949019) (lf 67623924949019)) (node (lf 942183) (lf 8855446081551400173658) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 1062960569982378058) (lf 1958111) (lf 1958111))) (node (node (lf 8191210140627507527822) (lf 927848737299611694) (lf 945853783786258482) (lf 8191210140627507527822)) (node (lf 5839118407) (lf 8855419025868775440412) (lf 5839118407) (lf 5839118407)) (node (lf 7315742763) (lf 909832137485139980) (lf 7315742763) (lf 7315742763)) (node (lf 3260709) (lf 8707628889501600137224) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3227955) (lf 9002857859474782650376) (lf 1204357)) (node (lf 1368227) (lf 981891933365026870) (lf 7453376426261984362564) (lf 1368227)) (node (lf 663561) (lf 8855220874082240544808) (lf 663561) (lf 663561)) (node (lf 1639378441600868452) (lf 882810540257738772) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 92368171745412) (lf 3539297) (lf 747678905225494548) (lf 92368171745412)) (node (lf 8633913990596238000266) (lf 981902379597906006) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133604958691475) (lf 123158188621920) (lf 133604958691475) (lf 133604958691475)) (node (lf 66528306159701) (lf 118760074952742) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 720655664502898824) (lf 954852740864573456) (lf 909817289648767012) (lf 720655664502898824)) (node (lf 12685041813) (lf 1008900884195442704) (lf 12685041813) (lf 12685041813)) (node (lf 67626072629275) (lf 9150666026733141884986) (lf 67626072629275) (lf 67626072629275)) (node (lf 9298289549712696230074) (lf 891820491177246788) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550643867) (lf 981891932425502760) (lf 846770193803214890) (lf 12550643867)) (node (lf 12953559227) (lf 123158187999256) (lf 12953559227) (lf 12953559227)) (node (lf 893029) (lf 1004384089891045384) (lf 893029) (lf 893029)) (node (lf 9482761497348356702400) (lf 1098993765584724050) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 1062968268442927112) (lf 2483101701)) (node (lf 56628003266567) (lf 1008908582051905594) (lf 1098997069488488516) (lf 56628003266567)) (node (lf 15906463941) (lf 963875884648546344) (lf 15906463941) (lf 15906463941)) (node (lf 7584211023) (lf 1099000914557960212) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 3506545) (lf 118757188304916) (lf 13624369291)) (node (lf 8707709974640019669132) (lf 1117012562409111619) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564368595) (lf 1117010366875762774) (lf 14564368595) (lf 14564368595)) (node (lf 16980549861) (lf 118760074985514) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013723795) (lf 13087637528) (lf 7748515306650433257508) (lf 12013723795)) (node (lf 1499191) (lf 1116998270368808976) (lf 1499191) (lf 1499191)) (node (lf 2072801) (lf 1117024661869101168) (lf 2072801) (lf 2072801)) (node (lf 17249050861) (lf 1062957271447494724) (lf 17249050861) (lf 17249050861))) (node (node (lf 88521223348365) (lf 12886310979) (lf 1062952873400696880) (lf 88521223348365)) (node (lf 16980091053) (lf 864783497901178908) (lf 16980091053) (lf 16980091053)) (node (lf 1099008066820014244) (lf 909832137216704520) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3326221) (lf 630578719991365640) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221666949) (lf 3457359) (lf 765688905688498188) (lf 13221666949)) (node (lf 26940786663461) (lf 131954281152547) (lf 129756868477008) (lf 26940786663461)) (node (lf 131405532717255) (lf 9150593959243499175976) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 909817291058266148) (lf 1974385) (lf 1974385))) (node (node (lf 95118293082253) (lf 3506557) (lf 882786896194338836) (lf 95118293082253)) (node (lf 131403384938639) (lf 94567663861776) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295802005) (lf 9297996778346138517550) (lf 14295802005) (lf 14295802005)) (node (lf 16577781975) (lf 14965932080) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295408787) (lf 878294296783290396) (lf 7231889380094826070054) (lf 14295408787)) (node (lf 1581225) (lf 8855446040869469945872) (lf 1581225) (lf 1581225)) (node (lf 1585337444088922192) (lf 8265123246295321624660) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 2105595) (lf 1098987168514752575) (lf 2105595) (lf 2105595))) (node (node (lf 1319063) (lf 136350985904248) (lf 134148203872304) (lf 1319063)) (node (lf 680003) (lf 864786796436111388) (lf 680003) (lf 680003)) (node (lf 8121098343) (lf 860277698176778252) (lf 8121098343) (lf 8121098343)) (node (lf 3440925) (lf 738665108900970504) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355901063) (lf 3473751) (lf 9002893890470824935436) (lf 13355901063)) (node (lf 32438747488267) (lf 1080977171206242382) (lf 32438747488267) (lf 32438747488267)) (node (lf 7583965201) (lf 954863188104085558) (lf 7583965201) (lf 7583965201)) (node (lf 7986896979) (lf 1098968476817285156) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892706443) (lf 138551552344099) (lf 747687701318516772) (lf 13892706443)) (node (lf 11289668611578869858322) (lf 8264843985735028801552) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8191327264458147414166) (lf 927847088569040950) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056315) (lf 97862910869554) (lf 2056315) (lf 2056315))) (node (node (lf 14429905047) (lf 1008895937198424092) (lf 7748515307749944885286) (lf 14429905047)) (node (lf 103916399583387) (lf 12886310936) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925349) (lf 9150666047623862812768) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 115461539381328) (lf 8658067577) (lf 8658067577))) (node (node (lf 6509830173) (lf 1008913530592428078) (lf 9002956961756329164850) (lf 6509830173)) (node (lf 98531217821735768159698950) (lf 819749701456150568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846266603) (lf 122604942393356) (lf 16846266603) (lf 16846266603)) (node (lf 3211559) (lf 909801896485978120) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90117) (lf 3244331) (lf 7231925392399170682888) (lf 90117)) (node (lf 12953329821) (lf 1135002774548742190) (lf 8707746011679214305340) (lf 12953329821)) (node (lf 1035945575395639430) (lf 963864889532268584) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250187) (lf 1098983321835044876) (lf 16846250187) (lf 16846250187))) (node (node (lf 13745036271621) (lf 3440987) (lf 1062926485121794060) (lf 13745036271621)) (node (lf 10994736881380117200906) (lf 963886879429279828) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 63228026200147) (lf 1135007173199233078) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846332147) (lf 1004400584578973734) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175854093) (lf 107213927612432) (lf 972868789983297572) (lf 26939175854093)) (node (lf 16308953267) (lf 864783497095872528) (lf 16308953267) (lf 16308953267)) (node (lf 136903762043093) (lf 8855419040162426601526) (lf 136903762043093) (lf 136903762043093)) (node (lf 8255332443) (lf 882810542942093372) (lf 8255332443) (lf 8255332443))) (node (node (lf 1261025489527685128) (lf 1135014318951071772) (lf 118758396526630) (lf 1261025489527685128)) (node (lf 138001260044443) (lf 123156845821976) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990887) (lf 122606687084582) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 14967046224) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1335431) (lf 3424567) (lf 8707745983091911983112) (lf 1335431)) (node (lf 1315106069458231330) (lf 1135007172595253302) (lf 9002902928456405270596) (lf 1315106069458231330)) (node (lf 12175328519692063694914) (lf 8855256902879259574312) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177957) (lf 909832138022010900) (lf 16175177957) (lf 16175177957))) (node (node (lf 5033271307) (lf 3342691) (lf 9002758786880050085908) (lf 5033271307)) (node (lf 103915460059277) (lf 1117010368419266646) (lf 103915460059277) (lf 103915460059277)) (node (lf 8043744303020015894674) (lf 1008919577772163150) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724936103172250681444) (lf 105014769352746) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 87970662154376) (lf 981891930814890000) (lf 1098968476816900132) (lf 87970662154376)) (node (lf 1548453) (lf 864786795630805008) (lf 1548453) (lf 1548453)) (node (lf 16846119123) (lf 1008922877649223764) (lf 16846119123) (lf 16846119123)) (node (lf 68727329366077) (lf 1004413780731969604) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698373275) (lf 1080956277062393896) (lf 118758664962090) (lf 14698373275)) (node (lf 12685107357) (lf 1008922871206674456) (lf 12685107357) (lf 12685107357)) (node (lf 7315693637) (lf 860280996443275272) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 134154915668084) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 6936642381429482881036) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 1135014320964337722) (lf 1062958370958999622) (lf 88859811120682653817520134)) (node (lf 1941701) (lf 8043708250025619996712) (lf 1941701) (lf 1941701)) (node (lf 7449731119) (lf 122606552743972) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944059559941) (lf 3252619) (lf 801722102901522452) (lf 15944059559941)) (node (lf 26941189316623) (lf 1080987068958376032) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443416787) (lf 1117015864433901664) (lf 16443416787) (lf 16443416787)) (node (lf 8121147507) (lf 105015977410608) (lf 8121147507) (lf 8121147507))) (node (node (lf 7748434236364146507923) (lf 13087801368) (lf 972886382169604132) (lf 7748434236364146507923)) (node (lf 12282388647) (lf 9150512881256066826256) (lf 12282388647) (lf 12282388647)) (node (lf 1135030266031145116) (lf 8043744299713359953998) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 16980549821) (lf 909835989198389318) (lf 16980549821) (lf 16980549821))) (node (node (lf 6936696433977169445004) (lf 116561320181844) (lf 118760409694256) (lf 6936696433977169445004)) (node (lf 516143) (lf 9297915703657241051164) (lf 516143) (lf 516143)) (node (lf 843815) (lf 122604673957896) (lf 843815) (lf 843815)) (node (lf 3277077) (lf 6272559592575707807752) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764803079) (lf 3293521) (lf 118756651433996) (lf 4764803079)) (node (lf 2751782921) (lf 136352529645688) (lf 2751782921) (lf 2751782921)) (node (lf 1071978770998050958) (lf 837765199745728558) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7583965233) (lf 122606553006116) (lf 7583965233) (lf 7583965233))) (node (node (lf 6346382602072256233604) (lf 3441023) (lf 7748524305053594992660) (lf 6346382602072256233604)) (node (lf 8781505959233624260750) (lf 954842291477086224) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426780905495) (lf 1135012670891589678) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147509) (lf 129755190755376) (lf 8121147509) (lf 8121147509))) (node (node (lf 1677910035) (lf 878301993364799516) (lf 118758396264486) (lf 1677910035)) (node (lf 1531963) (lf 105563585478680) (lf 1531963) (lf 1531963)) (node (lf 17248821465) (lf 9150666041026793046100) (lf 17248821465) (lf 17248821465)) (node (lf 2056439) (lf 122609103142986) (lf 2056439) (lf 2056439))) (node (node (lf 1269903) (lf 138551552737404) (lf 1099008059235991600) (lf 1269903)) (node (lf 1613893) (lf 864793393505976348) (lf 1613893) (lf 1613893)) (node (lf 991345) (lf 860285394758287372) (lf 991345) (lf 991345)) (node (lf 3440927) (lf 8707601867903835865096) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 90119) (lf 3457327) (lf 8707664918298619166728) (lf 90119)) (node (lf 1008911880453062800) (lf 105565331415094) (lf 909830484191166524) (lf 1008911880453062800)) (node (lf 4765294601) (lf 1116987276863143976) (lf 4765294601) (lf 4765294601)) (node (lf 68727060930667) (lf 860278798225293332) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2751602697) (lf 3318163) (lf 738671705970737172) (lf 2751602697)) (node (lf 102815948431499) (lf 1008922875703066708) (lf 102815948431499) (lf 102815948431499)) (node (lf 102157552558725185994768402) (lf 1080966176693944378) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880243) (lf 1004411579695415334) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398541) (lf 878301992559493136) (lf 6936741473815424745508) (lf 44533509398541)) (node (lf 133603213631667) (lf 9297915697060171284496) (lf 133603213631667) (lf 133603213631667)) (node (lf 1117015867454570708) (lf 981890284366020666) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16980599003) (lf 909832140706365500) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946378251) (lf 107213927809064) (lf 9003074048749571244070) (lf 1946378251)) (node (lf 9224227824150619963546) (lf 105564793585688) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 107764958093380) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 134153237332048) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1597579) (lf 3440955) (lf 8707754990291166740488) (lf 1597579)) (node (lf 15369314469) (lf 927843788759089210) (lf 945863679390908484) (lf 15369314469)) (node (lf 99740291233317385788735498) (lf 7600896320263237877800) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484325) (lf 122605479264276) (lf 16980484325) (lf 16980484325))) (node (node (lf 5033517067) (lf 3244397) (lf 9002776801278559600660) (lf 5033517067)) (node (lf 130304812884133) (lf 1008926176385433690) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 1008922876307046484) (lf 1744981) (lf 1744981)) (node (lf 16980549875) (lf 882798991828877354) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570207763) (lf 1080971122617221136) (lf 9002812838871671652388) (lf 5570207763)) (node (lf 2007205) (lf 9297942718657935556624) (lf 2007205) (lf 2007205)) (node (lf 1843419) (lf 1008923977160851542) (lf 1843419) (lf 1843419)) (node (lf 139105067245805) (lf 945863686705791044) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 33537050976269) (lf 1116999921246863400) (lf 882803388063301680) (lf 33537050976269)) (node (lf 12953559213) (lf 1008926169741606936) (lf 12953559213) (lf 12953559213)) (node (lf 6778560549) (lf 860290892048072712) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 1099008059235991647) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3244363) (lf 8707529812508821061644) (lf 10000343173)) (node (lf 127005875364007) (lf 116561320345684) (lf 1098997069622706246) (lf 127005875364007)) (node (lf 129755929673868) (lf 8043735271623384268840) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175194287) (lf 882810541331480612) (lf 16175194287) (lf 16175194287))) (node (node (lf 1206980094170578948) (lf 3506553) (lf 7453331363877431509012) (lf 1206980094170578948)) (node (lf 61026049810447) (lf 1135030264486920288) (lf 61026049810447) (lf 61026049810447)) (node (lf 14564368581) (lf 1135043457082949752) (lf 14564368581) (lf 14564368581)) (node (lf 7986798647) (lf 122608700391472) (lf 7986798647) (lf 7986798647))) (node (node (lf 46731190542357) (lf 117660831105048) (lf 118758262308900) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 8855391997673941401616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 8855446074954330406990) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 108858027147334) (lf 1056887) (lf 1056887))) (node (node (lf 221207) (lf 119859855065178) (lf 118760543928368) (lf 221207)) (node (lf 1564847) (lf 105564660269084) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 122610043125768) (lf 6912794663) (lf 6912794663)) (node (lf 3408153) (lf 7231790284410349322248) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9597689991) (lf 3277139) (lf 801717704855011340) (lf 9597689991)) (node (lf 3288670217) (lf 954876383787122766) (lf 3288670217) (lf 3288670217)) (node (lf 7583965263) (lf 1008901985586118702) (lf 7583965263) (lf 7583965263)) (node (lf 16175186156) (lf 118760074936356) (lf 16175186156) (lf 16175186156))) (node (node (lf 5301739535) (lf 107214061027363) (lf 9002920916466635718676) (lf 5301739535)) (node (lf 62125695639569) (lf 1116971880478343184) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311441748167) (lf 9150566940944269787182) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130805) (lf 134148203995184) (lf 16712130805) (lf 16712130805))) (node (node (lf 3691175955) (lf 927831143905607708) (lf 7231970444888118886438) (lf 3691175955)) (node (lf 67624059232299) (lf 954855485616750616) (lf 67624059232299) (lf 67624059232299)) (node (lf 876645) (lf 8855446079352376918102) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 118760812568650) (lf 2023663) (lf 2023663))) (node (node (lf 1564823) (lf 105564794544174) (lf 9002893911361545863218) (lf 1564823)) (node (lf 15369543813) (lf 1135012669683630108) (lf 15369543813) (lf 15369543813)) (node (lf 13282196226605658701864) (lf 1004410478438940684) (lf 13282196226605658701864) (lf 13282196226605658701864)) (node (lf 3178789) (lf 747672310303211528) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 846751502105542664) (lf 77978150488493595035746308)) (node (lf 352291) (lf 954863187500105782) (lf 1098981670956695612) (lf 352291)) (node (lf 663621) (lf 864786797241417768) (lf 663621) (lf 663621)) (node (lf 1639371844329750628) (lf 122605479002132) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 756683911430455428) (lf 3473761) (lf 972867689397911572) (lf 756683911430455428)) (node (lf 6862972516324592599178) (lf 1080980471888609364) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410953392339) (lf 116561118855252) (lf 120410953392339) (lf 120410953392339)) (node (lf 9224480056519836713138) (lf 122606687223846) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82209907429036952849072136) (lf 107215269789712) (lf 846766893926055972) (lf 82209907429036952849072136)) (node (lf 1466533) (lf 105564660170768) (lf 1466533) (lf 1466533)) (node (lf 1794139) (lf 1135012671696896058) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 118760075132988) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107389979) (lf 107215269986344) (lf 7231925411090868355114) (lf 6107389979)) (node (lf 173726931304476) (lf 113262583201816) (lf 173726931304476) (lf 173726931304476)) (node (lf 1597603) (lf 630578720997998600) (lf 1597603) (lf 1597603)) (node (lf 17248952545) (lf 122610043732050) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1089541) (lf 3277117) (lf 1098953083654373384) (lf 1089541)) (node (lf 30239724216359) (lf 963872585778118714) (lf 972892981386952772) (lf 30239724216359)) (node (lf 129207314800843) (lf 9150422822457658785832) (lf 129207314800843) (lf 129207314800843)) (node (lf 9298240007368016167084) (lf 1062972117538930708) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13624254603) (lf 3285391) (lf 909808493555744788) (lf 13624254603)) (node (lf 1062952877763674276) (lf 1080983770423492698) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327135043605) (lf 981902378054402134) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114405) (lf 1004413778987139114) (lf 16712114405) (lf 16712114405))) (node (node (lf 10403094675) (lf 107212852920344) (lf 8707709969688055742500) (lf 10403094675)) (node (lf 16443220117) (lf 954868683783176208) (lf 16443220117) (lf 16443220117)) (node (lf 1794205) (lf 1080987068757049440) (lf 1794205) (lf 1794205)) (node (lf 16980598973) (lf 118760409915460) (lf 16980598973) (lf 16980598973))) (node (node (lf 86322065875085) (lf 107214598930486) (lf 882808885621522480) (lf 86322065875085)) (node (lf 139101174472877) (lf 774711505353768988) (lf 139101174472877) (lf 139101174472877)) (node (lf 16443547845) (lf 891817738707189768) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 630578717843881992) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3359055) (lf 738667310071709708) (lf 11074117765)) (node (lf 8486322021408760414342) (lf 119859855229018) (lf 1062968272872112202) (lf 8486322021408760414342)) (node (lf 61028197556295) (lf 8855419032465845207080) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911023) (lf 891802892548751396) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293049483) (lf 3391869) (lf 9002857866071852417044) (lf 95118293049483)) (node (lf 96218744414351) (lf 1135043458626453624) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311307415701) (lf 7822257252446690033710) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130775) (lf 122609103093808) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981044251920580612) (lf 131954482479128) (lf 1062968270321975332) (lf 10182981044251920580612)) (node (lf 12953510057) (lf 8855419019271705673744) (lf 12953510057) (lf 12953510057)) (node (lf 1827031) (lf 8043744303011894837332) (lf 1827031) (lf 1827031)) (node (lf 1007711) (lf 122610043633734) (lf 1007711) (lf 1007711))) (node (node (lf 778263) (lf 131952939393136) (lf 115454224498736) (lf 778263)) (node (lf 565315) (lf 1116987276057837596) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 1099000913752653832) (lf 16577781927) (lf 16577781927)) (node (lf 3522841) (lf 9002677715489687502856) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 882782498147827724) (lf 11208351879)) (node (lf 11342749833) (lf 981897981551394894) (lf 11342749833) (lf 11342749833)) (node (lf 62127843434513) (lf 837769597792239670) (lf 62127843434513) (lf 62127843434513)) (node (lf 1990771) (lf 1062939679261450276) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 116561319460899) (lf 1098959680724140052) (lf 11745239183)) (node (lf 1466419) (lf 864776900026007568) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 9150666020136072118318) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712114393) (lf 1004410480989077554) (lf 16712114393) (lf 16712114393))) (node (node (lf 14429642899) (lf 963859940924637212) (lf 9002857875967457067046) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 95669054717976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 9150593986731289870426) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 1062972121162809418) (lf 1958079) (lf 1958079))) (node (node (lf 1318945) (lf 954858789453594670) (lf 118759201833010) (lf 1318945)) (node (lf 6912860231) (lf 8855446047466539712540) (lf 6912860231) (lf 6912860231)) (node (lf 7449960523) (lf 909804096918732812) (lf 7449960523) (lf 7449960523)) (node (lf 3309861) (lf 846751500763267080) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3277107) (lf 7305793433487435923464) (lf 1335429)) (node (lf 1400995) (lf 1008913531129298998) (lf 891820483728162884) (lf 1400995)) (node (lf 1477224662940811272) (lf 9150368779262130241576) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16175177963) (lf 882786897200971796) (lf 16175177963) (lf 16175177963))) (node (node (lf 92368641532038) (lf 3162467) (lf 6936723450620822208532) (lf 92368641532038)) (node (lf 8633913991695749628042) (lf 1008923977362178134) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361377491) (lf 131954281644144) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329415253) (lf 122610043371558) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 720655664502898824) (lf 954870333050617872) (lf 90165322580004) (lf 720655664502898824)) (node (lf 16443220147) (lf 1080958478233501712) (lf 16443220147) (lf 16443220147)) (node (lf 12765570287405265141786) (lf 981897981350068302) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2072701) (lf 891820484734795844) (lf 2072701) (lf 2072701))) (node (node (lf 14698127515) (lf 1008898686447255592) (lf 7305793452179133595690) (lf 14698127515)) (node (lf 106115557187757) (lf 131954281152536) (lf 106115557187757) (lf 106115557187757)) (node (lf 958565) (lf 860277697908342792) (lf 958565) (lf 958565)) (node (lf 3162371) (lf 1099000918718709842) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 1098997065461956616) (lf 4630585349)) (node (lf 56628540137479) (lf 1008913531397734458) (lf 9003074065242245660740) (lf 56628540137479)) (node (lf 13624713357) (lf 1008911880922333224) (lf 13624713357) (lf 13624713357)) (node (lf 7584210991) (lf 860278799299035172) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624500363) (lf 3178869) (lf 1062930883168043028) (lf 13624500363)) (node (lf 1062952877763625100) (lf 1117012567442522202) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311307530437) (lf 1008926174841929818) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980549845) (lf 118758665084970) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161207443) (lf 95668450738200) (lf 972885282657959972) (lf 14161207443)) (node (lf 30239992635415) (lf 1135012668878323728) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843357) (lf 1135039060378615920) (lf 1843357) (lf 1843357)) (node (lf 141304224653501) (lf 1062972120760156228) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805813397) (lf 13087801516) (lf 891820483057057840) (lf 10805813397)) (node (lf 9298023808194401632412) (lf 7822176177757792567324) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1892455) (lf 909801897895477256) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 972854494452875272) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3490127) (lf 765688907835981836) (lf 13221798021)) (node (lf 22542605918217) (lf 131954281570416) (lf 134154915053648) (lf 22542605918217)) (node (lf 113813078204559) (lf 9150666016837537234984) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194641) (lf 1004413778584485924) (lf 7584194641) (lf 7584194641))) (node (node (lf 10537279629) (lf 3539325) (lf 972885281584218132) (lf 10537279629)) (node (lf 855780147877691534) (lf 783705503086870544) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443416725) (lf 954868685796442158) (lf 16443416725) (lf 16443416725)) (node (lf 16577781943) (lf 115461539381296) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312389) (lf 94568940011548) (lf 801731996492890150) (lf 10537312389)) (node (lf 2040001) (lf 9298167898639304491024) (lf 2040001) (lf 2040001)) (node (lf 1585320401457250336) (lf 8855419056655101018196) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 2105591) (lf 1098987168514957382) (lf 2105591) (lf 2105591))) (node (node (lf 1319055) (lf 136352529481848) (lf 118761349333040) (lf 1319055)) (node (lf 1614019) (lf 9297942725255005323292) (lf 1614019) (lf 1614019)) (node (lf 991335) (lf 860278797688422412) (lf 991335) (lf 991335)) (node (lf 3490077) (lf 6936714436824497684488) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 909804095912099852) (lf 13356032135)) (node (lf 58827831894059) (lf 1080977173353726030) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192721) (lf 963870387358842934) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986896947) (lf 1099000915631702052) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745222791) (lf 89619861536784) (lf 6567788577942053109796) (lf 11745222791)) (node (lf 11289920815357227327522) (lf 774711504548462608) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9076798002144061571222) (lf 963875885588070454) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615731) (lf 122607492530226) (lf 8389615731) (lf 8389615731))) (node (node (lf 13745439023113) (lf 1008913529384468508) (lf 8707745999584586399782) (lf 13745439023113)) (node (lf 138001394393259) (lf 113261241024536) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990885) (lf 9298240000213807661152) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 115455096930384) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214797329) (lf 1080959579020197934) (lf 1062968271261499442) (lf 2214797329)) (node (lf 127008023109831) (lf 837764099965665320) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726091) (lf 118760074739724) (lf 15906726091) (lf 15906726091)) (node (lf 3227943) (lf 74772159791112) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 801715505831755784) (lf 155653)) (node (lf 12953329809) (lf 1135014320159031342) (lf 9002893916859104002108) (lf 12953329809)) (node (lf 8486466157489704943750) (lf 981879288041783336) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 1098955282677751820) (lf 16846250155) (lf 16846250155))) (node (node (lf 1677795333) (lf 3473755) (lf 1098955282677628940) (lf 1677795333)) (node (lf 102816082665643) (lf 963886881576763476) (lf 102816082665643) (lf 102816082665643)) (node (lf 63228026216531) (lf 105565599924282) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662547) (lf 860290894061338662) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361898509) (lf 783715955024183312) (lf 8707610890496253411364) (lf 44531361898509)) (node (lf 12550824083) (lf 8264898028930557345808) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930391) (lf 9150566945342316298294) (lf 136904298930391) (lf 136904298930391)) (node (lf 8255135803) (lf 882808887433527356) (lf 8255135803) (lf 8255135803))) (node (node (lf 1261025489527668744) (lf 94569274605603) (lf 1062940778772955174) (lf 1261025489527668744)) (node (lf 7010609527555859234970) (lf 131952938975256) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 105014501302310) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 129755190755408) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597575) (lf 3506487) (lf 9002893888271801679880) (lf 1597575)) (node (lf 10773348921001831055364) (lf 1135014320695902262) (lf 909834882237677636) (lf 10773348921001831055364)) (node (lf 12175256455500754599946) (lf 9150404808059149271080) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980517101) (lf 909808494965243924) (lf 16980517101) (lf 16980517101))) (node (node (lf 2885804043) (lf 3211625) (lf 765693303735009300) (lf 2885804043)) (node (lf 130304812884139) (lf 1135024764781297750) (lf 130304812884139) (lf 130304812884139)) (node (lf 8929188018558074372242) (lf 1080977171810222158) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724918087124272316500) (lf 122606955397162) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1204243) (lf 1008895936393117712) (lf 7231925407792333471780) (lf 1204243)) (node (lf 1548437) (lf 8264925050528321617936) (lf 1548437) (lf 1548437)) (node (lf 14698569883) (lf 1080980471687282772) (lf 14698569883) (lf 14698569883)) (node (lf 14020102025499227619436) (lf 107764957970500) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 8043618171440365453450) (lf 1080971124227833896) (lf 1062942977796210730) (lf 8043618171440365453450)) (node (lf 16980091067) (lf 1080980466318344216) (lf 16980091067) (lf 16980091067)) (node (lf 7315693605) (lf 105012487651336) (lf 7315693605) (lf 7315693605)) (node (lf 3260675) (lf 134154915053663) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3424585) (lf 7231790286609372577804) (lf 4630683653)) (node (lf 100617059377319) (lf 113262583898190) (lf 1098987168514834502) (lf 100617059377319)) (node (lf 1613965) (lf 8265069178910537269288) (lf 1613965) (lf 1613965)) (node (lf 16175194347) (lf 860285396368900132) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887580933094851559428) (lf 3375481) (lf 7748434233061047418900) (lf 9887580933094851559428)) (node (lf 61026184060967) (lf 1117015863829921888) (lf 61026184060967) (lf 61026184060967)) (node (lf 14295916693) (lf 1135030262943416416) (lf 14295916693) (lf 14295916693)) (node (lf 8121147479) (lf 122608163455024) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 113262784528408) (lf 8707755005684329529380) (lf 1220629)) (node (lf 12282290327) (lf 9298086833846011674640) (lf 12282290327) (lf 12282290327)) (node (lf 1826911) (lf 8265105228598277226574) (lf 1826911) (lf 1826911)) (node (lf 16980484285) (lf 909835982755938374) (lf 16980484285) (lf 16980484285))) (node (node (lf 270359) (lf 117659288232022) (lf 1062957271447273520) (lf 270359)) (node (lf 1581247) (lf 783720903631814684) (lf 1581247) (lf 1581247)) (node (lf 7449927719) (lf 1004418174752014344) (lf 7449927719) (lf 7449927719)) (node (lf 3293461) (lf 666607514862911496) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617368583) (lf 3162451) (lf 1062926485121531916) (lf 2617368583)) (node (lf 26940786647049) (lf 138551351337084) (lf 26940786647049) (lf 26940786647049)) (node (lf 1071978770998018190) (lf 105564794617902) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 111225898279995991998988336) (lf 945860936114782244) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1171471) (lf 3506559) (lf 9002902902068126203924) (lf 1171471)) (node (lf 26941189333009) (lf 981863889643962384) (lf 26941189333009) (lf 26941189333009)) (node (lf 12617996332616565440534) (lf 8855364992568851546158) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8658034805) (lf 129749620613168) (lf 8658034805) (lf 8658034805))) (node (node (lf 1677910023) (lf 837759151358033948) (lf 1098969576328527910) (lf 1677910023)) (node (lf 33539064487979) (lf 94569274605592) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272225) (lf 8265123247394833252438) (lf 15101272225) (lf 15101272225)) (node (lf 2056431) (lf 945866978798223434) (lf 2056431) (lf 2056431))) (node (node (lf 1564827) (lf 819750800632234030) (lf 7453367409167124955186) (lf 1564827)) (node (lf 5704818693) (lf 1008911880117026844) (lf 5704818693) (lf 5704818693)) (node (lf 8121098281) (lf 860290892316508172) (lf 8121098281) (lf 8121098281)) (node (lf 3473695) (lf 9002749773083725561864) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 155655) (lf 3506479) (lf 9002812823478508863496) (lf 155655)) (node (lf 1335331) (lf 107215270101046) (lf 972888582803505212) (lf 1335331)) (node (lf 663623) (lf 1135001675372658728) (lf 663623) (lf 663623)) (node (lf 68727060930661) (lf 860280997248581652) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2751668233) (lf 3375457) (lf 6936714443421567451156) (lf 2751668233)) (node (lf 129205167038635) (lf 1008922877850550356) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438002440724053245970) (lf 1116994973712973882) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315731) (lf 909832139229970470) (lf 16846315731) (lf 16846315731))) (node (node (lf 44533509398537) (lf 837759150552727568) (lf 765702101975515172) (lf 44533509398537)) (node (lf 133603213598867) (lf 783720902826508304) (lf 133603213598867) (lf 133603213598867)) (node (lf 136354006221012) (lf 1008911882130292794) (lf 136354006221012) (lf 136354006221012)) (node (lf 16980598971) (lf 103360469008444) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 783718705078321192) (lf 846770192460939306) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 1080959575597105176) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 122608834625599) (lf 1925283) (lf 1925283)) (node (lf 17249018097) (lf 134148203995216) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335443) (lf 3506491) (lf 945830694042075144) (lf 1335443)) (node (lf 15369347237) (lf 927848738104918074) (lf 118760409792580) (lf 15369347237)) (node (lf 14698537163) (lf 7896044225443127574568) (lf 14698537163) (lf 14698537163)) (node (lf 139104127590573) (lf 118760074805268) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9597722763) (lf 3260781) (lf 801722100888240148) (lf 9597722763)) (node (lf 130303739076749) (lf 1080983764853276707) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327135158341) (lf 1080980470345105492) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662549) (lf 1004410480452206634) (lf 16443662549) (lf 16443662549))) (node (node (lf 3422773267) (lf 1116999919636250640) (lf 7231970443788607258660) (lf 3422773267)) (node (lf 2007189) (lf 864791193677381648) (lf 2007189) (lf 2007189)) (node (lf 1794261) (lf 1135024766727454806) (lf 1794261) (lf 1794261)) (node (lf 16980599029) (lf 945863680263340100) (lf 16980599029) (lf 16980599029))) (node (node (lf 10477894764999764770828) (lf 95669055676462) (lf 97861903990832) (lf 10477894764999764770828)) (node (lf 12953559197) (lf 1080983764853276696) (lf 12953559197) (lf 12953559197)) (node (lf 16443613413) (lf 882810539452432392) (lf 16443613413) (lf 16443613413)) (node (lf 3326211) (lf 1099008066416705644) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074084997) (lf 3260747) (lf 9002677717688710758412) (lf 11074084997)) (node (lf 6715398561535624495238) (lf 117660630409302) (lf 945866977925791818) (lf 6715398561535624495238)) (node (lf 1695823) (lf 8265096200508301541416) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 882795693293994020) (lf 16040943823) (lf 16040943823))) (node (node (lf 1206980094371930116) (lf 3187075) (lf 846758099175309332) (lf 1206980094371930116)) (node (lf 91277957943850287122169894) (lf 1117024662070427760) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16443449557) (lf 864791195690647598) (lf 16443449557) (lf 16443449557)) (node (lf 7986667575) (lf 108864469516336) (lf 7986667575) (lf 7986667575))) (node (node (lf 46730922074117) (lf 119859854393368) (lf 1062939679261327396) (lf 46730922074117)) (node (lf 1581239) (lf 8043744265628499492880) (lf 1581239) (lf 1581239)) (node (lf 778319) (lf 9150593980134220103758) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 122608834707526) (lf 1056863) (lf 1056863))) (node (node (lf 221199) (lf 123156846370912) (lf 1062958370958917680) (lf 221199)) (node (lf 17248559293) (lf 927836091707932700) (lf 17248559293) (lf 17248559293)) (node (lf 16040911047) (lf 1062924286098661384) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 666607517010395144) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134560903) (lf 3293523) (lf 7748434228663000907788) (lf 10134560903)) (node (lf 11342766245) (lf 963883580894396494) (lf 11342766245) (lf 11342766245)) (node (lf 5436465169) (lf 1080959579624177710) (lf 5436465169) (lf 5436465169)) (node (lf 140753663541484) (lf 118758262431780) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5301985295) (lf 107214597963811) (lf 945837291111841812) (lf 5301985295)) (node (lf 1369121227842846736) (lf 1134986279256260624) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 135804250415315) (lf 9298140893534214635566) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130777) (lf 134155384815664) (lf 16712130777) (lf 16712130777))) (node (node (lf 3691175943) (lf 927848736091652124) (lf 7453331373773036159014) (lf 3691175943)) (node (lf 32439015923739) (lf 981877083783626776) (lf 32439015923739) (lf 32439015923739)) (node (lf 942181) (lf 9150593984532266614870) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 122610043666506) (lf 2023647) (lf 2023647))) (node (node (lf 1564815) (lf 105564793757742) (lf 9002902918560800620594) (lf 1564815)) (node (lf 1026937276495052932) (lf 8265069172313467502620) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925227) (lf 891817738975625228) (lf 1925227) (lf 1925227)) (node (lf 3195173) (lf 765686706665242632) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3162419) (lf 972880882732335112) (lf 1106053)) (node (lf 417827) (lf 954870335600754742) (lf 9002956967253887303740) (lf 417827)) (node (lf 5436383241) (lf 7822203205952626606120) (lf 5436383241) (lf 5436383241)) (node (lf 1639378441600868458) (lf 860285395295158292) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 79174032212100) (lf 3490145) (lf 8707601874500905631764) (lf 79174032212100)) (node (lf 8633913991695816810658) (lf 1117009268907638868) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 133605092925651) (lf 117660630483030) (lf 133605092925651) (lf 133605092925651)) (node (lf 2007157) (lf 945860936248999974) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 927831143100301328) (lf 882795691481890852) (lf 79724190736521)) (node (lf 1466517) (lf 927836090902626320) (lf 1466517) (lf 1466517)) (node (lf 67626072694859) (lf 8265105217603160948794) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250171) (lf 1062954528037240892) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361555) (lf 927848736896958504) (lf 7748434245155675324458) (lf 10537361555)) (node (lf 173731159187514) (lf 117660629778456) (lf 173731159187514) (lf 173731159187514)) (node (lf 8929278100447367282850) (lf 1004379691844468744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952513) (lf 1062964968028889170) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 872488965) (lf 3350935) (lf 972892977360420872) (lf 872488965)) (node (lf 30239724199943) (lf 981886984287633466) (lf 9002956971651933814852) (lf 30239724199943)) (node (lf 8634058124478159274122) (lf 927847087629516840) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 1098983322371915796) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 3457393) (lf 81369229557780) (lf 11476787339)) (node (lf 1062944631225090188) (lf 1117012562409111587) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531287650685304852) (lf 1008923975818674262) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16712114389) (lf 105014769614890) (lf 16712114389) (lf 16712114389))) (node (node (lf 12013707411) (lf 107213658325016) (lf 7305793448880598712356) (lf 12013707411)) (node (lf 16443023509) (lf 1008911879311720464) (lf 16443023509) (lf 16443023509)) (node (lf 1843413) (lf 1117015865776078944) (lf 1843413) (lf 1843413)) (node (lf 141304224719085) (lf 122610043617348) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361557) (lf 102266125443130) (lf 103359462211632) (lf 10537361557)) (node (lf 139101174472861) (lf 6420223628153316507676) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443547813) (lf 891787499385962504) (lf 16443547813) (lf 16443547813)) (node (lf 3260685) (lf 6936606350433440595976) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221601413) (lf 3408207) (lf 972867688861040652) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 123158188548192) (lf 118761349333072) (lf 8486322024707295297670)) (node (lf 100949364644900102929465358) (lf 9150566937645734903848) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 1004411579561197604) (lf 16040714415) (lf 16040714415))) (node (node (lf 95117487743109) (lf 3416479) (lf 7305793440084505690132) (lf 95117487743109)) (node (lf 131403384971431) (lf 702640708586242064) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704738771093) (lf 8855274920576303972398) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880279) (lf 12818448432) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981046450943836164) (lf 136352529055768) (lf 9003074047650059616292) (lf 10182981046450943836164)) (node (lf 16711688375) (lf 9150566924451595370512) (lf 16711688375) (lf 16711688375)) (node (lf 1827023) (lf 8265105231896812109908) (lf 1827023) (lf 1827023)) (node (lf 974943) (lf 1062958376529264710) (lf 974943) (lf 974943))) (node (node (lf 86441664369572614215221262) (lf 131952938975299) (lf 14496170032) (lf 86441664369572614215221262)) (node (lf 581699) (lf 1135001674567352348) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 860268902083624972) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 6125057697579801018376) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355835527) (lf 3408215) (lf 972885281047347212) (lf 13355835527)) (node (lf 92919873962120) (lf 1008919577168183374) (lf 92919873962120) (lf 92919873962120)) (node (lf 7584096337) (lf 105565331488822) (lf 7584096337) (lf 7584096337)) (node (lf 7852679251) (lf 1062972118612672548) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892722831) (lf 117658683621443) (lf 972892978165727252) (lf 13892722831)) (node (lf 32439284424723) (lf 7600761199080276983824) (lf 32439284424723) (lf 32439284424723)) (node (lf 118211661586583) (lf 9298239972726016966702) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249018073) (lf 1004411580500721714) (lf 17249018073) (lf 17249018073))) (node (node (lf 12282159239) (lf 963877533110681628) (lf 7305793449980110340134) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 100067101294616) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 9150666044325327929434) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 1098989367538212938) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 2214830105) (lf 954870335063883822) (lf 1062947375842721842) (lf 2214830105)) (node (lf 5302181895) (lf 9150666010240467468316) (lf 5302181895) (lf 5302181895)) (node (lf 7181262891) (lf 105012756348940) (lf 7181262891) (lf 7181262891)) (node (lf 3326245) (lf 882780298319101960) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3309875) (lf 7453367386077380771848) (lf 1597573)) (node (lf 1466531) (lf 1080963977066709046) (lf 7748524331441874059332) (lf 1466531)) (node (lf 1663051) (lf 9297942731852075089960) (lf 1663051) (lf 1663051)) (node (lf 16980484331) (lf 1004410478975811604) (lf 16980484331) (lf 16980484331))) (node (node (lf 92368641532036) (lf 3228003) (lf 7231871355800711905300) (lf 92368641532036)) (node (lf 103915460059301) (lf 1080981565829988387) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410953375891) (lf 136352328155256) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867109) (lf 1062954526560845862) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 79724123619464) (lf 963859940119330832) (lf 945846087204601892) (lf 79724123619464)) (node (lf 12013838485) (lf 1116987275252531216) (lf 12013838485) (lf 12013838485)) (node (lf 12765696389844703002650) (lf 1008919579114340430) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 68727732019261) (lf 1004411581708681284) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12550627475) (lf 1008913530189774888) (lf 882798990822244394) (lf 12550627475)) (node (lf 106115557187741) (lf 136352327729176) (lf 106115557187741) (lf 106115557187741)) (node (lf 827461) (lf 738665112055087112) (lf 827461) (lf 827461)) (node (lf 3187075) (lf 129756869156972) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 6051198665889813790732) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 1080966176089964602) (lf 7748542346939895201862) (lf 88858040197222780681601030)) (node (lf 1941707) (lf 1080969474960392232) (lf 1941707) (lf 1941707)) (node (lf 7449960495) (lf 1004393987374891044) (lf 7449960495) (lf 7449960495))) (node (node (lf 7453250302387237781643) (lf 3228021) (lf 1098959680723877908) (lf 7453250302387237781643)) (node (lf 1433647) (lf 1135026963804553306) (lf 1433647) (lf 1433647)) (node (lf 134704738771155) (lf 1080983768879988826) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443547861) (lf 1098983323848310826) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013756563) (lf 107214597963800) (lf 8707745998485074772004) (lf 12013756563)) (node (lf 65424633258023) (lf 7822347307946563190800) (lf 65424633258023) (lf 65424633258023)) (node (lf 2072789) (lf 1135043458425127032) (lf 2072789) (lf 2072789)) (node (lf 17249050813) (lf 1098986074036666436) (lf 17249050813) (lf 17249050813))) (node (node (lf 10537312397) (lf 113261241720910) (lf 909834881834975280) (lf 10537312397)) (node (lf 1564735) (lf 8264898035527627112476) (lf 1564735) (lf 1564735)) (node (lf 909415) (lf 1004413776705437704) (lf 909415) (lf 909415)) (node (lf 3522833) (lf 8707493781512778776584) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7231862348606289805445) (lf 3539279) (lf 882782497342357516) (lf 7231862348606289805445)) (node (lf 2751782949) (lf 131954281152579) (lf 1099008059235991632) (lf 2751782949)) (node (lf 131405532684431) (lf 9298239969427482083368) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194609) (lf 90165322702884) (lf 7584194609) (lf 7584194609))) (node (node (lf 11611021453) (lf 3359103) (lf 8707745989688981749780) (lf 11611021453)) (node (lf 1071961176664260774) (lf 819734300642705424) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470204565) (lf 1008911881324986414) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 122609640030256) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295408773) (lf 783715955829489692) (lf 846767993437683750) (lf 14295408773)) (node (lf 2039977) (lf 9150666003643397701648) (lf 2039977) (lf 2039977)) (node (lf 1585337444088922144) (lf 9150566961834990714964) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105583) (lf 1099000917913403462) (lf 2105583) (lf 2105583))) (node (node (lf 1564833) (lf 138550008840227) (lf 1098993765584617520) (lf 1564833)) (node (lf 1630403) (lf 6863008536317934354460) (lf 1630403) (lf 1630403)) (node (lf 8121016361) (lf 1004393985764278284) (lf 8121016361) (lf 8121016361)) (node (lf 3522845) (lf 7231862342004387381256) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3539287) (lf 9002920912068589207564) (lf 1122313)) (node (lf 10994520702000933650442) (lf 1117005970372755534) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12396716473473078771728) (lf 1008906383632629814) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8255332435) (lf 860280998456541222) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892706439) (lf 878287698908119056) (lf 6936723459416915230756) (lf 13892706439)) (node (lf 11289920813158002606098) (lf 6420223621556246741008) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076798002144061472918) (lf 1080969475899916342) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615723) (lf 118760075051058) (lf 8389615723) (lf 8389615723))) (node (node (lf 10330320810210796666888) (lf 1080971123422527516) (lf 9002893904764476096550) (lf 10330320810210796666888)) (node (lf 138001394393243) (lf 116559775957016) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876163) (lf 105012756471820) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 122609640030288) (lf 8658067553) (lf 8658067553))) (node (node (lf 6509830169) (lf 1080971124630487086) (lf 9003074055346641010738) (lf 6509830169)) (node (lf 1035945575865442498) (lf 105564660367400) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906726059) (lf 118756651819020) (lf 15906726059) (lf 15906726059)) (node (lf 3326247) (lf 118756382998536) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 286725) (lf 3326251) (lf 7748434226463977652232) (lf 286725)) (node (lf 15100813457) (lf 837769597188259894) (lf 891816085681651772) (lf 15100813457)) (node (lf 5436399685) (lf 1008900885806055464) (lf 5436399685) (lf 5436399685)) (node (lf 15772246187) (lf 860277698713649172) (lf 15772246187) (lf 15772246187))) (node (node (lf 22541666230281) (lf 3490139) (lf 1062968268711362572) (lf 22541666230281)) (node (lf 96218878664843) (lf 981901277938794580) (lf 96218878664843) (lf 96218878664843)) (node (lf 50033618214931) (lf 954865387127341114) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662515) (lf 882810541465698342) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175837705) (lf 878297594512916496) (lf 9002758795676143108132) (lf 26939175837705)) (node (lf 16308986035) (lf 8855193839290336739344) (lf 16308986035) (lf 16308986035)) (node (lf 136904298930389) (lf 9150666024534118629430) (lf 136904298930389) (lf 136904298930389)) (node (lf 16980599027) (lf 1004410481660166204) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269787) (lf 94569275613224) (lf 1098969576328790054) (lf 1269787)) (node (lf 9224227824150620029098) (lf 136350985551896) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 105014769737770) (lf 1892515) (lf 1892515)) (node (lf 17249050865) (lf 129749620613200) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1204363) (lf 3522871) (lf 891787498379329544) (lf 1204363)) (node (lf 1315106069256880132) (lf 105565599850554) (lf 7748542345840383574084) (lf 1315106069256880132)) (node (lf 12175328513094792527882) (lf 9297978760649094119464) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091565) (lf 105013293219860) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5033287691) (lf 3178861) (lf 7231889370199221420052) (lf 5033287691)) (node (lf 130303739125901) (lf 1135024766928781398) (lf 130303739125901) (lf 130303739125901)) (node (lf 8929206032956583854226) (lf 1117005968829251662) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724936101522781798484) (lf 860290894329774122) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1543675923) (lf 1008913528579162128) (lf 801730898994544676) (lf 1543675923)) (node (lf 2007229) (lf 8855220860888101011472) (lf 2007229) (lf 2007229)) (node (lf 16846119115) (lf 1117009268706312276) (lf 16846119115) (lf 16846119115)) (node (lf 14020102025499227619388) (lf 107758515519556) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1286173) (lf 1116985074618007587) (lf 1098971775352045610) (lf 1286173)) (node (lf 103916399599773) (lf 1117009263874179096) (lf 103916399599773) (lf 103916399599773)) (node (lf 7852564549) (lf 122604673695752) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 134155385634932) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 666609716033650700) (lf 4630814725)) (node (lf 96218610196615) (lf 113262785462350) (lf 972892981521170502) (lf 96218610196615)) (node (lf 15906414733) (lf 8855364989270316662824) (lf 15906414733) (lf 15906414733)) (node (lf 16175194343) (lf 860290893927120932) (lf 16175194343) (lf 16175194343))) (node (node (lf 1206973497100812292) (lf 3424633) (lf 9002812830075578630164) (lf 1206973497100812292)) (node (lf 25841409253391) (lf 1117015865977405536) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704470319301) (lf 1117024660526923888) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147447) (lf 107764957872176) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944596496403) (lf 116561319460888) (lf 909817290051633188) (lf 15944596496403)) (node (lf 16577388711) (lf 8043735258429244735504) (lf 16577388711) (lf 16577388711)) (node (lf 794719) (lf 8265123242996786741326) (lf 794719) (lf 794719)) (node (lf 9445872513900345131196) (lf 1004413780866187334) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 270351) (lf 117660831809622) (lf 1098986069003108400) (lf 270351)) (node (lf 1564859) (lf 819749700650844188) (lf 1564859) (lf 1564859)) (node (lf 7986798663) (lf 118760074706952) (lf 7986798663) (lf 7986798663)) (node (lf 3326229) (lf 6567707497755597504520) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617434119) (lf 3195219) (lf 7231925394598193938444) (lf 2617434119)) (node (lf 3288670245) (lf 138551552901244) (lf 3288670245) (lf 3288670245)) (node (lf 8781650092016033906830) (lf 927837192293302318) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663541484) (lf 945846088077295652) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1140973575) (lf 3539327) (lf 909808493958610964) (lf 1140973575)) (node (lf 62125695688745) (lf 1008885487810838544) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104422856248672278) (lf 8855392014166615818286) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1693423836756623476) (lf 129757338239024) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 3691192343) (lf 105564056289308) (lf 8707664934791293583398) (lf 3691192343)) (node (lf 33539064487963) (lf 783718697226534936) (lf 33539064487963) (lf 33539064487963)) (node (lf 1153045214564909216) (lf 8855419057754612645974) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2056415) (lf 1004418179181199434) (lf 2056415) (lf 2056415))) (node (node (lf 1826971) (lf 878301994572759086) (lf 882803388868755506) (lf 1826971)) (node (lf 11953940565910645915652) (lf 1080969474155085852) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 925737) (lf 882810539720867852) (lf 925737) (lf 925737)) (node (lf 3490079) (lf 747672308155727880) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155659) (lf 3522863) (lf 7231970428395444469768) (lf 155659)) (node (lf 303139) (lf 927841589735833654) (lf 118759872921660) (lf 303139)) (node (lf 5436399625) (lf 6715398561528040243240) (lf 5436399625) (lf 5436399625)) (node (lf 13429788193594314408036) (lf 1004396185324437524) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 92918464454791) (lf 3408225) (lf 7231862348601457147924) (lf 92918464454791)) (node (lf 102816082649227) (lf 1080980466318344227) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020455122562727954) (lf 1135009372222488634) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315699) (lf 105014501179430) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907356971112272592904) (lf 878304191582781456) (lf 8707628904894762926116) (lf 82209907356971112272592904)) (node (lf 8929061901273685835922) (lf 819749699845537808) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136354476007638) (lf 1080969476168351802) (lf 136354476007638) (lf 136354476007638)) (node (lf 16846315739) (lf 122608163618876) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 878301994170105896) (lf 882798990016774186) (lf 6107144219)) (node (lf 1548349) (lf 105565330522136) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 115461539487826) (lf 1990851) (lf 1990851)) (node (lf 17249018081) (lf 118761350226002) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597587) (lf 3522875) (lf 118756383260680) (lf 1597587)) (node (lf 8412490009117514285188) (lf 954865386523361338) (lf 1062957271447371844) (lf 8412490009117514285188)) (node (lf 15772278987) (lf 8264979106917989695528) (lf 15772278987) (lf 15772278987)) (node (lf 15906676909) (lf 118757188689940) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403029131) (lf 3309933) (lf 846758097833033748) (lf 10403029131)) (node (lf 130304812884109) (lf 1080983768276009050) (lf 130304812884109) (lf 130304812884109)) (node (lf 46734814781461) (lf 1117009267364134996) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028069) (lf 891817740988891178) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570453523) (lf 1134996725959720976) (lf 7453331372673524531236) (lf 5570453523)) (node (lf 12684927125) (lf 8855256889685120040976) (lf 12684927125) (lf 12684927125)) (node (lf 16980336853) (lf 1008926176184107098) (lf 16980336853) (lf 16980336853)) (node (lf 16980599021) (lf 1004418178778546244) (lf 16980599021) (lf 16980599021))) (node (node (lf 10478020867438799962132) (lf 107214062059566) (lf 118759201587248) (lf 10478020867438799962132)) (node (lf 16980123837) (lf 1117012562409111576) (lf 16980123837) (lf 16980123837)) (node (lf 15906676933) (lf 882780300131205128) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 5460866824533992112136) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3293515) (lf 738667307924226060) (lf 13221568645)) (node (lf 8486322024707362447522) (lf 117660831973462) (lf 1062960569982255178) (lf 8486322024707362447522)) (node (lf 44535523139655) (lf 8855392010868080934952) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943791) (lf 1004410480049553444) (lf 16040943791) (lf 16040943791))) (node (node (lf 95117487743115) (lf 3219847) (lf 972880883537641492) (lf 95117487743115)) (node (lf 91277957943850287122169870) (lf 1135039058432458864) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564368533) (lf 8855256906177794457646) (lf 14564368533) (lf 14564368533)) (node (lf 16712130803) (lf 122608834625584) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190509573) (lf 123156241842200) (lf 1098968476817162276) (lf 46731190509573)) (node (lf 1499305) (lf 8855401004873196158992) (lf 1499305) (lf 1499305)) (node (lf 1843423) (lf 9150666037728258162766) (lf 1843423) (lf 1843423)) (node (lf 1007735) (lf 1004418178912763974) (lf 1007735) (lf 1007735))) (node (node (lf 778267) (lf 123158389948512) (lf 111056043720752) (lf 778267)) (node (lf 1153027620231151776) (lf 954857689472204828) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040911015) (lf 1062972116733624328) (lf 16040911015) (lf 16040911015)) (node (lf 3473689) (lf 972858892499451912) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208302727) (lf 3342675) (lf 9002812825677532119052) (lf 11208302727)) (node (lf 92919941079177) (lf 963883583041880142) (lf 92919941079177) (lf 92919941079177)) (node (lf 62128917192783) (lf 1116988376643207214) (lf 62128917192783) (lf 62128917192783)) (node (lf 17181843694) (lf 122610043355172) (lf 17181843694) (lf 17181843694))) (node (node (lf 9731956875) (lf 13087801379) (lf 118757188567060) (lf 9731956875)) (node (lf 1369155862660497448) (lf 6198808649475800924176) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 135804250415303) (lf 8855446057362144362542) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956283609) (lf 882810542271004722) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5838921751) (lf 954852741669879836) (lf 846767994779959334) (lf 5838921751)) (node (lf 67623924949035) (lf 1080956277062172696) (lf 67623924949035) (lf 67623924949035)) (node (lf 876647) (lf 9298167937122211463254) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 1062960575552520266) (lf 2023615) (lf 2023615))) (node (node (lf 1826959) (lf 107215270035502) (lf 9002920932959310135346) (lf 1826959)) (node (lf 1630279) (lf 8265105201110486532124) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 1004411577950584844) (lf 7315742795) (lf 7315742795)) (node (lf 3227941) (lf 765686708812726280) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3195187) (lf 8707709954294892953608) (lf 1138821)) (node (lf 1351843) (lf 963877534855512118) (lf 1062968271932588092) (lf 1351843)) (node (lf 565257) (lf 8264925063722461151272) (lf 565257) (lf 565257)) (node (lf 1639378441399517284) (lf 860290892853379092) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 756683911430455428) (lf 3514795) (lf 9002749779680795328532) (lf 756683911430455428)) (node (lf 8633859947400709554314) (lf 1135023667417153620) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118211795902611) (lf 119859653738586) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867123) (lf 1004418176765280294) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88520417976457) (lf 927848735286345744) (lf 891802890870849572) (lf 88520417976457)) (node (lf 2007219) (lf 954857688666898448) (lf 2007219) (lf 2007219)) (node (lf 50033349713947) (lf 9150566947541339553850) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846119099) (lf 1098983325056270396) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361547) (lf 963877533915988008) (lf 9002812842170206535722) (lf 10537361547)) (node (lf 173731159187484) (lf 119859653066776) (lf 173731159187484) (lf 173731159187484)) (node (lf 1876069) (lf 666607518017028104) (lf 1876069) (lf 1876069)) (node (lf 17248821441) (lf 1098993770618060882) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 9002956938666584981512) (lf 1409359877)) (node (lf 56628540203047) (lf 981891933633462330) (lf 1062968272469459012) (lf 56628540203047)) (node (lf 1663173) (lf 954868685393788968) (lf 1663173) (lf 1663173)) (node (lf 7584211047) (lf 1098959680724262932) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476885643) (lf 3482023) (lf 945837291111579668) (lf 11476885643)) (node (lf 1062952877763674252) (lf 1117012565295038554) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1531287650685190164) (lf 1080981569856733270) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 139104664461525) (lf 93464864358442) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161191059) (lf 11544059928) (lf 882795692287361060) (lf 14161191059)) (node (lf 1098981675118133396) (lf 1080969473349779472) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 16980386005) (lf 1135030264285593696) (lf 16980386005) (lf 16980386005)) (node (lf 17249050869) (lf 1062957277017636932) (lf 17249050869) (lf 17249050869))) (node (node (lf 10537361549) (lf 12886311075) (lf 118759872757808) (lf 10537361549)) (node (lf 12684992669) (lf 6862945485923151052828) (lf 12684992669) (lf 12684992669)) (node (lf 15369543845) (lf 1004411577682149384) (lf 15369543845) (lf 15369543845)) (node (lf 3293453) (lf 7231754255613330292744) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074183301) (lf 3440975) (lf 747674509326467084) (lf 11074183301)) (node (lf 1384489) (lf 123158390112352) (lf 1098993765584617552) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 8855446054063609479208) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855513644349823500462) (lf 909832139095752740) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731940485) (lf 3441021) (lf 7453367392674450538516) (lf 9731940485)) (node (lf 131403384971407) (lf 756683904919994384) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443416773) (lf 9150422825756193669166) (lf 16443416773) (lf 16443416773)) (node (lf 16577880247) (lf 6375997488) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312403) (lf 138551552344088) (lf 6936741474914936373286) (lf 10537312403)) (node (lf 16711606441) (lf 9298140877041540218896) (lf 16711606441) (lf 16711606441)) (node (lf 1843297) (lf 8855401042256591503444) (lf 1843297) (lf 1843297)) (node (lf 115457138689183988937637950) (lf 1062972120894373958) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319067) (lf 131954482970736) (lf 129749620490288) (lf 1319067)) (node (lf 614467) (lf 6862972507520915324956) (lf 614467) (lf 614467)) (node (lf 1108016365720617126) (lf 1004384090159480844) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391773) (lf 6272631650169745866760) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 8707745985290935238668) (lf 11208417415)) (node (lf 1400875) (lf 1008919579315667022) (lf 1400875) (lf 1400875)) (node (lf 6510223377) (lf 927841590339813430) (lf 6510223377) (lf 6510223377)) (node (lf 7852679219) (lf 1098983323445657636) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 119857706909763) (lf 1098997066267262996) (lf 11745222795)) (node (lf 63225878470707) (lf 8043483056850111528976) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798002144061571270) (lf 864793395250806838) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410315284696) (lf 105015306485810) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14429642887) (lf 981874339434151964) (lf 7453367402570055188518) (lf 14429642887)) (node (lf 103916399648939) (lf 102266124582936) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892581) (lf 9298239996915272777818) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 1099000918181838922) (lf 2105473) (lf 2105473))) (node (node (lf 2214830097) (lf 1008901984982138926) (lf 1098976173398556722) (lf 2214830097)) (node (lf 47834057990151) (lf 783720904437121064) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040960235) (lf 76972189941772) (lf 16040960235) (lf 16040960235)) (node (lf 3162407) (lf 891787497708060680) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3326259) (lf 882780299124572168) (lf 1138823)) (node (lf 1351717) (lf 1080971125167358006) (lf 972886384317087812) (lf 1351717)) (node (lf 58829979639883) (lf 864791195287994408) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104127639725) (lf 891794096455729172) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1138699) (lf 3260771) (lf 7748380189865518874644) (lf 1138699)) (node (lf 95119232770189) (lf 1080981569252753494) (lf 95119232770189) (lf 95119232770189)) (node (lf 133605092909203) (lf 138551351410812) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867093) (lf 1098983323579875366) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 87970662170764) (lf 963877532305375248) (lf 118758262046756) (lf 87970662170764)) (node (lf 16443138213) (lf 1135001673762045968) (lf 16443138213) (lf 16443138213)) (node (lf 12765696389844702937114) (lf 1080977173152399438) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 70926889558125) (lf 909834889686761540) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698111123) (lf 1080956277062172707) (lf 972885283060613162) (lf 14698111123)) (node (lf 139101174472891) (lf 1008919572671741976) (lf 139101174472891) (lf 139101174472891)) (node (lf 827429) (lf 1004392885984198664) (lf 827429) (lf 827429)) (node (lf 3195139) (lf 129756868477023) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 666609713886167052) (lf 2483134469)) (node (lf 88859811120685952419553314) (lf 1080971125435793466) (lf 9002920943954426413126) (lf 88859811120685952419553314)) (node (lf 1663117) (lf 1116998271979421736) (lf 1663117) (lf 1663117)) (node (lf 7449927759) (lf 860280998322323492) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155085) (lf 3277173) (lf 7231925398996240449556) (lf 1155085)) (node (lf 26941189349415) (lf 1135026965952036954) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311307530389) (lf 1117012565899018330) (lf 119311307530389) (lf 119311307530389)) (node (lf 9298276040563618513108) (lf 105015306240048) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161240211) (lf 107214866432024) (lf 9002893903664964468772) (lf 14161240211)) (node (lf 11437512784544503578646) (lf 8265069165716397735952) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1745053) (lf 8265096221399022469198) (lf 1745053) (lf 1745053)) (node (lf 16980549869) (lf 1098986069003329604) (lf 16980549869) (lf 16980549869))) (node (node (lf 12684861589) (lf 113262785298510) (lf 107757508788272) (lf 12684861589)) (node (lf 516155) (lf 8855193845887406506012) (lf 516155) (lf 516155)) (node (lf 974951) (lf 105012487913480) (lf 974951) (lf 974951)) (node (lf 3178773) (lf 9002641686692668473352) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3211601) (lf 909804095509233676) (lf 1105927)) (node (lf 26940786663433) (lf 131954483134576) (lf 1098997070428012626) (lf 26940786663433)) (node (lf 1071978770998051014) (lf 9298275998224501112872) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 70926084186161) (lf 105014366961700) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 11610988677) (lf 3383707) (lf 9002893894868871446548) (lf 11610988677)) (node (lf 1071961176664260750) (lf 837748699420622864) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9002984002601856041108) (lf 1080969475363045422) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9150697582724241866934) (lf 14497079344) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 954848892909928580) (lf 878297595318222876) (lf 882796790993518630) (lf 954848892909928580)) (node (lf 16711688361) (lf 9298239956233342550032) (lf 16711688361) (lf 16711688361)) (node (lf 12987084341976450596896) (lf 8855446078252865290324) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105567) (lf 111063492853834) (lf 2105567) (lf 2105567))) (node (node (lf 1826977) (lf 138550009159804) (lf 129756868476976) (lf 1826977)) (node (lf 1663171) (lf 864791194482688028) (lf 1663171) (lf 1663171)) (node (lf 843817) (lf 860280996711710732) (lf 843817) (lf 843817)) (node (lf 3359007) (lf 7305649318299359805448) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13745036271623) (lf 3359067) (lf 945832893065330700) (lf 13745036271623)) (node (lf 10994736881380318601250) (lf 1135020366734786638) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1728595) (lf 1080963977670688822) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 105014500917286) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892968591) (lf 756694357259911184) (lf 7231871364596804927524) (lf 13892968591)) (node (lf 11289920815357025861650) (lf 6715371526736136437776) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9076798001593970114710) (lf 1116998272918945846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 118759201955890) (lf 8389615707) (lf 8389615707))) (node (node (lf 10330320810210796666888) (lf 1116999920441557020) (lf 891803991053746214) (lf 10330320810210796666888)) (node (lf 102816351084699) (lf 117659287601176) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 105013293342740) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 14497079376) (lf 8658034801) (lf 8658034801))) (node (node (lf 6509830161) (lf 1116988376039227438) (lf 7305793462074738245692) (lf 6509830161)) (node (lf 963883583311200390) (lf 927836092513239080) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943819) (lf 1062954524816015372) (lf 16040943819) (lf 16040943819)) (node (lf 3162411) (lf 1062924286098276360) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p33863 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a829a9c5a5256518661e5861882670f1c09942dd87960b72171c3cb05c5119e2aa84668527086c149429784360a5a14ac21b052910d61ef843488c31554230445f8aaa117a232c55508c90d2e1e4834a89430f84250438d878e0e321c3c3c7070d0e161e3838484a70864129424f8432093a12ac21904a90a6610d829889530f8425444a387c2128a126c2190499100e1ee840289ff154c27f44fd8aa613f227dc55309f50e761e3839c861f0874187429b84360a6a200c3dd08010ff61ee83fc87ff0f741ff44a787c2129a27bc55309ed13e62a984f8a657192493645298aa214a2202c3dd08094ca62d8932aa6370f8498d530f84364c3a2c9c59326510ed610183b4a6a3192c337534f824201cc128534d83024d2e44887cd91921f3216fc24d04a6173c16f534985b603ec07980928fc31f840ea47c591161f140a95347904a21ee44b887a90472324411534580e607c284ec19903853e6e84e8f9aa467080c1e751799012230287ac77505b207c2202c07b0baa101286dc0fb01ee00c284fd09f096212b486d509fa1ea12cc91944a587c2129284ed09d213e12cc8bc509d896212b484e5343879603cc30c5341842e013498e933f8aee08ba99ec18d035d4cee07781f0838b1e042a59335090221fc44088df11aa223443a855d038a139a99cc781242a4cde0fc8899035e1f7641b87dca66b064c38284810a394cce38683868ac3151c2b043ed809e0fb2998c6470c8a1652997c891118f232446352158a8e07e42ae48038b6e200a252c691094948161f083db09bd034e0cb80d3038546263c386270e8d3e6e8519189095e45f271cce391f3612bc7a050d3a1a648542579204a3bb471c85e84af23b912960a084a48a37063c240851aa65b0f7c3038594a657014c156822ea6531614012825287130f1c1c4532780de024a403c835100d4c9609b84a6a6474c6498e53218042024a98fc5530a9e142a98ec06f04a54c6e2a8855309414c662e985cf0ee90bf610a82fca62f0ba467053158e1a0e22989c3e109494c4602580988f5f488c914844f2461172607482d08487172433d833d0aea090c3d788a287170f1c1c5530f8c0e02ec14c530d8402036408f42e187960b82985c10716054c2616e93078ca6193c2ca5305842602841415303882e104490f53018ef61c9a940c3d70bea4a0493752ff808222d2937c21301560a0a45ac5a307cd20fe445883e913b04ac02184b1253a4a5c0a9480991161f123e3c8350f8d200e02d822e8ff716042c187188f77175493744638a9e03d4231416b88f607fc3c185470c760f0c0748363111a224c46f88b70fbe202446e87bb116a4bec16881110226199413b85c300c2028401a85f10b320a0c40288031116230c3d4889d0ff6004c2ba824302d61b240ea8757030e1be41c552fd8f2e08241e752fb8c760f0c17480e9059d4be6079811e876b0ed497bc78b079d157e2a3878308f6157a97ac205079d4bce05092be914b168445252f18b4a17c410980a125660a04977d2890fd54bb638387850ee94bae1ee85550aa6101296bc20725ad159e3cb8566902b02ac1404123919a205208ec12303b60472591c2e71645159e2a782090acd4ba607a811aa5cf16842d19230a5cb0504254433f87820cfa971c34324dd4b8614f92df80a608ba96ec8df10114b6e2a3855f035a1f5e447870991aa1f5a383c7090e0e165296cc20525af03cc09052d5a236458412d8ffa845f085c117425184320942937c21924dd4b4e0c7851ea51b155407f928ca5a303cc08e4895912e2252967c551078e1c5c3ba52cd840a046295cc5752572185a965c4b302520552964c0b70b0e16142c0829b033a00c2963c64b0cd94b1645587eea58721cc46f87c8a58309a411252bf806a042406352bd84ce089295dc5752573229c466889aa56f197430952b582020252959c20f007e089a958c65b255f17bc30952ad841e089a955c5f10c254aa641d88ab918622aa953c7230d4d4a960d3815e8f4f1e9c45f86a6908f211c4668838a547007c00b8094a543169c02284b307cd4a7e258812b02a94a762d48226a53707e40ea855d0fbe237c446529982aa4a5e3f887c391661f0a94ac847119a1ec2949c7d1112e232a338c6490cd9186632582e0813b02c4071409b813a005404d46158a9e159a2b5c6190ad61852335c66b0eba19c2948c5ef0c2d04ce38a8386826304cc09881f0a51f205446688baa51b1954231528b87960b7a93dc5550caa119a3fec55508c51ebe3d787fc8fff49ec3ff4843919a211a3cec79d1085000600380010b860902942c007000a4a12944c8cd0ffd4a1e00380030be20a02452c7230c2d21ae3d3886a8f431e84452528586ca19dc17f481b8f4e206a941c84b118621a23fcc7f9119e205a940c4270f56201293fc61724fb211c93dc8cd114d213e46787f885b70f2c16d47ab8f56213a93cc4d324ed1fde46687f6a4ef0f6c1f652759186200a939c89324e322dc3dd417582e605dc018417182ea05c401843cf878a0f3a937c07b04a549b62a8842d08c50e761ce8203079d49ae41488df11a149a604780910061499e2048417205108961078224a4cb1d843ac81990711498e52f891305d227ba8dcc65b0cc646e2930c26d057540f69309263006a00e481e5263a4c23f0401f8faea4c300dc01e80431f61) (ReplayFast.packedGroup 6 0x1f340be542f8caa50baa26c2db03d20d2aa25c089030551263028298a88f060ca22c7d11049510e0258094a8831154a1fc859112550f607081c2a87707f49b0543982f213f2a1bc2eb18154d869ab93610e4d50d64138756a867091c9e353a18efa4e82a18d0db05c150be07f82e0a85b074408953d18d9a0cfa473d28d261e4daa42bd3d110ad1f6647387d8a85705bc3669322a8534ebc0d853b1831a1c049d881b0a84f1f343ef5425a75e1c9aa11c08726b95086143928aa83f0dd428f8835105950760c7851ca837175403d8402a76f0e6c9db536b81fe4daaa0cc0c7282f1ee4420541581760a5aa09c04b266a00c2a08d36126ad503e0f18120a81b181c3fe418583f2052c0c2921489bb137493b540b829606b2a04c881111d4f7631392c6a76f4edc14283cf03ae076c9ee487390e6501e4468560a80b1e5497a4197832a065c934416382ca058c17e881b0f494f6e0c693daa80706540cb8030a7b70e449ed540182ce060a97bc20525ed1f9693887e490ab220442a53ff8ac206169a58184a7fb1ee445853fb8daa1dd29fcc64308a91a2e3458774a7ef080c9fac795079d0b3e32182cea7e71e843f653f18fd619dc44d53ef8eba0b829f6c42727d71eac3f353e980e2025238ac71507154f9e3cd87eb25594f960fb93e127c70e4432053e18efa15829dbc2850eb21d741c581e3276d4f7e4499271111a4b7417580e90c761724131811282d70ba40b553dda76e1d941c553db8e020dd29ecc5fd05294f5e2d99276a7ab1e5433753d391424f4643b84e8917302240894665917219929e7c1ff01124f362b093cba696060a9b1c78326c6157a9e4c07d046209d29e3c2db05c2193c14c53c5a4e6158206ac09101aa04729e1c0ed08ad4f0638b8528a77f052c0c053bd81aa033c01853bb82de13a2472c6290cd51906380818d077e1df40fc8547111a223c4148709117e0dd41b981af03621ca439388e5014217c433b81290c26229c944812311360a0417e86cb0c82227a31bc12311360bf43658637113d4ee607993b7850a4a2a9dac7090fc14ece21a844aa7631ca49d7c7dd11b54eb607a8120a757064c28f53a985360ad29d3c27705694e960378250a747192407a8671023e11043fe53a1a6c615823e5c7cb02fd4e7e31c8454a73b078c08d539b8dfe147a9ccc5a5272f4d4c9cad2c50c2d4e0e0fc9382a727036c1009386a72310b4946538f81b6047a9c6c14b035d4e2e06e811ea71307e42b0538781ea047a9c2c0f325154e0e2af93818fae06c29bfc6250ce14df6079936ca6f749c4089537981ea4caa9bbc63907e2115a9bac185035e1f2e38487caa6e7063c37f93718902147245cc561112a22e29b7c0f3050a4db6325928aa6d71954945536990d620f29b3c6ff0a394d969ab93638e524d8645f888ea6bf157c9aed27302254d6e40387e8a6b3227c446533580d601b40f8532383aa228a984c64908c94b6e00f8092a5a71bfc45b52cba22a169c89152bd8efa4d5a94ec4ad21614a6e31492c6a503192c16e50f586ea2c8e417889891cf1f340c148e58e4e1684394416b878e05aa471c3cb21e923862a3929a85bf086416f41c58d8a0712121c2110485237e1e5930891ab086499148d383f24b6a28dc5490a3515763c0855c919f16a495348cd8a924cd2464c0ab250117261e185c891870bac591489d841e227245ac3d3116920562fa8814916f1524969489780864a72445c5a92559221e02292ca906f167c95e42f9842a0be2110c20f04410b3e1e182ce84ff084c13f428384260a0a140c213050110ae1eb842a86830f041a0423f842208fa120c211048108f6108823c85a30f0c168442787ae109a166c3c30599088e107822284fb084c13e42ff842a0bfa17dc21505f50f9e1e983e6891b0f6424643f987aa0fe2244c3d9091112461ec849089170f64245451f8a92147a22ac54d08a91f8e41b87e2905f20dc4174827906e209a407c837101d1f4e41b87d28f7b20dc3de41d5912e07523edc8970fb5216e44b885a906b225c44347d1912e1f42009c83500251fd641a87f48f7320d43dc481f906a207a3d4c88b0f51218e44588628f6f222c3db486d911621b242cc8b710b1202e45b880a90e323244384877919221da422c8c9108922fe46a88d291032354440489f91be227a3d6c8df0f5921fe46f887e90e7237c439485391be214a414c8df1051208646f8820916722cc45f4833916620ca425c8c3109520c646188309027230c40947b391861eca42fc8cf10bd204646788109137233444d479b919a1e6a432c8cd10c91d5e473875691bb23843ab48a391ca1d5a450c8e30ead227e46e87568aeb227c2ba489b913615d23f4c8a30ae91f9e450857483ab1f9c0ea47e58fca07523f1c7e903a91f7e3f181d48f5b1f7c0ea40138f5a004a3d4c7a900251e963d280128f471e8c009479f8f3e004a3cdc79b0025089e10785a1044d0dce1df837286eb0efc1ba451d8a921472273c54b09cd13962a584e489d3152c27444578a9a115a212c3d7084910a61eb842888470f5c211448f87b2123a9abc5470ab915662a385588ab7151c2ad534184de4d02999c3c726650fb61ed83eca63b086498e532d84364cb298ac3c726294c961f09324a5c71754971455f83fe157a937c5f524dd4d5610292f8a5cb1a4497252a187a6)) (q (ReplayFast.packedGroup 6 0x542619182b6aa0f1b8c99f8e9d294e3a343b9876101ba0ab415486692a0e36cc6d68da91b5610ec6dcc3651b7e36e422788c8aa0f541c75f94fd021a3bdaa83c3c7088a3b1c79b8f0304d619741b28c30a9fb0f141358b0284df1b8c74694fd04de54162048e50a9fb53f4371550385d22e2aa80c685262553fe1e383cb29ed53f674694fd0dc63a3420584151e9153f66d984071b7d3e5e09583c70792536c18786871f2d53ee05080a329f33aa4a628f1ea9ef0aec15885fd05354cfe1e483cb049a00541e483cb267e093aa7ac2a1298d09be13794a6a9e7208c3ef54f1837e057aa77c3c7079204d418754ed82d251d4a75d293030153a61748cdaa9cf06f40af54e58b5a1cfc35f54e3907a19dc45986a4a9bf14842504e9d878e0f241e5824d049e008474e54d181620a6aa65c0a1018d53161e383cb2987181c05d829a90f721ec45154af80720882a54c5f5084d3a7e43d84e89d3b160c1874e958a9a03b40ea4e8f90da1fca746c3c907963a1e2ea807b04a93a1602385ab07ce21043fa92ac9d031fac3f987ef10861edc4558427018e11cc3094e7d8cb6184a71dc4eb1c1701c42014ddb81464afa6c2c0a30195344e33982fe97c720fc1f346e38dc6344c74346e39d3a3a345f18e3b0b3e1b8c02192ad0fde22ac309865b1d1d344e2098e8e901f069c38d83ba8dc72f8c71d859f1b0a0f1c1de83cb078a382c192832d062a3a1474f8e812952095c11187f110663a5437186e529860da41b28e7d1a2652bca658c65052a376c74e94c50bda203ca6854c3878e0f241e28cf717220e4ca3e816703ea3a6641287d10301344e705832d1d3e3a5437286e317c638ec2cf94a904ae088c3f788ab062a3a041928e851b0a1da43b083bd07960f1413b8e991d3a1d1c6898e8d0e46338c1b486110cba203a74cce0b1d3252a45f183c7079617f415382750536376c025809f004e530c0d384cf02bd530e5f18e3b007e167ca54825704461fcc3db80ca9d2b2f8c71d859f2952095c11187f111661fcc3db8e0b06ba0cb474f8e95062a3a041928e85078e0f2c1e28d11193a1a8c1b283910e4639f474e85fd054e538aa54ce0b065a3a7c74a83151d020c947428be31c76167c1e383cb078a537ca54822329862ff461487f30fe20d943db88b31cfa1a8c2fe82a70722538e14d8ddb013e00fc06554a997c652a471d54e18fe222cc35154df87920f1437083609d0f110c74354dd8d0a1afa74ac6771d2a3a02a6dc3c7079253660a08691061d3a561e383c90ce619d418781411d294e9e05f93a6a9af22ac30b4e8d8be23a3473e4d139d3a3a143b483c70ec20f1474f87470e46344aa6ac22129a71ecc06354cb878e0f14a6554d197c638ec9a987ef11561694309480f8c760b344078756a9873a7474287690ec20f14a618e9ea95f0f1c1e28c85295e52ee1e383cb2975533e02d94cd8b6e49da73fc119020e2bc25f1ce7f06263a041918e8506562f8c1e383c5298a532ea638e7d29930d9464254c7878e0f2c9ec54c59d3e3a143b487730ec219a474e87470cba2fae3918cc897c71da41e38761078a08a41168be325c24ca41548e7d1d3a3a1419583131d3e1d1c740872306ca344a5f1ce7f0652382c6ed82290ed20f1c0ee81e507960f14191832b06263a140e18e9f1d0206ac5dc8be317b20d941738e7d17ce0a848c48e9d0e462faaa61c7470e463102a60c599256d52fe05080ca9d1b0f1c1e585ed0bde0a6c05d8e8ca97b0d94982c5f126091ece3d987ee89bb016426e54b1a96208929a3d347290d52ee0588292a9731fb43d087ef1156167c32e86130ade17aaa5bc67f025e1232a5ac5b309a20fb226ec5b309b952ce95694b18d4a22cc3f854af86ca39f2a56c5b307d952ae33b86a4a953099c73f53258d0a4c92a53c3c907965296037824ca9470efc380889ea87b076c0f1943ca943160c200849e8d1f086c10c82dc893f127c27f468b8d1e1a2aa4fc7010e51508601890db284152760218220a93707dc0d85499a5160b8414482490b29525e10387930c29525635a8c8511ca343c2f18d10a927078429453f981da4fe2a20c1ff01d651042b053618efa4d829ffc1fd011211dc9ff549181de03c4018548f831a1c041b9548d8db60d2aa45c3b1079d52260ff84770ac1521e366816f068151a61c88c8aa8cb03cca32946925b152160b486c509cd20ae411882aa9071fd43f4548185e61a5419b53b187224ec2a3fc56128fa209e4138898a8cb0d341ac93550162086c079820528ca0f3c3ac875d05c2164c96c804900de4c74018858128fe0a640ce8305071151fe06e9354a8cb0d649aa80b101e60e641d593c705321604a32545b88ea516a9c0d38126ad43d638090f4a8fb059c3638340a8f705e427f54798dfe4e82a3bc1fd030551d636286e698f7059c0b48c7aa8e7059ca354195832a070a09fc13f027607c2a38c04f013151be025815ea8db005c00f8098a8d71e049e6c1fd279951a694582db0ca60d641a6931ca8cf0ebc97b5465a63a4b62a31c3c7033207c2a30c19907152d0e5a1846d08f2353a5a1cb5d08d62d0aa2fc7590cdd50060449400a81b0a5c326940ca8bb11ac6a6545b88d2353aa2cc65501fe11929e8c16f27a1515e05894558bfa0a5aa29c47708d22d0aa28d27302211f963f28110a78b4f14089544f8fbe) (ReplayFast.packedGroup 6 0xbe43f58e511d4e4a2413782111d860afc40a84411e150be6137822504b23b0a163c807063207740f283931bce378c6ea81c3008e16ac09492ad0fd61fc43f787f5024622ac19b8d0905fe19cc1638dff29ca1bcc6fd42c7824604a417f86730ae60be494483d31afa09bc10883c707960b1c6ef8df12522184c38d8dfb0de61afc2bc829b013e178c3cd823519ad342609483d307920f2c1e283651bbe344c5ec8d0917bd344e1b28df11bbe04a41e983c907960f141c892911bfe1cfc6808ce31a130bdc5c8c26f04220f1c1e58237046a1fa43cd85ed0cf7027c14d4393900e0c646848e1900863bbc6c5826f066e38c46898f370b4a4ab43f587f10fda4a2409187a1058e3aa474e85790b123b1c35f82590dc2170c6dc42c7906604a413783bd06ca17c46d482ff05f209fc14187210e3a19ec19d82c9058e02a44518b9103aa07d41c94d139ca216b475483651d8e04a413783c70796096415f949d18221fac1ae81231a261afa718ce190e3638c439f8f369c63010c2d292ad0fe21fbc41988ab1b523aa49858e9c9b530d941ca4d09866e34242098ef69a13011c2d592ad0fde22ac3f5812325123a146d48d091c1a394474e8e310bda4adc7084d0986ca342413f827d0ae638fe00782fe9a133424137439386ca20cc1c94da9808e16ac95687f1106636a41b28b9102960e4a6d4c0470b564ab43f788ab1b523a742f685790b12381c72884131f09381e30b871b0d7e1bcc95b8ede9b53104c75a4d09857e38425f1c5f10c2d201e18c8e4b1bb2201c7238e4517c6381c1968e770b4e19dca738d091c7e394474e8e710bda53f2684c32d1cee539c2d38e4706ca36a40978e65078e0f142628d089b530d9433b82ff1032048c93a88bb1b51539e02884ab29cd36a635387231ce249bc2208e5697c739140a28be3066d360617f881f0fd12f8e5f184ab095e399473586f30a1a13aca824cd384de0ef416182c526452e461e383c517212f8e0948e4704de0f1c1e58be31c7e0d946c0867f1cca390415f84c319a53606723812917c638fc1b282ff103249d4937843f1cad2f8e7288e9d1ce217b42d18da8900f0c647258e4529f20f1c1e28325064e381c73b8129008a19dc4038d81118220240aa81a717c60eea6c0c5a7008a0f1c1e286a70e360eec0d381550f8620f41f348078cee169c022838f07a637646c0826f055e0a8c7388e3f1c8217c415f880710820f9a403c12904de0ef43e38807103e02940aa815304fe0bf40c681f502ce1eb43ea81b097c739dc33b85a7008a1c6c3538be31181029610880a500ca004aa7cc325064e381c2598e76a9df04dc0af54e7895a399409b94e6a92b162435f530b8bda185a78cc23f0ae20bf2467cbe310390c66467831306320c5c73b4da9808a0f1c1e283e7108220ec3e388ab02aa185c1c894951a110c6646783131c9636a46ec831929de381ca6d8e65261611247388ea329f10c6618c84491ce10c662c48e9d1c7e17c4a6d8e65095a19d478c8e070632391ca7ec7230d4e22f445588a49e33536c73284ad0cea3c6446086a70e4653e61888e46a9a30afc761533f84523102985cf1911814aa614f94baa54f1fdc1204da9919e36a42d383131c9536a64678317062639da467c8cf0b5616a46d44f9784b23782713c0471c4d3d7e1f38f55a552184a7a4c4ad07cd3d0e0928f969e4b07b40ee811e9e3320fc9504ecd84b23b1a757c6611e493a8e2588675254d3a761e383cb29a1389e6fa8224919f0c544678e9d0826389a74ec8cf008e09bc12e822129b63a742098f789d3b1fcc41f8e8d895e0f9a6facbe30fe5233e137825d0446379c3f587f10fde1fdc45988131bea36b474688cf1e6d3a360248e511d523a34763826f0b86097415f824105e2017c95a4e8d9d8e198c7924df58fd61fdc6f3826f0b86097403082411bea3cdc7288e5f9d520afc7634e51878e0f2c2fe94d09beb1fc445988cf919e36a618b8f3c919f536c795867506220c547818e190962233a6d1c2230dc74b14309426f9b4609bc2cf86e31d1a36a46fa82251ca21fbc76688ab298217c42f78eaf298a3d0a6fac26f0dc6095c13382691be939466d48da304de167c11287ef1156103476a94c10be217bc75a94c51ebd36a672884431b5137b60858f249b531b8c7468da91bd937d6a538da49b531b8c746841308123d226d1cda30dc609bc0238e8d1b5237b678c840d1e4936a6371826f007e3a342238ded081a37d26d1c6e304de167c7468da3294e095c1118da91b673b342068ed49b4709bc01c86e31d1a368a6d4c26f007e011c3f788ab1b6611146d48dfe9b6709bc2cf8f37256e17c42f794f89b47368c6d94e518dc63a347aa840d1f0936fea6982249b5353042f885ef1be1368e208840d1b7d09be1378da91b4537c66ef94c51be136e632e85ea9b5309b43714da38dc63a34728840d1cbd09be13786e31d1a529c6d18e510822366a6d1c3c707961b8c1e4824f0b02093400f829b294e4cfc6d48da31b7203747518eb5021a53f26dcc3c707961b8c1e4824f0b02093400f829b294e368c0f681dd1d4604649854dab900a1edca5f4da9aa0e1b8c99f83cb07920f1c1278581049a007c14d8e9d294e3a340f681dd02325424155950b1b6636b46d48dab087236e2a85d30b08863b1a985c3c504d653f4985810d1be9))) (q (q (ReplayFast.packedGroup 6 0xbfa3a1ce2b090e1d0c7d384431c9e0cd47a0476d821650623a1ce75066a3eb2243ce2b0ee21d7c30486690eda121c25584d909b63ddc7768f410cba3a52243cec31e6a1d0c243865d1dda0cd472147438bde166476e92b7115e1edc6f1810b1ef9121e30480bf0aa615442438e7b0e860aec6568cb7090232f2243c487066a3bb2243c5ef01460f5c2cc854f0aa6154495b88a7115e22ac42187b71b7210a46f180cb0216069c2a1871b153a2a3c6ab8485090e0fdc95c87a30b76017c9758f4c953b16642a9848109062a7495c85c30b820cd47504f359cb60cd47bb476d8ee21d7c30486691c563b0c79a876d1ece3b4c32e8ed3017e07bc2a981df0aa23d8c08f810b169d1db62cc8ec31eaa1db402c86091d86533495f476d8bde028c1eb86950ee21d7c30486690b32154c3b68f2f29ce3b2c33a865d256e229c421889b08522a3c2408a9c9eab17bc051854f0aa2210441d87b92a1d3cd671584cf1e6a17bc7b64f359c56136425585991d863cd47b38ed31e460f6432e8f5525fd3cd671584cf09b212ac79a8e950cb6197476c551587ae1fac3f9883f07ce3cbc7a094e70cea226aa89c8a72a17210c6dc52bf8b321dc43af8e630cce4ac495f950b114e210c6dc844f1f0a3952a88c54f0aa21fcc3f787b72a1f22ac06586172a1b069c38d854296a73c5c7b64b4f96962d4c2408b4ea57f028c2cc92b127fa4afaa85c5990a9e154c6de8dc51b86028c2f7865b2562229c45788430f6e36e42148de308e2357c2408d6a8e8706fc2a7855109b61d0aa83c0cb297e027c0518eb32a0b17f414c4fa7882e10242098f4d1f0a370a761c4c51d851db63af854f0aa61db47d385090ded38f62e185c11c7a101472a4fa787ce12ac98f8f499e6a3e9c7a48f929c433874a828e211f0a105c6cc550588123872715ce2b081a38847c284191b313ea625d8fa89ea7372c7c28f53081a3e0aa7ec4d31e2d53e63e4818287ef121c1fb879aa9cf154c2aa85c30b823a2674484051e39535e1948e4e9d37154c2aa8e9b080a3d4aa68c04b1ebb09c477b4ea18aa6155475084051eb93b362a985511d9952760389310a7e7153c2a9850ea73b01649cac5af24ed4cbe2fe8632a567167c959531b8cea3c2c94f530b8a9e154c26585088f4b21ac3d252bba9ae22f293fc4bf1d8549d60b481fd0efa4d349ab517980e24baa7d4c4a3263600642bd92769f2f1bcc98f4f858aa6155475347a78f4e20f27afc4bb07d93cc62a885551e3302ec30384348e871d0c2a14f178a9e154c2844f15864a1d1a788c5530aa215541fe83ff0b02007c21a4f0ba2f21a9a167c0ed059d3c063b8875f0cdd372e6e584191f053bde03780989d9b04dc2544ec38aa6154475a4ebd8d0a4c6a75ac137094537766f784051bb93a9e03883fe9d3b154c2aa84091bde105c1ff80711b293a562f785a31ebd3a062a3869f0aba4cbc3734e77874a4c52263c4c707d939960eb939c9cbf0d8c14c4e518216031a33ec67d0cfe0dca723d3531c8b028c2f78e809c6b05543e187b490db21943df481d90da2072718c7f526a5388e95d8e7c9c2f06ac94f4e1582164002706c1ab25324ab2703d3f30449031603f80c49c0704240664df5857a379615a82bb07420a6a6f1c0a3018d377e2888dd50f1a1dd20cdc19b0a51375628886d30a1136e605185ef084d36a675181ab1182202494f4d7d8686094a689c70d0e8d1e7e427879e9a1319d4095820f112e1fac3f888651166334e24686a509c21b8428649ed8d721d1a05cc0b901760e2a407c6dd28f51fa605185ef24fe109a3a2c03f00723eda2b6c12f05fe15b4956463784b208921c9c2ff110e0db61c886a6858f0afc76f41c1900e0b1c0e084ab1d090b1e0e084ab100e0c641378eef1bce3864163833b067a203c68487e91e6e1d1402183191dde04a46f383931d524ab43f9880902aa054c0fa87ef10261fc445987eb024617c41c78d8b04de08441de83cb078a19dc17f86a706da0dbc38f81b11d8e334c4f687d504b218dc17747e9825209bc15783271e7a19dc76687e89a1316a43a2480f866e133479842c784de3b34094804319ae3cf411081290fd6048c17e867f09863caa0e0c2c70382203c70c4cd78b5219dc11287f985fa15b609187ea847f335c3f582250ada15a417e87f9047d335e3fb81231e31203e4038de7101e1d1413783931d52084444b87eb2512205421f8f1e901f09bc6f383931cbd1fa602185a9101e08923a2c3271e7907061638807063207046ea87450b56011c1378df51f2e08923a2c4b3064e380a0e0ce850382385425983271e0118469ca822483833a1466b826f04ba170c0e086110b56011c1e9826f042219dc11287eb113617d421f8e228c230c9c71a41c189660704137825d0b56011c11287ef11561fac3fb92890fea0f4c3f48327078a0f1c1dd871b0e8a3ea42f886110cba3ba23f4c26f0b86084415783271f523ba42f882bf0fd209fc17b823e99af0e4c70684b3064e3af2407c3c7078a1fcc3f888091166055440786a687270a8ca5d42f98b56011c95642c7900e0b1c7818de5008e16ac17c87f3107e0e4c78a88b507263c5402385ab1c2e0be43f788ab095e12cc7888f170d0a335c7538e9d0bda15e47034cd7808e16ac17c87eb251209bc108843f1e16534440a46139d2a228a1c9c0470b56) (ReplayFast.packedGroup 6 0x3c610080f103e13a2e74e84111d3a3a2c206901e9d3b3a747504ea584e6026a750ce8b20353a7620b841924353a6e204841322813a5e204841324893a4e2e182409d17104c20490269b4b09bc12d82591b493a262aa80f503e1252ea3d8179097a13f24a4c949129616526b6c5470a9635b2741c3b325ed39ee32685949ceb1d943fe4e6f85d203a423d94510abd39a607584730c72115a731c0b10531397e3c286f69ca3081c08f4e4381ea08149c54e3d831e383a719c8cd1c4750242ad4e2183f206ba707c1f9036137763c094749b6f19dc17e48738f0207f443994849b4321942464d8d85d6044a6c1c0432532089265ec009081a3a4a5a9c27301312a3e107889725de2052372c1c30e8e150a2b8c4ab299d00262b8800909963a6a004c0091b42105c2dec5530aaa3a222b8cf171d3513961ff801524ed13569a384e480133e147a68f8509aa00241958e5480133e142b88f091d9e1b942c0859f0012099c65e8223151e1fbc7a388ab25623d5c7d384471e3915c619384d480133e1426a86e50b06167c0048571008638342558ebd1b6e12bc6c68f1c8ae3154c2a88125025612a46db44d58dca161475084d51f0a15c226ac5530aa219d433b8db725ca13522b8cd831caa083c745806f1d42166c37285870b0a160c2c084050ae237740038e2b0b7a32f40258ecd151e36dc7a383d9113617d475880b10062049409a8b5309a937766c18e551d42010c745859b1d9e099c11287f111663a6c2b493f31e3a1b8425986a48ae33a2c2cd87eb117615c402182250ad23c7425985e90d49375e02680988dcb1b946ee84d4996f12c43524b539e623d1c1eb82f3042a02c45a982a30246085444d82ff0bda397a5a9c0b11e623d1c1eb876703ce0e2411187eb113617b42f78299054e3d5a372d1791d1632dc3728d831ca91b962b88e8b04e201bc2a985510b3e010c7678267044a1fac0918e210ce619fc6db84a9003202622dfcc5708d2311a2dec2671d9d15c674594d11c5513562a985551bad10162e085c30b763a6c26a94e71b4e3a2c2b48da1080a53f47154569809e3d72202c5c10b86383c7508e9b09aa539c20285bf0b7a15a42b885530a8a154401b8e2316a64b043f587f30fe2219440488b30dca3ea46db46e5825612c42468153091e1a9435381690dca1bfc9e94e238b86170426a94e71d36132c26a94cf29cd383e26a94e70b82170c6c6ce9b09a23e5a26ac5c10b8613546c684ab096612bc7508ebd1b6d36362e085c31d36363475086f31c1d388619c83431dea384e09482fc9c1f17042e193f31d35363626a80450b82170c2dd85530aaa383c5a9841707fa36846c1ce8b04e6013477b44058aa615546c684051b0513562e085c31d361db47158b5324fe13540238db71d4212b4707c5690ae2176c2ef94b09bbb3e14745827100de35f26ebcef5080a3a0a6dbc5530aaa3a5c2028f4e9b43154c2aa8db7080a36826d3c5530aaa0ff26abc269295d32f62a985551bb932de138931c96a7154c2aa8e3c969f02c414b44d58de6135498f4a9d9d3a37aa547c5510aaa02cc21a476d86521db42228e208f4707bc0ef81208edb001c1948dd68e8717bc44d4487825e19fc6c04007800e121c21b8e2089b7130c75e448780120ca43a18e6e890b1f743ab4009800e121c0048e331e223d5c2048fa129fa3cea004c0091c26136c0038f31090e002410f80bf0ee21d7c33482b5090a3b7493f8ee0890b083c2cf84851e223b3a242c5f10b823b641ec85530aa2196c7118cb7090a32f226dc0071e62002475244879f4e001c21c8ecb001300fc00385510aaa0db43f987b7001217ec21c84351f4e027c7288f2880130db43f788ab0b3e001c79880091c1e38cc2f892b680131dc43af866906da1fcc41f803f0b3e3b0c26d84370011001e7158007007e121c3d1836d0fe61edc3b68f730146031c0858f888edb083c2cf803f06da2a3c3b68b52951f1fcc41f84db9d86136426d84cf1e911e8e7158007090e00fc2cf820f1da63b9c9a9876d8bde028c76195110956136426d9514890f121c2218ec31e0200267d380091e5d121e26d84cf088600fc2cf8ec31e9221043fa8ee106db00fc41b40079c560db402080070886535a004cecb017e07bc0ef8f29023e198c085876c800f1dc43af86690e8600d402080331d86121c0038dc51f0a3d3c2068f7c800f02fc0f781df000e136408f87a31f05001e2cc80410012000c00385531e463b2ca7385ef0cba4adc4538843113610a433a848509063d0426d8d568f4700d4206865b0eda042c6d38f851d9d1db62a98551169d121e73a8f3b09b253321b6ce2b090e0db47d08743899e3c5a1b6ce2b08861d0c78094d71d86166c547876703ce1db4197836d063a0e2454e8e4307ce20e4420883d02461ee445995070f46031a54ec09f2a0a2a723d1c10b1efa3c3c77d86750f45396e09782fe8edb166c7618e691cb612b405183e70eda398a1b6c59b0ee21d9c0f7875f03be079c19782a1079e4a2c1c58a9d1c860f9c1b688410f72031c0858f0e9c873b0c25584ad1e2e3e4a1b6c59b1d860f9c420883d0f7222cc063836d021619d47be4a9d81460284759436d818e032c1b68d0f05d23342547ced31dba390c05184ad07ce20e4420883d02461ee445980cb065e3b1433a831d1d821e8e353812f0722)) (q (ReplayFast.packedGroup 6 0x63438092ff8ef24bbe363816726454bae1ad8c9aa207098488152e58de616e2958c099253301bc036834a817302e49589298a583414c0838fe0a5630d6495852bf8f024ade0fe8560a5630d6c8858cc6a53302e464d5145823a10ec23048a9915245128c5d18b05ce0bac586527f96e60b9c5b2520382ce4f3287fc5790aee43fa8bfd17f1d2946961a28252a3172bec1748bf6a2ff0de49e3517d95f6023456c40b9817235f287ec2070af215dc96b90fca2e700dc7ee516d840e18526bec65d1af9455e05882daa2674d342b0512fa86e2c72894cbfd05ce3192885c5e91811441e0f48118a1ff4b6487ec121214303d432b40b9864602e284dcc6505d22c4a828c7b71bc540661758af0819b1bcc064c4cd0a21000e066800301913fbe18a81c29fcb11c46524fdb96260bac5fe4fb5981a0bac58f4e9581e60b6a6bec663229922a6204913c8e433f8c604471d81e6080409042d98402070a05cc2d90172198c88646af80e2100205cc2d90cc61d943ae86af01721c74604826104d61c842d9874719921c8c7f28569220d1c8633185790b721ae4828841321fd1c7633185771812098413590fd1fb61c847f793a522160af42f894c1114e4a2440a912f0876104c89640b98cc61d943ae85b70b6a1d1c05c8c0922fe332413088a90e46104c8be40b9865216d42db86630af23024130826b0e3a426c8b59173008a12cc9508e95107645b44558313298202e42f8930f22ad1c763b2875d0ee21c746be811d1f6a042c58d471d865216d42db87650ee21d7438e8d7d91aa27561a68c9a8e3b40647e4900f008a12cc21f871c8d5f198c85091330eca1d74604826104d644144ea8d7d0d5e1d1a850c663214244a28b3d30f089542863b2875d0b6a1d1c19485b7181245fc13083631152462c8bd90a125420c4c41c9167024645e633b812905fd22a62bc88a8a25316dc2099202a24f1954750510d86b2326a828c75d22fe0c5c95b4fef8af215dc8934fe38bc6302a72ec313071135f62bc85771fc601bc9d28d7d05aa4adc894910f06ca322c2f28c8c93ab15e42bb875d1fc601bc9d28d7d05aa4adc894910f253253224e8c201023122a618992b68e4344cc828865d181209ac7ed93a5057a0b5488585f11db21ffca60471d9d2a4042361c1291b6d0b6616c89ed0d8645e432e8fef0af21d74664917f0e4646948a785b308960c5c05c46c39fde095c2cb863513da44348bc865d13aa2744664871d0e461c848d28e5d1cc244042e1843f228e17bca6088a71152226c3d085eb0d86227c46286e6a34b16dc2da8273230b48c420b9032a2ff4ac49198c9aa2f345342db8273245e105c818510d84e209b48a68fe10cba3324391914f0b66409e20b91369fdf44c42db82732402105c80942d985b244343b2875d204e09848c2910122de19742da87471fdd409e2bc87650eba302432e914d0b6e16d42258747204e0c4c05cc76501720e1c1c48297034619542ff512785aa094400f8296a21b15e43b2875d234a09ac93f92bf256e45fc3a385b30b6a112c8a69127261e19748bc910ca57f1d943b8875d068623541898fe0a56f1d941c3838905aa02dc14b51a5981219748419211229a16dc2da8329245e497487884b30356300429f8bb2a2ff15e43ae917f204e49fc94c91a505aa0a5294cc3cf24664ac4175820515e22c441c88b1ea34b469432e8c9aa34b47d48d283652532322a16cc9ed05b21d744f692bf256e1d943ae8c090cba45345fe8313079e075c1c452bfa04e4ade1309185220245bc32e85b51fdf3324391918693db1d943ae89ec85b315e42bb82d904a2195c9d2807300f6118421d8e8a85b315dc3b287710eba0b5416c8fef070e0e2ca3083431afa075c05788d5002a04840714fef8eba409c1358fef00a601247f04fefa2fe1d7416a902704d61d943b88fef24fe4ac432e91a520624a641a688d4a5632f44a348cc8a5331974a6491f4a4ff09ac3b287710eba4844809865d11aa0d4489ac5e9198d3fbe8bf82d501b63fbc89a517f8af615dc1a18d7d00420c3a7f7d3271fde40c4802865d22f30d946455135a64e404a813d027176630246068bfb0cba0e449085027a4662ff2243c3d9090d3eb6258931a9b4716946d1456d8cfe15b27d4c68f28413e8698394989f2f1d94a2f4f938b4a4ac226ac16f09a93a360228e8c9c1b00fc7064e818ef23a026d4c5a11b51380e01a8e029cfb166473e4f8984ce52e27bec47128813dde3be943a9ee707eca004f6d88ee4f3a46ad4a711a93d9e76e89009cdf07fc7374f5d807e08927aac0430449385e01e8e169e9f01041f34f4d8b464a427a4c59925613d1e23593768abb151c2ae494b8dba252a263c5b3098d1d160238744893f1b5424f4f358722523a78bc1f927c13c461e992fe902b084c40a4897841e225a787c2a728ad132626493249e1303d49844f0186b20eea77dc1d703c6047a77ac5c10b8645fa776c40d082644d2773c40d22853b7617289869db302842f88280818b0f5c05180c50f353b4e9e382929d9f1b74a1c4ecd8f363b163f582209d87080ca45433f8d8e0cfa760c561287e115a75ec66b088e0472759c04f01293ac604694769a9700840b994a096832d04758846d08f2352a758cb41167e11ac5ac45ff8bfe10d25a0c47708ea11a45a04ea18b9a100274ec07503e1) (q (ReplayFast.packedGroup 6 0x63c22a8b81083a126c29441778a0605daabfc7650ed612543568692938f0f841ee89c7101e26caabbd577090939761918e5c82ef125427d84f702ee1002abec3e107ba13daabdc21d07c21a442ca5579817e112aabbc359225d14662a387650c6a2dec5ba8ad916fe0f040b786c703fe03ac2b08f7d1122223420e8877113e1eb42738519030e11fc2948b80aaeb24dc49c8594aae727644ed8594aadb27344e78594a25f192c897956d193555c60248098aadb179cab653d18d9a05bc3b2876b10ee208c9e8556f83fa551ca978890a69b07f40a5934d242955b65fe912fa8ca44baab5c4950a2144be325910b06b644ba885c5e3221555a610d82191d29440e1339102a7a3139c9e8847f05e61a4a897d12f198d559e34f8726aacb11a46484e9f87e205bc74f5537aa6e301a578caf11765558e2348b14aac32c5c1728c00a71f4e3c606487d90fa156a274c4fd09d213daaafc0b5052d5576916955b88124902aacc52903c213fa9d7c1671d6130be0fe81672a85215e0b7885698431c9c5ded3af035d1ea61e18c4518b215343bc93f7069a0e645de8c210f5230baa08d411293d555e38088a090af0fc436688568927143c249851082330a5c05a8118aaab059caa9c77d2799554637e82371b01360e0958d82aa9f12ec27f52239d2e1034911530384661c04981554d869a2fe2249c493101d4d3e9d2934e8f5303b40fa87a8a203099c1309100aa97301c600874f83fa3a0434f874f1eed020eaa28082a9d753ac3735549882251caaa3c7810ac15516311866aaa874d342ad554196262ff41728c64aa7f05e41a5553d869a2c3aa9dd52f031a1f7a9fbc3ad27ed54e61339096aa6f2c641728c6a978b2b641728b72963b302c58e82e518dd2bc657882e5178954d6133914ea71f2c7c1728c7081074e3c0418b84aa670d6493f553182de139a8abd157278d54be0b387cd04d6060aa95c08728e54cde9e49472a1ff4cdc2b04e0f88f611bc58a4c8b83fa07ec582487d8fae383a041c87d06b221f404192fd21fe4e3c31a918b0caa0d6c58d8cc7194a07ec2a680eb1915020e43e835921fe4e3c04185b12316026c32a8b412a5230229c7c87d271e43fc2f1835b225d51067dc841720e543fe041887d271e08142bc857728ca195c07a90ff2882012422080992a4701c423054358cc651ca9c7c35910f94c0e1e086cd286a521a961c1672a2143f6100938e90af215c22b487d90fa326a84dd2c3030521f6a91887d2136195498190fd00fa020c2d6875d0ed612141ab86f70a0a2de46488c75038e325243ed303010615e42bb952b0cae21e6079952c89d305cc25341c782ce0fc436684e910f221f442c87d31e8e071c0c1552d88923942a95c20701ea112408f5303a1fa01f498155259d2e48c274dce9b226d4c0e64c8b790f0611d42f18c9d06ae480c63a5145860239da87ed3031fb643f4a929303187a451432a8d1f010634cc23485b12a5309ac1338fe0aa4f059c19f5525a606548e2f38bfcaa431e04a8e551f8d8a13a2a8ec1fd28fd546e0b38180a91f523c3e45303810616bc8a285b104ea091c32a8ea11d15499e9819266a28b44a48a29519a136326a894d1291935409e8138fe0a28b15e42bb8657010616c48a24d1d88d63472a8bc37f03e154560c69427a84e0602a1bc6bd286d543e07a950eaa231e0c23a93ccaa1f02bc0598e8926ee1182a83c46f28e5539e1028c98a803172c1fc42ed8fde204c176514584ea15dca0080f5228a3a2a949c18325261b9aa6bc5ef1b45532623a8b18a54f4a9c3f554b980420252a4cc35d1939020e0418359293152c623b87812941102e2059030a48740c42089242a95f1a7c64f440ba45e102c92154a183fe49ce2b09273021d526664d808310230d74242c5e3193902e623c846b1629020e0418485102202e23a5c7c90e96523e410834090230814a2047ed90221fb411240b98172099c5fe548b8d36226aa3dc03f0f66532a3ecc03f00061ece3d98224890b02e41338083017e2ff406d8bb30eba08141e7838f181218d4a33835b069a0e646068b6518162fe45fd877b03ea059c36383c1031a1c042428c0721fa01f43ec81b0890b151c2428e0e810702e413380829f6b072c0d7418b875a48ca041c5970106062c7da50198a7a30027dacfdb06b60d341cc83af1812462c32a863520322bec5ff8fb517f62d946058bf903ee1534075877b077e1ea60c6870125dd062e2cb8083075a3f6a041d18b0caa3f6c3ae92fd246630245d9835b069a083c57d8bff131251ec6038b650446302c5fc80eb0f061fcc1e0816728e62384041807f0312062c3d4547b95f611cc5ff546989663a1280cd0191765462e8c58c0916360b946364fdb9fb6326aa30c40101f60b6a893d3d300f6449a850d2f92141517e288850f097213faa2bc19d24d15146225852d017610d2a20c5790aee4d54850d0a1023d50ee1ae8510a87301a47494ee79dce452aa1bc3e90b71508603684fea83314444a5850ea80301ec1a78254a7e7068c1c653d380f609427eac2611fa94f3e68f84691a65469603b91a4a2af03dc8ab538b8d8e3a02933d26720414dde03c84f108054d1e32e925ca64f1974917531b8cc64c6a992c65d24b14c7e29e8510a637197487853098a12129c27f4c8b87320ebc1d6834d191633245e88c7f077e) (ReplayFast.packedGroup 6 0x11a442b46fba44654921d1c1ff08e215820c5c18b0a6a0e8c5bc818b0a76062c97e83a316fa1bec5c2864916f615345c3910d010618d45b0834d075e55845ba8b8916ee1b1c3bc869f2b110e8e0c5853507461f7c64e48c58faa21fc45b47df87461bec66393f70df60e8c6638caf221a31bc3248ca701da15341e1808317a607d40a5834d2ac232043ef8c8c8747062c29d818b0a6a0e8c29c818a87470e8c5e5910d0746062c46289cf040e2c3c49c814b192524e664f8c930ef207d449c4b0fa21a273c0fa864701061dac4db834f193e4d3c3bc8c930d3e26ec99883030696052ca7681791929273e0fa9541069e327c3bc8c93029624e634f847f18e9231637d8c9a87470e8c29a818a83131b1c0b383c30ef207d441087ad113e51f419f81892aa11ea675084fe8747062c29c818b0746191c32492fd071e4434041863506b20d34ab08327064a0c8c12787a9179a2f545e78bc7179215343bc869f0d8e1c04a5195868f5307d43d48c71195232c46418c8f07861534076814b0fbf059ca8a47a983ea1de43d4869f029611fc587954c8f5307d46348ca118f2321c60083c30a9a2c5223fc1670d8e53aa1d1c18b0a721bec0c592fd195a0d646048bd10296332434f8327064a0c8ca9c418b83162de40c58c9d031632641d185410746062c37d8083136e11fa28cd2df045e013408e447f8f02326c4dd93310d5614f45e587650eba324c0a58fb5071e560a1d1c18b193211fc1d1818b0df6020c64d878103fa1f7c586447f8746062c37d8c9b01061e040fe87650ed626dc4dd933106061ab49ab957f0d26224464a847f10ee52121d1c78103161bec88680831936191432487a912720e8c14a8519190631c4654851108d2468c15f951c8a3307f446243a383320e8c28c49398f0207f458e88c599263a043638c748e9f1d3c64947a983160d3c2f48bfc8dfb068414b418b8316519c37e8b8717061e042a3808312721bec5c28937266244345b9875d031608141e7863517120d345ba86c70f520d64ab083112afe2d945bb930316fd1ea65c38b830f02151c5be8e812b0207e446293d116c11bf60c586fd0f52519c66547a98dfa0d3464081671986151c04189db0df6331c4ec9331221a31bc3ae818b040a0f3c31a877d0f5232bc1ac9561062255fc6058c8d260632e23d4c77d269a4fdc5e946fd83161bec88680830dfa33041a6946718fa1924651854d139e27349988c6b0eba08141e78635198a1de458883592ac20c44abf87a919124c0c65a4b8183d20482588c77918fa1b1c31a8cab2b022314a51839919112c3e84b825921451bf63ae818b040a0f3c1c786fb221a020c31a854703fa0d34587864927ee519c1ac956106221bf45888c8317aa31c46548c0d191e0f0458ac16701da54ea588c78103fa151c88680830c6a2c449ab86c711222234a979590962319245e38c6118ee31cc58883c301da0634abf8c7b11c11bf63c086fd162a2c76a998bd4962b1b1c1e0878103fa151caa5874f2a5e555c6434b11936626c49984b0f8f0207f463f8359181254bc586c89126ad2bc60f4811e8c8355ac27e418b831632745bc818b1626062c64c81fd0df618d464d8649192203ac2389547111a214c22b86412a9231d23efc823136e26ec63a933102ce2e0419f8c9505e655fa320d10d069e55020c5d10d03160d6458e418ba21a062c1ac9536839b125427d418b8eba062ca3f910d039a0d6457881fd0a8e4434041918b0c920d34ab08641161a2c3c5888b15280e0f0c0b3818d01da1f7a320c083221a462cab086fb0eca1d745e28edd0c824cc49c786ad075e560e3128746aac31d741cc85192a7b075c1e7540795f654bc58746418f0207f49ab8891280e2fec1c88640a80f0b94a978c608c8326145fd89890c813b764d782e513152f1676e89ac8a3319143b2838907160874183829700564cc20e6c7810a8e1bec8868083170a2b645b9893712722d845e2864903fe03a4998835316f611c428c8495280e0f0c31a876b10a64f0c0e683ef0f5a058427f547f8eba062c1ac947eaa67320c6588167269951fe8868b1d15e254dc3c081f9178a51fc90a814b030a4d3444781cb02ce1c240d681072a7951feab08c68978b2f145b246fb8df62de488686fb2a6551d61ae91289b03162c32b46fba21a360432c912906ba1bea9a5d34b26ad36061ad86fa937307f474046fd98fa31e43a78c828df7560ca3a8c9d18ea1bec64c853b28ea3274ac18c750df632645e586fd0a72327a37ec6fb19321b1c0b3853503ea1dfc649869f029653aa37dc6fb193e1bf42a08bca8dfb1dfc0b3934d19261bec29e8c9e8df707f42a386c702ce0f043bf910d0c6a11d4aa3913328fe224444682111046231ca51889f067e319437386fb0dfa04a411b869d13723602a3ad10d0bc60d64a3a5591a9462feaac7c5f70c6556360cc83a32b170c041c44fb583ea4d5c448888f0f9a1c247da8180ab13528c38083912b0f234439355858a964dcc37f88dd91022372ac1d10d069e19641a69128a8eb31bc1738c0a9e8f03b47a34e7b8ca239ea897c307071144363259475221a44baac0c7790d3e1b9a0bfc14b0ab64d2c0bf55778ee61dc4098815ea8eb44bc1ae9576a7a31d7431a839d076a2ddca518b889703231c9e8869528e9126e1958746839b1d9431a81cd030e))))) (q (q (q (ReplayFast.packedGroup 6 0x4f6a52cc1cb166e1f3e0e58cfe83131f3c0bb8229057618c43e78ccd03964bf49119093165a05dc11493370bc60ac413b8cdf27a2296452e80e9277e1de436387650c6a3dcc2f087c90fa2208441488cb2a4e4f6c37382f30cee343c0c483890a92068c6985337a66e072c66692fd166d4cde0e58ccd25fa33fe2f19222999b05dc114835902ee072c911904921262cb4654866319fe2cda5cec6ab066d2cb66668b2c8f9f05dc472817701c20d640e58b9d2802072c5ce9049266e1f3c99d909308f24efc1a78ccd02ce1b1c08681fb03061f4446595810a6a34923e7c17701c22e740e587cf28030d6429c9048a71f53a4692534583ea2bca3e7c1cb266e4d1405f835921260d3c66681fb01123dcc2f187cf24e2043c0748cdea68b0d6499dc1cb173a4cdc8249093069e14d499d533786b2488a5cec17711ca0d645ce53258c5a16525cec17703962e748499303069e33fe2ab8229199a32a4086847b264932a63c093372a3902be3b98771015e4d1412a4bc783fa156c5e39542973b0d645ce938f069e05dc1ac81cb2446298c5308ca90c92514c0448d3d2aaa33fa9c7c1cb06b22ce2654c7651952189c9c79330a7e705042534ccd999a33f29e8cbe7279b0ba45ec53bf9a760ba4671538f877227b29bac06928014d3e0248094999b0ba4666534d8efa3b0299dcb2d16762ccc5c48af2a67314d428653178efe2cda981c5e3166d4b263c0808908ee3db40e894a0951f0afc5475049966a4124699522396724c5c69c50939736540c570504985d233727f7c5ef25713ed629684a909bd3a061d083369cb70acc1e780b103ae3b726a7c5e3165134d611482749a3319dc72d4d07899e070a644c3b702ae070a5fac7650ed6556243ec18d10f9072e0e581770c522fd2641d093007e41225fac66b0395195e1ef83db0895072e0e58bf503960d6432b4bf586b22e6a32bc5e31739072e69a853b069e34d40bb8e810396037487a8c8917ea0d6432b83b90a6a3ed25facc8300fa1d945fa8cf31a0e353c0fa83c302ce15340768d19289e052c29a8d629a33061c0c68d1907420e24981838a9913178c64446578bee037487a86571906081c7f7922299130d645f481cb0bee34d40bb8e8106b2037487a86571906081c03e8c892672488a644c1f5071e0e8429a8d270a56052c6449374a44708a4048808f0eca0ac491192c926060e2299ccd3503963fbe0f4952c9a6b0d647f78e811a6a01f41a79325a05233f4699816703fa4d2ca3b4fef86b234e469ac177045234d41db80d9056208043b28fef15e2488a7f7c1991fde0e2269ac5e31a694c0e10e828b060a49a269ac3591d0201f469a8d810f060d3c9ab88910f9a51dc0b38cfe83970d640bb918903964b7e114926b876e0aea920c28b0179488e3b98771198a34dc99d510d8342515a87ac207270d072e0e5918902ee08a415a82bb074233140778e509a6f02dc66241cb9a6e072c8c4817704520ad415d83a1198a03bc1dc8e8100fa18d408f81f3173643d41a78cfca1eb40a43638167030634cc6878d3b0f92151ca5141cb82ee462411482bb07420ee41c782b504ee3a0403e81ca9a6f05dc1149189056a0aec1d094c308963a7c2658510839734d46c08b9d1a721e0ca8884751a7a34440e590f50ac134361ee910c97cb2f9468683911a6d462606e8176a303197490851758cc61974818510d87be320c883c0f508c140a63c08d329f6b34ec5f38cfd1712349276ec76505460e246624b7586122dd2057c077015d3ac624b84fa997332e420c840d20513a7e33193249d03323c0bb4d8183f207f45b14cc58c020a6a65cd02f0822490265ad02f082e48b21fec5cd07f932c60ec9106995f34ec5f383911a1d32ae03d8ea099530ee43559188970307645c04ca78b864602650cb9903ea2f9264ac21b042e0ad2647c0dd0239323615b8389053532260c7818d1a2d12663b2876b0b1e1a4c24c8030990716146c040af8ee61d943b8875d190502b63b98771015e02b40f8407580ea1002643c5e91879320e98c8254990311a45234c7d83ae503a63dc02702bd31e624a850e98ef086c10e8a5127e6289a639c14b0efa3ed2578c1d915e131a6935949e97ab1f247b94bd1831e23825e7c07d03052f363009414978f223c0e5870903592f1600f80fb278d2e263bc81f502962e0e34f847e96ff07d49df46418c8213fa5bdc0990092047a5bbc05301392dd60ec81d70eca1dac349832d02852d862c8858f06120c1ca198030963b1aac58ac7650eba11243a34b1182964ce23a5c21b04320874a2646458ed605e426a880f07ba4c1c10c821d0695135632786530ed60f84abd930704320d2a0c5d57b09fd05de0bb835d031505de58a86470c9219140c5910d01061dac58e874b09aa2c4464c835502ed2c46283949682ef328c635956d180e31f40bb8233196a521c3668e9f104913563a58b1d162a191c324818b221a020c5888c931932525c10385050de64d3c64a83fd10ae0fb437d8b6117fa31946488c7507e208cc26a84ad22e91d2e0c5874b06b62de23a5cb150c9244345b08b112aca2ff40468c6518ea059c11993cd0e963ac25b0c35103152c760c5910d06b6550258ad10d03162c44a3a4b0f88d20fc4587856096230d6c0c54b0fa87e4f0a4e7c4772ac524e6011840090af3af474547df81da) (ReplayFast.packedGroup 6 0x1dac1ee807109d60264349801b1cf514de1d7876b23ba464429b850c89ab13548c480ad0396191478ad4670d6205dc18b832709361dac1b092990132006c00e933b290e458a322c4d523121aec35880ad03961434a3386b10d561ae41b081790c8a521c9ad44d5a31251ec26a864f8396462402787650eba02b43a383af0ed60264010806f00da552c72f84cb07da14e4298857b2611135626a80ad0eca1d743a383af039644a48c4947b1b0113568c4947b039646243b2875d015a1d1c1d280f32aee193c1888f15093651b414c93c702ee4f3c9f881cb231201bc18883af09aa081c8b5557780923bdc8ab556b888a0aeaab0caa1156612045495507980e2ffc5fc8c0b16ca541c60440ad8c6202b2aa7d1012a9d45c61309170a397006c0118098815b072c8c480ad02ee475420684132396470caacc07128e151ee0388ea0a347452c8c190812346167c12e947aa2c7447c8b1825d17f9555e88f825d22c502b605685392a5d5446a888c3c815b14e40e59189088602b4318853d0a2214241ad91291b02527427590b7192544e62099138831745bc12e9130815b03cc0568e510315554602595768317462432986550d5e1d943ae81cb28da02b42fb87710ed618c4315853d0a2214241a888d501e64f1c77d8af1031639daa81c5cd08b21abaa43c06f04a1135632986550d5e1d943b8875d11aa46941a894870a22143cabf84d4a3bb4644287516ba5f2094289ccf9b04ba44e2896d16b04ba44b285bd503216e4772117c5b1045d02b629c80acaa9f446c12e9160a2ff444c12e915c815b03748c4946703964ca4024809900de54bc03680ad225201c42238d80815b462408b80ad0ee604543b881f10092072c9a4915722fe0dfc19b81b3099e55da78ac7650eba0cb478a554ba6b60d82aa4c7b92a8722c42b5535b86a21d943ae876b26b60d2c1888746aa770c4c1a552e9840e4ba29add53b06c1093e2e7824e99f705a467d4fe78bea4d6c40a4fd59faa3f9aa9dc3170695126e3b2875d0646126aa9ccbf9180e2d94a398c0aaa6f059c0fc814b2a85358e2f485e71ac554ce0bb8ff6aa5f1aec3588510a95302aca545189a3120472a96c21b042e0aca7eac26b04ce3f52a92c343066d478e2d491e284a3173c128551d897e53ba965d2cb0b5216ac8e344f589ea14a2803c6750cee401aa8ad1e1096642e287cc051098a53ba7f3d0f91fce3f6287cc26904c643e2a81d1dd096212cc8e04fe784d209747f354ed8cea1a9a89cd139211e12c489f54e98902052c8765189a312535622291baa94334cc1738cdca90f0d84407850ea37746eca42cffb263f105c8df51bb882610647fa4ff7a3763fdc2048ff4a377104420b91baa53b1ae494e49ed8eca1d743a389ed253b1aac998519186c20c44a9f4bcd8d62397a115c22b201e104c809422b8832105c90041cb8396521c98f817729aa14f4a508257020247545e6822b07da4a725e6d06323be447c2d2803f26a65214722919123a2086c98783df179a0e9499d54d5823a52860e59487263e05dc8ea844525393ff68ea8ffd082a470aa43c0dd19994fce2f793968d231a449f9548581425352a3fc0431f95514e2d28224a7e3477c8c891e120c6472c88f90b9235e166410985f1007a0f542e093f125594cee3b2875d0e8e27b499d53cf8d7216e2762c4ad1d093606a2991bf0812472243ec1f910f934761d2838a99431444aa7850e963b36046504b15831e3882320d3cf08ea34720e5c1cb0caa194c58e86af0c6214e43b5835d02ee19041ed8b1515e22d86a2f944e962b14e40e58655163a0d7431881770c82194c35780f316c21aec58a4b6187b61444a274b1580562c541d28271278d190658e863106ba05dc0e586550ca61abcab482bd0c5614e412b876b260e1aac5b08af10c82143c83191cb04e209cc8b1911f287200fc3fb8ec496c3024407995690ee61d943b8876b01a2045c9348b61027e1a4a58ec1cb01e655a43158631023a111c0688b1d19570f747454b1d8caa4c1c58e83a5278e32ac745544fa39610248e141cb83961124139811c8397112408e808f289e3a841ae81cb263e51d68ea840d23954c7e1ae8539263d513e22485f70c621894686862b289e0a5429c825702020d740e5931f28bb418c88f919128b7167ca3d5457a3aa4a7620991c299af04a466b50b7a53a42daa29c40d082646eaa27c3a50dfa513c10e8e7aa89f0e9418386fc8ccb1e0c332544d83ea502a37ed3330dfa4c52a1fc4cf0a2150ce06e844aa82b144424b850ea81f1c040c68bbd977a1ca2a03c0dd1ca150061878336a7a30a141d082b2a6771aac9834b239e2e2c8c9ed5337a8b651746bc530381ba0aea69bc7730ee2180414d8d37016a07c267fc69f26c133361148ca987720aea0c4c18902ee18a4335818897ab18a464a4189831215040c4853b02ee06240e5875d1d864124911909317aa178c65493bf03f633341a78b2c999b1e0431a93570d8e1e042a3888d2946343a654c17703120edc11481cb0eba3b0c849922317aa07ec3b281992b1a0e2459682f302ce32a4a93810d288d2f563ae81cb031205dc76192230eba3b0c9814a598ef24d5a0c4c34f03111f3e5798391166106261ac81cb02ee06249119093165a29641d083b927a24efc3e78cdf1a1e2f54410882928fa0afc9ed4c6998d2)) (q (ReplayFast.packedGroup 6 0x214472688638fea514a42fc45f0ffa13ac1fd81e30e1e14a2424cbf508bd1eae5a384791ab51c3e38787130b2916de32487fc88fb12ac288442b81ea11920c8c4f108b607c209dc0f52619016e00b8c7a800b0014684842b0826016c6f48e370826196c2a685470846212420c885f1b5e11f403880492569016e0028d090f5606442158413083236bc038805b0022393202dc413083236bc02d8e1b099e381409d405b882610646d7805b00e2196c2a68547112e1fcc43192b508f9016e209865b0a9a151c0258e1b112e1fcc4318e7908f900163d5842b0322166c00284cb07da111493b84370066016402d85b7083236ec6cb8d9d1c8a225a684c7ab0826001420684191e3636d426583ec8f57104c79987ab085600140c884191b923e441f6843709563dac244928308451eae2098f33000a10646e484c107d910ae21587ab08263ce23d5c4490f552d4e3fe80f5012904ee09d8f2c90db014c07147ab885610f42098de91e42218442887f5083236bc2068f1b012e1eaa433c40d1e351f9e20c8dae8f5721b4726442b888610aa2dbc4191b2510ae2228e010856218421b8f70885716dc7cf80050322213443584891f2a12ec21545df80aa49da2dbc005095610ae1f684191b990fae0f084fa833f15342a480ab0bea10aa09dc0711b1638ec27585831d4e1284989819f003204ec04a8509040e3a2204bc071002301345a940058322219c00285b70b5e39cc22284371c023dc443088510fea0db477240058b6e165c2a4854b081a106432d84371ca619d41f583e9000a36ec72c8f451ed601c42228df3007e342404b8e2510d652742488257012a0494080815f034e1f62002c67507b215242a585ef084639b4428884d0f561c8c3fa886b091212442588011000a04943f385df28a63924a788e089ca716dc2bb8e531cce3b242118843114e3e4a764cdbb1ed638ec7a24e6d8bde108c93e860e9ccf3d942118843114e3d22729cd9d1ca639b471d8e669cfb00840af486d86da3b22433c867032121862a6854910c112262a4854b0cea1222433c4130aee15242a5840d08323c6c6d78f3300e2382c2758f2d0cea219c04d809504ae00cc025804d1c36393425884891d1e0882433c40d1e3610646d78f330aee382c2758f2d0cea1abc03893770a9a151c08080f510da3b243318e7d10ce217c23e4e7d8a92152c2488489024a04ac255946f1c3521b633a8d8b0afe15f42a485450a96069c10081f1280600cc0258e1b09621224436929e9cf3042c7644e37887e3c82702c04b0cea15242a5803f26a61fac3f988650f6e122424884ab001e049495280ca916b15242a584ad0cea22d49b48488884715342a485ef084521860518424832306442098f3e832321840c84dd1899649da430c861088a3812430ceeb1c6e013c2218fab0a9a15242a5803d1ba249dca6685770b2e39e4206865b1eb63e940388e0b09d63e64095809710d612442b98e7d086e229ca858f74812f15342a387f110c2089423e82570202025a6e8ceeb1c6e569443084431f5615342a38dd0ab4b12ac435848b09823e62245c5490a9604ac2454eeb9dd6104c79f805924ee134c7d24eebab4a3dd42098f3f0a9a15242d78fab0bde108c42188a726763baaad2c413086e3cfaad1c13700613746ad18dd108f9568e3308eea9ba3042c775419188323742054d28901520a0c0c8879a85fb19fc17e4fe78542515231bc5ab0c6d084e1098fe6ab3f01ecacf55a18f2a4d42acfc5d50801555e8819556ab3b1b6427e544986f6512207bc64b0c3203dc16e54b38b5252caacdc2dd251603ec12947ed8d1a1a243ba46d58daa1dd434684fe81ef03dc14c42ef8fda0bbaaccc6830d021dd2acbc677025e36dc40e848cab2b1bfc392559382ae056c86d55918da21b3c2ca53258c3e4c92ac6c38f25f956263c9866eaa3f05a4a8f544b83f6512aac3c6d309f955eeabd8c3ca71f4e3c59955838ba21dd2abfc7971d8555ee60982e916050ff6a0d82e10caa0ff2abbc68f0062436c03782e0aa97086417155158036008c04b52978086089494b8150a92b16b4a4a8632a94354548e149398b0e24e2a10c58300e94fe62bb85810c654fc604b806b00e211929e9cc510bc6313a62ac5e30bce3152644c1db03c6036416c8c8902b652429e1c5f90c654d6e8dc91b4859f0b3c9fc885b10194d163c786149d9b083c12d80611d994cee2f794c0a6130eac97e50e1a1b2102487041cb87ba072a88bd11b081a445a614cbb918820e4461451dd85aa521a8c4c7830efa34ea8b5d4a118753a8e2d08ea29b5300f46d450f9837a43e268ec70d1a39458e0fd9344839b1b540e650298efe40a2893c6432785352e36a8d4a9e2b16947ae4d0d8baa4f4a24fc173093d031601a80c49a1312c468443f787aa0fda0b1c16702c51ae603894208c9f173c893464589fe143a29bc1ab0fb1072e2e68594815b072c33580ac89ab006401080988937013411741cb8c4a02b6056849b03960ee498141cb815a46240e585371e2a1d7426a8537039646240568655290e126c3b28747075e44a48b14537839646248e584d50caa14dc35c86ab1a1a39ea29bd189039614dc027864f00e2026229bc0ad09aa1d943ae87470396195429c9189290e14dc188849b25ca14f40e586550eca1d743a383af225246242848d810eca) (q (ReplayFast.packedGroup 6 0x1dd21bec14d010a00142a4854706fa35620f5c6bd0b2906460a6854b0a8e02145fa8d54829b14d40a680850a92152c2958d52829b0214002814d099a06420a6c52b029a185429a81d90202021400285490a8a1eac324853903d613a422d86be829b00140a6837d89ae133427e414d810a15241be916d02990df604281918a5615242828d5d1742001434a87550392074c3a68419252505362958b46810b021429c8190810b0644295800509560534370837d0d7e02142a485450a9613dcacc86491ace11e46948b4d1c8632ca27bc5490a960f14694437d810a00142d9857708b2382c0cf4191810a152c2a385491aca053437084ab000a0644a7286830d0a10b429481e32656178c6b54191810a152c2a384f71ade15246b284ab000a1a543a981cf039206442d986711ad610b4299844b17de02fc292838f072234540d181af094a0df2292d429260106460a686e10956001427b80850a96151c6b785491aca1a543a981cf03921d3435f8685085a14cc0d78bef1a2a0e440c88ba889ef15242a3854b010a14c46b244f583460df638b8388829b02140a68d6d0a96151c1ad8d2a829b14ac04285490a9635a4248916d169a02142a4854b08f2359c32486670c5232ca042c4ab000a15242a2808503b607b407a814d06fa13d430a850516aa11e46ba86492b32539433344f5800a15242a2854715562aa45a88d730da611e46b886492b321dd433385ad0bf216541fd819f0872117a22dc6d3000a13ec253801927ae13f21bec5490a8e053404280f506fa2d44255800508f235c4324845b09d316b4333445b83da151400285490a8e03d45a884791ae21924acc86e126fe1afa1bec6e1095600141be845b0b6610dc29c94dd1ab511f620a840f1e35116e0cf837d810a076c30a86e101fa03d40f684ab000a151422e845b09de56643ba94e50e5a1afc2d9844b269e116213cc76309e636720a6c14d010a14c429581ed0a8a0014acc84ab04f21afc288852484f30534216845f010a14c40f68545000a56643a981cf03921d342a386d3259e1dd438983fb07ba14ac34a853306fa09e20a6c08503d212ac002876b0ca2193422e84ff07c21a14274819e810b02140a6847d092202121becac9129e25e41be8a3889231bcc002445988261f9a0a6c52b02990df61c88191a84a4e320a6c37d010a12ac0028549029a06443fe84610c9a19241ee84590a0a13a42488ab71aea072c23c85ad16aa50cc65f44e98b6649dc00d8594892312ac2a484130832178c6d78bad0aca14ecaa88bf10296386a22cc6490c9a00142a48547155235c40e584790b6616d42d68b510896036c9e7854283230014255814d06fa13d40c8437d8ca20fec2324191832211640cfc41310cd0646274808508ca13bc2a283c90eea180c24884ab029a067c00284130aca0644a72872d0cce3ce435f87190cb616d41be8383087e0ae44ea44e9810a12440a6819f0aca021423284ef0a8a104c6c587750c0613c40a684ab000a1524a72872d0cce3ce438c865b28c62eb46ba8bf11a062e246bb4491895602140a68511033f0f7c00285490a8e1414554819f08ca0fec21782798d6616520cfcaa907be1acc73d414d810a00140cf86a90a92001434286870ce615142a584e9156a2ae45d787d12b320f2c1e483c704de53146c78d891b0e13dc6758d051a2e08d40978491029a09e43d247d18a92151c6b985910b1e192422c8d75093e11e45aa8431087e4ba49348c5489d31d340e981c90a921d5400286950a8a13a427b95990c9253ac2f18bac89ef0cb46bf44e9895614442748549172e0d642f48b6c89d3052c00286950eaa15240e481d30e9a1b9c46587d10306512c03e853b15ee10fc974419f810a4a343fe8649000a19cc2a4854709d235c45568ab10a0a35d420984190bc2176c0cf8c5309ee3c82629c673296a36ec27bc5ef27d6108a0cfc0050832104c27b800509d215246ba86850d0e19cc20985e90886314c7788189033d13a600286850d0e19cc32d84130cc6106427b84431de2067e0cf85490a963c847968de9025e12449418860833f15242a584e9088e3c847968eab025e1244941819e89ef3ce4a5a8dcc89d33c3c7724085800a15342a4854b010a364c3b5864d0caa13a433986870d0a13dc27d845903c23dac7c88eff025e1244434884b033e10944308ebb013e37f476e8b4e89d31dac32684ab000a13a427e85b324ee006c0e54d93895600142a287fd08ca07ac1fd84fd09eb0f7c2d992770036364a042c08524d907aeacc86850d0207ac27d40859b6a001427a86850ed655f43268651010a16526dac0050a4b16cc27ec4131e6513d63b58db509ed02163b2808503c210b427a8460810b006c32487730eca1dac255854709fa13ec22c92770a562b0423c8925010a149474440858a8e14ac2998979043a086c0eb8531071a253c56480851471161e2c1858707f63812704cf51081e3722702ce7b08be119421981e92b3a1652700cf33082a37226f9c1e103d239d42944db58eca1164a4984fa9b3b078c22d852889ef13e427b81e90ed611926c9c42f0b29356e22f84610ed607a427f47cb83c614a2042c14b010906be0d193c0810b073c0e481d30e9a0e44a0781af010a1f2a684c52d0a2131ee2968a8a97eb15242968d64810b1054042808d1e42386c7828423065e) (ReplayFast.packedGroup 6 0x38640e1832b03563cf43a3872317b508d60008ec704de1dcc3b083c9078a08d417382330cda33f211ac3cb078e530c78f80011e6e034c6f394fb0bde003476387690ec20f1411a82e9047a392c14e8f03047e22bc3db827d1c320cd479e87470e464cfa13ec03d0356032a11fc0011e6e0f2c1e394c31e3e17bca608ec6847b16943718f14846b034c6f383cb078e530c78f80011e6e08d47258f15007e41443f9423580023cdc0698de7001a0a74781823d046a3bba11ec3c70792536418f831d1e563cf46d48e18846b08f4006829d1e060f2c1e394c31e3e000479b85ef07ae09bc10887690ec20f2411a83351e7a1d1c33b8723257208a411b8c26846b3c0c1e583c729863c7c0698de729f60f5c137821103ba07941e483c51c32070c01e81290356378c11a87b0847b000479b85a106563cf2069cec704de003414f8e4b04b2000479b83cb078e530c78f85ef1d5e368a006c001001a52ec1e39166801b151476340019d8e0f2c1e28001298e13dc632400180023b1c00682a1055a3aa427b80d306263bba069cde7071e0f1c0ee81e507960d941948e19038606ac5eb400d80023b1c1e383cb001a13dc2fe82a70536379c725803f09ee09bc12c82210fd61fcc3fa88090f6e08f477780d3047e069c09183cb078e530c78f83d700b60cb42628f3d1e5616a433b812f17220bf211fce4b007e0f2c1e384f72986361478f40d387960f1c27b94c31e3e028c1eb838f04de08440ee83c9078a386406981ab025208d63cd823517bd08f61e383c929b20c5c18a8f2b1e7a385c70c400d9c9600041e383cb04fa3aa4a6185fd054e3c7c14d8de707ae028c006838f03ba0f2c1e28e1901a606ac5ec400d9bce00fc763826f04b20c5477782ed044208fc3f5800d0fee08f2176cde7007e3b1c137825904421fac3fb812305da159419686771e790bb61378259007e088417a8ecd1b5a0bb408092a28acb09bc17f800d1d2509f6763826f1c9609641c78277056202fc18c81c11dde0d941968f3d0b5219dc11187eb2512048c71f827c80033c0c0008565055e379c763852509ee0aac725836d0fde204c1ae8f2504de09841e58ded1a9e0bc22b2cec71e0614942a2c4f707960f1463244fd864a0702000cec704de0984781852509ee3aa41e584fd1e3e20545fb880125120aac42787eb1c96000441b4525854a531a27ecec704de09841e583c5298a304c27bc26f057e3aa2248c1ef0a9e077c2aa8490891f047c2474491823e2d02247c66d168111f692584ad248d116e09584b10cea123a22cc459218e12b48624459896612bc8fc4433a54e0892207c7950cd10df668680ff2b3d067e0fc9360829b220443a4085a66219ba002c54d033e02142a4814d000a152c6a185051a9217a462183591a3509e6644930c833f14ac002419188f235020a6c0050a560014042854d0a92159c68d4005800a067c27e84cd010a06440cf85470a9a11643578583029a15246a3800504f214c435f4279833e124427e419f829a067c93b83ed00aa04740428191029a067c93b80150802160c75080050a9a151c5a0837d0cce18a4651419f89ae00120c8c14d000a064427e8e0909ae0fb20c8c547010a153400286950eaa07240e9874d173e06446a6851109a211f494941918a8e02142a6819117da05342a58d45000a140c69f819f029652d493b80591c3e103c6cb41cf87624fd20c8c0850a9a15242a385331a8d05cea148726829b00142d98577010a067c3578458810b05346da8085032209e40b9875d000a151c21685330e6e14b43fe86bf06fa078c07a87910866073c6bd847916b510ce6af84791691073e2a38191010a13dc3ac80050d2a1d4c0e781c90e9a10cc0a28321066630841c48be48867151c0c884f708b610ca27bcbf308f22be222dc14d029638ba219cbb108f22b9a1bec78d0f0e1afa0a6c19104f202143ae8759000a1bbc21684cd08be0534275850a84f309e42a485471a5e02142a485470f2a35c423c8b511c8632ea13cc0850a92152c3c982791ace11e45a680f5280e32ca13cc0850f2e1e241be86e102e6001434a87550a9207240e9874d04f2140435f85b3172e4a4c03e845884f302143c4837d0dc205cc13c800486fb064404280050a92151c3788d72832305cc04280050f1e1e240c882799b6a14d435f41918ac602120b9c08502e6158c04281730f261e3c0c882790a9615246b385e31ad109e604280050d0a1d743ad84fb03d21ff421b84fc82e7064400286850b22163c2bd80850ec21d743ad85490a96151c6b2827909f607840ec81e902e62eac3fe843106fa1ab42a485450a8e35647c88dc907da504c79984af1c5d0df62a4854700fa02247008b51087632c213cc085000a1bbc00286ad0a2106460028685010a1d743ac842d029b117c6ce87fc810b00142a38085029a064413c86830d0a1a042198d5b06fa37cc6ce84fb0ffa13343248d5f0bc6179c6b08c4d06be348a1bec0050a92151c1be4433800a09e40a680850a92151c216837d8d5a356213cc191029a0214002854706fa10cc13c84cd1516116c73d842d10bd116e2a3814d010a001413c84cd0b5a19c46af80050a8e348c35983591ac2179462642799b6a06441be8433029a02142a2854718f609e2219c3e107be0f7442442799cf6161c702870f0b2a10cc3fe81ed04f2)))) (q (q (ReplayFast.packedGroup 6 0x28400680011c5a010c13783271f46225c2d487eb047617d411b40c7818e01946fd83231cd638b4021826f078e0f2c9a985a50fd609fc75c94c3052a0a4c7b485ed013e0f5c11d823884ff0c8c73580651bf609bc16392f0818f0c8c7358e2d00860034000826f018e149475c8edf04b20afc11087eb2512205411bc4391ed1031e0328dfb064639ac71680431f3a4d4c2d287eb056a09bc1e383cb29860c9c7b48fa307ae17bc051823a80cb00342228000801b019419182c91dfa09fc71680c7017e08dc7ce806529ea3ae41e381dd03ca0f2c78981c303560d945e48bd704520032164c31300c909fe1948064818f08dc7ce80651bf64ca413984171b8d01961f182fb018e019419981c080cb39ac11b8f9d018e149475c85ab008e4ab43f9883f0f6e1fac421928901420bec13f8efd07a609bc10883331c5a04a43cd806900ca0c842fa926f102a52a47468429299652fc1b782c908da115c42a941c818f0bec735827f1dfa011c2d582371f3a0f1c1e58f1306364ab43f987b7066a3ae42fe829b013e3b7c063810b1efd0cd695687eb02464a240508365050615b493785731f1e3da417f86850986148409284a686370bec1f1832d03810bee735827f1f460c6c17d8f13066e011c44587f3107e16ac7a7804711161fcc3db82371f3a0f1c1e584ab066a3ae42fe829b013e032c0d3805a866b011c44587eb251209fc77e82371f3a0d949378321887a3da217dcfa305f63a1218dce6b07c637ec0e0831b064a3c4a18dc2371f3a0f2c7878eb904fe3bf4023888b06ca1fac944926f08823da213fd4db1f1e09fc7628fa286330c44789427fa9b63e3c1f183190b561a541908e2d1e8612bc18d8e0d1e2508de11b8fa304fe3bf418f94db064239ac7c78e2d095e3a1213fc2371f4609fc198c32b1cd509fe13f92890fd60be213fc3f71d7208dc7d183351cd609fc1988f1284ff17c41378365058e09fa19ac3f71d72168c0238335017e0f8c10f81c1046e3e8c1998f1306ca15b49378f8f1ed21484264433587ee3ae46fd83351cd617141de8f128b8b52f494487eb26a50cd66fd804107ee3ae411b8fa30b8a0cc478981ab066a38b22e2c26f297e1ec494482c71db10fde11b8fa30b460f8c1e381dd03ca0f2ca618f69077a3c4c2e283f70f6a37ec38f81c28f6b02fc95481bd0381171602080471bf64aa473543f7877a3c4c1e583c729863da411b8fa30b460fdc2e28dfb0e3f1a9419a8e6a8d4b028c2f79353272e1fac3f988430f6e10a40658513072213242b68f8e8b8b0f2c1e394c31ed217bc13792a91cd63b7c12c8da30cc23dfa1fbc3bd1e260f2c1e394c31ed20f8c716812907ee02fc95481c087ef17bc2d183d304de08440f68dfb014606ac06587b10f6a1ee43db88430f361f0c45887f30852017c03081551e9a4ab42898dc709561c6c735804d0a86394404a43bd846e08e61938fa2846f08dc789823905f712cc1928e2c846f0ef47358047047212b47c794db1dfa19dc34a85a30c120f4c13782110ed20f1c3b083cb071e1c8c11387470fd61fbc09188ab1e9a3da4a628eb90be20d9417d889b046e33621dec23909660ca471642398b460f4c1e383cb04723ae4a618f690bde1f446fd80411e22028c41c8841107a210c3e388b3085236e43f38e2d10ca17bc13782111b220ef411d8efd29b63e3c33a812b091a53b428a83f711361a940a986c52a3e1c7c2e2887a8477048c10886770252226c3cd823b1b6d1f9e3fa826f04224d4c735831d1dfa19dc2e1889a8fa34aa47428e6a84731f442f885a31b2209bc1de8e2d10023c4474287e71cd608e477e48019c5a17c42d183e31b2209bc1de83191dfa4a843f3c1290cee01141e982111072210441e812311361f1c05288b31b6e0bfc2e2888702a61a94353818d06de07d497f47d19d0a39ac2d1826f0fce0f9c76f82bf250e4a2445387d08fcf20ec45587d18be222941978f12847317c42d183e307a609bc108831d29b60c647168f8f00820284788812b0cea20e43cd9289113608e476c47ab89b2016a3d2c55327f51e7e07092de8eab03cc87e47538d160c3a39bc7930c5219b2389c0f31ca21e4c224866c8d7b03cca03446384524f420e7c203039d02ce10380b308c61d743b986512a1e45b2341c5ab1e9d19ce02595a28c9b0f040b387e284bf09bc6cd825f1c81161e36b83030695147e2b094090a3d13f627e8b7d0756161c97e8ba28b0f0d645b586e10b0e2b8c2ab809b0a2211dc045902e8c2b11c478b45b58e2244ba2c3c35916fa161c2a28ba48b0f2dac1ad85e5174d159e10293a28acb1cc43ba45458756501227ec35b174d0bee33b836505f513de29184a0855b169415642fd825e0bf223ed201081a47fa17ac03f0ad90bb6abe84fb03e204dca4842ad807e391a154c47d243d0a76904920f089e4832120c21b2a9508fe3b2838881a71e7c120400d84de0f1c1e48bb704662f72000c23f06323bbc6f38ec701a613dc754800d00023cdc1e387730ec20f2c334865d19aa0d9478182a909f908fe069800d000202fc11ed509056908d608380c681a7003411a823f01a60a7472540d39d8e034c6f3823f07960f1ca618f1f00023cdc2f78eaf04790a761e583c50452304a11fc23501a6379c00680011e6e3b1c13787690ec207740f283cb04b2392c14e83291e06) (ReplayFast.packedGroup 6 0x151404d80712ae20214327837d0aca4d5469c4565ab3e43d49aa90290ffa239c986841d1a66343c5f393911a621c1490a9409116d15160428071285e3a8417080f30135103e29584a6810b021404d43a7874e4272063caa918ad021620785651c86103c2b2808500e20264026946d2ae2031c686807d0a8a16fc88085570bd24cda2dfc5570b7e2ad41d594f6956b08141cd83cf0eee0d3455a920316de178c5b84ab59846178c61245658aca103c31480c7081e2ae417d45fb86020d2a2b2c0c7081e2ae433582fb85f630fa207c40f0bf62ff2207c17700e255c41e28205081e15942e88ab4881f031c2fd8177081e1c822fdc0c702ee34342fd8ab7081e44d417385e918dd2ade33588c28bf734340388099009a031c0428557156e17ec686807101320134042817715920fecab2954e8bf7031c686817715920d8446191cb07ba382c3578179063e161c2fd95450b292bde2e886dd1c152b260388099009a55c41e285650ba2382c27795568acb08147c28ac90aca15dc55a4ac9840a160455ad3870d5d15962b293d50c6515963c5856525ed02160388099009a472cab880c71a1a0f7455a8ac915ee10042bb858315f2021459c8c6718da11ac8804b3985ce44d257cc17718d60b9c64c93d519812bde07a90f529ce047a564cab500e255c456490f5180d2b2655a8c0700e210042c18577018e472c1ee80850e412ad60388099009a51b4ab880c71a1a2b2455c8af7156902163c9808495ef43d461d4ac9818e4c245648c590bc6151462b4ac9818e4c2456482e70a8a17a46bc4ac9818e2b249848cf1075650142f18cee959301c404c804d28da55c40638d0d1572305c87a8ab5956a3a9a55cc07101320134a369571018e343455a8ea721ea2ade2879556956b0d8436e82c723220c04a7b4ab1834249022dfc4750b7d213e916925b096643ba424c0f5280d20060fc93a08fb317443698e0a8ce718141bd829a818f19cc03887d901ea031c1028b7a818f44a43ec80f500e2031c7c280992ae2013408f81dd0dea1bb44008503080617343fe8775085a14f421e87fb056a0dec15d4801818e1bcc3ec80712ae243d404c804d009e4c44686850909d621243ec80712ae243d48b583511001212688091390b45200603e8b69183e4b0c61e47d980e2031c6868ea701320134282807d06b645ac320954f16d254440b38351183d031e339835b018d19ce3c6866f0b6f1924a3d40c780e216dc04c804f022e44a455681011a1a19cc0638621085e50ca063c099009a44a43ec80c707420aea3eccaad0132012c027804d22d604043ec84752aae30f2339c07101320134027804b0dc2343432087d9109116de686807107ba2ac4578811f01ea03bc49c8ea7080215dc2c085b7009e0fb440080308b6f2bc42db811f01de03d48948673109e50ca339caad023e03d432080ef15e216dc33981010fb344a404c804d2a9e2da48d19081245a452c87782a50b3a1f640a581471c1a483a558c0dd22512ab6103934495532c141748c168bf317dc2fc87749187230c8944a8b82ce51da51ccb6705d22b5a4a7c525079d232e0ec81e927de0f3a461cfdb02ee0c82458cb6905d62b8244bc62f0c42165243dd3070b2a17f494543498692545a43ac7590d25219e290854290bf17dc2fe938490ab2c6c7f28cc0909f148421a4849a4b2452c8408f8906d920de366816921364eea3ffd2ab0ffe2052400c6d31d611f9e2cf859d0b3244f23e8c663264d1f0e61f8d3905d62ce23dad1b923011c7e60d82e916111a963c58d1285030afc2f88e9300160a022fac8ab0ad5171608581ab000516de36984fa8b47336c1738d248107020cac742958bfa0a5211dc5890475139e46184e719bd14960ed82e089cf0b9459b44c98cee0bfa1fbc7870cdd0ef615d80b105650cd614f8b4e86671d6c3b5866e85070d9471f8282852b541414a80b505c10cc62fe82a70c650c8607982e0863f03d42db431d883a1b349dd84e707de14542338635113d0c6e2fe82a71cc50c660ff954685f7178c64342c9a2fa022c0448b64858f1b74a9f427f8a421a4213ecdab260908ee14488de8473130c11c40d3857e034a11cc6850a42129a11bc16729e6549a0f2c6170ffe49ba0d8c18d072206c2063c017009201349d4406598820bac59d400d80ca3bf418c800d0002111400680011bf6031c0f28fa300ca3bf4a6d8f8f001a000439185a11b5238b418e8e6b086e4fcc7b441e580ca3bf40068001088a0c7c6fd8e6b088610dc7ce82371ed1031e2218f9c80cb031c7358329001a00042228e2d018e39ac0328f13001a00040f681dd03ca37ec0e181ab047208ec40182731dbe39fc6e3423b818e39ac0328f1304de0f1c1e58229047653d475c8edf06ca0afc5eb423b9f463c4c13787690ec20f241e58f9d0e8e1c8c5e18be104662f6a11cc331018f01940638239043e00340008443088a0ae211cc00d000208e401f84451bf508e61e583c729863da411d8f9d0bde08e211dc00d0886000211cc0651e26169495687f30fde1edc4558239114a3e8a11cc5a5001a00042228dfb014609f43528e2c818f0f1c1e580c71d72531ca6194bb1f3a3da46fd8237855a3dfa063c0651e2609bc1e383cb06ca0b1c6314065864a003400080c71f3a01941eb823680cb01946fd83231cd6031c7ce85251d72)) (q (ReplayFast.packedGroup 6 0x84c1a6896304060d6c1d68a2106b2263c2f293f5143d061e1a38252820b084c07b81d909fa04140c3834d1449061e55c8187069a28420c3c18726120eac292834d143514961c8870103ee11c44008f171646182444782770e120adc05f81b0830f4edc1a68a08820b185427e93b701ee07dc55c80250b0a0f7c1f083390782059c1d593090f1604145168a3b0a9a03ac2388f17111a1eb40c3818f146e14a43ac876506b20f3c1298524820b059c1e081f7157206341c887cb14ee1df44709381020604148da47cb872206340b383c1067207dc01285850a9a03ac32687ad03aa236c3ea882d03624f6c05f827705620adc114860904a6527c940877b0efa2b0a3c5c1f71502290c565854d01d60634238864d11324afc1ad8ad28c2b03dc55c861501d6251230ac4fd01ee18541a6893c8c2b2ae43c593b70c2a063449f478b8a9a251230acab90f1622644a28957261218544a8478b87820ce49db81f70b1e00942be858b0b0a0f741f0882f0fc605840b7835904a6255c49f894927b613fc13b876b05b913f61ac898b2b42179c4eb41d98426076407b8539034e13f455c83590b0a162c2be858f2ada275c0fb898b05d62e5c2c7857d0b1616144df89d72aea262c07594230abd13f61ac878b0056162c1ef83e109fa0f3c1cf87330532238c3e5936c89fb192c1e581db03be2df430c8775068e164a0ecc2130f164f74109878b07660f3c0ec93b70a7203dc0fb8ab90b1e15f42c5858507ba0f845d580bf0a6214f45d68547172e23f40758baf129a254c27e893f1c661c143c186390abe0efc4954baf975e2a245498a31156a063c3c183bf11c12ebe0a58bc6975b07dc53b8a3b12a22a342a680eb077e06345d493b528152eae1ed83df0c62112a5d4c3dd07c2059c0b48ba594362e8e4078a9a9257252444684ff0d82227a47ec3dd07c228b453b8a73128a29ac719814b14de30bc4078a1081ef240c07b9309124d03de07b892b12061e5494d40f781ee0d6c49640f78f0603dc47e81f91572245c2378561112a18e42a683dd07c22e8c48783bf12062e9445186c70d8a2e9e485880f123d2e961ef83e10df21c04382893112461e2c1d9953d0a512e8e9db890281ef2ae448b854d07be0f841a6890b07820d6c49687810d8e03dc495863908de0e74446889f0df2066c49186ff0a8224c21cec7810ab103de3ca839d2466162c1ac83ab0b2603da5cfcb9f158e1e0c5664b9f8efe1e04561499d933a2b1c2f28ac28da7140c3694b9788e211ec53d4b918eb20f3a5bec02b0b161d9438682992515238e01780250056162c2c280f705320694129936d03b607bc0f4834711c52db631c866496d74f8c78b4b558f160e7ca9e9314969b22243ee8b5a8da71b4cabe4af987ba0f8436386c50b8f28344078a4e8427084c23185c68e4b14cc29f8a5314961a7caca469b81c226ea2e3c66b0425118e31489ba8427244c5a6899308c61c920b9c391031a1c041df877b0c7211cc075854d03624ec40b987d50c1a084a231caf914be26ec55c8a470c7211cc075854d057a0f441ed83df16aa112c295853b0a7214d405f8a5312d2299c525818f0dfe1dec231860d04524f4451483bf03620e443ea8173042720a4429889f0d364f6c9cf8e690b8e084a231ca5f0ef626ec9d8846296ab112452f89bb0c62299c3bd860915f214ac29d853514a625a4525818f0dfe2d545de814b12851c9652f891313762d344c98ab9148e18e423980eb14ae07fc3c1872512d22df45338f17269a223c3848b6d0c122e445aa8b6b28f2294a5c8c1ff017e10449394b6d87b60f7c5b6844a96fb297c3c181ff13762ae4523847307b60f7c318844b0a6214f405f856114a6292c447818f16f71c24a05894296db02fc0d8846388c628a25b5c3df07c206bc2968a29149606345add38d12852d564dd838f072228a4114828505611c9655c8a4714be26ec070878303fe264c31c847301d623bc1e883db07ba0f7c22586090c6214cc29f8a670ac23b045298a4b111a223c2e086ff10a622fc392939f0d36166c20f889b0fd608a41118e9a96a31b4c282957c969b179c52f4b498722527a5a3c53114a52ce629c8a5695f307ec4a14af783fe4d7a55cc65515712b2651486ff035e294a55cc3dd07be03fc2334ab78c92117a55ac3dd07c2059c0b48826955303fc93d4a8585e60c04a938a14904f28544078a848d6f07f452c88272a4d15163dd942e810b021435b866a86fb0df4945423980e255c20e6d41b285e3a9a042c1cd010907aea178ea105c107360388dd6810b151435b81cd010a567c3dd809b00e255c46548efb228a239a0e6c6b70a8a506c3dd817915ee07ac27d959f013601c4ab890f50132013c26a808526d6193c2ea837d023e08043fe93910472150c2dc81cd26591ade2a285bfab3e193c1be83828acb1ce43978774870710f43fe43498b5a21ea0f5c0710132013c2a2959f013655c487a81eb06921444255864f06fa1ff421e87d11d0a35f21a4c3510f7507ae2a287bb06a21514a0d959f013601c4ab890f50132013c025946d0f762bdc042936b0c9e17541be821907963e141ee85110aca4ee414893550692075c0f5830b070216543ba87990d6e1ce42dc41eb85220f2c73b87990eea512438881eb066d0d260bc83cb03e20d241bc8383066e1dd4a9787988acb) (q (ReplayFast.packedGroup 6 0x1efc3fb812311364d5c7498881111a18f4a5146978a7e258a33cc6790d2e1b9a440c6c72a4e132437347d587b60f741f08411082e48722f0c7d512ae07f4569878126ae224446388230f9a220425583db07ba0f8446d8145028e481447184e1101e2894a938a8b0bc2232c33b8411082e1a9c90e8da11175238e2ab850e91b707f43c0935711221f340c081d987ba0f840b4816703b1232e3c083dd07c21b9c6ee88c98d8e0762309c6430c25221654c880f14312206266859290e7067c9b081fd126521661e1882f81ee27e2405caab035e28ea3ffc6390c761f8e53b8ab913f11f862cf856c8fab14fc29e89828f9714ec4bf478ba612043a392caa1280a247a389c63b14f51c0e07b89f48caf02fc32b46d38b3a19743ff45938b26104c1ee955a8d37104caae46158812450a154c3db07ba0f8420482a88b8f558423c891e8b270f6c1ee921f081a48b228bc20f007e028c9f34463841e16942f794832559115e2d58e2688ab1e4497a442187b60f74933440b87b60f841fad09f247243dc257925e87e31d8c3a34213901e2a8a0ecca25101e2a9a0a7c3c10786279a087c14f14ae0f7408783df220e291c23480f713de03b4321854703b2299c1e183e1042615044b481f90ab6223442987ad08ae0fc43c58a4e84270764533853114a6063c2a08968821f0764533810f1671053e0ec853914cd043e0878a5f122603dc4f78e6f03b2299c5a3891301ee043c9318a5f042607fc4f7863b0cca053c2af81d90b321fa444692dd0b92170c97d85f110fe299c47783d10a824ae44b48703116d053e489821303fe043c52f878301ee27bc31d926301d2157c760889324e21044089410f83b2299c1ed83df0c4a112c48981d914ce145c52586250cb202fc0828a4703b2299c29c8a57042614c452985490a8225a40c781f708c603dc4f780e9078623bc1e883db07ba156c446888f1126214c3d6870924e2115c22a81ad021e0fd42108127029e01f400995430815145e0ec853d14cd084e23d847114be041452341d9842625a434d81d90c12195a0ecc4630a2e295c3be8547042625a436980f713de0f0c1ee83e10b261c9453181d9112222343e6889f0b8e293c4078a0d12864ebc1ae89928b8f1b341a88a0c83b3145c52b877d03b215622c9c1d90a2e295c3be88d9112a15620ecc1d914be145c52b8105190107661ed83df042625a428b8a570b8e036c29f83dd220e291c2c980f713de18ec3be83e115e2250c0fe8b0f2aba0764527459387ba0f7c23785928b8f03dc4f7863b0cb2244c93181ff08f6199228bc2130a7625a2109c6d301ee27bc1e183db07be084c5318af90ef2118c28b8a570c2a0e44389889f11a226ec2e381f7122650cc30487288b8f18541098a630ef21b4c23180f713de0f0c57c851714ae1c4c3ab818d0b8d1c4e2a4852b14a5185638986d307c20f7c51481af14a6063c1098a630ef22be407b89ef0786118c2a487570b8f171c3f187cb0c2a293a3e5c3dd07c21e2e4078a0d02ce250a369c3df07c21c04564451788c6084c531877915f203dc4f783c307be0f842a381f926ae223444a88a329462b22231c0f713de0f741ef86350c86117c52342138b8e084c52b877d08c6145c52986d3149e03dc4f783c317a218560b489428b8f03dc4f783dd07be03a407689130b27441c52345178a5a118e1098a5703f21df41ef83e11496118c0d78a29031a0e449ab888f0e122d6a231d50d042703dc4f783dd07be084c52f8b51149e14d4525852b14a6118c9b98913110a21648838f47148d118e0c7854903ee03dc4f780e90c761dec1e183dd07be0f849b984812b0a22144408b4d0fc2202c42c839109c64bec73488c92479084e07b89ef07860f6c1ee83df07c2041452389430a9a03b40fa852b08c614d4529844b1496063c05f814b035a1f5443f87ad26e6059c2e3410587ba0f7c55b40f7842603dc082946514ce1854514870112d2164c28b8a5f1572291c3c586bd01ba295c2378b23100209dc304823c8f1703dca3289ba8c2b03dca32861513751c4e0fa89428c2b03dc082821328ca164c533851714be25a455c8a4707c20f7c0d78a53050a0e8435e80dd14ae0adc0fc846f0c1251e22c9c0f7020a084ca328a6712d203cc1c78391145226ec9dc828505b61d941c383010b2608a4292c0dd0561145e10980f7020a519453389690a2e0e44514936f1375145e08280f7042651944b484fd14ae07e49be827714ce0f6c1ef83e10a2e3c5c591888f14521c240d78a5328f238f430495788a2f03dca3284fd14ae2ae464044fd8c961c4a109c10501ee084c29892f7073e00ac2c58e8305324e143b880f3278e08141e5802f07b616141ee81a503e246941389532842714e452b84fd1572291c07b83db07ba0f8423484490a7a2bc4109955c89fb14e427e853d149513f632b80bf14ae04144b4853114a6063c0fc8ab9148e11a42ad8b7b111d084e28481d99baa13fa082c75501ef084c08281d92b4213f407b897d06b2179c4ac40f781ee0eb41ad816703f60f0419c8ab9004a16141ee83df07c24bf49198b9f06b21d6c3ac875d04a6066c46582e109fe03944ce8547172e1584446889310a61eb49388517134a54ac56645178a4a26544cb899913564e7c28b88728a4b07ec0438d8c89fb0d6c4a9895506b2179449a41d9820a) (ReplayFast.packedGroup 6 0x20bc27f89e70326058431e81fd1eee4d5c1c789b3112222349fa87cd0f5a287c0748881038915662ac85470be5156607b83dd07be0f842ac8d5b10ee1c4c4f84559821e080c3808559071e4fd22acc69f0ef21c9c2ac88d68bc3066c109869f0b1e15f407388e30d7e0f742108aab0a92064c2f0939b0bc62b0c0828a770be6114c22892448be71de438083bf0ab222822f0c421110615664639580829b22140a688cc89072ae40bd810513ea246c549855f0c764d621e8c3dd07c2203c1b4c0e70a16164a0cdc8e302d2260c0cd81d98a762b2a0cdc8e302d2260c0cd82130cf2039c54b83bf0a8e1e041b48abf0326067c446887f113e4eac28e83d115022ae40ec43d1890617cc0cf8891118e23e41e883db07ba18e431f845315a2278c46586290d4212b495c922086d3238c0b48533130507660ec8a04833f1e042f0855883370f7c1f086f90e0a066c55f41698b1e15f407388e30d7e0d8c109802f0056162c0c6819f152e05a4565878103f24d5c446874d01ee0a6c3ea830f06d22c444ab436987b60f841b583692326465c25691948e9b1e042a38679077e227c0ec80f714090766321863b15020414568416984260efc471819f01ce2a5c0c6875702d21d343bf8ad101ee04145028a8101da255c0ec81f50296509a3abc7050a562afa0b4c213077e238c0cf80e7152e19e41ee83df07c21d5c5408ab9020a14ac5028ad11ab605a455f863b11ba2a9a3abc21311c6067c0738a970cf21f4c568852b157e1d5c502864b0e6e278a3abc54d031a0efc1ee83e10c8603b43ab88a3106a2334553880f144a255c0fa864c8fa7153410983bf11c6067c0738a970cf218e43ab87d312ae07645bf419f833e039c4a3819f104e084c3bc8701031a0efc07381f5156a03dc4fa879714d623ac0bd80e9123523ae1ee83df07c22384546852b1ab6117c0b4863526451e5e2a68612833f0e4410987790e02069c2c7857d01ce238c35f8363005e162c1ed801d07c21a7c393819f11ae231c0af8e3921a623b41dd83c511d614ac3cb87190dce42dc36081770ee923b61d5810e91d7163c2be858b0b0a55b246ec8dd1199209e10980e707ba0f8441348e38a72202a464c643113e22342348558910b1204a9848278d8a1b1c41341c58e0a15241df821301ce0f741ef83e11236071448f88ef0d8e221444f888d073a11bc6ad8916910b18e431d89171572241a43bc6390c8627f2417c3dd07c21b1436388849017039c28885928427084c2c947cb889e1f2a109c2130fff039c28847e3a1e612b486c421381ce163c2be85390d7e084c29d897f020a29f40738a95005e0f6c00e83df12aa057c0a5878b0f961f8c86c844f21ad1f8e256840721e51f2e1ed83dd21ca12b486a478b87ba0f7c1f090e921da113c871421393b6043c3c587cb0a562aec0c7853915a61bfc10983db07be50cc3f181f512a91e2e3e5852b1576063c29c8ad30dfe084c1ed83df125a07dc3c5844b021e1f8e30480e7152a56345de814b12a91e2e29d802b003a1e2c07147bf83fa44ca394c46908ea29ea073c53d01cd1a5e3c092148cf30f741f086c5119117862f0847515a1195e1ef83e1113e528c37f880a8c7b163c2be858b0b0a0f741f086c50d8e2524407893c8bc311a40828a8082cb190c58740e781ce14d40b2853f12f510861ee83e10d8a1b1c5d2431d87b632aa109c77b0ef22b320b4c54b0a922a620b2c0e702ca14d4565416581ce14d44a88ac702ca249c07b89f902f629dc076864302d105ee1ee83df220d05960b281690ffe2b0c0828a770c8620ba0b4c1690a5a2aaa0b4c77903ea2ea442c83dd07c2152437f818f03aa4bbc4518a1b0d8a2e8a0b2c0eb01d21f8a073c63d0bc21084073810f0a5a2aec3be81f926ae224441187cd069a2864a3e8a8b04c60d644cc414f87224cf2073c10f01ce0e3c3be81f926ae223c45f86ff0e5218240c786572701039e07b86970292051c37f877d03f24d5c446887f031e1474969889110ee151c25583d104261efc1a6814f02ca03940e880a701d203ac07388eb13ce27c400986b7063a21bca5b416583f21df49ab88990a8e19340a481471122231c25583d1029e23b4470816902ca05ec33c848d10de52c405180128f7f03dc3be81f926ae22443e688951132151c3df88e3120e2204326834d13cd238e3be81f926ae22443e688990a8e0f741f083c311c62384326816102d223bc97a875b09fe0d3450b48fd87ba0f84508880f14dd23be1ee83e1174d238e07688e28f7f03dc48187bf280a275a471c0e507ba0f7c4408461122d22060e880e501ba2f3c966421381ee163c2be858b0b0a2804ab983c3042603b40748a7d1c8624b2109c1f926ae22642a383dd07c2238432681690426288234bc77d03f24d5c4478709162a0e3c08793ff0d2d1f561a6810e8d2f1df49ab88910f9a1a5c1a6951b12151efe4d783c30c76228c36286c7138d1a5e3be935711221f341ee83e125ea1d6c1a6818124ea05840b384ff142d18f64aa810f06b217a449a4421884214fc4994421884214fc4bf442183fa17843be934b0bc20f741f0863d101e14fc2ab897502d251dc03e850f084118f60fe877d26ae2244463863d15161a5a31ec1fd0efa151c1e888230faa19e434b81670d8e549ca3e81810dce0854094859b04c6170c0308037253e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aec4f94203876a05f61ac898d06b627fc1c783db13d20e444ae820327ea17944fd40879276059c4ff898d071e0f6c4f48023042e086c00d83dd120a024c043817d0f922084a93947d06ca3f5c12c8fec87bb085c10d852482fb07ec043817c876b0ed450143db843a086c1cc83d1870a075c5c883868747006c011809484f3007413c41818d8e059c3e68823118e0604a9386e7028a52021b4c4eb28350c761c483850c0a2d3a154c5032b0d084e37486ef0ee907663b5875d0ded06be36885d6833f401c806867f206d066e273957a82f705e436e945f1d9d05a64588b9a8057037457840258402341a00ec02b06ba009400e80990639043e32187de820b0a8ca2440f78c520aca073c0eb08e24d741d1402f84524c0a015c80b0a7200ac07b8983020a05ec087858f0afa039c35f802f07b600744ab815f02961f8c3c540f7833e0764015c02b02f6084c34f819a805703dc0bd82130d3e1de40cf81050a9a043c2c7857d01ce1afc01583dd07be0f8451d8859084206bc5559595248a234432b845324a103de0bd82130d3e164c15480250b0a03dc12a858f0afa039c35f810f02d217bc0bd802b07b60f741f09231248a495c9739187095e08442e590f3062a121c8fb42a987ba0f8440780e70a19067e07385930aae1442082c17b0426067c34f81051501067e0cf817b0b1e15f407386bf07b61ffc1549238820b084c08285e315a1067e1ee83df07c20da46ad819e86d305ec087858f0afa039c35f802b04260f7c1f08a81145a1a7c0d7925714e61204537853b08b1067e0bd810f0056084c073802f003a0f7c1f0819b0d3e290c5538957035e14ec55f815f29d2260a0cdc17b021e163c2be80e70d7e00bc1ed801d07c248c492b84af0fc614ec0af417b8426039c0bd8a6b020a178c549417b8336043c0738a97081205ec321870282f7039c0bd83e107be00ac51881af15121bfc2a482130ef2209c451885b224e1c0a0cdc10f0426039c54b877907c20f7c0158a31035e2a2437f817b0a92209c2c7857d0d7e0f6c1ee819b083e486c22988a110460fcc4a387af07b60f84087922b01ce2a5c0158a3111e6084c34e8487150a479a0cdc3db07be48920bdc3c30e05043e015821301ce0f7c1f08005021e209c5188a97035e1de454486ff02f62a340cf8a6b0336150a0cfcab909060f0c4fa419b87be0f6c238846f12362a4c06d844b0c52270a0bdc0e7021e2a5c1ee83df07c2066c4078d5b142a29ac4a3816702f614ec4b8417b81ce0f841ef802b146206bc54486ff04261de44138005031e07d40bd846b08da27d454984fd1235066e073810f07ba0f7c0cd8a6b020a441c54984791235066e073846b08da2a4c48d850d292d05ee1e18612821f163c2be80e70d7e05ec087819f0336101c25780e7005e00741ee815f21c9066e0bd83dd033e163c2be80e70d7e066a0cfc10f02f6039c017801d07ba0f8425684b3080e057c871410f82f6084c29d810f0d3e12cc1b4419b87c2066a087c17b07ba163c2be80e70d7e0f84087819b880e4922087c5330a7605ec0cd858f0afa039c35f8213095e043c2ac84810a15043e29d83db07ba0f7c2278f5921ca06f40df844b0c12043c555846f156618a44e5410f88a2001428a8481021e19e4565878126b2067a087c00507ba0f843bc959511a2227c363842108e211bc477810f280a1c944078a1e82f7102c299840b0336084c1ed83dd07c2162c34f853b15960f4490e844f150205ec082893108f62b421e8c69f09620f422c5c58f0afa039c35f83db07c248d420583df07ba1ebc2ac8481042614ec285c50b020a2a0447e8a77038a2512285c0e70a161ca453b450b87ba0f7c1f0817b1ab6247c2858a9a8ab3039c1ee83df07c229cc29d817b020a356c55589230a1711ecab0440b8336163c2be80e70d7e084c1ed83dd07c2102c91a921d0d3e113c540817b020a24c423c8ad08817163c2be80e70d7e00ac1ed83dd07be0f8420587af0a16150c0d78a2d147605ec082890f08f628fa285c3db0b1e15f407386bf08160f7c1ee87af042614ac22c8559090229cc0bd81050a16248a2acc3db07be0f743d78a6f02f604142e3450b88f2558222cc3dd07be0f842708d5b11fa2a044b68b891289102e0cd858f0afa039c35f802b042600bc00e83dd07be0f8434f84b1148606bc55f8481154e356c540815f0f95066e2c7857d01ce1afc109802f07b600741ef83e10336489c914869f0962435c0af83d18a760da656588db12ad071636389b883370f741ef83e1033612b4203923c8337163c2be80e70d7e0f741ef8407247d05a61ef925082c302b4336402b82c214ec0154161821e039c017801d02be05a407b895f01ce25c42c7857d11c61afc01283db0b0a0f840b0896304aa3e6c119835912b105860b4858f0afa039c47186bf12e2102c1ee83e1101e1432015c16102d2084c0cd80e712e203dc01583630b160a6c34f858f0afa238c35f802f07b600741f081c523524684257815f215507160b48213033625ec07389710d3e1c042c7857d11c61afc1b1802f07b600741ee83e10b26057c2858873101e0d94187845923d50586109819b0ef21c041df80e702c2209c5468547090603dc53588c913e90586299836907a2084c0cd87790e020efc1ee83e10d3e17842a380f7021e080c2ac86c10d8e) (ReplayFast.packedGroup 6 0x80c10b821904e9163601683ab12b50cee19d84078b1a240219dc4070d8a0cec10181a71e0200b2203c33b0a72273219dc02d077200b41d587cb0d8a069c5138a65148a08dc19d85e713210cee3bd870103ee25042a6808701d218ec1a78a0b080e0cea362c6c5005a0e644db46c5874200b22c5c3ab00590dbe4db858b00590d5e016836f076e26da18cc0870786087410c82c706ae293453086c526b20c623e5c7cb14b600b41d589d28f971ebc47289b68f5f00b41d583590407545410189868f5309d44c3407980f23a723cdc78327111e2e0d187170742562a3abc39928090a5e05d8607052d1d3607e80308e97036c16c47299a1a4a34acf4727831e07e428f472588f62bda385c70b0e8d1c4e37f889f111a4af2387c5cd2b0519ee3fb8e930f360af433d401d803a21ea1a4c01d06911c1e00e88968e07007499246e9803a50c211dc01d04751b4600e870e8d9b0074abb46c1803a500a350c01d2b211a7600e95928d1b007494e4679803a27b232fc01d2219065e00e81968caf007473d4643803a3ea231fc01d292118f600e8fa08c7300749834637803a504a31ac01d2779184e00e88de8be7007497645e1803a1c1a0b8c01d02e105d600e81748b9700749344031803a00c22cac01d0b2902f677d80bc89531a3429184a88b8f0b5415a81768b0b085c10c85851fa9164e02185918cee52ca2c7c1290cee1fe22c6c02d075624422c5c3af13bd161612b91ca87470e8c22543df83f20f7a049c257012509061208990870703d41c145678f2a159a2bec0470c6d13de34684f684bf369412f4559807e222a082c0b1020900160028e288a4b001476b450b800a3c9a27ec0051b81139e0028e9089c7001477c4499800a3ada243c0051cc1120e0028df6890300147c34459800a3d82229c0051ef511460028f8c884300147a5441f800a3e02205c01d057a021c86d440787824bba1f9c391281d0f860fc90fe87bf1df4a0843dd8b2212620bfc1f502fd058e10a816287b73bb474d43b583ea2962057c5cf015d0e8e299843486df0eb4016436b810e24441748a5a81ef03d43fe402d805a150407b40938046085c10c801b0125096695f81811121024e0498fd48483021c1738a5a805b00b429c80f6846f289c0c68966805b00b407b86312a5a00b601680f7043209644e6823722ba0dac4d889b725ee0d4c120898686d7021c11982cb82e6261a11bc54712b607e410e821b01ee4ccc4da818d010e0f0c10b836506d626dc1ad893713b21e041a689b10d8e060411b82cb1141096607b825912024bdc4db4259810e04047b3817386b226da016c0f7010e00a400d825925ee05cc071802d06b23d9a016c95b01ee00b410d801b231a41640d590a50a7a057a1a0c6f90dfe1c0463b424386e6090c1ba433b86ba298215cc34f141509ee0028f0c84b71b1c0b383c30a92064c0ea92ef104a0b141a040f781ee09664db8173842e086ca968449056103de0b980f707ba0d644c3835b0bca27620b9c0f7280a0f744e940f786b25454101817301ee4bf412c8087042e086c47f89a105d207fc31d847b1cde199430480bf057105ce12d81730116261a0b9c17311fd096e97e825913be1df40438f67010e240407481ff08ee4f12121c27b048509664e680f706b62b144cd85e51581090601182170432006c889915d0126096c7f940f7842e086c07b4203842e08647ea414d81c23252043c14d010e080cab488ff06b22442101c14d010e086410d868f05b61d740ed820313220f3c1d58986840708640808217074609d20b7c36f06760cf4991414d810e086410d9281010e05bcab4814d0482080c494847114f1090610b82192a9d0536043956904ae053410b82190436006c560892505d6080c9a492d484070534043816f0482080c4924241829a021c0b7847b08e629d2101c46f122905ce045808d11f505be07f86550481053629d80872ad21a3c10c942f04364a0416d80e50ed61d2c29a821d03c61d941c681e90c6a16440168023042e00a400d85390a56129c10183b507c2096405f80e308920acc1c7814d15062a9451988f512e605cc54f414d810e1a3c10c821b25020b6c3b5874b0a6a08740f18765071a18d40a68a3507be25920a6c54d010e1a3c10c821b25020b6c072876b0e9614d431a83bf029a26045678a23157a07dc0c6847307b61b340b787050fca197c991414d877e1534043868f0ed61d2c10d821905b6039431a92810e0205345438a9112de284c0c9877b03ee50aa0a6c0870d1e1dac3a5821904364a040a688f712ee2abc0b9c1f702e50536466814d032622244b087dd29350f86484890d124224640a6891c876b283c5348a6d14560534538425984b20ed44b0896512ee05344b743b5876a28d41efca07145e28f452083c10d9a1decac243b58afe16341da86090c660f6c50e8aaf029a2a421edc3db261229921edc18d077e07dc2a687010ef62d2446c88d110b6075444f84e31cd10ed664a89c9136227040a6c6cd0299096612c8c95138909662bf858d0c664c2452642038ed61ea2043c9eb135a021c50183b3042e086c31882b2810f26b41d583db13d21c044d68087042e086c1ee82b325fa241430489f726c618a44fd417daa4e20ac79a4087871e087410b835b06b20d3449d89e502fa280c101895d135a021c0a2814b066e)) (q (ReplayFast.packedGroup 6 0x154eab18b188aa316a47aa454f9c8a3c522a3c10b0a3b00fc3d984da89cb1984a6b44db807e378a248c23506463232247c12b03560dd601e8e3500050dce301843483cb17c40f2407f814601fa11ac31106260aea0d0c1a1033a00c201ac03504690bf66c0947b2375058e220831e829310ac9f84147828e11d42358b05085631120a3cc57160e11a42158c46814b1c140fc855d111a21fc45b83d7031e147444787091052224441183bf0f0238f4710837506e619f40518149028e058ca5b88e110de029440f947d05f911fe99685fd0895101e2d7801c80ef01dc03981e6880b1344a67437d8c9e0df468641b38366079a1ecc6ad06910dbe05b81e686d70b5466243578ed6174407b840080f316941114007800e01e21a0c0070e1d084e0038212867b001c2fc433b800e1592176c00705d90c66003875285f3001c36a42d1800e1fb2165c0072b3103c600380f08573001c6ef427d800e1a2a09fc007027d09e600386368487001c99a4237800e4c62106c00711a907c600385f28263001c09841ef800e1dd20f3c00703e1077e3bc956683ab052c23f416f800e086439587350c3a4c642ca40079f4e001a0a9d4172541001e00384430ee21d7c336800702a6111424841539f064c2c0034151a58a4aba0a6d4d32565001e0a88449000e12447944007829a3c8c79481531bd605440038f851e3a113c0f7854f03be155408f8ecb02162cfc31489ce82a711240a8c7710ebe19b47948f3b02a2198476541519e5215540038f851e3a0534791854f1682113ca198ca4829b10fc21e8f290ee207bc3af854f03be1554247407fa6a600fca694009a7961572003c009000e3d4c03f8e4f03aa39542088d9e80ff002400384171b3d001e0f3841702de3d4c03f80071c5653f46f5407f82de3d4c0f3807f08860534794407f80fe37ac0ea8def081a37e203fc07f1e7607542088f5680ff00e49a987f310121edc03f81a70006032c007808902a101fe2a7855100fe132c21b85430e3610649cc85ef1ec501fe9a987f30f6e20242d280390a9e1544106871b0a8612ac25c8f2f07b204ac11b8f230a2e378c03f8152846f3cc475692f31e5108369a987ef115616945f193991d5a17bc7988f2283cf05bc6ca81e71b6210dc6de84431b9e0ab46e141e783ce05bc6ca820d0d0621043fa82f883cf05bc0038d9482df05bc0f38dc2841b12cc2578dd309b637120f3c16f088a105c794416f8ee21d7c2a785550f4619bc5a0414d883236c2055c67f05fd00267d3832b001202ac22183291dc2111410640d38b6a1652055c443046e09b40f7877105c21d7c0ef866906b208a40909518801308dc202826d197a1db412b83290ee21d9c0f3816f1b623b2c004832b06460c4c1148ef3071204a40a6843d1e4602ac14a8eac81570f5c10880ab01a505367838f410ee21d9c3af86691e7605343a38bea846f0cac11b8fa70486372c194820d864609e426584b9041a3d0211bcfa704861dc43b3875f0aaa1114191832b1e763c1c6d887471e821c8c21f86671e523c8c32d8c5d046e354213cc7670ebe153c0ef81e70aa21b92121c3290eda0c8c99484431f4e077c0f381c30aaa10f40f78a9d1e0e36c479181ab02363ca40848aef15ea08de131844f0b7908367838e1d1bd63cec6d48f2e8407132ca6741d58aa615546d384cb0aee13920b9c4d72959049e2d6812682df05bc022803b1b3105be70e80371b6105b606d80e12a31053679d865d1d95049e2fe8741054a18ca089c2230fe21fbc45988ab00c71a9c2b988a480c3005473e400980c2018c00440e78efa3db2061c61b0c461652060c61d0c561a82054c01725b5024e35986a90b29019e1db82788047343476740138126004c1b78013005a0eac1dc8a648027039c0098173010e101c1ab82e9004600b410683ab07420dac4788967144e192439b8a5508ee4f92009c407004600b41c782cb02de004c32486290e6e053464a80bf12ce29541d0847710fa289a009c16f14b600b4165816f0742289c01682cb0046039c0b783a1076e1134054877b010e03a4016838f0786087410b820d043223c44b3823714a207dc2a481130fb620d40ea81b1029e4b4c9b381270182030c1018851103e1fd4009822100ce05b417e90fa840752a46dc8c6882271c043bd80870c760f0c406882d1146172479a833d057102a63bd80870c7600b41db852b0152080c406882d25f6172452a847b0225080e29588950abe29520b7c58b0595044e2a3808701d20f0c01683b707560e844b38341144e08dc18c8f3502de282a073c987005a0eac4c840a983fe07dc4bc4023880e008c3d7846d1489008e3e58023022602a4429888d0abd02a63e580a90226080c0738022840700b453f8a45076626f2089c0a9005a24bc1d789108153101c01181ff0f96021c05482e9022318ec33240a9815218240438e6f017e03a4174872500fa07fc78b93df042e086464a87a88153080c04382e901d218ec0ff833b101a0b4497d860b0c1a1e0c2a382170432039c42e87bd0226044403e826300c202a413a88e881cf39a4208808705d207fc3c180e6815320b4016838f010e0f0c106803504c609f4a5f87010f62228c0548242867707fc44a93e0840700b44b58a45076226f2011c0230676259c01683b7136e008e19d858d005a0ec4011801b012a) (q (ReplayFast.packedGroup 6 0x4d0c0ac81f303ae08141038201014a05841a78bfc814b19ac3128f9704720d7464c807d16f205ecab2831f1e124de414b83ef0fbe197c63a8c9f193a2f2c6428c97106e07141c880a4847305845fe415982b20d3c0b0834d17f906560b38c7482f731d464e9473193105663358449268605ec11c83330cd609cc0b0810115e2047c07794552a8a05640bb85b728ba233427f8f5f1b0105663358443268605ec1398f97047219ac08f80ef28aa02449c3862527aa562433787771df62bc4792833300fa04040ca87df005a0e2c31f82ed0572143ca0a84ab02b223440a183ef062e10f424e8377193a2f941ce8891108a106c74290532292123c848449d963a203464c42ed881e3a9c27d849d092e150a0cac66b0122047c9c386251df62bc47928333104a103c49c8ea70c7e14fc1768195071e1d3a11cd34306ba05ee0b08bf702f61e3433586470cde08e4223817705f905ee0b0836102f6159c5ff46479f2e05847928efb270e090c5ff817b0f1a19bc04c875f02ee062e0278d8082f705845b28bf902ce0f0c60583610d8e1d5ca3393f717f630345d987010ef207d40c6879682e31a140a1416182c205c40c581770d3505c612b91cb09aa51b40c585b70c96521c47c88f30c8e525c3d1804902e205ea3d1c647292e095c26a88f311f2062c32594870b6e2bc40bdc58702f5191e0c5864b04ae521c32387a28b7b23bc64f4585a2263a148d9438da3863a1488f4377a36a4664905916f2262484c54790cc8317062c335811d088e3a2c12b818b06ee047433584410e510dde0c582570b7a3f520c5c25706660ddc0c580492ae23bdc03885d68317095c47c958906660ddc578818b1dee1754027945f081d062e77d8af104ae23cc47c95890cd63e5c19993d50b0a0ddc1c6849b2a9e52342eb85fb2aae0c54287818b0e96235cab28be4871b51b41c7888300922bc477d87b3049651541c6853f0e9d0dde12b866b1f2e5624479946d06ee1e8c9d28ef726fa217c02482991df6562a3d1c25711f21614335849b11e6555c28782c70606030a1bbc25728da23e4ac4858506663e5c33588f30792220c027804915e21ecc9d2937d10be0a641bb832701861a4c3d183830d5e103a47cc35111e523d62f48cc291e7095c47988f511e3081411c88f091ef17a45c3955519950236638877d011923c63ca88f091eb095c1b048f38f1a19bc32488f082c318940b048f18cd619bc0bb844305f902366358c6116e602349014239a70e3c2411c93ac91df2f2c476c391190923ae0ab815b006123a680a8419241d237646e8b7882f705ec466418baab201c4008818b082644b2471c50f0dba3282470c03f0299237e02584d502bd08de13782368b1f163c956446387ae118a011c023058d1d3e64c8c9d16f21d3c64f48dd82962f2a375c4111fc1024e375809291b716b435f410f9a423404696810f19c523663be93649017202c5cc48d787f63c2246ac8c90cdd1f766718bd919ba31cc5c541318262057a1ddc7dd07750b2e16586be8d373af48dd440faaba1a6c206921e82f705ec4078535081d234624f86d90185233699c850e8db31b642eb48cb8086335a464c64905f90e361dd8301071922c60bd850e914305c41b048839dee220a44bc5770b061afa445c4191fbd22262bc8dd0910b490c20684192055220ea3681710f65220602c84d924ed21f618982c690f7444c71391b290ef011484548738b4a478a40ed111223a2074891486fa236389c8df482f822e20ba0b0c78702c1219e0b38e9928f921760448b0890b714ac9d948598976533a429c44b106b14ac78c482f822a04c42e5482d86220c940a1482b82b200c240ecd19103a52da413c6a10ded024e19e8092904b1e4c40fc53f0a2120369ab846911222e4c67c87cd1515202e5c78b951716043c5c947ff867a18ca3fcc3592a311fd61c186ae8cd31e1c33447ed8c56187436d47e5a7aa55023f1c4310ff91f7e1dd831107191f7629987188fb749fc5b7473d82ee1e640f747338e661cf23eac59f252d1f4e1a680828f971b6c0f74083a7f2020cacd4667803e199a003c00707fd1ef60448b068f670c441a547b18b064c4a3d7c05924f1174e15e8087079607bc17086db0ba6094a333c0150ccd1ea63d286d90b291e8e63c82b88eeb07f457047718a423c6239ec73d03dd1db6a2c8f188ecf219c225475f8682100218dc3a50636047236dc6db0dae16523a9c29505b91d062fe85948cff187433f437986f202dca82473b8cc65482398c7310e7607ba39bc6ed0dea07ba392c02d0bc219f238dc0ad2b1d1c3e19e8633015a19fa372c297089511f623e84130812481a36acf0b02a9197e016865f07151b46223844101ee18da362c30502851916a0a86448d674c3c354c7fd0c6d0b6673282d88d3b1c3433e468b83c6076c34e81c28d0716c499741878ba6061a33fc1f10c6519f6358866d8f0a1d1a333c0210d991996813841308323f7231bd59f1d15188e038959f03d5186e165827d066d0d261e585ad0692186c31941f18d4207c230dc7350595180e13893a48bf3013c9f445f3840a047a0b1c1632b3d1726038934e826b04d401845bdaa8a14622c6c06b2a45155636883728aa715542a9402b80da00ac04a458b82520dd22b9d1b720c647848ef8da923b5159615a8379057515564e7846d1945) (ReplayFast.packedGroup 6 0x62c3ab93f9013607643fa944e8b1715ec319420d82ee1d5c1a8835b1fb644a4190931d27f207863c2872f0419062e0f0818b013608141e28efb048600420c5c1e1069a062c042864f03c2026ca3294a507564bd43ad875d0bae00b41028efb023e03bc2c594f6811b23d404688f705ce31fa327c18b0eae078404d9467010a51941a694a5040a04041e2807d1df6090c04c804f07b214d429d82ed0bf730046068b6518162fe45c48bb287b305dc180837d85da051a0c5c1e1069a026c102946728ca0f140c583ab26124bd43ac837d005a52943ab8efb15e2047c74480ef29ee0e241798317060a18fc02792cb0a2212ac1ec93372a9e21ba1ecc5e90bc60f621bec1e103160eac04d92f50eb25194102802d1df6047c07794f707120c5c18a83050c7e013c2cb418b83c2026ca33875727f208141e28efb15e2090c74486af031602621a2c37d0689162e2da8706892b0ba4607449389260b9c1758b2a89272d7c1728cf487e72efc62e8c5702c230c21eccc5d18ae308c35b8b6e86fb0df417382eb16510df667982e516b90d2e0d5858a868b1c7c62d43038c720b82180d54f2a710b1e38694f6852b30a42f38cae83c3078404d82951ca201ac008429583c20c4c1b082950433004428786dd2531078604d829506c207841a282190c5e0b1c1818e5101de0c02181c62f056217f4042836128320c0a163c6310c5e0ac42fe808506c20b1c35e86030b0614d435f8302858f0ac4318875707b108661a281e106c2026c14a87570622086416382410c5e188436d834b03d2501c2874219868a0ee41d081e1010a0d8404d82950eae086435e864f0c050dee2f385e3187d086631082190f32143c2888493101e125438c82370e0d0d265dc82e717b10d1e5cd8be71a76343c0fa814b07e50d160f083610792026c3ab88c3225205dc4db806f068e217c079824b270a0d24728837d02ee1cc4997873d0af60dea0f0c361068a078441b946d013618bc180c02d1df62bc42c3830129ee18e4190430186020e243b185fa906f1d5c412cc9d0bc6326a406c4d528da0d84aac804f114218fc72888e283c320343188345101a0ac414a8361068601bc04d875728da4c44a9285ad07b21af40f084cd0d7d0f6603793112a4a1e64287851107b234344a5471ba0ba445401f871a901b0d841a1806f068a0f2440693112a4a2e740b7480d86c201bc1a2809b0eae4fe49d2885f0c6616b41bed3112a490d161888345052a0d8416388cc868b0d841e4809b052a0d1c2b483bb068a0a941be8d808c9f14ac2b187fb046d0d163ab93f9274a193c0798e5106c20d141a3945e8c9f193c3fa414da0ba42c488a803d0299202e8af825d22290b7ea53806f294a03cc16f4295852a026c0808e5100d6110c21e80110f52418c8e191d1223e010436bc0a30299078636b8583274a53dc0f0834a8fc30064990429586c20a543f0802d101616b41958317056217f436d929928e2202c195809b02021ea43f243d98b5a00b41e491dd07b20b2a405c7e1005a0a541b086210c5e1b6c405831325320042405c09b02021f8414a862106c218bc3f2808506051fb60c28b68853b30a414e8c34860700b436d946d09aa0c0c0258315253200c2181c02d0db6549419b8301060653dc2ca86530bad1f96831911f007e0534051843d23a11f8614a836105560c9c18883250c4218bc3f0804f23961b6c44147e186c20ce43cb87a9810a103a3cbd2cb0f2d0a561b083c90eae126c14a87a90d5605bc3f047a98b5a0d841e487990c661f9419e4295852a00b41b083c901361ea43f680ad06751ea614a849b06c21d5c3cc87a90fcb0d1c3f0d55717f91ea624d836107921d5c19e86330b5e1ea4025831525611ea6a9288c30b2f447c8e194a11d090a5624d836106721d5c1938311064a026c08087a3068e165c05682948f47230caab911f23c246bc46590b88b2f1e641e48339067a18cc2cb857b0b5e1e5c0bb873d22520dec9c24797a23e47848d790b92386528402188cf0d851e368bf887a877702b4398437b86f60eea14ac3c9074a1cc41a388c32aae0a54a2e4757814a026a3a7c32705751c6e88a91ab0fc24702388cc83007a4152374c3ab06c11a6e05281770fc9101e323840683ab07d40ea416f8c5605ba347c77917050076323801c8d07029438d46798d1e1ba211dc579047518f6323863c8c27191c30942398e2208e232fc29f16ed192e0fc92bc82f70a8434140c382f6030a1bcc2a506f105ee0bd80128c8f55a400944a78af6129a11bc231046d096e382825a8a2f0f5c28b45ff814a42822dbc02d0cf107860f085b487b35494169824b07b1159e1868388893b162423f448fa38e46ac88a8593216110d6225852d086905c63438170883755c426a81a50485029647280a487df50cc29585fe87bf3a0438c40bd806218fc05e439d823a0ad4a36829a870f00fc6df438187520a6a09ec13d03cd0dde6f193fd255d0d4e016863e863f45c48db42ed84ce0f6a15cc305070908e6183838683e7530c22541d787020cda0bac17509f5071605b829a82f7029406e8bd482c70a941508336821f155c087880b0efa554c9018cfa815f1ea40f740a582c602943ca820511e209c41a9935118fa02bc9ea4163814a08e43358271023a058c42b416187220f7a052c66b014a0566224811c814b)))) (q (q (ReplayFast.packedGroup 6 0x394412d85f306c1096e4719474849700440388219289d08fe04d810109aa008c016809300fa20dc1a692fd28ca061ca52804d08960a5c38c8413060107ce87790810356483a0e3c06b28b2199c181818b0ed60a2a050c17722523f6ca2c844b01424e120c3c63f0be505968db91d5235e478485c865b0d861c8c2fa881881a710d43b340a1a61e01fe27a8f188047026c8e5802301a6028404d91cb09aa034c027863f00fe05943ab85f32251034e0b283230126034c072c3a103e60ad2069c07f010a026c0b283230eae01f4894834d075a0ebc1cc94a501a50236046953881a744a408085f305da03941ec8c0b0fb62fec5d98bf717f23034604852b0a6a1dfc0fa825b1712312a011c07f010a1354a3691cb01361d5c0b283110646024c0c3804f1dee18fc0e383ab0dd20edc1d083b9056a008ca618cc504ee3944233916b163a440c8c480d3177230d42348b231881071e0e381878f5201fa050c3ab101901fe04d91cb09aa0284027863f00fe17cc04d91cb10190286a368165064e0c8c04985b901420ad46f285890b0211fa050c07f02ca0c9419383230126026c08086e5014212ac85b814d0a1901fe04d810102ca0c8c049818707420ad4a6191df223e418c03f91d0830f061c0e3c04f0136472c26a863f1dee0c94188832706461d5c2f9836106721e8a0c3c09b020251b40b2832506220c9c19194a10142071c1b083990dd20a4a0b2c32506220c9c19180930eae026ca36946506c208fc00a804f02ca021419183270b7251941b080f30c8e2bc47289459030e0ee415a82890f321b6c3d985c70496174c2aa844a847f1354a3686470d9a1dac44141658672026c07986471ca2071c287851109c21b742558883006622c427581651d0a448c88895972239071e19c879683171dc4225418781e639441e588c302ee061c9c2844b261e3c643998799259d059696591c7222a46ac2c790b082c7078c94540d3985a30ac0b28c10812709e4042818b01261bcc2d686b507da103a049c4430126058ca36809b239653440c58279010a14dc1948325056217f418a81c7053618bc77d823f01a5071e190876b0eca076432984bf0d261c1a0b1c09302c60c4c18882b10bfa51b414a818b06b60d4413c80852396026c3ab807d05520a6ca52862f0c620c1c1bf874b01a6076432b82ed038e2ee48b583bb23121fb2154c31306220ac41a8808509aa026c142830f29b2160c367931d0642076435e850915e213fa0b1c09302c6062c13c875701360d4416f8e952396135403e86090126021414a86310552013431f8e5103160d6c1a882790136024c3ab8efb068d0aa619b83b706b60d4420782ed0b4643d40e3c505187230f45b48c35038e307a14ac093052a0c4c18882b10bfa51b4a7f818b06b60d4413c808509aa472c04d875700fa3bec5788067055211f420786f50a0e0aac16382ed185218bc14285b501a645ac32b8641021d0aae8ee94a527720c6214ac18b06b609e404280930ab20aac15086310a7e026c3ab8efb08fa0e1414a455983160d6c1a88279010a026c04986090eae0cdc15283b707420ee416f8e9509561b841ed86fb0a6a0bb4742916b07e611d4870859323cd14de03388de82a701c46c0414d89d63602050c15320ba463c050814c84f3026c080818b04f21bcc19587e484f309e400880710886360213cc55904f20d262d783ec80071e34001880b222a417429b90b084f3062c13c86f50126026c8e5946d069213542ac85cf29fe0d6c08086e100ce237c2ff857b186d17fe965880b22fe000c2bdc57b216d09e6049946d0316026c26a83490b9e53fc8e581d9064253dc2ff8201074e066413c45ff8316024c04d84d5069215642e792cb02021b8446f94a10f1a000c405905d216206ac5dd45cf82020c94152871902a6528485b86f51e4a15ee6c084a99c760d0427584a88ab3110c2ac40d3864206bc06994f68ab315ec255809b0202062c37092cb0b0a000c8e3911520ba15643f987b709b610f48de40039d0a413c891804107ce210441e87b91166000ca5581ab22220c5484542c7856217f4a7f862d0f0a02b44138321058e1cda2bdc4ab0316026c08080930dc20c4419282a502a6110c24741539d0a413c8919109211601040a994ca8693062c1a8809b09aa024c0378ef70f76534498e94a505be004402785830b9e4ee4152830f066e1bcca2740a981521f84366819a868f182403e821705560c4c1508067070a0b7c3188e9522d60eec8c4857b22d646241dd8347195e0b9c1a481851715168e1dd916b23120e3c1d083470af71fb45dc4347877645ac8c487dd05ce0d1a1ddc5a3186d0bf605188e085171d94349414184360504a6c828b0061083684c91650b26456a049c18b041a024a0f0c59d082621ba049c18b06a2026c77d8f2509aa51b48e5849b0eae024c3c280ad03c20c84a2a8d1d06320bf42d79559035e19fa17ec6b11e4a0bf437683bb0e790bf65e687d91b01024e0c5809b1e4a04048e5849b0eae4fe404982fd0b5e1a0c9e187370fc9024e378809285fb062c1a8875727f24c7404d946d0af65154190942f05f915ee3ab93f901363c948e5818b0c9e1bb437a870f0af60cf41a8835b1df6135424d871f0eca17fc10087df07160c3c39ecd81293a0cda38fc09b0fea360238cd05d222a463c405945a8c9f) (ReplayFast.packedGroup 6 0x331a16fd3e30c950b1e23a8c08855732d420c8413204101de440844a803f007c0d280768553078c171415d82ba20aa088c47502210a76079955e852b195c22f429398b211ec584428d97d234441c88d3c8517112c2938372838f16242c5413d827a100a069c3a301a506de12e822282a74524256914e829311bc5b6413d8ff60d02001c09b014a054c09e83c50292000a0a9c13d000655c40388db2827b000c222813c829355c406e81c6827b000c04d80dd027a0d6c145413d827a1114001413d851a04f400192fd28da026c08b9571048606dc149413d813604f4001809b014a55c40388153009205dc207850f02920a3408b807d052a1d6c36e83cf06460bb4a834295800655c4038840f00da517a149c52b0732106a0a9c00302a655c2146c09b0006037400184450517026c001957100e202940e38d8084f3196c85d425b8ede1d8437b424ba63642d20ecc1d923a904f606e8002827304e409e40a181420bea120c5ad067a1cac319423f87660aea116ca3916dd086631882b505760ea4a61420d8a42128a0ecc65b23bd071e0bb8667225106be10083a6830f05dc19d41659d4e382c32880f6828f1e4476140f188c2117ca2c81db03d234da054d2cb043102862f4837b1a7102661e487ca81271514a2c4023a1ea008c026c5810af21272011ce5101de216a001c0930eae008c1ad8003010a090405086ed0dea01340278569013651b426a80990c7e01b47928efb1ca203c40548177015a08f43008203099610dc15d8de515520e3c320954f041a30da054cf25064244a411e810f057608b46e8404d8006008c1ad80930eae051ca36809b009a12ac3ab80930046000c05080a90dda0d6c120808515e2019c0b280ad030e43d41f741878a121d9c27f416581363c9404987570046000c05080a9047a02140c3404d81261d5c0118003014202a411e809b009a05943b291dd0c0251b404c823d046a1bcc1ad8241010a3bec0d7822d038e12420d7c23d046a1bcc1ad8241010a4b940e38de482cb1d5c011835b0006028404d8093048202140b2822d28da3bdc79281af0895061e21587370896149c78c41658046028404d8093047a1bd437682bb28da3bdc792810e809b1d5c01180030142024c0548235009a00cc37980850dc21bec1ed8591038a3a148f440a98de60d6c1a8817722523f6c1e5938506421cdc9a0946d0c0a51240eb82988143008c1ad8003012602a41958327062e0aec0bb823f0eae021405040a98006008c1ad80930eae02a40a3c04b064a0ca415d8177030d02a6001802306b6024c3ab80a90956051c02781d928da1354a6783ed1dee19e42bc8de52251043e0f783210ce502a63ab802306b6000c1208093021e01341918313028e076404680a90cfa1354a67863f0a7e39443ab80a9010a3bec0a486410712483c74f8cae828f1ea4001410f8eae008c1ad8003048202141a8809300fa059402781d90152040411f82bb056a32a41d0946d09aa026477b863f0d9a01b4a6195871ca2119c8b59557028e043a0e2c5a5038908fe3ab804f030f44a4333809882cb000c04280230dc2024c3f38165030e44ec0e2803f008641120e2cf892559061e742861482cb22a474292368007061c0b282030005061e0b283290646024c0c38235047e026ca678101095646dc83191af069642e20ccc199038908fe04b944e841b30ec5dc8b6918e631020b2c7570126008c1ad818705760c9c19281650dc208d411f804f0132017c04d8c9509aa18fc2b495590742394488b8873041a12ac1f68579073a0af4a17864120c2553c8b08ef5007e10ca106c20d04ba30dca1b8dd0847f1f9c6c084d500e202640198219095642dc71d84eb0f6108662478e8507ce448ca71911082cb061c04982bb064e008c37081652ab251d20c3c75700460d441ad809b0006013c8e584d50c7e01f47288186835f1cdc0d7842b0aa9078620691cc82cb4b2c18883252942123c742904f2242448c88894e31e21000e00181530021000e0b2809b09aa008c1a886e10126515c37a86f3000652746c040038fce04047928d810f7608640014187993631d45bc92c3193105961928311064e0c8c011835102ca026c79284d50dc21bd46c087bb0432123c0c3954f03c1086625490b6830f104c2474165864a0c9c1918596811b1d8c3ac86f68047024c011802d013613540b2808d0576013431f8e510432061c15d94cf0a7e0044036809b005a1354026863f1dee0cac11682b7046a02143ab8361101a54eca4685870eb61d8c3b586db265a1d1c14684671d3e0a74657831e8433024c011808d0576026c01684d5009a061c10c407f80fe530a10cc0930046023415d801100da026c01684d5009a18fc77b8329065608b411a81650eae0d8410c887d0b0e0c0c7da931307ea0eea046c1650136008c3ab823f0496013c026808c8497135404d802d0eae3bdc31f85f3118508fe97e912901e63942046c16502ee021404d81010eae008c03e823f069a519497b837d011908fe0b280850eae008c049836111860d0c050416581361354011802d012608fc11a82bb009a0cac194863f049617cc04d802d06c2203419c816523bd092e0498023047e0aec04d802d09aa013431f82351ca2004403680710136092c1b092f50eb62d8211fc4d50136008c016823f2ab2013c04c863f00da)) (q (ReplayFast.packedGroup 6 0xbb688a91ab23820bd482e41cd839a349c165c5e31a4907360a981cd082644fc914907903af167c2a341cd8826073489284c90cc6166c40b8d3b0f421a7c2f541cd8b3e088c3f581230992419c2a391e482a7054c918914f24ae47dc2ce83e50ad9054e2cd8153226e48ac8f382f520e5054e0a983e5095a493436b907e83770374032800306ba016c277835900e2004428887991e4a07bc26783830a5a1abc3fd83a103ae0ac202dc50f10923a9a019c06500060d7402d80330c5e01940388007269e4a8c0088631064e53fc99c85010ac60b2a0bad22321262cb48b180a98d8e059c949405b800e0324019c00700ca01c404a8019009623342758033000609c412b80110c6201f41a7835908ce016c28080a9216e05742808b3308f23492054d223271e424c59682590d8e059c34f87790a76458c949405b84ae14443cc84ab087a14fc02d8b4102ba4124911909328e62cb202dcb1d0026095c30483fb0ffa1c1c0f6861b04fa1e941c786f900b602a40ae81750bc634ca0bac477073905768df813d88ae446a02dd04911b20962003c0070b9a0194a3d86550c06000c1ae83d128ad002614382da800f01940048003012218c403880070b5a00ac310835d064e00b402d86ad0b2a17441c6843d02c9016e35f889729ba1a0427d8402800f0194001827100120c84048825700e20044318835d069e0d64317862101ba3c9402d80070a6a137c3cc8383087a14b435789391d4e1d7c24b87fb0b9618fc558400781ba3c9477d802b020204f4103916d0a56394487a80070eb603bc49c81750d220cdc15291a3082644ec83a945b233d04f606e8f251df600ac310862f0f3204f41c18938827b04f40dd80af05a20dfc29183de827b01c40b28ea7085a01d417686c50279016e0018091005603741ac835d00e2004418a8325005a0ac4033805b0a6a05743cc80bb02ca13140dd405b9df6016ca7b84f507121d648b6854280eb00c407c87e280130194001835d00ca000c138827300e218c403e834f06b24a8c9a780950032012c00486950b5a0c9c03a94f7039a12ac29f8492839b1afc44b94dd0d0216d41f5840280eb01c40e681eb285e07a403a85d1112e0e3626184fa8013119c28284ab071a424c9118b2d02ce14fc29a916300124122282c597244609649c7869f109e104c91c446783d650bca10846689470d740014493871a11fe8499223165a458c363816725264c5c3bc93be88cf03fc14282a528010ff633b83fc87ff173470543fda9c2088a1fac2a700430124001934f04e2008416d43d98b3e38321e8c08528f650bc0c440079d12001a032cc8f00c90f361e6879880cb01941528e8b01fe46ec1e88065054a3a2c07f83a287a30eac0cd41478926307462e82e9161501960a392fd00ca46ec74583a303350eb68c2841307e90e8e1288d3484b34efc59d40659d16019407fd36b08cd01960a392fd23763a2c11582ab01fe18c4142853b00c903fe07d850525fa08a469a959f26d60a9c14280ff0a760a3207fc78908fd03ee1fe80fb01fe0ffa0a3d1bb0746149c25182a1074619942cf82a70e8a0af412c81471d1646ec009835d06a21a2c95687bb012607ac3f58fd51682017c3fb8b032882041c7498fea8747096440f82aa84b318c41158e8b23760e8c251860904a2149c69a834503360d3412c831307a217a41d6425984a234d4293834505623f5405f8259045a031c96483d88a4f0d741ad819a87e7436420b8fcc875b0d1411680c7075a0fcc04494350929128e9b58e8b08cf119cacf857728c10e8e29383a306b60d74251452787460a84293835923763a2c1288fd504b20fbc063452787460a8423784a3833646ea237c27504a23a2a1d1c2850c620e8c1ad835d09450e8e1428631054e0a84155846f06b20d3428884ab237608ac332809304ce3a145a083a3075911be15582850c62004c3cc846f094746ec032822a88df0a1414383cb054209d4a1d824704920dac237425984a209d40cd8345018e0d343c0822d04b2322c25145078986537226ac10d02163eda078d4c301e112fe81d84ad2069102e7e2810b1f5d0b6e20582da89530c1ca7b4259868a12541168c8b04b2031a24ac4951845128e584878115ae096457f44a18f021b9a24fc2eb05ca33ba24ec26b04ce3f72248c49f0e0d11fe1e5802d0c3e18b413a82b1048e092414381f105aa1784381847f015e1432247c03b008a3f020f8c21b04920b540f8447f82ba186a237c15d0c361c1a234c1b500c1106e18294f684a3106c68640fd88c2117c07e825080cb32bc614806505d61f3a233d36b2b3e184ca1082da88370d3c7434245848a09d20e1c1e303b6070a134d529223609a47fd43f5883240921f7c47707b311d458343cf8c76228a07cc0f90e990eb61d68aee87770fec36c41bb874e13ea0dac1bb036a079a1c2cf8b095a3de2146ccaf0bc60a32154c02d04720e1431c82a8875b2c2c1c88b008753010482943a78ec61dac3b780ae874741cc083901e873b236459d437fa9b21c5c348436f8bc21d1a05ac0b506dd0df62b592c500f10dee0448b6885f717c417d43739f9e12cc81d434ba042041c83a4347a07e042485a4343980e0cf623b8afa863f1d8c2eb431983ee2b9a180c1ff03f22b5217dc5a50dc64ab2176c2d10941037e06f805c803f008400f42e38bce) (q (ReplayFast.packedGroup 6 0xd641ae834f19320e9c276412586fe13cc29c82711d4a0d641ae825727f2140ca1795191b02515c0388e0b1c76510c2809495216e2c5c65684790249140e9fc86af04e20d641ae8d812a3205dc16e932f0b5a14d437d8c9d295e324a279c37f1f2e0ccc3c981ef09e305dc46444ed993a32642ae88910f9a31d45458b7889bf3dcca22952689b7170465344c981122de21eec0f306420f7418144c58eb621d224bc781092d052664d8c99029232420dfc4751931056e0ab815b037d0ede5e58b79192607d446e83b6895303d4a178492892f1e0c66340c188d63242046c02d1cbe0234060866c892702c4a06445d8996112a1fdcc8f06b20d74248431d8b5e001a082c3fb23cd035e647831d066e0d641ae834f01e6191c13a811d18fa2e041248247088a034421f80d7006220b408280ad0d510b567fd82d188224722082c11d020a4b5c38e8c7d014a1f7c3cc82d503de0b4436f845d09da32e2082c765020a4e12248c48506a511fe32e82f0863b0474224811d06460d64114831318fa124423f84450a7e31f418e8bcb0a7a11cc115447fa99e11fa248c22904da03cc19091570eca397223fc22906b2047406d91bb014a324c5bc8bcb02964c6c64d447391da327a233c1ab20ed117627985d10d121b7a1a9c0a5193506fe0df83530369106e3ae87650e8d100e3da935a86830d04201436f805a16e41b743ff9ac64f4a11cc59d0b32166c91d4133826608e21fdc4190826400a1fac41920450fae0e5932e85c71c8488582e287cb001c15a43df8b4e1e9a120c7630eb209021ecc8730b32448211cc2390b290f561ea81fb16690c660fa831887ab0e9c5cc431f8e8e0c7c1b743bb82ee54641e581ee876f31d45bc8c9d0d1e327a1d3c1ff0ee9061e0c390b6873f3fd4084905c873b0f4c1ea9218871b40cc842810723b10dfe314800686970d2c8e1430f820e411a07ec0fd241d044e39181128503098414041b78b3e06da181c647060501960398064860b19441dd41af81b206ba180c39f0d4908ee323823a837718040dd42f9869e000a09ac21d02690bd610d874085db084433d42d78a921c4a089c5a102250abe42a8e0f163211cc651427da76e0d1212ac2e10ea6078c98a41cd82ee1d4ca8c41cb8bfa1bf49ec41c383fa0c020ddc2d72abd05d625694ec82870ba459841418eb60e9a07ed0ef24aa04ac8a583d92101033e9468d0d01f903265a5846b1679019e033803d0086414a033d091007e411a032c2d30499016e12386428067190c12a40218886001e032800306b200cc06e8021064e00b418b832d00ca128c01985ad000e18c477d8af1081e016c0778e510191016e2e58507028500ce0108065000e128c019840f0a760322019c021064e0d3c03284a30d2a09cc003863100fa360423f83f500cd00860328007094600cc02d8021064a0a94032827104e6095c00382bd028210f41ed86fb04461fac3f9883f019e0576950841321c1008603284a3000e008429f853b0a22103a0a9c019297105062cf859d0b3644fa067c17524321034912402180661dcc03284a304e6001c0a082a7019e008402d40cf805a023c08b80cf039a0cda0a0c03306b201942518273000e18c402d806785620a14146847c80b706246c0403386b20194251827104e618c40338033076e50f40a9853f0a764c34288850480670d6403284a304e209cc003863100b60abc207803315e23c94215810104ae10f40a084ab0a6a0f6c2cf822308ae1fcc3db8641244a136c83941418a2214342b186d905f21c1c53086fb14921a7c0e540338c62001c032827109460d3c1ac805b071e0a941d0807d05ba182421e845f1b0200cc29a852d1682057202dc4490376019c0328273066e00b4310862f06b20d3c2518271000e18c4158805b01220c840478af105da05042878799074e13fa02dc06504e60ac40dd8067066e00b41ac834f094609c40038631254653fc0e1805b0e0e1b6446641c3838609f42b1879885db081c0e68e5101de106c31f41cd817e045431a81c10271072e2f18d3a8387199c142809500320c3a033c065094609c4003804b064a00b40dd81c300ce133c286815f0db212420e1c04b012a070c29f853b0a21070e26780608377001c2074175a5121fdc40a919b287245620aec2592092424c0fe947927421c04685415385ba0b8415381c280ff03e42324033a44609649c7869f0ef205d2003c065000e00cca3d845d00fe054c37994070191054e032800700e2004400182570066173471d863100fe09c41ff947b02760374a81845d280e1d9477d85290a86140c1e884cf024a12ac721810102a6087418887070b6a0a342c24153866e0a94209905d222a516c8c740cf819e20ba03fc03300ca001ca3d86550b9a38ec2fb800304e2095c038801100264a8c9a78095009601fc2d686f303960f44343832729ee0d8c09284130e3504960ae90b523a612bc8df407f80ca01c4003934f2546004c019947b0caa173471d87650ed60044383869300b70c44254403380ca001c0388631006601fc379805b019a140444b8849080101fe0328007000609c401983210122040412b8071002218c41ae835900b6138427584f101ba06ec87a8e510a023bec357893901de18fc2dd8125105a0ac4a7b8363060a01fc0e692cb05da054c22b881c82a74b2c176841302a5) (ReplayFast.packedGroup 6 0x106486641999832333ca90826328e506567af85771c75064e12f882e82f71c140c9416f833a0ae20aec3a707a905260fc831882830f5c1ce401d814a0072071c05101c606e412f81b281a7216c069411b87c6057207ec77d05ad02b62d483fc8133029415d801d0561020e0fa81f715c10096012840d111500963759140803b008400e81950005007604180fd0bfa008414e801d015a086c997868307f602343978739013200941b040fd8042020c18d932e8107008400e85af0c56020c7fe4025a5b20814787811a803b007443c8140803b03f4012811d028203cc00e863102ee1b4417040fd804a00740a08083054e4b42041c3fb01050096001801d028203cc10d80250ca605dc153828725f2001c18e85cb1ebe2dd42034025828203cc14082e0803b11240a0816f0c6200943049355163a007414788e7029100760a0816f015a18ac278821b023a172c3189505011e02445788efb01e60f2c2fe80fd003a188c32281f10b660c346a582a0803b1c341e586550af61cc42b3801c82df00840a0932f0b5e03cc224843d023a4a343118d8082cb1644140942e82830084787811d032a13c2093c003191d03f60a086a10a1d00963aa8f0f004a03f408e40258bfa06647878025054a049caaf89d0824f14fc07ec0fd0bfa005c0259455035e0a6a07ed3951e1e08042fe811f000e557a056c5ad02de0cc40bd932f015a000c0478127000e10e4a5694b509ba131c2558af10a6a03f40b2835709f503f6883859101f905be2d685fd043605bc355859482df18c42d685830e6a1cac11b85b3024e0c5c1f540ad8b46049c2d6932f298e1aac18b80ad02de09540e545b381e60c0a2d1c2a70239065625181948b2f18ac2f080ae8b2710d428844f989f613e42e884008b2302942c7c6410b170d64001458788263f2a264c4c9162515fe20990c887030aec1c082b48af750bc2ea94588adb43cc2b6841321bd15b62b68445209915b62b68fd3055e425c027857b04ae097477b90a28af715b47e990f3086e43ac15790970b3e151c85e457584ae000a2b6c41921e515a605281250abb1d843b9866e8ab3105c816455596f2022458f454f892a2bfa1c2cbe7279a2bca12fc0bf088a097c194880684bf43e412f832d088a0004209838484bf1114000821f08ae095c001825e8327064ca0f454589a6012c46f9395299e0d741ac9303092114de2018c9a82af14dc26980db04020fb42bf804b02ae18fc08f453789a6026c0a9804b02be14eca1d452981e60482289c79326a1117e07d94588377117c0dd846088cf119c86e4429807e534c78a43798cea32da065d3530fe61edc3f58843007e17bc05184292732032c289950c86e318a440142ffa3a216942a742f58b6613442ef428184e2000a104c37105fd075e8fb828103ae0822140c4192019075e1bc912b05ea45a412e91f7083240340eb91fd00f247dc20c900d06f244ac17a81d723fa46c4331810122d209743f587ef25121fdc40988ab05020bc47a49197057a47bc14b80bb0c0e03746f241518b4a05442be452780965472291c2a701fd0bd617a900d00060bd4138900c8a0f0af41784505830e3f9a1bcc2af201a0bd620c91f6855f09cc00141d7a3ee0abc223906f087247bc8d8800304ae09cc0eb912a855f47dc20991ea841347dc206841323da17e48f541e784e60fea08cc0af0681020e281918b0232020c1a68fda8233000c0bd85031fb6462c0bb81e70ea63f5408c41e7838e4fe417a85af02f6140c7ed918b02ee0b4c0f381190d65079e8c582d307963f6ca9491a5055e4bf4104837903cd0abe7ed918b055e0d34049411982ee4f5408c85030fa6462a281c00302b10466281820500064b642fe8f0f0231140e0e393f905ea16b40bd8c09181a05dc8c585030732253c3c88fe28a070e646048afb25fa301c23d877b25fa301c57d8b6505924ffc90181452a4a2fe2280c70107222002279c41b0cd10fc63ad83f0870752fc9fe8be28553063c9b840d781ae09b40c3849b10064dac31b40d7a85e0aa43a98bc502ee194c22180d70802126c7fb42a9864616c418981870551039e0b380e686770cec5d983830bd22f4a1dbc67702521b521c1c35b17950cee1ac8bca832b01f41ac834f067614fc29a853d032906fe0df8c9a832b2c740528b79193246249ab88910f9a0654a3b433b869e0d6419d853b0a720eda19dc08f0a221124792843d08860294a2b840f02ee0d5c1c1833b27f21002278c003023904860018120895312a4276c32506b64bf4a1f44a98952136427744a9895213b419284ef272a533c98144ef80060aaa276c4ed028a02945b28c09180e11d4617954c89db0c9497e44a980a2012c08e43dd81ba12a2150c3dd0a1108be2d088191036048c45585751176183c2ec86a283c7025435c850d0019061e15080d7045e005ca8281871006126c7cb8e5d03c618642df8e8a830f0a8406b822f002e0c4c24d88030b62061c15080d7045e005ca8283130b624cbc73b849b265239920c3d505265e2d547ed91ba81af09cc19483cb06560c4c06b83cb088604961bf8125030e0d741ac834f0556144429f8b79163a13b40448b12830f04948dd837f024a13c41ac951905563a2c07d80ff09de14042758c9309e6567c13a83290656061c0bd44f3887a4a32278c4f12b110496092807d06fe))))) (q (q (q (ReplayFast.packedGroup 6 0x3e42304097a0ca04248eb406384ee0ada029c107021a420a01bc2af0656035c0318105006e409481994cf0956014c2228fbe80a70cac15780530626075c0948e1506e900de0298313065604140eb812900c6035c1578097006e1064918925d299e12ac0aa87c1115604cc842838d06e904ce21d91d926764942082c0d700a60c4c2cd8105026600dc0a094cf0956051c3918fad076e10648f8885923e5051e1918141055e080c4744141855e0c8c1158053026600dc082859b00c6035c189832b06521c8c0a0814723ce085433b83b70956213c21f922507ae17bc0d9822f233a45e414f83631cc615e497081e7287614ec32f4147883204ca0a0c10500a604cc03180d7012e0c4c0a0841920e5050622580370b361c8c7d683830282479c915919d009a062c0a3881910620e5a0a3c0bb22f21b0c1b1833905360a6411480928283196caa48e028267041403182af00a60c8c099900f203e1c8c32d856b115e1edc0a081470b8a3fd20a0c2af00c6166c08281330646403c391901f0cb60c4c2b588a7200619dc10a80bf087e07c480e85c307ae1d0a099c32b012e0c8ca6784ab0b360abc0298313088a080c260819f02661a9c46088e910123eec70b9034820b0abc04b8323065604140a08187040604ca0c3c141012e106410192588283018c15780970281041603182af012e04140a0c3f5245d04162cd80d7055e025c02983230626533c255853d0282041480590171fe219dc1db86a7251e4a120a0d4cf0956166c157809700a60c4c3358105201640c47ff83b70cc600f4664829f1f7904162cd8037076e10648fa40638626014c08280d7254221043e38887012e0abc0c3814100a60414950883b115620f445984b300c505061f181b8820b0cac1f182af0759035e19583130646014c04b82af020a035c0a08413202640cc80290310e4612cc950867707bd0506082841701ad02de25980b6820b533c0828437012e0c8c194844508ba07ca082c4370282041415783230332106480841998cb6166408294cf0956014c189832b035606740cc844520f90676222906883331c8c33b86a70bea22f2082c445020a05042f7865b0b36533c25582af012e014c191831308ba130447481ab0e46183c45688b31d461a9c33b906c8283533c04b80530646111422e92170356421a082c32b299e0abc04b80530646111422e9089035623a206bc2af06560eb41578313020a06740dc80970652085433b81cd03e2035c233917b087e09b4394819881af06e43918677012e0cac11c80d70ade06bc45240d7833a06e43918053042a19dc0e681f10646050420c80d68283025c1958239087e092c11b83d7028245dc1368728849717bc20c9224846f085495c41f1812e0cac11c82af203e408c7db8fe9087e196c391826d0e52407480d81410bde17040f841cd8cee085404b832b04720abc0e6901f20463edc21f865b0e46170c80e83d70bde07c644d88a70c1d073604b81cd083248ba0e6c053012e0cac11c83230e4619dc10a85c30832035c21f922507ae3fba0dcc2af064608aa0cec2af00a60c8c0d5822a833310449104187882e402a099d01520761c8c81c411b823604cc1738b252ade2c82099cb2f2ade2d6208dc49f05ca0bac0cc40d7a0e606ac90040638e46168403140b78b4e04a433b8392812f025c05b8273093502de22180970b620c8c189821701ae0d6413680b703ce15a409981cd2375035e04b85b10a32035c08d809701ae1a6c8dd414788263eda04bc229012e0dfa08dd18b237502de11485b106460c4c2828187016e0fac9ec8f970711025e04b880280a70ca4157805302363f4420c90f082674ccc9fc813282370abc221832901630fcc20c8586812f0dc4010405386560ca42b68053033a1c8c058856b115e20fc1f1811b012e051a058c65b0c120ca4125405380a610dc19490d9081a435404b84191f950276987829709ea1db2029c32900a608dc0298329013a02c40a3c3f3082a161a058c32b065215b40ce87231e9a22bc41f80970235014e194832b0ada06743918053013a168482290d721b21fa4948844f115e43543db8ddb012e3f2a04ec32b065215b40ce8723016219dc04e85ef0ada1684a6784ab25761a9a04ec32b065215b40ce80b10cee1c8c2d090b3013a22f4455856b0cc2439a058c05306560ca42b6819d0e4616841899041218217bc0518617115e1edc8568035037102762b886a680a7111419583290ada067421f814703ca19dc10a8609064602c42a0841b07ee014c39185a103e2435c85390d907ae17bc14f809d1e92196c95c81e7115a302445985dd0d4507c619583290ada067421f814703e208de20990e683e30f4c33b82150e4616842f78f4d257206be45688b30bb61a8a0a3c329062606ba058c43f06560ca42b6819d0e46182418980b104520a7c06e866b03e2079486090bf215a1b4c15e814683e3429c20b80031f85079639185a10be22f8c45381cba512048c0e541b386ca0792058c43f06560ca42b6819d0e460c8c18980b106560ca42b6819d0e460c4c0d98677035d06ce2d08617115a22cc4f089dd0c124ae435185d9036502c630485ed0bde17c487390a90cb602c419a8e6319920294963926510d9072e33b828283730abc7e341b38cd633220d7d0bf0826430a0cec32906460abc7e483230652) (ReplayFast.packedGroup 6 0x17bc1eb859b0b86084444d87eb036d04ce2f783d7044a04cca4587ea845701ac036822a84c30214aa094590aa5097e19282ba81c74a8c0e4944300d6038a12ec03928fd096e8e084572239032e908913120e2032c905409780a6025a12ac347021a0c3a117c6b9269d085e21b91ce810f10bc14a400d857a021c31c4005800a0032106c0050c9907ce00287ac83cb001444f41d383a621dc88a41d3808e010c8584141828211dc23c8cc0839301b4a2141a78d260c0a082c11d023e03d42c8407f96ca301ca9b8bf8806b19748414005800a107c01a84170a15015625e8104806b015403f400583a6079427e8035000a072420f84530de612f404ec4eb0a1900160d3842100fe00d403884872ae20cb413880050a4a139c04e8e8f0af9079601a841f03ca52d428541e5883e01fc01a82f51b5d074e1958034839310840d3c41f00fe069c02ac055039a00d20d3c4090a150276257848a80ff01fc002832d006901fe20f81a70392108401a809d08a6130c03f868507c613aca6f844a8393102403f41a7813a114c03f80350b5a1cfc26194dd0812105c20f842109fa1bbc03884eb09ee08ba04ec48300fe12bc245886910d6212c41e8f1109022184132407f8a1610dc285848308b200d4292807f295a097203fc4d70069010639f84cd03e6236a01ac04108a2120c01a807f08a6027428584b321f2001204ec041088a120a03fc4ad00fd00d60208483006a01fe222850a806b114401a84810b420104241809d090e011c03f83e6813b01042418451006a12041948005254201fe41c8843084610fc22c404188a200d4240804108a6107c25c807f090e069c285809d000a04dc1308459041a13ac2048420834f10dc130845880ff114401a84810082114c20f84b900fe0274a67850a813b0104229841f0972168405f85490a960f8c95084b304be20e441e852104fe1e7409188b31aa6138c27586c3295610840d38ba080ff085c228803509020104229841f0972168405f854d0a92001409b832f00ae09ec39187e908b210dc290827f041a138c27581e50932062c04e807f28b2192420d8ced0a4a09546bb82e916ad0106020850b039210dc22c41c98082142c2a68db9109a21ac24484ab04b6533c2434041808222d20d3c1c903a6069ca3e8411288d09862a6825b9b7238c442841a78a9a152c9ba40358886142c13080050a9a1524132826d0146109442887b908a2169c12d84ad0082107c2298525006a361427e81a70a4d09b6224848284cb10f422c4261888610f4224845104bf120c22c850b0b4e12cc12d425d89fa00d60518861252a00d212dc861108e3d3a12ac22909e109461328224849702240fd889111261f34938818303a20702121c22901310676304819c8483090c120835b19b6324c1ae800301ba4b42121c24328ca0d6460a80a50bca339a121c0a505950906693946519d104ce2d28610819304cc06441f7867607dc58942398cce025211bc25104e90006000859682630004098411980020462092c0010249056e000815a845f00041a0422b800211a20dac0010369007e000801e8273000409c421380021ffa101c0010481043e000810e815f000405741f38002084a0f8c0011d1104fe000813e83df000412141ed800207ba0f1c6c10e9507761798695028a06420ebc00309520b620d8c1f91e2e1f5c0d841cd89a24f5a05ac001016a0a6a0e0c1fb117106ee1f78b0508f2315a0dcce070bd5064e0c98002836707d4a8d4009802e00220cec88f0e122234414819d03610026013800880b7016c33c41af800200b40c98115022e172c09c8190833b4e9c9ed419984ae000c01b8fd4832300dc19b4187a8b20a5c0dd4151a19a42bc2bf815121a210642cc8fc9219e000c12b8445208610dc10190cb0a8e42320a8d0cd088615fa0a0d4c9163504ce2368190824319d4258812b19a5020e04d91ba801b0f0c1e7400b8106458c5b1400180160004265800c8017002c0f681dd07960f142ae81330242066a099c00d026605040f6940728750506000826f046200dc13a83ed0af2013c9ca83c50796002c2ae83c72a324a8c14d8445056904ce00580010ee61d841e583c5088a3c940a0400b806e09bc720825d00163ba40008133296a0032099c1330dc209bc11883c9078a09d41b04133801a09bc0058ee9000208c41e294b50de609d461f400b9c8204cc7088043000209bc2e181511db6536c75f86770886002a0a8c26f1c8209740998e11008608843f888b30fd6219400685a90002051e33a812b09620de424686e109c2132c2864133800204cc269800c82673904099800d00020164137823107921dbc1e28361064a09d40ab951d0a8a078a099c26f0b86097c6f0803f062a3afc00084dd1dd2096c33b84d3273a002e7718463086e3b42000c00b0002104c76a400b8266002a007c6c70941002e01b83cb078e061ca6183c50aba002ca8c800705760c940a3400b87960f1c0c394c304ee00041378101003a066432e800b1bb205446f8400b8cba0f2c1e394c304de0984000859d07a601041bb8e570afa23846d187eb0016003c2f682ec833337fc73882fd1edd061e01b87690ec21dbc1e2855d07ca3c941dd4133817e04ca0aac37f0575051eabc81c0828319bca8c413384be00dc0e0410982a6057a082c4eb2a0103e631284f281af)) (q (ReplayFast.packedGroup 6 0x2f040fc81470ab5039e0528b0908e219c462440d99816150462f8c3f01b22c241a68b7101ce309206cc3b101b2075a0a8c0e10341053662c8c3f2612302a0a3c8910f9a3dcc09ec34d184904e63de8b6e826705ac2af40579682006200ac01500ae0164028832502a9012e7439266803708eca178434802f170c0b8401580ba015c0258275046201741ae834f026604c464e8c750262006c00b8015028a23ac5bc81f710cd04ce02e804b07f504c61ac805c825718a402e41218242011c01f907282430ea489b40439906010c3884111894640f2084c3531625038e23b824b2911035e02e9499193201741a7803716f231d464d873b279250d2065d46509220d7402e40c58eba396a04ec03701390046001808f0021027604e80dd07560262056c19d0c9502762c5811d088a162c1fd805d237502560528c0716ca2fdc60481fd0221011610e804480ef3434127846480ab025404e920f00ee015429a8590813b015429a809500ee110c907866b16810256265805480ef111403b4045822e03440224077806e01541f48437009e110c02a8dd100ee16340a884d709820aec5a981770ae501a602e801880ab01a402a804f272a533c0528151005a000c201808f260632b45c2814b03c60cea034c04f295a128c2fc8153012a01bc9ca94cf005a10dc22284030cd6035c15d8b1b198e027465692112426482c898916f0d3206da02ac04f272a533c02a8109014a237c98183590a6d015602a80e101b6038a02ac00300aa2bc402780550a7610dc016819704024e54a6781f10b22032a02ac1c9009e025403581b4803300648ea403b84ae000c1344019815a12ac01d812b216a031427584a5235a048488d801923b212cc33b91bf06d2110c21b916123ae06dc8e7401980d200ec02a8019039a5212095c069025601648dd412b807604dc05684ab02be031427585331d69048601d806910b246ea062c06905a902b60348ffb006e0b4406291ad007613ac034911b015a167c45994850976143437086f329564762062c03b09d601a425284bb290902b63f880691ff6355c88d403b806e01a4056803b23b213442558269027900ee0568069007600dc88d813309a604ac85a403b815a132c3f9883f015a12ac0348ffb237e00ec2d383e6815b474c06291d9006e446c2d480ad216a04c43f587f110ca22cc0904131815a42d401b911b018a4764034812b84d21542056c0691ff64c7c062803723b20c548d6806904d2446c7fd8443064a475c8da8723015a1b8422184450a22047415d853925fa1552062c13923a601a47fd832d216a12bc09591bf088a0c5c8308037026246b488d82691aae08543ea87eb0fe61edc0628216827301a409c803704d104e609c90b509ba04ca09cd1d3027246fca67911b0b3e360c222813082730f8c099d48500d315d4034813d00d246fc0ab90b5095612cc8ec86f30a1a055c85a8069237e12bc0a691d280d3000c139911b0b3e055c85a8043050245842e182110aea52d48ec806909560d2421b91d70266473a034c57502ae42d40018273223652d48ec85510fde22ac3f587f70f3a167c021828122c2170c0a38f5f097606542d791c923ae01a4a1c8113236a04e4370850d09c20fe42f182fb255e0b3a0a3c57502ae42d40018273223652d48ec85510fe222cc3f588650b3e051c8e941578356055c0de8af102b5055e0d58003065a47640ab91bf04ae149c8e984ad0279055e0ab83250a8906ae0258095099e08aa09ed1bf006e04f209cc2210fe222cca558311235904c683081ab064e46d205ec0bd01e3049404d40bd85f201f40018359000e32640528c7516f24b0c64d40458b96045409c402f8b1a3aca014c047091d009e022804322e500762fc8071009e009c014802f01e2007401780030bf203c482f8037209e03bc728809f04ae41942f790fd20c216443d5844d207e109c021886310a100be01480270bf201c4027802f0872007600e80bc805f17e400180ef1ca2027c0808257006e00bc214911b0b22113421891192a263d22078c0ef1ca210c42c89060805f17e4080800304ae00bc832859f070d00be01b802f22aa52d48a9402f81e2132c017803700e203c40ca91510962000c8908271220a17e41f682410aee0afc200910f07ba43d4a1d402f800617e40388037009e425401784ab07da15dc200939301ea04c4103943b22a500be0018037224217e484a8d7d014a454c2698cad064a00ba078c03722a502e6a2c80f0813b02e42368ca48047087ca9a9085007e08843f788ab24ba19742d28f8925561b848d38253075a1bec038925b013a510c011943e84a7087ca9a9085007e088492e87ef11564cec21b9250813b421492e8f1523b215b49188457095612bc92d92571f123a5c370809c83730f041df8cf6834300dc935401f803e094a0b8c2670b3e06e202ec17100ba0d6c17141798a6a32b20b8c05d0f2a05dc33740c383e653e203ac34d18fd017602e80a500ea326a03dc3a50d3901d602e80a52252000c03a92d7193101d65fe8475000600dca94405d9fb619acaa0805d0af609b42a98fdb02ee562202ec26d1fb655044db81770a2619bc2a9826128b2024c473942f251a117c03d8439088205e406182ab061613ac2628037065a017403a81a102e109b604d80372a522ff2132c6c71516059c119948e836f) (q (ReplayFast.packedGroup 6 0x343a013c027211d01de02682b480e734941ad835907fd01a605681608043001c11e401b8b9208da003c00700d2110c2b440078042001c03b807301ae006a03bc15900ee111c00380bc80ef047400384430179001e03b85390886112400393f921ea047403fc6af000101de221812500d101ce1ac806980d214e403b807f00e60174034878f0a06026c04186ed042616bc8dd4083888613ba03fc073004101de039802105c601ce22180690c521e4c02e88d480d301cc034812b003101a6010806900e701dc03f850300e6154a03fc0730a06033c0cc834280ef01cc21c805d0a06020a039c50306fe18a421c8b410376033c0cc404981260106126807300ed006e0a08018801301d461e801b177e01040048b0716de07ec0248c4f06b6018c1a68c23271655fc62b401b80822dbc0248c4f003630f2020cc3d06b6018c62e8541177e0124627804118ae2dbc004878102720612024cb6f0a6a315c29e8c5d0092192c44888c70f9a30f403f80630efa268c4cf82df18620d341cc8c230d8e1adc0d981dd0dcd01fe1ad8c3c809314fc5df40418a6a313c29c8b6f18ba006e1ad806317120d346114009813a30f2000cd811d16128c2078e8b05020004a2c80410036032c003823b00121af406e85928037010400094591d16103c0018273050201fc3b58177000e006c024885307c9012603f8177081e3a2c140800100821dac003801b0a72010403f8177000e103c745800105021dac00d815300920b6c14282a325fa11f4070828c80374a8c288850f003612e4117407f881e3a2c9518153000251643238003050200c416e8049009a01fc429859280ff03c4745404180023a2c20782810666144c30c81e928bd0006745800300020294092866a80033a2c001818904e60f6c140857500024a8c02087e700fe0d3c1ac8223165a488c84987eb0fee048c05486950b72039c07483e5009a3792074c07d269e017c07581670d8e0f040c187c910420cfca3e86771d260b0c16280c303ca04b410440e78eee1de412c83b901cd02a67458575000609cc3f383db04461fc4419835921260d3c5968167078201f437d832708fa03ac05481830ef21dfc98b87c9072a337c26f80e906ce07ca075c0030f3e458a03fc7f90005010600180070ff100067458041017a03ac00040419d16103c00181890856010403f809d090901060018273286603741f288531a123c62000c535081e000c0c49589000e010437d809d136e0a04649850d0db2000464f869f193903ae2b1840e81c7038c23b84791761038e574847515cd02fe2fc8ca0815f197403f40a7864208e203ac07517090256a16946a80eb025458d807519824bac24b807f01c501d629d8c9b014e01d4664833b069a0d6c63f8cc7171205e2053c07519920cec660835b198e0ed444887cd10460d341ac8c7f181251f41318a8a80eb4bac03a8539198101d6663833b092e029c0a5869711221f3464d81b300e9029e65680a713aa31fa053c6bb03ea01fc0718b0d0f9a208c0d99527028a0bcc0c883af0211025604e8c9a80ff04c464d4005800a301c19e8c07014a0b1a002cbfd000a01fc2968c0080ff301c03f8b6506760d345fc8167059205fa03fc0050676301c0fc80a516ca30243cd888f0e1201fc606852d1802052c0a78bfb07320d3422a85fa80ff14bc600834d00fd001619d8c05000a025457d8b652032301c0528c090f06063c90a888f0e12513405f84f0812b301c19d8095014e302423d855f112649c4600810100ba2d9416481c103a205fa053cbfd180e11dc19d8005012a30040538625180a063c60381f9015e03ac5b2855b111a223c43f870905523884601838f06b6018c3c081330b6e03b2099c6dd07e22fe434a81d481db18943c381ed0e5a13ca075c0a703f21d2438285150ac22fec448830110e21a5425a40af814e18943c3818f03f2261c07580bf01da158439383e11122223437c8751071e21c443f87470a361a546018f7d096e2ffc1f1864909d2112c21780ae81db07e43a48e23116d03ae0c781f911a606b43a488c4814f052c5b240958a7a0016602833b181a301c3be818f03f203ac57d8b65014a30240028475256e22641068bf902b62ff2002c0a518121bfc603877d031e07e44c2898900ba11d495b851f112a029c5fe815b02662fe45fb8095000a03b4305860d0d921b2c9f640eb8dfe301c3be815f01d203ac5fb8bff251a107423b872682bf301c080877d03f2017423b856111260b249bd415b814a30242f1835500c5055e093805c829b15e493b40318062091c33c41478b4a4aaa022c045000504f601c8250808f011c12e4133840a14a2073c02d063d000630e800081b313541cf40418e7e071c101804080c7053460580d91782051c62f8133186630fc0738c5b00c6027458440638e0206341c8938326c611ec05f860916460eac03140e7987e03645e081331866051c62f89a9134e19643ca862901ce2daa099cc3f0736269c4d4814702ae306c04e8b090266316c3148b710f2a317c3be80e710ba480c09e4157a76e30fa0a3c14702b6302c0ab815f0aae316c149801882bf09f43e1415782ae302a0adcc0b187e03645e0853d18a230cc0a38c5b02ae2c242af888f0e1218c40c68b71289a02fc01b823e82af3a0c61f4147987e1e1c605862701ce03645b880a51612) (ReplayFast.packedGroup 6 0x33e0088ad8819b004456f40c18026165205ec011164902ee0088b448173004457640b780222d62059c011166d02a60088ad6814f004456d40a580222b9a04ec01115b9026e0088aea8133004456a409780222d7204ac011165d02460088b5e811f0044593407f80222b8202cc01115c9004e009801180220474053801129a9011603880358022510a016c007005a0294009868d0cd100b600383af09e500760ae8c9d16262de42648c99257e224c9388094802300b401a80070006026c1388011014e0074a19804d0176016487a813b285e10b402282190a8612e4a2b4059806a00b402c885b0b2101160168035002202645788efb0006001c64a809b003a50cc05d882d0b95007601a8003005a026c008809900b2029c1d0804501de007472880b90b2101160168035000e325400182710022026406a8af11df601642e5882d098249dc2bc80ab1bca1af42c8403581ba00b2018c0070e9d00b601a802d02e60334047402d80fe011401a809d000609c400380a501ea50bc87a80b30926036c193802d0b9601d40188402811f029ca2b407f806a01fc29a94ac80ff011401a808f155a01fa047c0350de6011403fc535112e01fa022c539008a00d4053952f28ad011601a86bb295900d601a844515e23bec02281f1014a029c00c8075013a0302022c035014e000c12b80370202011404784cb28b9023e01b8045040e029c0018257020250eca2e4045800609c40538019040e1644a1781db006a503400e8186806b011405380190006023c048809d000e029401a8efb00ea025c0ed80ef01ea041409a828b0a7214ec1928389067611cc8dc4097814a029c00c809d1ca206fa01ac00301a200d2022c007014e00dc1ec80190006095c13881d3007602dc08b8115008a034411280a90fd6086c76981230b960d8c09f90b704b6115c04b91aa816f029c00380370006095c00c803b0152001c22580a70032000c138804d052e0a74a178e510b2102a60e983d9044a02a420991c481531fbc455865b0826051c8c7403b8826445201ac325035d00c60b785bc802f16ac7ae87ef1156115c34f856a802b00dc0038035019e42148408017210641c4391803b07c6048482982270fde22ac7a6907b0b561fc4459817520fe1fcc40487eb024600b400c82bb02ee12e413f906b016e02f4823905b002a04dc14b80bb0061005e06780171f720064842803b20a616ac09e87f3064a20fc0724017806a42040039083002e1b8401d83e304e20064335844b015e0f9403b80bb0151033e193800701d2420a01ac003019d005e06782af000600ec1f1812120a6001c138801920ae00d400b40e5a542411a067c03b07c6510201dd081000e420c07280cf007503968398405007700ec01b90528077421402a904720e6110c841803b0aa210dc83d87ef11560392067c32701d1032e38081de816b001c33540a7816a032c0798059014e04747288164814f029c05ac0cf09e203ac12180b5019e0d7427840b5819e13c40c480eb023a0244578800700220ad40038059014a0e84a61943301ee163c1038535029a02d2075c09d014a01d4067881109e1033e06780dd07f60172067c09d014a05b406e833b013a2de44db80a500ea033c0688193000e004498d8d7d0296115c22287d0819f095c0ab40a781ba032a04fc3732041016606e8007014e006c01b803b0202027c841914d0b3e147402c409f814e006c21b8055006e019c0808599013e414c8a380cf06ed027e053801b086e015401b8067007608843f788ab013e039483d409f814e00ec02a803700ce08843f788ab10260404214809f003211fca6082bd0bda3792053cc8f000608a4001809101ba0f8c05280eb000e09c41f2943300ee02eca8180a71bc903ae1f18000815750bc6f240a38bc6179c0314097825e02aa02cc437249d015600d803b064a01542698059299e4e5422280e900b2134c9ca8445299e10dc841914d249e028c47081010356025c81840e9803219ac15d80ae81cb4cec00c405589b2015426e94cf000e496c8a592590e460df474f801880ab015447440cf9afa006205ec5f1039500ee01b803a803702f4472801901d6033c00d80bd01ca08a400c8007017a000407f8287051203ec072825720e60af489b836d0fde204c1788107203e01c4138942f03d6214c0c5843503d250ec27c40cf8002033c2e480bd01d20a7c89b801b0032000429187d101ca095c9178599057a407c01c82ee81d3000407f801a81cb000400c8085001209ac80f401b800e02f407480e5057603b400080cf003503960748007017a0394003922f017a0a8c8ce85f101d244dc00c87d101da095c6d140e981d203b600080191a1a066400480eb800e1f42074c2290179039e1bd8b02819f033c07580e7022e048400c913701d2095c11087ef1026029408080bd000e0f94917844b00ee02ec6fa847e81d7039c05e80dd01d2023c07580cf226e029405e801920e63bec578809925f2047c1b681f101de0004200959f28f616042e8800707020f94917810f1f121b841e640eb81d203ac08e811f21ea023c077800108021604003885a81d7037405e40e9824e02f2073cc8f0179033e05e8011191d02f60568007245d02b630480190cd602ba054cde5017650bc41a85928137001c0f382b48127129c93b406983f201a2041ccd10286)))) (q (q (ReplayFast.packedGroup 6 0x1a7c00e80ba807f019c00385750092013c01580ed023e04942518077088a001c00c809d043e10dc29580a520c600fc08d40a580d2016c3b588cd0996024c27f406991123792033c049088a087c0038575013a09c4024801301d6015c09383590f3e03940f7805f01da047c09284a31952019c2b2859f034a01a468482bd09b600be2199182802703b4092802f002610ec055404981da15d404e8271000e087c0008071014a03c415a804910a5029613884a3000e01c4078844b05760ad465480312a06181c08085b901560a2c08c404d800e112c15a86070156013442d943a80d303cc082810f00d2020a050c1990139021604280d0813b01fc1ad80d08133095420540918132024467085e301f102461ae809081330d64048c0090121013602694508083026402084ed01370174022c35d022d010601b8007064a0aec2228045000e00dc19280410575026605f80bc812b001c0654091800602f203fc0a100b3000c04280bc807b1b84097400580fe033c048800526120292002c03d00b2037400280b901b6039c08a8095019a4edc1a680a7013a0f0c31d835b01fa026a04ac005017200f402c86ff01ce026408a839119fe04c2002c0db000a026c1ac85e5015102460678091073614f405c809525fa029204ac0cf012200f402c86ff01ce036c3c18557276e029c31d83c3013202549c4888d03ca179c054835f01361b1c1a7809c8123039c04c8535014a048406780cd01ce026429e80b901b6155c04a8132807b033c01e852b012900f6048803d0a6202e403f80e701323c5c44692dd01b6045409980cd07361c5c0d1838b04ee1e2c04e835901b6029c31d80a9001208cc16641339e2e223c45f8709111a20a438083911e6a053c98082f3028a1a541d58190807b00f429880b8807b00f4048c52b014900f62ab809500fe039c04c8f17111e22fc384888d1052045415e93b7019a06c42808b23029e3cd476c8805012200f409487c48123039c04c809102630d6c04d40e781ce033a07ec6c701f900161d98004825f17a40684075819601d2096c01b0197198c065412b800201c407840bd803246ec222807b006e02f47d98007011a0ab421b8ff8823b40047e292a11fe9046e88f82ff20c5034605180d0816b3a7c0ec4083816a020a039c0b500e5035e05a80d6815f02d40574075816a01d208bc0b51049032605a80c8822302d4097410f816a04aa084c0b505c5028605a80a0820b02d408e4101816a0f32023c0b5008d03fe05a80fe81ef02d407b40f5816a03d2079c0b501e503be05a80ee81d702d407540e9816a03a206dc0b501b503e605a8cde816702d405940e3816a2f9a04bc0b5012d038605a8a5c81ab02d45cd402d816a00b2065c65b0119031e01b82b2812b02d40714057816a015a020c0070652025402080250cca134c21d87af01c215dc0308401251a0e8c0044041818e0cb402a83e3012a0ca4a948051037a54740208456818f025420c841304ce11141fa84e5087e407204ac3290032025405ec4191fb102ee05a8d1e816f11ac23682f0808b01140004095800e02fca6a8019043e023432d80b504be01d2046c0771ffe01ee20c801880ef006403b812503c101de8e284130031012603b80aa803f111400a400586ba14e400283510d6203e40468085000e015c29e87250a120124182400586a2150435887850aee14e4003870b00f60d6c01b80e506de007cab5819900090236358808c81230e44065408f800e08d2031c00724c1004e2bc8012808f021408440138b12004a020c01b075a12b42ac402d805a02442368d50805b11e423580ba801f4c6c0234009816a01040168111010a040408792fd0006002417382e5016e036c01b834d093a025420b82648013002408b811102024bf40638085021e0d340968475001d010602e8007022200dcab5402d816a00b4088810125fa010424f80bc8083044408092fd010a043c016808f05d62e34031811b08e233940208198811f00b4042810f0bca023a031c34d020100b60828c1701aa0174088808500c6304c016800908f6045c007834d0929003e95f8891118e208c3c081672a4e003c0ee87be805b1e0406a81ff005a073c5b38c1d176a0ed4448834d006e0604607410582224bf4082411180ba0eac082c0b50201034605a800881131c041e1882903ca0b049ed4031806e00c2042c35b010a02d400381050012000c8ba808901a10216042819906a21eec000408586a2021402e8037000e000c3708025110a04c42228111038904c600383252ad5039e0038150810b0d6c05a87bb03320024042800701ce45d2023c279003100a6169863c804f00a40238026803b198c9a3401180220072071c01101c5039e00880e68107004404140bf802206aa017c011005d021e00880be80af004402b40138026021a064c011019104be008814080170044005411b8022046a096c0110a9d04ae0088384824f00447594125802217e208cc013023104860088148823f00440a9411d8022096208bc0110459031e00880c6822b00440e1410f80220d12084c0110f8504160088168820300440cd40ff80222cb207bc011271d03d6008909281e7004482440f180224d3a077c011244503b600892a281d700445a040e980222d0a072c011041503760088ae281b7004457440d580222bf2068c0111605) (ReplayFast.packedGroup 5 0x2ca009c32704ae087c0088005004e514c3f78813069e09d400a8017082e004a00bc34b238611fc15e804a802b0c9c12b821f0022001401394530fe620fc003800f002a005c0088413023a51a40114017802215b47e28faf0cba005c7c44015801e087c0088327071e095c002802728a61fbc45587eb10ca048c2d28359000e00347fa8fcb20064094057865d22f24b7c01092af01c609dc00a80b302f612e406c845b2059003e20b80050832006a002c445000a0c94005c21f002209d41ae835900c6045a002c44500220014003800b1fa202341ac803101364b7c2659175002a038a005c4450016087c008803304e9002e12b80790fd6048c0028011069e0d64003800d064e0074057865d25be0e8400580e3037202cc00780150982132c0cf9035005240ec8048e13113a06a4081816701850056039814b01a9003e04c8fcc800b11142cf8007003e0234006800f086e00540838005005647ec92981290102145a015c21f002209d41a7835d06b2001c04d84cb25be333401580b30492091c94686630802490a00ac359000e014c00a80950165003e003801f011a0d648258107001e02ca019c063000e00ca00fc35900f619740598107021a007a019c075015900c60089038805300447dd400d801a11140188359005100c6008808f00ba02f2014c00d088a087c008800706220aec04d80bc801b003412b82670085003604e803f0622004410f8275000e0c5c12485b900520c1c060800d0522058c38a4029807e087c0088317062a001c1ac824506225364014809b216e00c2014c21f00220c5418b803f048a001c2dc8275048e092418883bd018e0dac014830901be00ca01fc03f0012010e0088ff725c6028201fc011043e11ba01ac03d008d007600880bc8027004404f8456802300740098575013a0444251835901ae0042009c01d002500c622b821f011a471c0898584803b007401a853b0a6a0182009c575003a00d404e80070f3e0184255845700e201bc10f805501d6004c000401d8aea0074251809d005f0d6408b402d8016024407a80ff01de043c082808302ce1b1c3bc808929f100ae07a80ff01de043c0828b8901ed00760248445007e019c29c821f000e15d404e82710092004c093805f01da1e7c092835909460be4018859f04461fac3f78813005600b415e853509b6010c00e802e805b087c15d83a1041e03d407f80ef021e04146f280830bda05f417b80b509b6038444d402b8aea02740038031043e023c03382710092049c035804f005603b408f8125094601a402d876b0eca01dc28684ff0a56024a00ec0e9005a02dc00e80c880ef0fa425d81a6803b)) (q (ReplayFast.packedGroup 4 0x5c005800d003607a406984f8802b0d6403e800100320054003804f088a0aec66692df074203b41a7811f024e0494011806d003a1dac0438445003214ac0524015825603b4138804c800302f40008125002900661ae80588013000c004400180020062002c01f021a042c0024023857a00b2000c001007500860008024803f0004960401d8cce024200dc0fb0121005ea178090802b000488b401380021992008c0011dcd003e0008d7c801b0b84048400b85120242004c0011fb100167d88001800e0004002805d00390016005800500020664006800900fe4bf41a687bb28b2004410f80eb04d10036002821f001a002c0cc80c70576000400792fd069a1eec032805728b20314232400f800201fa005c001075601fa002c09d000300040038011000a003c2099030800b001c00280110002408c01c825704421fbc40980130119000612b801100020cb400a8017001601440de804108ae12aca7784be802f000400a800500220104810400b800a087c000832502aa0d740174001802a004412b800500160d7422b84ab0162000415584af0a1a13ac209902c8017001400d8005002a00440058257087e40742728ff4802b105c00283590036007408680148027001400382570022087c000801b025a08dc08685068017004c00540158cc2) (q (ReplayFast.packedGroup 2 0xc03f400180020422001c045000300040028035010a06640018037069a1eec0104005806e006400080d1007a028c04b808b00110006114800b06b2001c0008013001e111400280b28017005400581250021002e00a835900fa000400c840f00e2001c1a7827101e203b41e882bb199a4b7c15a83a10046) (ReplayFast.packedGroup 0 0x60d641ad80008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33863 : (runProg 6 (evenMask 217) (s33863,get4 s33863 0) p33863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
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
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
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
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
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
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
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
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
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
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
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
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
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
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h22 h32 h36 h44 h52 h76 h88 h90 h92 h100 h102 h104 h110 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33863 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R Z6805 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),Z4364,(R Z7690 u104 104),(R u79 Z786 79)⟩,⟨(R Z1814 u100 100),(R Z5201 u22 22),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2739 113),Z6095,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u36 Z150 36),Z3735,(R (R Z7017 u44 44) u104 104),(R u36 Z150 36)⟩,⟨(R Z1046 u22 22),Z4648,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2084,(R Z5350 u22 22),Z2084,Z2084⟩,⟨(R u113 Z2940 113),Z6242,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z353,(R Z3986 u22 22),(R Z7181 u104 104),Z353⟩,⟨(R u90 Z1262 90),Z4772,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2269,(R Z5607 u32 32),Z2269,Z2269⟩,⟨(R u63 Z3128 63),Z6446,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4186,(R Z7365 u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1491,(R (R Z4947 u22 22) u76 76),Z1491,Z1491⟩,⟨(R u113 Z2530 113),Z5887,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),(R (R Z6635 u44 44) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3572,(R Z6843 u44 44),(R u65 Z25 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4464,Z7739,(R (R Z885 u22 22) u26 26)⟩,⟨Z1886,Z5243,Z1886,Z1886⟩,⟨(R u102 Z2789 102),Z6136,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u1 Z200 1),Z3773,Z7066,(R u1 Z200 1)⟩,⟨Z1109,Z4684,Z1109,Z1109⟩,⟨Z2130,(R Z5390 u22 22),Z2130,Z2130⟩,⟨Z2979,Z6292,Z2979,Z2979⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4030,(R Z7213 u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1324 90),Z4800,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u110 Z2326 110),(R Z5731 u32 32),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3192,Z6539,Z3192,Z3192⟩⟩,⟨⟨(R u79 Z658 79),Z4242,Z7452,(R u79 Z658 79)⟩,⟨(R u90 Z1531 90),(R Z5037 u76 76),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2546 49),Z5968,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,(R Z6684 u44 44),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,Z6888,(R u1 Z42 1)⟩,⟨Z940,Z4510,(R (R Z7777 u44 44) u104 104),Z940⟩,⟨(R u102 Z1960 102),(R Z5267 u32 32),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2824 63),(R Z6178 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z249,Z3848,Z7099,Z249⟩,⟨Z1133,Z4710,Z1133,Z1133⟩,⟨(R u110 Z2167 110),(R Z5412 u22 22),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3018,(R Z6352 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4078 u32 32) u76 76),(R Z7258 u104 104),(R u65 Z452 65)⟩,⟨(R Z1366 u28 28),Z4880,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u110 (R u102 Z2394 102) 110),Z5820,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨Z3221,Z6568,Z3221,Z3221⟩⟩,⟨⟨(R u110 Z717 110),(R Z4286 u22 22),(R Z7525 u88 88),(R u110 Z717 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5071,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u52 (R u49 Z2597 49) 52),(R Z6003 u104 104),(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3415,Z6731,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3692,(R (R Z6952 u88 88) u104 104),(R u1 Z91 1)⟩,⟨(R u52 Z977 52),(R Z4546 u32 32),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R Z2025 u104 104),(R Z5314 u22 22),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2875,(R Z6207 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R u102 Z293 102),Z3882,(R Z7138 u104 104),(R u102 Z293 102)⟩,⟨(R Z1180 u88 88),(R (R Z4740 u32 32) u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2189,(R Z5462 u32 32),Z2189,Z2189⟩,⟨Z3071,(R (R Z6384 u44 44) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z512,Z4138,(R (R Z7313 u88 88) u104 104),Z512⟩,⟨(R u92 (R Z1445 u76 76) 92),(R (R Z4905 u22 22) u76 76),(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨(R Z2479 u44 44),Z5848,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3252 127),(R Z6603 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4311 u22 22),(R (R Z7560 u44 44) u88 88),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5126,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u52 (R u36 Z2661 36) 52),(R Z6046 u88 88),(R u52 (R u36 Z2661 36) 52),(R u52 (R u36 Z2661 36) 52)⟩,⟨Z3462,(R Z6757 u104 104),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3536,(R Z6813 u44 44),(R u1 Z7 1)⟩,⟨(R u79 Z794 79),Z4424,(R Z7700 u44 44),(R u79 Z794 79)⟩,⟨(R u52 (R u36 Z1821 36) 52),(R Z5205 u22 22),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨Z2753,Z6103,Z2753,Z2753⟩⟩,⟨⟨(R u36 Z159 36),Z3741,(R Z7030 u44 44),(R u36 Z159 36)⟩,⟨Z1053,Z4656,Z1053,Z1053⟩,⟨Z2104,(R Z5359 u22 22),Z2104,Z2104⟩,⟨(R u113 Z2952 113),Z6256,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z366,Z3998,(R Z7188 u88 88),Z366⟩,⟨(R u90 Z1271 90),Z4782,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5656 u32 32),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u127 Z3152 127),Z6500,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4191 u22 22),Z7387,(R u15 Z619 15)⟩,⟨Z1496,(R (R Z4951 u22 22) u76 76),Z1496,Z1496⟩,⟨(R u113 Z2534 113),Z5903,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3293 127),(R Z6648 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R Z6851 u44 44),(R u65 Z29 65)⟩,⟨(R u90 Z901 90),(R Z4472 u32 32),Z7747,(R u90 Z901 90)⟩,⟨(R Z1896 u38 38),(R Z5247 u32 32),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2795 102),(R Z6143 u104 104),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u1 Z211 1),Z3811,Z7074,(R u1 Z211 1)⟩,⟨Z1119,Z4694,Z1119,Z1119⟩,⟨Z2135,(R Z5396 u22 22),Z2135,Z2135⟩,⟨(R u90 Z2995 90),Z6310,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z414 1),Z4038,Z7225,(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z4811,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨Z2347,(R Z5738 u32 32),Z2347,Z2347⟩,⟨(R Z3201 u46 46),(R Z6544 u104 104),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z676,Z4247,Z7478,Z676⟩,⟨Z1535,(R Z5043 u76 76),Z1535,Z1535⟩,⟨(R u49 Z2550 49),Z5978,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3325,Z6710,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R Z6896 u44 44),(R u65 Z62 65)⟩,⟨Z950,(R Z4526 u32 32),Z7786,Z950⟩,⟨(R u110 (R u102 Z1970 102) 110),Z5290,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u127 Z2840 127),Z6191,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3861,Z7118,(R (R Z271 u22 22) u38 38)⟩,⟨Z1142,Z4718,Z1142,Z1142⟩,⟨Z2172,(R Z5416 u22 22),Z2172,Z2172⟩,⟨(R u63 Z3031 63),(R Z6363 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z470,(R Z4098 u76 76),(R Z7272 u104 104),Z470⟩,⟨Z1381,Z4885,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5830,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),(R Z6574 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4294 u22 22),(R (R Z7532 u88 88) u104 104),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5076 u22 22),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2609 49),(R Z6011 u44 44),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3432,Z6737,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3701,Z6963,(R u1 Z104 1)⟩,⟨(R u52 Z986 52),Z4622,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u36 Z2035 36),(R Z5320 u22 22),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6212,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z308 15),Z3907,Z7146,(R u15 Z308 15)⟩,⟨Z1192,(R Z4748 u76 76),Z1192,Z1192⟩,⟨(R Z2214 u44 44),Z5492,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3100,(R Z6398 u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z519 15),(R Z4148 u32 32),Z7331,(R u15 Z519 15)⟩,⟨Z1454,(R (R Z4926 u32 32) u76 76),Z1454,Z1454⟩,⟨(R u49 Z2509 49),Z5855,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),(R Z6610 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4322,Z7595,(R u79 Z751 79)⟩,⟨(R u102 Z1755 102),(R Z5146 u32 32),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u52 (R u36 Z2667 36) 52),Z6063,(R u52 (R u36 Z2667 36) 52),(R u52 (R u36 Z2667 36) 52)⟩,⟨Z3467,Z6769,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,Z6831,(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4440,(R Z7716 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5210,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R Z2775 u22 22),(R Z6114 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z179,Z3760,(R Z7046 u104 104),Z179⟩,⟨Z1064,Z4662,Z1064,Z1064⟩,⟨Z2109,(R (R Z5365 u22 22) u32 32),Z2109,Z2109⟩,⟨(R u113 Z2958 113),(R Z6267 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z377,(R Z4006 u32 32),(R Z7202 u88 88),Z377⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z4787 u22 22),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5661 u32 32),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u127 Z3163 127),Z6510,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4210 u32 32),(R (R Z7406 u44 44) u88 88),(R u15 Z630 15)⟩,⟨Z1510,(R (R Z4991 u32 32) u76 76),Z1510,Z1510⟩,⟨(R u113 Z2538 113),(R Z5935 u44 44),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3297 127),(R Z6655 u44 44),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3601,(R Z6867 u104 104),(R u65 Z34 65)⟩,⟨Z917,Z4488,(R Z7753 u104 104),Z917⟩,⟨(R u102 Z1901 102),Z5255,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2799 102),Z6162,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3817,(R Z7085 u88 88),(R u65 Z226 65)⟩,⟨(R Z1123 u88 88),Z4699,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2146,(R Z5402 u22 22),Z2146,Z2146⟩,⟨(R u90 Z3004 90),Z6316,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4048,(R Z7241 u104 104),(R u65 Z434 65)⟩,⟨(R u90 Z1332 90),(R Z4838 u32 32),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u110 (R u102 Z2382 102) 110),(R Z5744 u32 32),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨Z3212,(R Z6550 u44 44),Z3212,Z3212⟩⟩,⟨⟨(R Z695 u46 46),(R Z4262 u22 22),(R Z7500 u88 88),(R Z695 u46 46)⟩,⟨Z1540,(R Z5051 u76 76),Z1540,Z1540⟩,⟨(R u113 Z2574 113),Z5992,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3372,Z6714,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,Z6906,(R u65 Z66 65)⟩,⟨Z966,(R Z4534 u32 32),(R Z7802 u104 104),Z966⟩,⟨Z1980,Z5296,Z1980,Z1980⟩,⟨(R u127 Z2849 127),Z6198,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z277 102),Z3873,Z7126,(R u102 Z277 102)⟩,⟨Z1154,Z4728,Z1154,Z1154⟩,⟨Z2176,(R Z5443 u32 32),Z2176,Z2176⟩,⟨(R u127 Z3049 127),(R Z6370 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4108 u76 76),Z7281,(R Z480 u26 26)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z4894,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5836,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),(R Z6583 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4301 u22 22),(R (R Z7541 u44 44) u88 88),(R u15 Z735 15)⟩,⟨Z1659,(R Z5085 u22 22),Z1659,Z1659⟩,⟨(R u113 Z2634 113),Z6027,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3437,Z6746,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,(R Z6985 u104 104),(R u65 Z118 65)⟩,⟨(R u92 Z1004 92),Z4630,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2039,(R Z5326 u22 22),Z2039,Z2039⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6226,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3931 u32 32),(R Z7156 u104 104),(R u79 Z331 79)⟩,⟨(R Z1205 u22 22),(R Z4752 u22 22),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2224,Z5504,Z2224,Z2224⟩,⟨(R u92 Z3110 92),Z6411,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u79 Z550 79),Z4164,(R Z7348 u44 44),(R u79 Z550 79)⟩,⟨Z1466,(R Z4935 u76 76),Z1466,Z1466⟩,⟨(R u49 Z2515 49),Z5863,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),Z6623,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4340,(R Z7612 u104 104),(R u79 Z757 79)⟩,⟨(R u36 Z1770 36),Z5184,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2707 49),Z6070,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3493,Z6791,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3557,Z6838,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4452,Z7733,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z5219,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6130,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3764,(R Z7054 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1074,Z4676,Z1074,Z1074⟩,⟨Z2119,(R (R Z5369 u22 22) u32 32),Z2119,Z2119⟩,⟨Z2968,(R Z6274 u44 44),Z2968,Z2968⟩⟩,⟨⟨(R Z400 u88 88),Z4022,(R Z7207 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1320 90),(R Z4795 u22 22),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2315,Z5705,Z2315,Z2315⟩,⟨Z3175,Z6534,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z647 79),Z4236,(R Z7437 u104 104),(R u79 Z647 79)⟩,⟨(R u90 Z1527 90),(R (R Z5008 u32 32) u76 76),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u52 (R u49 Z2542 49) 52),Z5960,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3316,Z6671,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R Z6876 u44 44),(R u1 Z38 1)⟩,⟨Z936,Z4498,(R Z7762 u44 44),Z936⟩,⟨(R u102 Z1956 102),(R Z5262 u32 32),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2814 63),Z6168,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3831,(R (R Z7090 u44 44) u88 88),(R u65 Z238 65)⟩,⟨Z1127,Z4703,Z1127,Z1127⟩,⟨(R u110 Z2163 110),(R Z5406 u22 22),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u90 Z3009 90),(R Z6330 u44 44),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4060 u22 22) u76 76),Z7251,(R u65 Z446 65)⟩,⟨Z1341,(R Z4857 u32 32),Z1341,Z1341⟩,⟨(R u110 (R u102 Z2388 102) 110),(R Z5750 u32 32),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨(R u110 Z3217 110),Z6563,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z708,(R (R Z4271 u22 22) u32 32),(R Z7520 u88 88),Z708⟩,⟨(R u90 Z1544 90),(R Z5062 u32 32),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R Z2593 u116 116),Z5998,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3380,(R Z6724 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3684,(R Z6932 u88 88),(R u65 Z70 65)⟩,⟨Z971,(R Z4541 u32 32),(R (R Z7825 u44 44) u104 104),Z971⟩,⟨Z2015,Z5308,Z2015,Z2015⟩,⟨Z2859,Z6203,Z2859,Z2859⟩⟩,⟨⟨Z287,Z3878,(R Z7130 u104 104),Z287⟩,⟨Z1174,(R (R Z4735 u22 22) u76 76),Z1174,Z1174⟩,⟨(R u110 Z2180 110),Z5453,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u127 Z3061 127),(R (R Z6376 u88 88) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4124,Z7297,(R u90 Z495 90)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z4898,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R (R Z2475 u44 44) u46 46),Z5843,(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨(R u127 Z3248 127),Z6597,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4306 u22 22),(R (R Z7551 u88 88) u104 104),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5091 u32 32),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u52 Z2652 52),Z6034,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3454,(R Z6750 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3721,Z7000,(R u65 Z129 65)⟩,⟨Z1037,Z4638,Z1037,Z1037⟩,⟨(R u36 Z2049 36),(R Z5345 u22 22),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2926 49),Z6231,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3970,(R Z7174 u88 88),(R u79 Z341 79)⟩,⟨(R Z1256 u26 26),Z4764,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2237,(R Z5600 u32 32),Z2237,Z2237⟩,⟨Z3124,(R Z6423 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z557 79),Z4174,Z7356,(R u79 Z557 79)⟩,⟨Z1481,(R (R (R Z4941 u22 22) u32 32) u76 76),Z1481,Z1481⟩,⟨(R u113 Z2526 113),Z5869,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R Z6630 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4356,Z7622,(R u15 Z762 15)⟩,⟨Z1791,(R Z5195 u22 22),Z1791,Z1791⟩,⟨(R u113 Z2731 113),(R Z6076 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3500,(R Z6798 u88 88),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,Z6808,(R u1 Z4 1)⟩,⟨(R u79 Z787 79),Z4366,Z7695,(R u79 Z787 79)⟩,⟨(R Z1815 u100 100),(R Z5202 u22 22),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2743 113),Z6098,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z152,Z3737,(R Z7020 u104 104),Z152⟩,⟨(R Z1048 u22 22),Z4650,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2089,(R Z5351 u22 22),Z2089,Z2089⟩,⟨(R u113 Z2943 113),Z6244,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z356,(R Z3988 u22 22),(R Z7183 u44 44),Z356⟩,⟨(R u90 Z1265 90),(R Z4773 u32 32),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2271,Z5644,Z2271,Z2271⟩,⟨(R u63 Z3136 63),Z6494,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4188,(R (R Z7378 u44 44) u104 104),(R (R Z590 u28 28) u44 44)⟩,⟨Z1493,(R (R Z4948 u22 22) u76 76),Z1493,Z1493⟩,⟨(R u113 Z2531 113),Z5890,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),(R (R Z6636 u44 44) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3575,Z6846,(R u65 Z26 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z4466,Z7740,(R (R Z886 u22 22) u26 26)⟩,⟨(R Z1892 u38 38),Z5244,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2791 102),Z6138,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3774,Z7067,(R u1 Z201 1)⟩,⟨Z1110,Z4688,Z1110,Z1110⟩,⟨Z2131,(R Z5393 u22 22),Z2131,Z2131⟩,⟨(R Z2987 u26 26),(R Z6294 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4032,(R Z7214 u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1325 90) 92),(R Z4802 u32 32),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R u110 Z2327 110),(R Z5734 u32 32),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3195,Z6540,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z660 79),Z4243,(R (R Z7469 u44 44) u104 104),(R u79 Z660 79)⟩,⟨(R u90 Z1532 90),(R Z5038 u76 76),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2547 49),Z5970,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3321,(R Z6686 u44 44),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,Z6890,(R u1 Z43 1)⟩,⟨Z941,Z4512,(R Z7780 u104 104),Z941⟩,⟨(R u110 (R u102 Z1967 102) 110),Z5287,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u63 Z2826 63),(R Z6180 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z258,Z3854,(R Z7100 u104 104),Z258⟩,⟨Z1135,Z4712,Z1135,Z1135⟩,⟨(R u110 Z2168 110),(R Z5413 u22 22),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u63 Z3019 63),(R Z6358 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z455,(R (R Z4080 u32 32) u76 76),(R Z7260 u44 44),Z455⟩,⟨(R u92 Z1369 92),Z4881,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u110 Z2397 110),Z5823,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨(R u110 Z3222 110),Z6570,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨Z718,(R Z4288 u22 22),(R (R Z7526 u44 44) u88 88),Z718⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5072,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u52 (R u49 Z2598 49) 52),(R Z6004 u104 104),(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3417,Z6733,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3694,(R (R Z6954 u44 44) u88 88),(R u1 Z92 1)⟩,⟨(R u52 Z980 52),(R Z4548 u32 32),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R Z2027 u104 104),(R Z5315 u22 22),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u52 Z2878 52),(R Z6208 u104 104),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z294,Z3883,Z7139,Z294⟩,⟨Z1181,(R Z4744 u76 76),Z1181,Z1181⟩,⟨Z2209,(R Z5463 u32 32),Z2209,Z2209⟩,⟨(R u52 Z3073 52),(R Z6394 u88 88),(R u52 Z3073 52),(R u52 Z3073 52)⟩⟩,⟨⟨(R u15 Z513 15),Z4140,(R (R Z7315 u44 44) u88 88),(R u15 Z513 15)⟩,⟨Z1447,(R (R Z4910 u32 32) u76 76),Z1447,Z1447⟩,⟨(R u110 Z2492 110),Z5850,(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨(R u127 Z3253 127),(R Z6604 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4312 u22 22),(R Z7566 u88 88),(R u79 Z748 79)⟩,⟨Z1712,(R Z5127 u32 32),Z1712,Z1712⟩,⟨(R u52 (R u36 Z2664 36) 52),Z6050,(R u52 (R u36 Z2664 36) 52),(R u52 (R u36 Z2664 36) 52)⟩,⟨Z3463,Z6762,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3540,Z6816,(R u1 Z8 1)⟩,⟨(R Z810 u76 76),(R Z4426 u32 32),(R Z7705 u104 104),(R Z810 u76 76)⟩,⟨(R u36 Z1822 36),(R Z5206 u22 22),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2755,Z6106,Z2755,Z2755⟩⟩,⟨⟨(R u36 Z160 36),Z3756,(R Z7039 u88 88),(R u36 Z160 36)⟩,⟨Z1057,Z4658,Z1057,Z1057⟩,⟨Z2105,(R Z5360 u22 22),Z2105,Z2105⟩,⟨(R u113 Z2953 113),Z6260,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z369,Z4000,Z7191,Z369⟩,⟨Z1274,Z4783,Z1274,Z1274⟩,⟨(R Z2291 u76 76),(R Z5658 u32 32),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u127 Z3153 127),Z6502,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4192 u22 22),Z7397,(R u15 Z620 15)⟩,⟨Z1497,(R (R Z4955 u32 32) u76 76),Z1497,Z1497⟩,⟨(R u113 Z2535 113),Z5915,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3294 127),(R Z6650 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,Z6854,(R u65 Z30 65)⟩,⟨(R u90 Z905 90),Z4482,(R Z7748 u104 104),(R u90 Z905 90)⟩,⟨Z1897,Z5250,Z1897,Z1897⟩,⟨(R u102 Z2796 102),(R Z6144 u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3813,Z7081,(R u1 Z213 1)⟩,⟨Z1120,Z4696,Z1120,Z1120⟩,⟨Z2136,(R Z5399 u22 22),Z2136,Z2136⟩,⟨(R u90 Z2998 90),Z6311,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z415 1),Z4040,Z7226,(R u1 Z415 1)⟩,⟨(R u92 (R u90 Z1329 90) 92),Z4812,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u110 (R u102 Z2376 102) 110),(R Z5739 u32 32),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨Z3208,Z6546,Z3208,Z3208⟩⟩,⟨⟨Z688,Z4248,(R Z7491 u88 88),Z688⟩,⟨(R u90 Z1537 90),(R Z5047 u76 76),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u49 Z2551 49),Z5986,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3326,Z6711,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,Z6899,(R u65 Z63 65)⟩,⟨Z961,(R Z4528 u32 32),(R Z7790 u44 44),Z961⟩,⟨(R (R u102 Z1973 102) u104 104),Z5293,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2841 127),Z6194,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3863,Z7120,(R (R Z272 u22 22) u38 38)⟩,⟨Z1145,Z4720,Z1145,Z1145⟩,⟨(R u110 Z2173 110),(R Z5417 u22 22),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u63 Z3036 63),(R Z6364 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z472,(R Z4100 u76 76),(R (R Z7273 u44 44) u104 104),Z472⟩,⟨Z1393,Z4886,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5832,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),(R Z6575 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4296 u22 22),(R (R Z7534 u44 44) u88 88),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5077 u22 22) u32 32),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6012 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3433,Z6738,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3703,(R Z6964 u104 104),(R u65 Z115 65)⟩,⟨(R u52 Z989 52),Z4624,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u36 Z2036 36),(R Z5323 u22 22),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6214 u44 44),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z309 15),Z3914,Z7151,(R u15 Z309 15)⟩,⟨Z1201,(R Z4749 u76 76),Z1201,Z1201⟩,⟨Z2217,Z5501,Z2217,Z2217⟩,⟨(R u92 Z3101 92),(R Z6399 u88 88),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u15 Z524 15),Z4158,Z7343,(R u15 Z524 15)⟩,⟨Z1456,(R Z4930 u76 76),Z1456,Z1456⟩,⟨(R u49 Z2510 49),Z5857,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),(R Z6611 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4326 u32 32),Z7596,(R u79 Z752 79)⟩,⟨(R u102 Z1757 102),(R Z5147 u32 32),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u52 Z2669 52),Z6064,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3488,(R Z6772 u104 104),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,(R Z6832 u104 104),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4442,(R Z7717 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z5211 u32 32),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6116 u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R Z188 u76 76),Z3761,(R Z7048 u44 44),(R Z188 u76 76)⟩,⟨Z1070,Z4664,Z1070,Z1070⟩,⟨Z2110,(R (R Z5366 u22 22) u32 32),Z2110,Z2110⟩,⟨Z2961,(R Z6268 u104 104),Z2961,Z2961⟩⟩,⟨⟨Z378,(R Z4008 u32 32),(R Z7204 u88 88),Z378⟩,⟨(R u92 (R u90 Z1316 90) 92),(R (R Z4788 u22 22) u32 32),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2295,(R Z5662 u32 32),Z2295,Z2295⟩,⟨(R u127 Z3164 127),(R Z6514 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4212 u32 32),Z7413,(R u15 Z634 15)⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R Z5004 u32 32) u76 76),(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,⟨(R u113 Z2539 113),Z5955,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3298 127),(R Z6656 u44 44),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z35,Z3602,(R Z6868 u104 104),Z35⟩,⟨Z922,Z4490,(R Z7754 u44 44),Z922⟩,⟨Z1911,Z5256,Z1911,Z1911⟩,⟨Z2801,Z6164,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R Z7087 u88 88),(R u65 Z227 65)⟩,⟨(R Z1124 u88 88),Z4700,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2156,(R Z5403 u22 22),Z2156,Z2156⟩,⟨(R u90 Z3006 90),Z6320,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4052 u76 76),Z7246,(R u65 Z437 65)⟩,⟨(R u90 Z1333 90),(R Z4852 u32 32),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u110 (R u102 Z2383 102) 110),(R Z5747 u32 32),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u110 Z3213 110),(R Z6551 u44 44),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨Z702,(R Z4264 u22 22),(R Z7512 u88 88),Z702⟩,⟨Z1541,(R Z5057 u22 22),Z1541,Z1541⟩,⟨(R u113 Z2575 113),Z5994,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3375,(R Z6717 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3680,(R Z6910 u104 104),(R u65 Z67 65)⟩,⟨Z967,(R Z4536 u32 32),(R Z7810 u44 44),Z967⟩,⟨Z1989,Z5304,Z1989,Z1989⟩,⟨(R u127 Z2850 127),Z6199,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z281,Z3874,Z7127,Z281⟩,⟨Z1167,Z4732,Z1167,Z1167⟩,⟨Z2177,Z5447,Z2177,Z2177⟩,⟨(R u127 Z3050 127),(R Z6372 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4112 u76 76),(R Z7285 u44 44),(R Z483 u26 26)⟩,⟨(R u92 Z1425 92),Z4895,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5838,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3239 63),(R Z6584 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4302 u22 22),(R (R Z7546 u88 88) u104 104),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5086 u22 22),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),Z6028,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3439,Z6747,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R Z6994 u104 104),(R u65 Z126 65)⟩,⟨(R u92 Z1010 92),Z4632,(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2040,(R Z5340 u22 22),Z2040,Z2040⟩,⟨Z2912,Z6227,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z334 79),Z3946,(R Z7157 u104 104),(R u79 Z334 79)⟩,⟨Z1235,(R Z4757 u32 32),Z1235,Z1235⟩,⟨Z2229,Z5506,Z2229,Z2229⟩,⟨(R u92 Z3113 92),Z6412,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u79 Z551 79),Z4166,Z7352,(R u79 Z551 79)⟩,⟨Z1470,(R (R Z4937 u22 22) u76 76),Z1470,Z1470⟩,⟨(R u49 Z2518 49),Z5864,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),Z6624,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z758,Z4342,(R (R Z7613 u44 44) u104 104),Z758⟩,⟨(R u36 Z1771 36),Z5187,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2712 49),Z6071,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3495,(R Z6795 u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3559,Z6839,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4456,(R Z7734 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u36 Z1840 36) u44 44),Z5220,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u102 Z2782 102),Z6131,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3765,Z7057,(R (R Z192 u76 76) u100 100)⟩,⟨Z1075,Z4680,Z1075,Z1075⟩,⟨Z2121,(R (R Z5370 u22 22) u32 32),Z2121,Z2121⟩,⟨Z2971,(R Z6276 u44 44),Z2971,Z2971⟩⟩,⟨⟨(R Z401 u104 104),Z4024,(R (R Z7208 u88 88) u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1321 90),(R Z4796 u22 22),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2317 u46 46),(R Z5727 u32 32),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3177,Z6535,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z648 79),Z4238,Z7444,(R u79 Z648 79)⟩,⟨Z1528,(R (R Z5009 u32 32) u76 76),Z1528,Z1528⟩,⟨(R u52 (R u49 Z2543 49) 52),Z5962,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3317,Z6672,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R Z6877 u44 44),(R u1 Z39 1)⟩,⟨Z937,Z4500,Z7768,Z937⟩,⟨(R u102 Z1957 102),(R Z5264 u32 32),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2815 63),Z6170,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3842,(R Z7093 u88 88),(R u65 Z239 65)⟩,⟨(R Z1128 u88 88),Z4704,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2164,(R Z5408 u22 22),Z2164,Z2164⟩,⟨(R u90 Z3010 90),(R Z6331 u44 44),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4062 u76 76),(R Z7252 u44 44),(R u65 Z447 65)⟩,⟨Z1355,(R Z4858 u32 32),Z1355,Z1355⟩,⟨(R u110 (R u102 Z2389 102) 110),(R Z5751 u32 32),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨Z3218,Z6564,Z3218,Z3218⟩⟩,⟨⟨(R u110 Z710 110),(R (R Z4272 u22 22) u32 32),(R Z7522 u88 88),(R u110 Z710 110)⟩,⟨Z1550,Z5066,Z1550,Z1550⟩,⟨Z2594,Z5999,Z2594,Z2594⟩,⟨Z3395,(R Z6726 u44 44),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3686,(R Z6939 u104 104),(R u65 Z71 65)⟩,⟨Z973,(R Z4542 u32 32),(R (R Z7826 u44 44) u104 104),Z973⟩,⟨Z2016,Z5310,Z2016,Z2016⟩,⟨(R u52 Z2871 52),Z6204,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R u102 Z288 102),Z3879,(R Z7132 u44 44),(R u102 Z288 102)⟩,⟨(R Z1176 u88 88),(R Z4736 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u110 Z2181 110),(R Z5457 u32 32),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u127 Z3062 127),(R Z6378 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4126 u22 22),(R Z7307 u88 88),(R u90 Z502 90)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z4900,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R (R Z2476 u44 44) u46 46),Z5844,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨(R u127 Z3249 127),Z6599,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4308 u22 22),(R (R Z7552 u44 44) u88 88),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5101,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u52 (R u36 Z2655 36) 52),Z6038,(R u52 (R u36 Z2655 36) 52),(R u52 (R u36 Z2655 36) 52)⟩,⟨Z3456,Z6753,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,(R Z7009 u104 104),(R u65 Z130 65)⟩,⟨Z1038,Z4640,Z1038,Z1038⟩,⟨Z2050,(R Z5346 u22 22),Z2050,Z2050⟩,⟨(R u49 Z2927 49),Z6232,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z343 79),(R Z3974 u76 76),Z7175,(R u79 Z343 79)⟩,⟨(R Z1257 u26 26),(R Z4768 u22 22),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2238,(R Z5602 u32 32),Z2238,Z2238⟩,⟨(R u63 Z3125 63),(R Z6424 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z567,Z4176,Z7360,Z567⟩,⟨Z1482,(R (R Z4944 u22 22) u76 76),Z1482,Z1482⟩,⟨(R u113 Z2527 113),Z5870,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R Z6631 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4358,(R Z7625 u44 44),(R u15 Z763 15)⟩,⟨Z1808,(R Z5196 u22 22),Z1808,Z1808⟩,⟨(R u113 Z2732 113),(R Z6082 u44 44),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3501,(R (R Z6799 u88 88) u104 104),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R Z6811 u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z792 79),Z4368,Z7696,(R u79 Z792 79)⟩,⟨Z1817,(R Z5203 u22 22),Z1817,Z1817⟩,⟨(R u113 Z2744 113),Z6099,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u36 Z156 36),Z3738,(R Z7021 u104 104),(R u36 Z156 36)⟩,⟨Z1051,Z4652,Z1051,Z1051⟩,⟨Z2095,(R (R Z5352 u22 22) u32 32),Z2095,Z2095⟩,⟨(R u113 Z2946 113),Z6250,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z357,Z3990,Z7186,Z357⟩,⟨(R u90 Z1267 90),Z4780,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2274,Z5645,Z2274,Z2274⟩,⟨(R u63 Z3140 63),Z6495,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4189 u22 22),(R Z7381 u104 104),(R (R Z591 u28 28) u44 44)⟩,⟨Z1494,(R (R Z4949 u22 22) u76 76),Z1494,Z1494⟩,⟨(R u113 Z2532 113),Z5891,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3291 127),(R Z6646 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3578,Z6847,(R u65 Z27 65)⟩,⟨(R Z887 u22 22),Z4468,(R Z7741 u104 104),(R Z887 u22 22)⟩,⟨(R Z1893 u38 38),Z5245,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2793 102),Z6139,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z206 1),Z3794,(R Z7068 u88 88),(R u1 Z206 1)⟩,⟨Z1111,Z4690,Z1111,Z1111⟩,⟨Z2133,(R Z5394 u22 22),Z2133,Z2133⟩,⟨(R Z2989 u26 26),(R Z6296 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z406,Z4034,Z7217,Z406⟩,⟨(R u92 (R u90 Z1326 90) 92),Z4809,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u110 Z2328 110),(R Z5735 u32 32),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R Z3198 u46 46),(R Z6542 u104 104),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z669,Z4244,(R Z7472 u104 104),Z669⟩,⟨(R u90 Z1533 90),(R Z5039 u76 76),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2548 49),(R Z5974 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3323,(R Z6687 u44 44),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3654,Z6891,(R u1 Z44 1)⟩,⟨Z948,(R Z4522 u32 32),(R Z7781 u104 104),Z948⟩,⟨(R u110 (R u102 Z1968 102) 110),Z5288,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u127 Z2834 127),Z6182,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3858,Z7101,(R Z268 u22 22)⟩,⟨Z1136,Z4714,Z1136,Z1136⟩,⟨(R u110 Z2169 110),(R Z5414 u22 22),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u63 Z3024 63),(R Z6360 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z459,(R Z4092 u76 76),Z7263,Z459⟩,⟨(R u92 Z1375 92),Z4882,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2401,Z5824,Z2401,Z2401⟩,⟨(R u110 Z3223 110),Z6571,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4290 u22 22),(R Z7529 u88 88),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5073 u22 22),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2607 49),Z6008,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3418,(R Z6734 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3697,(R Z6957 u88 88),(R u1 Z100 1)⟩,⟨Z982,(R Z4550 u32 32),Z982,Z982⟩,⟨(R Z2028 u104 104),(R (R Z5316 u22 22) u32 32),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2883,Z6210,Z2883,Z2883⟩⟩,⟨⟨Z300,Z3885,Z7144,Z300⟩,⟨Z1188,(R Z4746 u76 76),Z1188,Z1188⟩,⟨(R Z2211 u44 44),Z5485,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u52 Z3082 52),(R Z6395 u88 88),(R u52 Z3082 52),(R u52 Z3082 52)⟩⟩,⟨⟨(R u15 Z517 15),Z4142,(R Z7319 u88 88),(R u15 Z517 15)⟩,⟨Z1452,(R (R Z4921 u22 22) u76 76),Z1452,Z1452⟩,⟨(R u110 Z2493 110),Z5853,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨(R u127 Z3254 127),Z6607,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4318,Z7589,(R u79 Z749 79)⟩,⟨(R u36 Z1727 36),(R Z5144 u32 32),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u52 Z2665 52),Z6058,(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3464,Z6763,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3542,Z6817,(R u1 Z9 1)⟩,⟨Z811,(R Z4428 u32 32),(R Z7707 u44 44),Z811⟩,⟨(R u52 (R u36 Z1824 36) 52),(R Z5207 u22 22),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨Z2764,Z6110,Z2764,Z2764⟩⟩,⟨⟨(R u36 Z161 36),Z3758,Z7042,(R u36 Z161 36)⟩,⟨Z1058,Z4660,Z1058,Z1058⟩,⟨Z2107,(R Z5361 u22 22),Z2107,Z2107⟩,⟨(R u113 Z2955 113),Z6262,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z372,Z4002,(R Z7195 u104 104),Z372⟩,⟨Z1280,(R Z4784 u22 22),Z1280,Z1280⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5659 u32 32),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3154 127),(R Z6507 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4194,(R Z7400 u88 88),(R u15 Z621 15)⟩,⟨Z1499,(R Z4963 u76 76),Z1499,Z1499⟩,⟨(R u113 Z2536 113),Z5918,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3295 127),(R Z6651 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R Z6863 u104 104),(R u65 Z31 65)⟩,⟨(R u90 Z908 90),Z4484,(R (R Z7749 u44 44) u104 104),(R u90 Z908 90)⟩,⟨(R u102 Z1899 102),Z5252,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2797,(R Z6150 u44 44),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z221 65),Z3814,(R Z7082 u88 88),(R u65 Z221 65)⟩,⟨Z1121,Z4697,Z1121,Z1121⟩,⟨Z2144,(R Z5400 u22 22),Z2144,Z2144⟩,⟨(R u90 Z3001 90),Z6312,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u1 Z423 1),Z4044,Z7238,(R u1 Z423 1)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z4827 u32 32),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u110 (R u102 Z2379 102) 110),(R Z5742 u32 32),(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R u110 Z3209 110),Z6547,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4254 u22 22),(R (R Z7494 u88 88) u104 104),(R Z693 u46 46)⟩,⟨(R u90 Z1538 90),(R Z5048 u76 76),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2572 113),Z5990,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3327,Z6712,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,Z6900,(R u65 Z64 65)⟩,⟨Z964,(R Z4530 u32 32),(R Z7797 u104 104),Z964⟩,⟨Z1977,Z5294,Z1977,Z1977⟩,⟨(R u127 Z2846 127),Z6195,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3866,(R Z7121 u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨Z1151,Z4724,Z1151,Z1151⟩,⟨(R u110 Z2174 110),(R Z5432 u32 32),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u63 Z3037 63),(R Z6366 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z474,(R Z4104 u76 76),(R Z7276 u104 104),Z474⟩,⟨(R u92 (R u90 Z1421 90) 92),Z4889,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5833,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),(R Z6576 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4298 u22 22),(R Z7537 u88 88),(R u15 Z732 15)⟩,⟨(R u92 Z1645 92),(R Z5080 u22 22),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2632 113),Z6023,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3434,(R Z6741 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3704,Z6965,(R u65 Z116 65)⟩,⟨(R u92 Z998 92),Z4626,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨(R u36 Z2037 36),(R Z5324 u22 22),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6215 u44 44),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3922,(R Z7152 u104 104),(R u15 Z320 15)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4750 u76 76),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2218,Z5502,Z2218,Z2218⟩,⟨(R u92 Z3107 92),(R Z6400 u88 88),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u15 Z529 15),Z4160,Z7345,(R u15 Z529 15)⟩,⟨Z1464,(R Z4932 u76 76),Z1464,Z1464⟩,⟨(R u49 Z2511 49),Z5858,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),(R Z6612 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4327 u32 32),Z7604,(R u79 Z754 79)⟩,⟨(R Z1762 u100 100),Z5168,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2700,Z6066,Z2700,Z2700⟩,⟨Z3489,(R Z6779 u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3553,(R Z6834 u44 44),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4444,Z7722,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1831 36),Z5215,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6118,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3762,Z7051,(R (R Z189 u76 76) u100 100)⟩,⟨Z1071,Z4668,Z1071,Z1071⟩,⟨Z2112,(R (R Z5367 u22 22) u32 32),Z2112,Z2112⟩,⟨Z2965,Z6270,Z2965,Z2965⟩⟩,⟨⟨Z380,Z4018,(R Z7205 u88 88),Z380⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z4791 u22 22),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2312,Z5694,Z2312,Z2312⟩,⟨(R u127 Z3165 127),Z6526,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4224,Z7417,(R u79 Z645 79)⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R Z5006 u32 32) u76 76),(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨(R u113 Z2540 113),Z5956,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3299 127),Z6667,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R Z6869 u44 44),(R u1 Z36 1)⟩,⟨Z934,Z4494,Z7758,Z934⟩,⟨Z1923,(R Z5260 u32 32),Z1923,Z1923⟩,⟨Z2806,Z6166,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R (R Z7088 u88 88) u104 104),(R u65 Z232 65)⟩,⟨(R Z1125 u88 88),Z4701,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5404 u22 22),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u90 Z3007 90),(R Z6322 u104 104),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4056 u76 76),Z7248,(R u65 Z440 65)⟩,⟨(R u90 Z1334 90),(R Z4855 u32 32),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u110 (R u102 Z2385 102) 110),(R Z5748 u32 32),(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨Z3214,(R Z6552 u44 44),Z3214,Z3214⟩⟩,⟨⟨(R u110 Z704 110),(R Z4266 u22 22),(R (R Z7515 u88 88) u104 104),(R u110 Z704 110)⟩,⟨Z1542,Z5058,Z1542,Z1542⟩,⟨(R u113 Z2576 113),Z5995,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3376,Z6720,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3682,(R Z6912 u44 44),(R u65 Z68 65)⟩,⟨Z969,(R Z4538 u32 32),(R (R Z7818 u44 44) u104 104),Z969⟩,⟨Z2001,Z5305,Z2001,Z2001⟩,⟨(R u127 Z2852 127),Z6200,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z285,Z3875,Z7128,Z285⟩,⟨Z1168,(R Z4733 u76 76),Z1168,Z1168⟩,⟨Z2178,Z5451,Z2178,Z2178⟩,⟨(R u127 Z3056 127),(R (R Z6374 u88 88) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4116 u76 76),Z7292,(R Z484 u26 26)⟩,⟨(R u92 Z1427 92),Z4896,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5839,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3242 63),Z6594,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4303 u22 22),(R (R (R Z7547 u44 44) u88 88) u104 104),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5087 u22 22),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),Z6030,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,Z6748,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,(R Z6996 u44 44),(R u65 Z127 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z4634,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u36 Z2047 36),(R (R Z5341 u22 22) u32 32),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u49 Z2920 49),Z6228,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3951,(R Z7158 u44 44),(R u79 Z335 79)⟩,⟨Z1247,Z4760,Z1247,Z1247⟩,⟨Z2230,Z5507,Z2230,Z2230⟩,⟨(R u92 Z3116 92),Z6416,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u79 Z555 79),Z4168,Z7353,(R u79 Z555 79)⟩,⟨Z1471,(R (R Z4939 u22 22) u76 76),Z1471,Z1471⟩,⟨(R u49 Z2524 49),Z5866,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),Z6627,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4344,(R Z7616 u104 104),(R u15 Z759 15)⟩,⟨(R u36 Z1772 36),Z5190,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2719 49),(R Z6074 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3496,(R Z6796 u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3560,Z6840,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4458,Z7735,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,Z5221,Z1871,Z1871⟩,⟨(R u102 Z2787 102),Z6132,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3769,Z7058,(R (R Z193 u76 76) u100 100)⟩,⟨Z1107,Z4681,Z1107,Z1107⟩,⟨Z2122,(R (R Z5371 u22 22) u32 32),Z2122,Z2122⟩,⟨Z2976,Z6286,Z2976,Z2976⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4026,(R Z7209 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1322 90),(R Z4797 u22 22),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2318 u46 46),(R Z5728 u32 32),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3186,Z6536,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z656 79),Z4240,(R Z7446 u104 104),(R u79 Z656 79)⟩,⟨Z1529,(R (R Z5010 u32 32) u76 76),Z1529,Z1529⟩,⟨(R u52 (R u49 Z2544 49) 52),Z5963,(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3318,(R Z6682 u44 44),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,Z6884,(R u1 Z40 1)⟩,⟨Z938,Z4502,Z7770,Z938⟩,⟨(R u110 (R u102 Z1958 102) 110),(R Z5265 u32 32),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R u63 Z2821 63),Z6172,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z244,Z3845,(R Z7094 u88 88),Z244⟩,⟨Z1129,Z4706,Z1129,Z1129⟩,⟨Z2165,(R Z5409 u22 22),Z2165,Z2165⟩,⟨(R u90 Z3011 90),Z6346,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4072 u76 76),Z7255,(R u65 Z449 65)⟩,⟨Z1356,Z4876,Z1356,Z1356⟩,⟨(R u110 (R u102 Z2391 102) 110),(R Z5752 u32 32),(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨(R u110 Z3219 110),Z6566,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u110 Z715 110),(R Z4282 u22 22),(R Z7523 u88 88),(R u110 Z715 110)⟩,⟨Z1553,Z5069,Z1553,Z1553⟩,⟨(R u52 (R u49 Z2595 49) 52),Z6000,(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩,⟨Z3399,Z6729,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z87,Z3688,(R Z6949 u88 88),Z87⟩,⟨(R u52 Z974 52),(R Z4543 u32 32),(R Z7832 u104 104),(R u52 Z974 52)⟩,⟨Z2022,Z5311,Z2022,Z2022⟩,⟨(R u52 Z2872 52),(R Z6205 u104 104),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u102 Z289 102),Z3880,Z7135,(R u102 Z289 102)⟩,⟨(R Z1177 u88 88),(R Z4738 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2182,(R Z5460 u32 32),Z2182,Z2182⟩,⟨(R u127 Z3063 127),(R Z6380 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 Z505 90),Z4130,(R Z7309 u88 88),(R u90 Z505 90)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z4901,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R (R Z2477 u44 44) u46 46),Z5845,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3250 127),Z6600,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4309 u22 22),(R Z7556 u88 88),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5115,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u52 Z2656 52),Z6040,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3458,Z6754,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3724,Z7015,Z141⟩,⟨(R Z1044 u22 22),Z4644,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2054 u38 38),(R Z5348 u22 22),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u49 Z2929 49),Z6234,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3980,Z7177,(R u79 Z344 79)⟩,⟨(R Z1259 u26 26),Z4769,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2240,(R Z5605 u32 32),Z2240,Z2240⟩,⟨(R u63 Z3126 63),(R Z6430 u44 44),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z586 u28 28),Z4180,Z7361,(R Z586 u28 28)⟩,⟨Z1483,(R (R Z4945 u22 22) u76 76),Z1483,Z1483⟩,⟨(R u113 Z2528 113),Z5879,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),(R Z6632 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4360,Z7632,(R u15 Z765 15)⟩,⟨(R Z1812 u100 100),(R (R Z5197 u22 22) u32 32),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2733 113),(R Z6083 u44 44),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3506,(R (R Z6801 u44 44) u88 88),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3525,Z6812,(R u1 Z6 1)⟩,⟨(R u79 Z793 79),Z4422,(R Z7698 u104 104),(R u79 Z793 79)⟩,⟨(R u36 Z1819 36),(R Z5204 u22 22),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2745 113),Z6102,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z158,Z3739,(R Z7029 u44 44),Z158⟩,⟨Z1052,Z4654,Z1052,Z1052⟩,⟨Z2096,(R Z5356 u22 22),Z2096,Z2096⟩,⟨(R u113 Z2947 113),Z6254,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z365,Z3992,Z7187,Z365⟩,⟨(R u90 Z1268 90),Z4781,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2280,Z5650,Z2280,Z2280⟩,⟨(R u127 Z3151 127),Z6496,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z618,(R Z4190 u22 22),(R Z7382 u104 104),Z618⟩,⟨Z1495,(R (R Z4950 u22 22) u76 76),Z1495,Z1495⟩,⟨(R u113 Z2533 113),Z5895,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3292 127),(R Z6647 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,(R Z6849 u104 104),(R u65 Z28 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4470 u32 32),Z7742,(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1894 u38 38),Z5246,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2794,(R Z6142 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R u1 Z207 1),Z3810,Z7072,(R u1 Z207 1)⟩,⟨Z1112,Z4692,Z1112,Z1112⟩,⟨Z2134,(R Z5395 u22 22),Z2134,Z2134⟩,⟨(R Z2990 u26 26),Z6306,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z408 1),Z4036,(R Z7220 u104 104),(R u1 Z408 1)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z4810,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u110 Z2329 110),(R Z5736 u32 32),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R Z3200 u46 46),(R Z6543 u104 104),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z671,Z4245,(R Z7473 u104 104),Z671⟩,⟨Z1534,(R Z5040 u76 76),Z1534,Z1534⟩,⟨(R u49 Z2549 49),(R Z5976 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3324,(R Z6688 u44 44),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R Z6894 u104 104),(R u1 Z45 1)⟩,⟨Z949,(R Z4524 u32 32),(R Z7782 u44 44),Z949⟩,⟨(R u102 Z1969 102),Z5289,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2837 127),Z6190,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3860,Z7106,(R (R Z270 u22 22) u38 38)⟩,⟨Z1141,Z4716,Z1141,Z1141⟩,⟨Z2170,(R Z5415 u22 22),Z2170,Z2170⟩,⟨(R u63 Z3025 63),(R Z6362 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z460,(R Z4096 u76 76),(R Z7265 u104 104),Z460⟩,⟨(R u92 Z1376 92),Z4884,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5828,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3225,Z6572,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z728 15),(R Z4292 u22 22),(R Z7530 u88 88),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5075 u22 22),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2608 49),(R Z6010 u44 44),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3420,Z6735,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3699,Z6961,(R u1 Z102 1)⟩,⟨(R u52 Z983 52),(R Z4552 u32 32),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2029,(R Z5319 u22 22),Z2029,Z2029⟩,⟨(R (R Z2906 u104 104) u116 116),Z6211,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z305 15),Z3886,(R Z7145 u104 104),(R u15 Z305 15)⟩,⟨Z1189,(R Z4747 u76 76),Z1189,Z1189⟩,⟨(R Z2212 u44 44),Z5491,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z6396 u88 88),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4146 u32 32),Z7330,(R u15 Z518 15)⟩,⟨Z1453,(R Z4922 u76 76),Z1453,Z1453⟩,⟨(R Z2505 u104 104),Z5854,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3255 127),Z6608,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4320,(R Z7590 u104 104),(R u79 Z750 79)⟩,⟨(R Z1737 u38 38),(R Z5145 u32 32),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 (R u36 Z2666 36) 52),Z6062,(R u52 (R u36 Z2666 36) 52),(R u52 (R u36 Z2666 36) 52)⟩,⟨Z3465,(R Z6765 u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3543,Z6829,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4438,(R (R Z7713 u44 44) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1825 36),Z5209,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2774 u38 38),Z6112,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z173,Z3759,Z7043,Z173⟩,⟨Z1063,Z4661,Z1063,Z1063⟩,⟨Z2108,(R Z5362 u22 22),Z2108,Z2108⟩,⟨(R u113 Z2956 113),(R Z6266 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z375,Z4004,Z7200,Z375⟩,⟨Z1287,(R Z4786 u22 22),Z1287,Z1287⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5660 u32 32),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u127 Z3162 127),(R Z6508 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4204,(R Z7401 u88 88),(R u15 Z622 15)⟩,⟨Z1500,(R (R Z4980 u32 32) u76 76),Z1500,Z1500⟩,⟨(R u113 Z2537 113),Z5931,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3296 127),(R Z6654 u44 44),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R (R Z6864 u44 44) u104 104),(R u65 Z32 65)⟩,⟨Z913,Z4486,(R Z7752 u104 104),Z913⟩,⟨(R u102 Z1900 102),Z5254,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2798 102),(R Z6151 u44 44),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3816,(R Z7084 u88 88),(R u65 Z225 65)⟩,⟨Z1122,Z4698,Z1122,Z1122⟩,⟨Z2145,(R Z5401 u22 22),Z2145,Z2145⟩,⟨Z3002,Z6314,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z426 1),Z4046,Z7240,(R u1 Z426 1)⟩,⟨(R u90 Z1331 90),Z4835,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u110 Z2380 110),(R Z5743 u32 32),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u110 Z3211 110),Z6548,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R Z694 u46 46),(R Z4256 u22 22),(R (R Z7496 u44 44) u88 88),(R Z694 u46 46)⟩,⟨(R u90 Z1539 90),(R Z5049 u76 76),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2573 113),Z5991,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3328,Z6713,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R Z6903 u88 88),(R u65 Z65 65)⟩,⟨Z965,(R Z4532 u32 32),(R Z7801 u104 104),Z965⟩,⟨Z1978,Z5295,Z1978,Z1978⟩,⟨(R u127 Z2847 127),Z6196,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z276,Z3868,(R Z7123 u44 44),Z276⟩,⟨Z1153,Z4726,Z1153,Z1153⟩,⟨(R u110 Z2175 110),Z5440,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u127 Z3045 127),(R Z6368 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z477,(R Z4106 u76 76),(R Z7277 u104 104),Z477⟩,⟨(R u92 (R u90 Z1422 90) 92),Z4891,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5835,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3237 63),Z6580,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4300 u22 22),(R (R Z7539 u88 88) u104 104),(R u15 Z734 15)⟩,⟨(R Z1656 u88 88),(R Z5081 u22 22),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2633 113),Z6024,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3436,(R Z6743 u44 44),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3706,Z6970,(R u65 Z117 65)⟩,⟨Z999,Z4628,Z999,Z999⟩,⟨Z2038,(R Z5325 u22 22),Z2038,Z2038⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6216 u44 44),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z328 79),(R Z3930 u32 32),(R (R Z7153 u44 44) u104 104),(R u79 Z328 79)⟩,⟨(R (R Z1204 u22 22) u32 32),Z4751,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2223,Z5503,Z2223,Z2223⟩,⟨Z3109,Z6410,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z531 15),Z4162,(R Z7346 u104 104),(R u15 Z531 15)⟩,⟨Z1465,(R Z4934 u76 76),Z1465,Z1465⟩,⟨(R u49 Z2514 49),Z5859,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),Z6622,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4328 u32 32),Z7611,(R u79 Z755 79)⟩,⟨Z1765,Z5179,Z1765,Z1765⟩,⟨(R u49 Z2706 49),Z6068,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3491,(R Z6786 u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3555,Z6837,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4448,(R Z7725 u44 44),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5218,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6126,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z190 u100 100),Z3763,Z7052,(R Z190 u100 100)⟩,⟨Z1072,Z4672,Z1072,Z1072⟩,⟨Z2113,(R (R Z5368 u22 22) u32 32),Z2113,Z2113⟩,⟨Z2966,Z6272,Z2966,Z2966⟩⟩,⟨⟨Z390,Z4020,(R Z7206 u88 88),Z390⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z4792 u22 22),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2313,Z5700,Z2313,Z2313⟩,⟨(R u127 Z3166 127),Z6530,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4232,Z7422,(R u79 Z646 79)⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R Z5007 u32 32) u76 76),(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨Z2541,Z5959,Z2541,Z2541⟩,⟨(R u127 Z3300 127),Z6670,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,Z6873,(R u1 Z37 1)⟩,⟨Z935,Z4496,(R Z7761 u44 44),Z935⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z5261 u32 32),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u63 Z2811 63),Z6167,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3830,(R Z7089 u88 88),(R u65 Z237 65)⟩,⟨(R Z1126 u88 88),Z4702,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5405 u22 22),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3008,(R Z6323 u104 104),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4058 u22 22) u76 76),(R Z7250 u104 104),(R u65 Z441 65)⟩,⟨(R u90 Z1339 90),(R Z4856 u32 32),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u110 Z2386 110),(R Z5749 u32 32),(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨(R u110 Z3215 110),Z6562,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u110 Z706 110),(R (R Z4270 u22 22) u32 32),(R (R Z7517 u44 44) u88 88),(R u110 Z706 110)⟩,⟨(R u90 Z1543 90),Z5061,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2577 113),Z5996,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3378,Z6721,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3683,(R Z6925 u104 104),(R u65 Z69 65)⟩,⟨Z970,(R Z4540 u32 32),(R Z7822 u104 104),Z970⟩,⟨Z2002,Z5307,Z2002,Z2002⟩,⟨Z2855,Z6202,Z2855,Z2855⟩⟩,⟨⟨(R u102 Z286 102),Z3876,Z7129,(R u102 Z286 102)⟩,⟨Z1171,(R Z4734 u76 76),Z1171,Z1171⟩,⟨(R u110 Z2179 110),Z5452,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u127 Z3057 127),(R (R Z6375 u88 88) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4120 u76 76),Z7296,(R u90 Z491 90)⟩,⟨(R u92 Z1429 92),Z4897,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2454,Z5840,Z2454,Z2454⟩,⟨(R u63 Z3247 63),Z6596,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4304 u22 22),(R (R Z7550 u88 88) u104 104),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5090,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2645 u116 116),Z6032,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3452,Z6749,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,Z6999,(R u65 Z128 65)⟩,⟨Z1023,Z4636,Z1023,Z1023⟩,⟨(R u36 Z2048 36),(R Z5344 u22 22),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u49 Z2921 49),Z6230,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3955,(R Z7166 u44 44),(R u79 Z340 79)⟩,⟨Z1248,Z4763,Z1248,Z1248⟩,⟨Z2236,(R Z5587 u32 32),Z2236,Z2236⟩,⟨(R Z3118 u116 116),(R Z6422 u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z556 79),Z4170,Z7354,(R u79 Z556 79)⟩,⟨Z1478,(R (R Z4940 u22 22) u76 76),Z1478,Z1478⟩,⟨(R u113 Z2525 113),Z5867,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,Z6628,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z760 15),Z4354,(R Z7617 u104 104),(R u15 Z760 15)⟩,⟨Z1783,(R Z5193 u22 22),Z1783,Z1783⟩,⟨(R u113 Z2727 113),(R Z6075 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3498,(R Z6797 u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3561,(R Z6841 u104 104),(R u65 Z24 65)⟩,⟨Z864,Z4460,(R Z7736 u44 44),Z864⟩,⟨Z1885,(R Z5236 u32 32),Z1885,Z1885⟩,⟨Z2788,Z6135,Z2788,Z2788⟩⟩,⟨⟨Z194,Z3771,Z7062,Z194⟩,⟨Z1108,Z4682,Z1108,Z1108⟩,⟨Z2125,(R (R Z5372 u22 22) u32 32),Z2125,Z2125⟩,⟨Z2977,Z6290,Z2977,Z2977⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4028,(R (R Z7210 u44 44) u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1323 90),(R Z4798 u22 22),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2319 u46 46),(R Z5729 u32 32),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3188,Z6538,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z657 79),Z4241,(R Z7448 u44 44),(R u79 Z657 79)⟩,⟨Z1530,(R Z5032 u76 76),Z1530,Z1530⟩,⟨(R u52 (R u49 Z2545 49) 52),Z5964,(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3319,(R Z6683 u44 44),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R Z6887 u88 88),(R u1 Z41 1)⟩,⟨Z939,Z4504,Z7775,Z939⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z5266 u32 32),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u63 Z2823 63),Z6174,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z247,Z3847,Z7097,Z247⟩,⟨Z1130,Z4708,Z1130,Z1130⟩,⟨Z2166,(R Z5410 u22 22),Z2166,Z2166⟩,⟨Z3012,(R Z6350 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z450 65),(R Z4076 u76 76),Z7256,(R u65 Z450 65)⟩,⟨(R Z1364 u28 28),Z4879,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u110 (R u102 Z2392 102) 110),Z5819,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨(R u110 Z3220 110),Z6567,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u110 Z716 110),(R Z4284 u22 22),(R (R Z7524 u88 88) u104 104),(R u110 Z716 110)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5070,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u52 (R u49 Z2596 49) 52),(R Z6002 u104 104),(R u52 (R u49 Z2596 49) 52),(R u52 (R u49 Z2596 49) 52)⟩,⟨Z3412,Z6730,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3690,(R Z6951 u88 88),Z88⟩,⟨Z976,(R Z4544 u32 32),(R Z7836 u44 44),Z976⟩,⟨(R Z2024 u104 104),Z5312,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2874,(R Z6206 u104 104),Z2874,Z2874⟩⟩,⟨⟨(R u102 Z292 102),Z3881,Z7136,(R u102 Z292 102)⟩,⟨(R Z1179 u88 88),(R Z4739 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2186,(R Z5461 u32 32),Z2186,Z2186⟩,⟨Z3068,(R (R Z6382 u44 44) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R Z507 u76 76),Z4132,(R Z7310 u88 88),(R Z507 u76 76)⟩,⟨(R u92 Z1438 92),Z4902,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R Z2478 u46 46),Z5847,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u127 Z3251 127),(R Z6602 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4310 u22 22),(R (R Z7559 u44 44) u88 88),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5116 u32 32),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u52 (R u36 Z2657 36) 52),Z6042,(R u52 (R u36 Z2657 36) 52),(R u52 (R u36 Z2657 36) 52)⟩,⟨Z3460,Z6755,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z146,Z3733,(R Z7016 u104 104),Z146⟩,⟨(R Z1045 u22 22),Z4646,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2083,(R Z5349 u22 22),Z2083,Z2083⟩,⟨(R u49 Z2932 49),(R Z6238 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3982,Z7178,(R u79 Z346 79)⟩,⟨(R Z1260 u26 26),Z4771,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2241,(R Z5606 u32 32),Z2241,Z2241⟩,⟨(R u63 Z3127 63),(R Z6431 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4184,(R Z7363 u104 104),(R Z587 u44 44)⟩,⟨Z1490,(R (R Z4946 u22 22) u76 76),Z1490,Z1490⟩,⟨(R u113 Z2529 113),Z5883,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),(R (R Z6634 u44 44) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4362,Z7688,(R u15 Z767 15)⟩,⟨(R Z1813 u100 100),(R Z5200 u22 22),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2738 113),Z6094,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3517,(R Z6804 u88 88),Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33863 ok33863)
