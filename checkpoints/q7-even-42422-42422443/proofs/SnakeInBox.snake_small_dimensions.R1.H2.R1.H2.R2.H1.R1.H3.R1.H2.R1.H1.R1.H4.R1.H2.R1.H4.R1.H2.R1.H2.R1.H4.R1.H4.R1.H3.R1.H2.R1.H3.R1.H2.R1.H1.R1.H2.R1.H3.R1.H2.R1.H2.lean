import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s28941 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7084252365015470014480) (lf 57349) (lf 57349)) (node (lf 129204227498123) (lf 7600923344060025405484) (lf 129204227498123) (lf 129204227498123)) (node (lf 133605092909203) (lf 828743704423890952) (lf 133605092909203) (lf 133605092909203)) (lf 8389615731)) (node (node (lf 7453250302387237781643) (lf 98967723868206) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213598867) (lf 8855301948771138011194) (lf 133603213598867) (lf 133603213598867)) (node (lf 17248821469) (lf 1062926485121630220) (lf 17248821469) (lf 17248821469)) (lf 8658034753)) (node (node (lf 14161436819) (lf 16643981388) (lf 14161436819) (lf 14161436819)) (node (lf 1126004372998078618) (lf 9298240000213807661152) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315742763) (lf 828755793951522858) (lf 7315742763) (lf 7315742763)) (lf 3457327)) (node (node (lf 1319055) (lf 9150485866255372320796) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 860288695306485802) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 17248952557) (lf 3457393))) (node (node (node (lf 872488965) (lf 1008885487811264528) (lf 872488965) (lf 872488965)) (node (lf 11611234445) (lf 8265069181109560524844) (lf 11611234445) (lf 11611234445)) (node (lf 794711) (lf 1098976174740488200) (lf 794711) (lf 794711)) (lf 14020102025499227553852)) (node (node (lf 95117487743109) (lf 12080218164) (lf 95117487743109) (lf 95117487743109)) (node (lf 16443187381) (lf 1008911876090331200) (lf 16443187381) (lf 16443187381)) (node (lf 1089999768121016514) (lf 134151559872550) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3187075)) (node (node (lf 12282159239) (lf 138553095848026) (lf 12282159239) (lf 12282159239)) (node (lf 35738221912093) (lf 134149546172424) (lf 35738221912093) (lf 35738221912093)) (node (lf 62129722466349) (lf 1099008063396741170) (lf 62129722466349) (lf 62129722466349)) (lf 3522881)) (node (node (lf 4362346513) (lf 1116987273641295912) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 1044940129259290680) (lf 1663051) (lf 1663051)) (lf 9224480056519836713138) (lf 3473789))) (node (node (node (lf 13355786375) (lf 131951865233436) (lf 13355786375) (lf 13355786375)) (node (lf 16040452267) (lf 7084387492795500675124) (lf 16040452267) (lf 16040452267)) (node (lf 138003542139083) (lf 1044956068956667912) (lf 138003542139083) (lf 138003542139083)) (lf 1153060609204256988)) (node (node (lf 13892722831) (lf 131953610063926) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925158) (lf 1117002666804346952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16040927463) (lf 127553281785916) (lf 16040927463) (lf 16040927463)) (lf 3293453)) (node (node (lf 12550627467) (lf 774704902915325980) (lf 12550627467) (lf 12550627467)) (node (lf 35738222010401) (lf 1062926485121916940) (lf 35738222010401) (lf 35738222010401)) (node (lf 7584211047) (lf 1099008063799394360) (lf 7584211047) (lf 7584211047)) (lf 3490125)) (node (node (lf 15302295724) (lf 1116998268757737512) (lf 15302295724) (lf 15302295724)) (node (lf 7315497035) (lf 120959835824202) (lf 7315497035) (lf 7315497035)) (lf 8121147447) (lf 14362894422))) (node (node (node (lf 900799099506311300) (lf 16643981352) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131954281660588) (lf 8265069185507607035956) (lf 131954281660588) (lf 131954281660588)) (node (lf 123160135155868) (lf 747674507984289804) (lf 123160135155868) (lf 123160135155868)) (lf 2056431)) (node (node (lf 9731940489) (lf 131954281152576) (lf 9731940489) (lf 9731940489)) (node (lf 136901614297269) (lf 981897974504865868) (lf 136901614297269) (lf 136901614297269)) (node (lf 66527500509225) (lf 134156257493100) (lf 66527500509225) (lf 66527500509225)) (lf 3490079)) (node (node (lf 720662262378037388) (lf 7600896313666168111132) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736550504854519879) (lf 111060607295562) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 70926084186217) (lf 8707908148962381332554) (lf 70926084186217) (lf 70926084186217)) (lf 3514795)) (node (node (lf 1035927981531652230) (lf 6862999537914772619308) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16174932169) (lf 134155989409896) (lf 16174932169) (lf 16174932169)) (lf 8121032761) (lf 94567664025616)))) (node (node (node (node (lf 9518673074317735018500) (lf 1116971880478474256) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 1053937981860438154) (lf 8855301941074556616748) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1089990970752647314) (lf 1044916486538067976) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16980599027)) (node (node (lf 42333143965709) (lf 11677564974) (lf 42333143965709) (lf 42333143965709)) (node (lf 1089973376486105234) (lf 9298059835337991585850) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 942187) (lf 990902978091761676) (lf 942187) (lf 942187)) (lf 17249050873)) (node (node (lf 810733704834072708) (lf 123159127523406) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738222026797) (lf 860280996443275272) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906726091) (lf 1044928579018129450) (lf 15906726091) (lf 15906726091)) (lf 3359031)) (node (node (lf 1269903) (lf 1134992876326453276) (lf 1269903) (lf 1269903)) (node (lf 4899528713) (lf 1044940128319766570) (lf 4899528713) (lf 4899528713)) (lf 2105585) (lf 3424627))) (node (node (node (lf 10000343173) (lf 8265123208911926280208) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125901) (lf 9150666019036560490540) (lf 130303739125901) (lf 130303739125901)) (node (lf 8120967255) (lf 8707691939896383438856) (lf 8120967255) (lf 8120967255)) (lf 1711438235534458940)) (node (node (lf 702640716170477700) (lf 123157382692916) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1499191) (lf 9150512907644345892928) (lf 1499191) (lf 1499191)) (node (lf 893029) (lf 134152365178930) (lf 893029) (lf 893029)) (lf 3293443)) (node (node (lf 1269787) (lf 136355548954736) (lf 1269787) (lf 1269787)) (node (lf 68723570810925) (lf 860280996711710732) (lf 68723570810925) (lf 68723570810925)) (node (lf 139104396091627) (lf 1044936275599523896) (lf 139104396091627) (lf 139104396091627)) (lf 3227973)) (node (node (lf 12953329821) (lf 900818886352863272) (lf 12953329821) (lf 12953329821)) (node (lf 12175328513094859710474) (lf 134155385372728) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 139104933028069) (lf 3383707))) (node (node (node (lf 13355901063) (lf 11677319208) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 9297996781644673400884) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003407855771) (lf 1099008060578168840) (lf 138003407855771) (lf 138003407855771)) (lf 1007735)) (node (node (lf 13892706439) (lf 109963645616186) (lf 13892706439) (lf 13892706439)) (node (lf 1515577) (lf 8265069196502723313736) (lf 1515577) (lf 1515577)) (node (lf 16040911047) (lf 134153707356230) (lf 16040911047) (lf 16040911047)) (lf 3440913)) (node (node (lf 1279039888305635340) (lf 9150359765465805717532) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11806492703664705601568) (lf 105014501736486) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175194347) (lf 16376283196) (lf 16175194347) (lf 16175194347)) (lf 3490127)) (node (node (lf 1368103) (lf 981894675969933352) (lf 1368103) (lf 1368103)) (node (lf 1495254455082893324) (lf 1062972121162809418) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 16712130803) (lf 16644595832))) (node (node (node (lf 5033271307) (lf 100067101294636) (lf 5033271307) (lf 5033271307)) (node (lf 131954281644176) (lf 9298167918430513791028) (lf 131954281644176) (lf 131954281644176)) (node (lf 138553499295900) (lf 8560054939110678544396) (lf 138553499295900) (lf 138553499295900)) (lf 2023647)) (node (node (lf 1187981) (lf 113263120072776) (lf 1187981) (lf 1187981)) (node (lf 1116998273120780468) (lf 1008923970718318668) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136904835915977) (lf 8707628905994274553894) (lf 136904835915977) (lf 136904835915977)) (lf 3227943)) (node (node (lf 990878240020267148) (lf 9297996768450533867548) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736550504854511622) (lf 14967079060) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1657395039200723052) (lf 134155989565544) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3309923)) (node (node (lf 57728185999369) (lf 8855247897879028072492) (lf 57728185999369) (lf 57728185999369)) (node (lf 16174932113) (lf 134156258107500) (lf 16174932113) (lf 16174932113)) (lf 136905775456441) (lf 102264245534736)))) (node (node (node (node (lf 1597573) (lf 6862999522521609830416) (lf 1597573) (lf 1597573)) (node (lf 33538124898317) (lf 7600959372857044434988) (lf 33538124898317) (lf 33538124898317)) (node (lf 135804116164807) (lf 8707610875103090622472) (lf 135804116164807) (lf 135804116164807)) (lf 16846315739)) (node (node (lf 81000834017446539126980612) (lf 123156980039726) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 169328817668149) (lf 9150566947541339553850) (lf 169328817668149) (lf 169328817668149)) (node (lf 1990885) (lf 134154512597004) (lf 1990885) (lf 1990885)) (lf 17249018097)) (node (node (lf 810733704834072708) (lf 119861129461846) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064504349) (lf 74773166522376) (lf 33539064504349) (lf 33539064504349)) (node (lf 16846250187) (lf 1099008062859870250) (lf 16846250187) (lf 16846250187)) (lf 3359035)) (node (node (lf 1564823) (lf 9298086840443081441308) (lf 1564823) (lf 1564823)) (node (lf 598025) (lf 860288695843356722) (lf 598025) (lf 598025)) (lf 16846332147) (lf 3449251))) (node (node (node (lf 1220741) (lf 98966515908636) (lf 1220741) (lf 1220741)) (node (lf 15906218125) (lf 864786791067549742) (lf 15906218125) (lf 15906218125)) (node (lf 991305) (lf 120955406352392) (lf 991305) (lf 991305)) (lf 141304224719085)) (node (node (lf 1140973579) (lf 102266795671606) (lf 1140973579) (lf 1140973579)) (node (lf 101717107957911) (lf 9298167925027583557696) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443613413) (lf 115461070159928) (lf 16443613413) (lf 16443613413)) (lf 3383707)) (node (node (lf 3959644179) (lf 810733698323644444) (lf 3959644179) (lf 3959644179)) (node (lf 516155) (lf 105012756185100) (lf 516155) (lf 516155)) (node (lf 139104127590573) (lf 990902981044551736) (lf 139104127590573) (lf 139104127590573)) (lf 3211591)) (node (node (lf 15101075617) (lf 1135006070465789992) (lf 15101075617) (lf 15101075617)) (node (lf 120410416439435) (lf 129755190755388) (lf 120410416439435) (lf 120410416439435)) (lf 1135043461982863588) (lf 13087408144))) (node (node (node (lf 22541129293829) (lf 12885426216) (lf 22541129293829) (lf 22541129293829)) (node (lf 12953444497) (lf 8265006135112823734324) (lf 12953444497) (lf 12953444497)) (node (lf 9224371956933029675162) (lf 909808497985142796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 909407)) (node (node (lf 18143082815497) (lf 136351925076026) (lf 18143082815497) (lf 18143082815497)) (node (lf 35737953558569) (lf 8265105225299742343240) (lf 35737953558569) (lf 35737953558569)) (node (lf 15503777959) (lf 134153975791690) (lf 15503777959) (lf 15503777959)) (lf 3375389)) (node (node (lf 1279055281669775372) (lf 7379508363183486566428) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 1153027620231119008) (lf 122607493087282) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943823) (lf 1062977062656868412) (lf 16040943823) (lf 16040943823)) (lf 3391835)) (node (node (lf 88859811120682653817520134) (lf 136347495530536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893198023) (lf 127558315819112) (lf 13893198023) (lf 13893198023)) (lf 16577880279) (lf 927851487487967304))) (node (node (node (lf 10403029131) (lf 11543347244) (lf 10403029131) (lf 10403029131)) (node (lf 63225878437907) (lf 864791189114060854) (lf 63225878437907) (lf 63225878437907)) (node (lf 778327) (lf 7453313345080875483148) (lf 778327) (lf 778327)) (lf 9445859000902036996286)) (node (node (lf 10134659219) (lf 131954818023496) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 1117024657037197388) (lf 1531963) (lf 1531963)) (node (lf 9150666052579048063176) (lf 1098979475288686630) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3195179)) (node (node (lf 778273) (lf 8043645193033766928412) (lf 778273) (lf 778273)) (node (lf 118210990497927) (lf 129755191083116) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194349) (lf 1099008067020619880) (lf 16175194349) (lf 16175194349)) (lf 3342697)) (node (node (lf 90068884478223274941366282) (lf 7379535393577343860780) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16175079569) (lf 6567671468958578475016) (lf 16175079569) (lf 16175079569)) (lf 141303956185273) (lf 113259361976336)))) (node (node (node (node (lf 1204363) (lf 9298023783451228373008) (lf 1204363) (lf 1204363)) (node (lf 1351139264859291660) (lf 9150485875051465343020) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 999917328870719638) (lf 7305676339897124077576) (lf 999917328870719638) (lf 999917328870719638)) (lf 16846119099)) (node (node (lf 86321394720907) (lf 100067638165556) (lf 86321394720907) (lf 86321394720907)) (node (lf 12148170901) (lf 7600959383852160712768) (lf 12148170901) (lf 12148170901)) (node (lf 1892547) (lf 1099005861823315980) (lf 1892547) (lf 1892547)) (lf 17248952513)) (node (node (lf 5838659603) (lf 138552827412566) (lf 5838659603) (lf 5838659603)) (node (lf 68723570860061) (lf 1062954524547579912) (lf 68723570860061) (lf 68723570860061)) (node (lf 1941613) (lf 1098989371698790450) (lf 1941613) (lf 1941613)) (lf 3408193)) (node (node (lf 1318945) (lf 9298275991627431346204) (lf 1318945) (lf 1318945)) (node (lf 13490512009) (lf 1062954527366152242) (lf 13490512009) (lf 13490512009)) (lf 16577880243) (lf 3219847))) (node (node (node (lf 4765048839) (lf 109961632350236) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 900815588086579246) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12765696389844702937114) (lf 8560181037701221892104) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 1153060609606975724)) (node (node (lf 5301985295) (lf 113261912113206) (lf 5301985295) (lf 5301985295)) (node (lf 100617327796375) (lf 963880277192048712) (lf 100617327796375) (lf 100617327796375)) (node (lf 7986815079) (lf 134152767832120) (lf 7986815079) (lf 7986815079)) (lf 3326217)) (node (node (lf 12550643867) (lf 6641602571436743295004) (lf 12550643867) (lf 12550643867)) (node (lf 1564859) (lf 120959097995276) (lf 1564859) (lf 1564859)) (node (lf 1135039063399415980) (lf 1062970470687408184) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3244363)) (node (node (lf 417827) (lf 864793387331960872) (lf 417827) (lf 417827)) (node (lf 981897982089117834) (lf 1044943978019749958) (lf 981897982089117834) (lf 981897982089117834)) (lf 1135041812513980596) (lf 13423370312))) (node (node (node (lf 9740205152082650513412) (lf 14362001448) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16174817453) (lf 9298059832039456702516) (lf 16174817453) (lf 16174817453)) (node (lf 123709890977949) (lf 1062930885316018188) (lf 123709890977949) (lf 123709890977949)) (lf 2105583)) (node (node (lf 1224996691971784712) (lf 113262583201856) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524816023605) (lf 9298167929425630068808) (lf 66524816023605) (lf 66524816023605)) (node (lf 62129454227497) (lf 129757137240172) (lf 62129454227497) (lf 62129454227497)) (lf 3522845)) (node (node (lf 88521223348365) (lf 9297969746852769595420) (lf 88521223348365) (lf 88521223348365)) (node (lf 630857) (lf 9932890172) (lf 630857) (lf 630857)) (node (lf 16040714415) (lf 1099005865715630150) (lf 16040714415) (lf 16040714415)) (lf 3408225)) (node (node (lf 100067236438150) (lf 1135030259721961512) (lf 100067236438150) (lf 100067236438150)) (node (lf 13893165199) (lf 129757136912479) (lf 13893165199) (lf 13893165199)) (lf 16577650871) (lf 1080983770423492698))) (node (node (node (lf 13624270987) (lf 123156845821996) (lf 13624270987) (lf 13624270987)) (node (lf 102816485367955) (lf 7379562422871689527354) (lf 102816485367955) (lf 102816485367955)) (node (lf 1827031) (lf 1098979473543856140) (lf 1827031) (lf 1827031)) (lf 8658067553)) (node (node (lf 12013723795) (lf 14362001484) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109995) (lf 9150593980134220103758) (lf 138001260109995) (lf 138001260109995)) (node (lf 1117024664621465800) (lf 8707908129171172032550) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3391789)) (node (node (lf 778255) (lf 9298023790048298139676) (lf 778255) (lf 778255)) (node (lf 8486466157489772093634) (lf 16376389780) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1974511) (lf 3342701)) (node (node (lf 96218878664843) (lf 8855274919476792344620) (lf 96218878664843) (lf 96218878664843)) (node (lf 131956429406352) (lf 7453115184498247565320) (lf 131956429406352) (lf 131956429406352)) (lf 1121531563521933496) (lf 131951059927056))))) (node (node (node (node (node (lf 90117) (lf 7379400270195359711248) (lf 90117) (lf 90117)) (node (lf 129205167055019) (lf 7896071249239915102252) (lf 129205167055019) (lf 129205167055019)) (node (lf 1089990970954113218) (lf 81372987752456) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 8389615707)) (node (node (lf 1155085) (lf 100067235512366) (lf 1155085) (lf 1155085)) (node (lf 837769598330101906) (lf 9150449853951027707962) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 15101304993) (lf 134149814321164) (lf 15101304993) (lf 15101304993)) (lf 8657969249)) (node (node (lf 7748434236364146507923) (lf 16912449612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998013082) (lf 860264503768612872) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7181262891) (lf 7453313361573549899818) (lf 7181262891) (lf 7181262891)) (lf 3506479)) (node (node (lf 1564833) (lf 9298059818845317169180) (lf 1564833) (lf 1564833)) (node (lf 1646665) (lf 909820589593149482) (lf 1646665) (lf 1646665)) (lf 1974509) (lf 3482023))) (node (node (node (lf 73733) (lf 1116971880478769168) (lf 73733) (lf 73733)) (node (lf 15906218155) (lf 8265123224305089069100) (lf 15906218155) (lf 15906218155)) (node (lf 712777) (lf 828737102253850632) (lf 712777) (lf 712777)) (lf 1711438235534573628)) (node (node (lf 95118293082253) (lf 113261777895476) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702591025301) (lf 1080969471202000960) (lf 134702591025301) (lf 134702591025301)) (node (lf 1876069) (lf 828755799857102890) (lf 1876069) (lf 1876069)) (lf 3195139)) (node (node (lf 14429642887) (lf 131956428636256) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311917) (lf 81373256474636) (lf 68723839311917) (lf 68723839311917)) (node (lf 68726792233005) (lf 909828284765143096) (lf 68726792233005) (lf 68726792233005)) (lf 3547567)) (node (node (lf 6509830161) (lf 900815587817930792) (lf 6509830161) (lf 6509830161)) (node (lf 50033081294923) (lf 1062954527768805432) (lf 50033081294923) (lf 50033081294923)) (lf 139104933028083) (lf 3506557))) (node (node (node (lf 11208351879) (lf 136349911810076) (lf 11208351879) (lf 11208351879)) (node (lf 11745419407) (lf 7379535397975390371892) (lf 11745419407) (lf 11745419407)) (node (lf 121510733373595) (lf 1062970467466182664) (lf 121510733373595) (lf 121510733373595)) (lf 1056891)) (node (node (lf 11745222795) (lf 136351656640566) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 1135017065582264392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577798375) (lf 129752305074236) (lf 16577798375) (lf 16577798375)) (lf 3326221)) (node (node (lf 14698111115) (lf 7600833263271384809500) (lf 14698111115) (lf 14698111115)) (node (lf 11806208975238779568160) (lf 134153237528588) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7584211023) (lf 1044943972181000252) (lf 7584211023) (lf 7584211023)) (lf 3359055)) (node (node (lf 15302230148) (lf 1135012667535654952) (lf 15302230148) (lf 15302230148)) (node (lf 5167996941) (lf 1044946177043005514) (lf 5167996941) (lf 5167996941)) (lf 7986896983) (lf 14631329882))) (node (node (node (lf 109960827576454) (lf 16912449576) (lf 109960827576454) (lf 109960827576454)) (node (lf 131953073684624) (lf 8855364995867386429492) (lf 131953073684624) (lf 131953073684624)) (node (lf 1135030266232520860) (lf 8560036924712169029644) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2056415)) (node (node (lf 9731940489) (lf 136352327729216) (lf 9731940489) (lf 9731940489)) (node (lf 136902151184567) (lf 1008919572671742028) (lf 136902151184567) (lf 136902151184567)) (node (lf 108807456308923179341512744) (lf 6789167522324991524902) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522847)) (node (node (lf 8117288054694580748428) (lf 8264979100320919928860) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027664488512367419398) (lf 14094073951) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 13577380161132323242088) (lf 1099008065007353930) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539297)) (node (node (lf 31338833174537) (lf 7084360466799689891884) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893181585) (lf 134155988697183) (lf 13893181585) (lf 13893181585)) (lf 13872528070710259417144) (lf 95667175669776)))) (node (node (node (node (lf 1106053) (lf 7084324422609508073488) (lf 1106053) (lf 1106053)) (node (lf 1053944578930204810) (lf 9150449846254446313516) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8929206034056095482002) (lf 1062930885047582728) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16980599019)) (node (node (lf 42334217707533) (lf 113261375242286) (lf 42334217707533) (lf 42334217707533)) (node (lf 1089973376620322962) (lf 927843783054819386) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 13060808272824844976162) (lf 8560199054298754662412) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 17249050865)) (node (node (lf 85771907383428) (lf 131955220676686) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738222026781) (lf 860285394489851912) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906726059) (lf 134151827587114) (lf 15906726059) (lf 15906726059)) (lf 3424567)) (node (node (lf 1564827) (lf 7896134290838605381660) (lf 1564827) (lf 1564827)) (node (lf 4899528713) (lf 1062954526829281322) (lf 4899528713) (lf 4899528713)) (lf 1990771) (lf 3252619))) (node (node (node (lf 1122437) (lf 10469310492) (lf 1122437) (lf 1122437)) (node (lf 1417357) (lf 810743595539005486) (lf 1417357) (lf 1417357)) (node (lf 8120885321) (lf 1098979473275420680) (lf 8120885321) (lf 8120885321)) (lf 139105067245805)) (node (node (lf 774698310208405636) (lf 131953475846196) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339772796967) (lf 9298086860234290741312) (lf 31339772796967) (lf 31339772796967)) (node (lf 15906709733) (lf 101165002358840) (lf 15906709733) (lf 15906709733)) (lf 3318163)) (node (node (lf 1946378259) (lf 138554572243056) (lf 1946378259) (lf 1946378259)) (node (lf 68723570810909) (lf 765688908842614796) (lf 68723570810909) (lf 68723570810909)) (node (lf 139104127639725) (lf 1062950674377441336) (lf 139104127639725) (lf 139104127639725)) (lf 3293509)) (node (node (lf 15100813469) (lf 98961147199528) (lf 15100813469) (lf 15100813469)) (node (lf 12175328519691929477130) (lf 108864469516348) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 139104933028021) (lf 3473791))) (node (node (node (lf 13356032135) (lf 12080021544) (lf 13356032135) (lf 13356032135)) (node (lf 12953444525) (lf 7379562419573154644020) (lf 12953444525) (lf 12953444525)) (node (lf 138003407790235) (lf 765693309909024780) (lf 138003407790235) (lf 138003407790235)) (lf 1007727)) (node (node (lf 13892968591) (lf 12482871354) (lf 13892968591) (lf 13892968591)) (node (lf 35737953558581) (lf 9150512912042392404040) (lf 35737953558581) (lf 35737953558581)) (node (lf 16040911015) (lf 115462278119498) (lf 16040911015) (lf 16040911015)) (lf 3457297)) (node (node (lf 1279055281669775386) (lf 9297933718055750565916) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 11806492703664705568800) (lf 105014770171946) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175194343) (lf 127558113624124) (lf 16175194343) (lf 16175194343)) (lf 3539279)) (node (node (lf 30239724216359) (lf 1117002666804314152) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 134153975357514) (lf 1695823) (lf 1695823)) (lf 16712130791) (lf 16913031292))) (node (node (node (lf 2885902347) (lf 102266124582956) (lf 2885902347) (lf 2885902347)) (node (lf 1466419) (lf 9298239976024551850036) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 1098971776962347020) (lf 1826911) (lf 1826911)) (lf 2023615)) (node (node (lf 1187977) (lf 117661166649416) (lf 1187977) (lf 1187977)) (node (lf 136351858475188) (lf 1008926169741606988) (lf 136351858475188) (lf 136351858475188)) (node (lf 136905372803301) (lf 1098976176753754150) (lf 136905372803301) (lf 136905372803301)) (lf 3375401)) (node (node (lf 990879889489035404) (lf 7379562406379015110684) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 118211393167559) (lf 127556167827560) (lf 118211393167559) (lf 118211393167559)) (node (lf 1657395039200723048) (lf 134156258001004) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3178857)) (node (node (lf 10920940896786378440712) (lf 9297969755648862617644) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16175079625) (lf 666609719791681544) (lf 16175079625) (lf 16175079625)) (lf 141303956283625) (lf 105562780467216)))) (node (node (node (node (lf 1138823) (lf 9297969740255699828752) (lf 1138823) (lf 1138823)) (node (lf 59927477723179) (lf 8043681230626878980140) (lf 59927477723179) (lf 59927477723179)) (node (lf 118211661586583) (lf 1098969577670623240) (lf 118211661586583) (lf 118211661586583)) (lf 16846315707)) (node (node (lf 81000834017453136398098442) (lf 131953073193006) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12416622771) (lf 9298167921729048674362) (lf 12416622771) (lf 12416622771)) (node (lf 1876163) (lf 1044956069225103372) (lf 1876163) (lf 1876163)) (lf 17249018081)) (node (node (lf 98966516703364) (lf 123159664394326) (lf 98966516703364) (lf 98966516703364)) (node (lf 68723570860085) (lf 891817738707189768) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846250155) (lf 1098979476093993010) (lf 16846250155) (lf 16846250155)) (lf 3522875)) (node (node (lf 1826967) (lf 8855446047466539712540) (lf 1826967) (lf 1826967)) (node (lf 7047028745) (lf 891817741525762098) (lf 7047028745) (lf 7047028745)) (lf 16443662547) (lf 3473785))) (node (node (node (lf 1105927) (lf 100066027552796) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 7600923345159537033262) (lf 1433647) (lf 1433647)) (node (lf 8120967241) (lf 1044909887320457224) (lf 8120967241) (lf 8120967241)) (lf 141304224719069)) (node (node (lf 1140973575) (lf 105565330604086) (lf 1140973575) (lf 1140973575)) (node (lf 135802102669491) (lf 9298239982621621616704) (lf 135802102669491) (lf 135802102669491)) (node (lf 1941733) (lf 120958628298808) (lf 1941733) (lf 1941733)) (lf 3178761)) (node (node (lf 6107389979) (lf 837755296490520604) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 891789698409218060) (lf 516151) (lf 516151)) (node (lf 1135039063399416036) (lf 8707773031077955321912) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3227975)) (node (node (lf 1008911880453062800) (lf 837769590141796392) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 129206509461643) (lf 16375341116) (lf 129206509461643) (lf 129206509461643)) (lf 9298276040563618513076) (lf 13087506460))) (node (node (node (lf 40134926016521) (lf 13422362664) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174817455) (lf 9298023803242437673012) (lf 16174817455) (lf 16174817455)) (node (lf 9224371956933029609626) (lf 115458654175244) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 115457138689183988937637950)) (node (node (lf 10035172900632860393480) (lf 138550948364346) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524816023607) (lf 8265123239698251857992) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076870068535266164902) (lf 14765670548) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391773)) (node (node (lf 86322065875085) (lf 810733699934355484) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 105015709696056) (lf 1630403) (lf 1630403)) (node (lf 16040943791) (lf 134155988697148) (lf 16040943791) (lf 16040943791)) (lf 3490139)) (node (node (lf 100617059360903) (lf 138546787221544) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040714443) (lf 129756465823839) (lf 16040714443) (lf 16040714443)) (lf 16577880247) (lf 981894683016511560))) (node (node (node (lf 11476770955) (lf 113261241024556) (lf 11476770955) (lf 11476770955)) (node (lf 102816619602099) (lf 900819986133090358) (lf 102816619602099) (lf 102816619602099)) (node (lf 778319) (lf 990893082486964236) (lf 778319) (lf 778319)) (lf 2105473)) (node (node (lf 10403094675) (lf 136352864600136) (lf 10403094675) (lf 10403094675)) (node (lf 33539064487979) (lf 8043744299713359953998) (lf 33539064487979) (lf 33539064487979)) (node (lf 1117024664621465828) (lf 120957419618342) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3244331)) (node (node (lf 221199) (lf 8265006121918684200988) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 129752305074271) (lf 127008023109831) (lf 127008023109831)) (lf 16175194349) (lf 3178861)) (node (node (lf 90068884532266470469812234) (lf 837764093791649836) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131956429406408) (lf 6789032397843495747592) (lf 131956429406408) (lf 131956429406408)) (lf 1153058410315284712) (lf 117657408552976)))) (node (node (node (node (lf 1597579) (lf 900799095412162576) (lf 1597579) (lf 1597579)) (node (lf 11068532865973856059404) (lf 9298059827641410191404) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1108007568553951382) (lf 8560054936911655288840) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9298289549712696230074)) (node (node (lf 95117487743115) (lf 102266661453876) (lf 95117487743115) (lf 95117487743115)) (node (lf 16443154611) (lf 8043681241621995257920) (lf 16443154611) (lf 16443154611)) (node (lf 1990891) (lf 1099008060846604300) (lf 1990891) (lf 1990891)) (lf 17248821441)) (node (node (lf 5838921751) (lf 123159932829786) (lf 5838921751) (lf 5838921751)) (node (lf 35738221977645) (lf 1062924286098661384) (lf 35738221977645) (lf 35738221977645)) (node (lf 62129722712141) (lf 134155183996978) (lf 62129722712141) (lf 62129722712141)) (lf 3440961)) (node (node (lf 2214830097) (lf 864785690750451752) (lf 2214830097) (lf 2214830097)) (node (lf 128106595147913) (lf 1062972119552196658) (lf 128106595147913) (lf 128106595147913)) (lf 16846315731) (lf 3375485))) (node (node (node (lf 9597689991) (lf 10469605404) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 7600959373956556062766) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510733439179) (lf 8707754990291166740488) (lf 121510733439179) (lf 121510733439179)) (lf 1153060609606975708)) (node (node (lf 9731956875) (lf 117659958689846) (lf 9731956875) (lf 9731956875)) (node (lf 135801968418983) (lf 981894675969966152) (lf 135801968418983) (lf 135801968418983)) (node (lf 7047274567) (lf 108861583835196) (lf 7047274567) (lf 7047274567)) (lf 3178765)) (node (node (lf 14698127515) (lf 6862963500321660567580) (lf 14698127515) (lf 14698127515)) (node (lf 1564855) (lf 120955675074572) (lf 1564855) (lf 1564855)) (node (lf 1135037413930598572) (lf 134155184046136) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3293515)) (node (node (lf 12148121733) (lf 1135009369000722472) (lf 12148121733) (lf 12148121733)) (node (lf 1053955576127045770) (lf 1062972120894373958) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1135043461982748852) (lf 622627))) (node (node (node (lf 9740205152083120300036) (lf 14630469672) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16174653585) (lf 927840484519936052) (lf 16174653585) (lf 16174653585)) (node (lf 139103053766813) (lf 134150351847436) (lf 139103053766813) (lf 139103053766813)) (lf 2105567)) (node (node (lf 1224996691971768328) (lf 117660629778496) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 66524279119913) (lf 9298239987019668127816) (lf 66524279119913) (lf 66524279119913)) (node (lf 66528037642313) (lf 16376365204) (lf 66528037642313) (lf 66528037642313)) (lf 3359007)) (node (node (lf 121506840682645) (lf 7084387479601361141788) (lf 121506840682645) (lf 121506840682645)) (node (lf 1459221259950292996) (lf 14966489148) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 8855513644349823500462) (lf 1062964974337228874) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3440993)) (node (node (lf 126456052433063) (lf 1135043453861691432) (lf 126456052433063) (lf 126456052433063)) (node (lf 16040714383) (lf 16376389852) (lf 16040714383) (lf 16040714383)) (lf 9150697582724241866934) (lf 1135026965952036954))) (node (node (node (lf 11476885643) (lf 131952938975276) (lf 11476885643) (lf 11476885643)) (node (lf 133603213615283) (lf 864793388137316410) (lf 133603213615283) (lf 133603213615283)) (node (lf 1827023) (lf 909804095509331980) (lf 1827023) (lf 1827023)) (lf 8658067521)) (node (node (lf 14161207443) (lf 14630469708) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109979) (lf 9298167932724164952142) (lf 138001260109979) (lf 138001260109979)) (node (lf 1117024664621449416) (lf 1099005863568146470) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3457325)) (node (node (lf 86441664369572614215221262) (lf 900805692481929244) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7896134315035445444742) (lf 122610311807014) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16175177961) (lf 3375473)) (node (node (lf 129204361732267) (lf 9150422824656682041388) (lf 129204361732267) (lf 129204361732267)) (node (lf 1080987069697294480) (lf 990868892962357256) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 1153058410315186360) (lf 136349106503696))))) (node (node (node (node (node (lf 286725) (lf 9297861653864642740240) (lf 286725) (lf 286725)) (node (lf 837765199746654346) (lf 8043645201829859950636) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 981902380672499858) (lf 891794099207192584) (lf 981902380672499858) (lf 981902380672499858)) (lf 8389615675)) (node (node (lf 15944059559947) (lf 105564793733166) (lf 15944059559947) (lf 15944059559947)) (node (lf 1089973376620331187) (lf 9298023806540972556346) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1153045214564941984) (lf 8560181039900245147660) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 8657969217)) (node (node (lf 99516339626131) (lf 117661569302606) (lf 99516339626131) (lf 99516339626131)) (node (lf 9224227823600260169882) (lf 630578720997998600) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040960235) (lf 8560118005998136262698) (lf 16040960235) (lf 16040960235)) (lf 3522863)) (node (node (lf 1826977) (lf 927827290380402716) (lf 1826977) (lf 1826977)) (node (lf 598087) (lf 122609640751146) (lf 598087) (lf 598087)) (lf 17248952553) (lf 3506545))) (node (node (node (lf 106501) (lf 7896134284241535614992) (lf 106501) (lf 106501)) (node (lf 11611234445) (lf 8855446056262632734764) (lf 11611234445) (lf 11611234445)) (node (lf 991319) (lf 7305739390291907379208) (lf 991319) (lf 991319)) (lf 14020102025499227553852)) (node (node (lf 95118293049477) (lf 117659824472116) (lf 95118293049477) (lf 95118293049477)) (node (lf 16443154581) (lf 1116998268757835840) (lf 16443154581) (lf 16443154581)) (node (lf 7315726437) (lf 93468420964394) (lf 7315726437) (lf 7315726437)) (lf 3219847)) (node (node (lf 14429905047) (lf 136354475212896) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311901) (lf 122605479755788) (lf 68723839311901) (lf 68723839311901)) (node (lf 110016382146554406048989228) (lf 115461069439032) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3178821)) (node (node (lf 6510092321) (lf 1008901980485435432) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519692063703115) (lf 1062972119954849848) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 136905641320629) (lf 3539325))) (node (node (node (lf 13355835527) (lf 138548935098396) (lf 13355835527) (lf 13355835527)) (node (lf 16040452263) (lf 7896044232040197341236) (lf 16040452263) (lf 16040452263)) (node (lf 138003407855819) (lf 8707908112678497615880) (lf 138003407855819) (lf 138003407855819)) (lf 1056879)) (node (node (lf 13892706443) (lf 138550679928886) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651826838) (lf 7896134315027861192776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15638257863) (lf 16375775292) (lf 15638257863) (lf 15638257863)) (lf 3375377)) (node (node (lf 14698373275) (lf 8264916049926136627228) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705601592) (lf 134149814607884) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7584210991) (lf 1044946171204288572) (lf 7584210991) (lf 7584210991)) (lf 3408207)) (node (node (lf 15302295684) (lf 109956263641128) (lf 15302295684) (lf 15302295684)) (node (lf 59928551710733) (lf 1044946171204460618) (lf 59928551710733) (lf 59928551710733)) (lf 7986896951) (lf 15033983072))) (node (node (node (lf 109960827576452) (lf 95669054717996) (lf 109960827576452) (lf 109960827576452)) (node (lf 1080969475363537040) (lf 9298086853637220974644) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 1135030266232520860) (lf 8707610877302113878028) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2056383)) (node (node (lf 10805715085) (lf 138551351017536) (lf 10805715085) (lf 10805715085)) (node (lf 136902151184565) (lf 1135020364117164108) (lf 136902151184565) (lf 136902151184565)) (node (lf 108807751456828358694338600) (lf 765703200144965670) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162407)) (node (node (lf 990879889489084564) (lf 8855274910680699322396) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027736546106405347334) (lf 14966997140) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13577380161132323242088) (lf 129757137748076) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3162467)) (node (node (lf 57728185999399) (lf 810742496027377708) (lf 57728185999399) (lf 57728185999399)) (node (lf 16175079631) (lf 134156257845356) (lf 16175079631) (lf 16175079631)) (lf 136905775554793) (lf 98965710602256)))) (node (node (node (node (lf 1138821) (lf 7379472327789397770256) (lf 1138821) (lf 1138821)) (node (lf 1053944579064422538) (lf 9298023798844391161900) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1761367) (lf 134150351814664) (lf 1761367) (lf 1761367)) (lf 16980599003)) (node (node (lf 42334217805837) (lf 117659421818926) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 1135009369000869946) (lf 1482805) (lf 1482805)) (node (lf 1892581) (lf 1098989369148653580) (lf 1892581) (lf 1892581)) (lf 17249050849)) (node (node (lf 98966516703378) (lf 136353267253326) (lf 98966516703378) (lf 98966516703378)) (node (lf 68723839311931) (lf 860288693024784392) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040943819) (lf 8560181056392919564330) (lf 16040943819) (lf 16040943819)) (lf 3473719)) (node (node (lf 1826971) (lf 8043708243428550230044) (lf 1826971) (lf 1826971)) (node (lf 57729259986953) (lf 134153237774378) (lf 57729259986953) (lf 57729259986953)) (lf 1666398940256165938) (lf 3408249))) (node (node (node (lf 10000375941) (lf 94568469331996) (lf 10000375941) (lf 10000375941)) (node (lf 1941677) (lf 9297969756748374245422) (lf 1941677) (lf 1941677)) (node (lf 794697) (lf 891787497708158984) (lf 794697) (lf 794697)) (lf 139105067245789)) (node (node (lf 774704907479523466) (lf 136351522422836) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 93696104730989123407757334) (lf 8855419045659984740416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443580645) (lf 891813891221798968) (lf 16443580645) (lf 16443580645)) (lf 3326211)) (node (node (lf 3959660571) (lf 138555109113976) (lf 3959660571) (lf 3959660571)) (node (lf 68723570745373) (lf 860285394758287372) (lf 68723570745373) (lf 68723570745373)) (node (lf 139104396091621) (lf 134152767111224) (lf 139104396091621) (lf 139104396091621)) (lf 3342661)) (node (node (lf 12953329809) (lf 1008905279020367912) (lf 12953329809) (lf 12953329809)) (node (lf 12175328519692063694858) (lf 111057050353724) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 136905641205941) (lf 3506559))) (node (node (node (lf 7305658333200028598407) (lf 12214255656) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745468561) (lf 864790089602433076) (lf 11745468561) (lf 11745468561)) (node (lf 9224371956933029675210) (lf 828743704692326412) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1007711)) (node (node (lf 7600842263877932630150) (lf 123157785346106) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772813353) (lf 9298086864632337252424) (lf 31339772813353) (lf 31339772813353)) (node (lf 16577781959) (lf 1044946174157324362) (lf 16577781959) (lf 16577781959)) (lf 3490065)) (node (node (lf 10478020867438799962124) (lf 6862999529118679597084) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12953526433) (lf 122606956216362) (lf 12953526433) (lf 12953526433)) (node (lf 16175194319) (lf 129757136912444) (lf 16175194319) (lf 16175194319)) (lf 3359063)) (node (node (lf 56628003282983) (lf 123151745384488) (lf 56628003282983) (lf 56628003282983)) (node (lf 12322920488879339945998) (lf 14967079122) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16712130775) (lf 900805692213190684))) (node (node (node (lf 5033517067) (lf 105564659515436) (lf 5033517067) (lf 5033517067)) (node (lf 32439284441139) (lf 837769591349788726) (lf 32439284441139) (lf 32439284441139)) (node (lf 794719) (lf 1098976175008923660) (lf 794719) (lf 794719)) (lf 1958111)) (node (node (lf 1319057) (lf 119860189937736) (lf 1319057) (lf 1319057)) (node (lf 136352328261814) (lf 1080987063388209228) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904835899593) (lf 828753594928267302) (lf 136904835899593) (lf 136904835899593)) (lf 3424553)) (node (node (lf 270363) (lf 864776895462899740) (lf 270363) (lf 270363)) (node (lf 113812943986823) (lf 127553281785951) (lf 113812943986823) (lf 113812943986823)) (node (lf 1657395039200706664) (lf 1062977070173093992) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3211625)) (node (node (lf 1400875) (lf 7084369473998944649260) (lf 1400875) (lf 1400875)) (node (lf 15101141137) (lf 6124949611188743929864) (lf 15101141137) (lf 15101141137)) (lf 141303956283577) (lf 109960827043856)))) (node (node (node (node (lf 1204359) (lf 7379562399781945344016) (lf 1204359) (lf 1204359)) (node (lf 59926403964941) (lf 8265042159511796252716) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804116066455) (lf 6789167505832317108232) (lf 135804116066455) (lf 135804116066455)) (lf 16846250203)) (node (node (lf 81000834017453136196747268) (lf 136351119769646) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 101716973740181) (lf 9298276008120105762874) (lf 101716973740181) (lf 101716973740181)) (node (lf 1925351) (lf 1062970467734618124) (lf 1925351) (lf 1925351)) (lf 17249018049)) (node (node (lf 1237015) (lf 131955757547606) (lf 1237015) (lf 1237015)) (node (lf 33539064438813) (lf 909801897895477256) (lf 33539064438813) (lf 33539064438813)) (node (lf 15772246187) (lf 134152364458034) (lf 15772246187) (lf 15772246187)) (lf 3350935)) (node (node (lf 1564815) (lf 9298167905236374257692) (lf 1564815) (lf 1564815)) (node (lf 7047028745) (lf 909824987639660594) (lf 7047028745) (lf 7047028745)) (lf 16443662515) (lf 3539321))) (node (node (node (lf 2617319431) (lf 102265050841116) (lf 2617319431) (lf 2617319431)) (node (lf 25841409253391) (lf 9150449847353957941294) (lf 25841409253391) (lf 25841409253391)) (node (lf 1794139) (lf 1062924286098374664) (lf 1794139) (lf 1794139)) (lf 141304224653533)) (node (node (lf 3154255887) (lf 109963377180726) (lf 3154255887) (lf 3154255887)) (node (lf 101717107859607) (lf 9298276011418640646208) (lf 101717107859607) (lf 101717107859607)) (node (lf 2007269) (lf 1044936278552674360) (lf 2007269) (lf 2007269)) (lf 3211529)) (node (node (lf 10537361555) (lf 864776894657396764) (lf 10537361555) (lf 10537361555)) (node (lf 516143) (lf 909804096918732812) (lf 516143) (lf 516143)) (node (lf 9298240007368016167084) (lf 120960373424184) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3162443)) (node (node (lf 319523) (lf 900819985864507432) (lf 319523) (lf 319523)) (node (lf 129207314768011) (lf 909835982755938374) (lf 129207314768011) (lf 129207314768011)) (lf 1135043461982863540) (lf 11543085091))) (node (node (node (lf 9740205138888510980100) (lf 622632) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174669969) (lf 900818886621462580) (lf 16174669969) (lf 16174669969)) (node (lf 9224371956382669815962) (lf 120956212314124) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105595)) (node (node (lf 1224988445433233416) (lf 109964048269376) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524279136297) (lf 8855419050058031251528) (lf 66524279136297) (lf 66524279136297)) (node (lf 1908841) (lf 129756466151532) (lf 1908841) (lf 1908841)) (lf 3473693)) (node (node (lf 121506572230805) (lf 7896017197248293535772) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663171) (lf 122607895740472) (lf 1663171) (lf 1663171)) (node (lf 16040911055) (lf 134156257165372) (lf 16040911055) (lf 16040911055)) (lf 3318163)) (node (node (lf 127005875364007) (lf 1008919572671741992) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893197967) (lf 127558114336872) (lf 13893197967) (lf 13893197967)) (lf 16577781975) (lf 1080977173353726030))) (node (node (node (lf 13624254603) (lf 117659287601196) (lf 13624254603) (lf 13624254603)) (node (lf 100617462112403) (lf 9150485880549023481910) (lf 100617462112403) (lf 100617462112403)) (node (lf 1843423) (lf 8560117989505461846028) (lf 1843423) (lf 1843423)) (lf 8658067577)) (node (node (lf 12013707411) (lf 138551887888456) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 8265105228598277226574) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1080992019110461640) (lf 1062940778772791334) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3309867)) (node (node (lf 778267) (lf 8855301932278463594524) (lf 778267) (lf 778267)) (node (lf 118211393151111) (lf 129757338566764) (lf 118211393151111) (lf 118211393151111)) (lf 16175194345) (lf 3244397)) (node (node (lf 90068884532267569981440010) (lf 7600896322462261133356) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123159128375440) (lf 630578718649188360) (lf 123159128375440) (lf 123159128375440)) (lf 9445854497302812360888) (lf 119856431841296)))) (node (node (node (node (lf 1597587) (lf 7600959357463881646096) (lf 1597587) (lf 1597587)) (node (lf 1351139265865949196) (lf 1008900880974053420) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1108007568553853078) (lf 8707628889501600137224) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2072701)) (node (node (lf 95118293049483) (lf 105565196386356) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322573461) (lf 9150485886046581620800) (lf 134702322573461) (lf 134702322573461)) (node (lf 1925315) (lf 828753600833847334) (lf 1925315) (lf 1925315)) (lf 9482761497348356702400)) (node (node (lf 12282159251) (lf 131956025983066) (lf 12282159251) (lf 12282159251)) (node (lf 35738221977629) (lf 1062972116733624328) (lf 35738221977629) (lf 35738221977629)) (node (lf 68727060930637) (lf 8707908135768241799218) (lf 68727060930637) (lf 68727060930637)) (lf 3473729)) (node (node (lf 4362346525) (lf 900814488306286632) (lf 4362346525) (lf 4362346525)) (node (lf 15638012041) (lf 134153237839922) (lf 15638012041) (lf 15638012041)) (lf 16846315699) (lf 3391869))) (node (node (node (lf 10134560903) (lf 117658213859356) (lf 10134560903) (lf 10134560903)) (node (lf 11745452199) (lf 9150485876150976970798) (lf 11745452199) (lf 11745452199)) (node (lf 138003542139091) (lf 1098987169856929800) (lf 138003542139091) (lf 138003542139091)) (lf 1153060609606910172)) (node (node (lf 9731956871) (lf 119858981978166) (lf 9731956871) (lf 9731956871)) (node (lf 135801968320663) (lf 1008916274136842312) (lf 135801968320663) (lf 135801968320663)) (node (lf 7047274535) (lf 111060607123516) (lf 7047274535) (lf 7047274535)) (lf 3195149)) (node (node (lf 12550627475) (lf 7084324429206577840156) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 122610311593996) (lf 1564847) (lf 1564847)) (node (lf 1135039063399366828) (lf 8707908139066776682552) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3342667)) (node (node (lf 15369412781) (lf 900825483422728232) (lf 15369412781) (lf 15369412781)) (node (lf 1053962173196812426) (lf 134153706922054) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2023543) (lf 1597516))) (node (node (node (lf 79174032212100) (lf 15033172008) (lf 79174032212100) (lf 79174032212100)) (node (lf 16174817425) (lf 1080962874132234292) (lf 16174817425) (lf 16174817425)) (node (lf 139103322218653) (lf 6272640659568023879692) (lf 139103322218653) (lf 139103322218653)) (lf 2105535)) (node (node (lf 9731956877) (lf 119859653066816) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023593) (lf 9298276015816687157320) (lf 66524816023593) (lf 66524816023593)) (node (lf 66528037642281) (lf 1062977065341255784) (lf 66528037642281) (lf 66528037642281)) (lf 3408159)) (node (node (lf 121506840682637) (lf 7379535384781250838556) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 108861584040006) (lf 1630279) (lf 1630279)) (node (lf 1974385) (lf 1044956073385853002) (lf 1974385) (lf 1974385)) (lf 3473761)) (node (node (lf 126455515504774) (lf 7084333445201925619756) (lf 126455515504774) (lf 126455515504774)) (node (lf 8781650092016033906830) (lf 1062977068226936936) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2039929) (lf 85771570872336))) (node (node (node (lf 13624369291) (lf 136350985551916) (lf 13624369291) (lf 13624369291)) (node (lf 102816619585683) (lf 7600923351756606799930) (lf 102816619585683) (lf 102816619585683)) (node (lf 1843297) (lf 120955674787852) (lf 1843297) (lf 1843297)) (lf 8658034801)) (node (node (lf 12013756563) (lf 15033172044) (lf 12013756563) (lf 12013756563)) (node (lf 855786745484361882) (lf 8265123247394833252438) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925227) (lf 1099008062591434790) (lf 1925227) (lf 1925227)) (lf 3359023)) (node (node (lf 1319067) (lf 7600959364060951412764) (lf 1319067) (lf 1319067)) (node (lf 8486430125394151096454) (lf 1062972118746890278) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16175177961) (lf 3408241)) (node (node (lf 102815948431499) (lf 7379562415175108132908) (lf 102815948431499) (lf 102815948431499)) (node (lf 131956429357200) (lf 8559919828922833928200) (lf 131956429357200) (lf 131956429357200)) (lf 1153058410180968632) (lf 138548129792016))))) (node (node (node (node (node (lf 90119) (lf 1008885487810969616) (lf 90119) (lf 90119)) (node (lf 1053944579064430763) (lf 8265006130714777223212) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1089988771729391762) (lf 115458654142472) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 8255135803)) (node (node (lf 24740957921293) (lf 109962840309806) (lf 24740957921293) (lf 24740957921293)) (node (lf 1089971177462849682) (lf 7896107285733515526202) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 876645) (lf 945866981818056716) (lf 876645) (lf 876645)) (lf 8657838145)) (node (node (lf 99516339626117) (lf 119860592590926) (lf 99516339626117) (lf 99516339626117)) (node (lf 35738222026805) (lf 122605479723016) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846266603) (lf 8707691958588081111082) (lf 16846266603) (lf 16846266603)) (lf 3424565)) (node (node (lf 1269911) (lf 1008892084881031196) (lf 1269911) (lf 1269911)) (node (lf 7047028807) (lf 122610311839786) (lf 7047028807) (lf 7047028807)) (lf 1974505) (lf 3539313))) (node (node (node (lf 9463472261) (lf 8265069165716397735952) (lf 9463472261) (lf 9463472261)) (node (lf 15906218155) (lf 9298167914032467279916) (lf 15906218155) (lf 15906218155)) (node (lf 6510272585) (lf 8560117987306438590472) (lf 6510272585) (lf 6510272585)) (lf 1711436586065690684)) (node (node (lf 6346382602072256233604) (lf 119858847760436) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1098979476296319124) (lf 1135012667535753280) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 860261) (lf 134151828308010) (lf 860261) (lf 860261)) (lf 3227907)) (node (node (lf 963870385950048390) (lf 138553498501216) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33538661785629) (lf 747674510333100044) (lf 33538661785629) (lf 33538661785629)) (node (lf 110016824868412175078228012) (lf 120958627577912) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3195205)) (node (node (lf 10805813393) (lf 819754091852234792) (lf 10805813393) (lf 10805813393)) (node (lf 12175256455500821782538) (lf 134153237889080) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 139104664576181) (lf 3359103))) (node (node (node (lf 11208417415) (lf 11543085096) (lf 11208417415) (lf 11208417415)) (node (lf 16040452239) (lf 8264979113515059462196) (lf 16040452239) (lf 16040452239)) (node (lf 120410684874907) (lf 1099005861554880520) (lf 120410684874907) (lf 120410684874907)) (lf 1056863)) (node (node (lf 11745222791) (lf 105565599039546) (lf 11745222791) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 8043708267617806041160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638257831) (lf 1044943975134068806) (lf 15638257831) (lf 15638257831)) (lf 3408145)) (node (node (lf 1286173) (lf 8855211860285916020764) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 134155385012236) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449731119) (lf 1062960569982206012) (lf 7449731119) (lf 7449731119)) (lf 3457359)) (node (node (lf 125356406571140) (lf 927851479636181032) (lf 125356406571140) (lf 125356406571140)) (node (lf 7315496973) (lf 1062960569982378058) (lf 7315496973) (lf 7315496973)) (lf 7986667575) (lf 16107724912))) (node (node (node (lf 2885787659) (lf 98967589650476) (lf 2885787659) (lf 2885787659)) (node (lf 131954281660560) (lf 8855446060660679245876) (lf 131954281660560) (lf 131954281660560)) (node (lf 138553297944732) (lf 6789167508031340363788) (lf 138553297944732) (lf 138553297944732)) (lf 2023663)) (node (node (lf 10805715085) (lf 13422395464) (lf 10805715085) (lf 10805715085)) (node (lf 105565532897460) (lf 981902372551442508) (lf 105565532897460) (lf 105565532897460)) (node (lf 136905372803303) (lf 8560054953404329705510) (lf 136905372803303) (lf 136905372803303)) (lf 3211559)) (node (node (lf 990879889489084556) (lf 9150422815860589019164) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027736550504451858438) (lf 14765162591) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1657386792662171752) (lf 16376365266) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3228003)) (node (node (lf 57727112241161) (lf 8264952087519248678956) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101190289) (lf 134156257165407) (lf 15101190289) (lf 15101190289)) (lf 136905775554745) (lf 100065222246416)))) (node (node (node (node (lf 1204357) (lf 6641611572038928285712) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 900814488574951468) (lf 1417261) (lf 1417261)) (node (lf 12618104422856248573974) (lf 990883186613731336) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16980598971)) (node (node (lf 80999653353768227677749252) (lf 119858445107246) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538930286643) (lf 8265069188806141919290) (lf 33538930286643) (lf 33538930286643)) (node (lf 1925349) (lf 1062964970176479244) (lf 1925349) (lf 1925349)) (lf 17249050817)) (node (node (lf 98966046916740) (lf 138552290541646) (lf 98966046916740) (lf 98966046916740)) (node (lf 33539064504365) (lf 105012487749640) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040943787) (lf 8707908131370195288106) (lf 16040943787) (lf 16040943787)) (lf 3522871)) (node (node (lf 1237135) (lf 8265069172313467502620) (lf 1237135) (lf 1237135)) (node (lf 860233) (lf 134151827873834) (lf 860233) (lf 860233)) (lf 16577896691) (lf 3424633))) (node (node (node (lf 1155205) (lf 95667980976156) (lf 1155205) (lf 1155205)) (node (lf 15906218125) (lf 7379562416274619760686) (lf 15906218125) (lf 15906218125)) (node (lf 991329) (lf 115457848213512) (lf 991329) (lf 991329)) (lf 139105067180253)) (node (node (lf 774704907479523460) (lf 138550545711156) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101717107957927) (lf 9150566950839874437184) (lf 101717107957927) (lf 101717107957927)) (node (lf 1908965) (lf 909828289731313720) (lf 1908965) (lf 1908965)) (lf 3482023)) (node (node (lf 6107144219) (lf 783712100156768284) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 860288693293219852) (lf 532543) (lf 532543)) (node (lf 139104396091565) (lf 8560181064089500958776) (lf 139104396091565) (lf 139104396091565)) (lf 3162439)) (node (node (lf 15100813457) (lf 1080962874132037672) (lf 15100813457) (lf 15100813457)) (node (lf 129207314800843) (lf 127556167467068) (lf 129207314800843) (lf 129207314800843)) (lf 139104664461493) (lf 3539327))) (node (node (node (lf 1122313) (lf 12482723880) (lf 1122313) (lf 1122313)) (node (lf 16174669997) (lf 7896071253637961613364) (lf 16174669997) (lf 16174669997)) (node (lf 8191345281055680184474) (lf 81373256187916) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 974959)) (node (node (lf 1187857) (lf 131953878499386) (lf 1187857) (lf 1187857)) (node (lf 66524279136309) (lf 8043744296414825070664) (lf 66524279136309) (lf 66524279136309)) (node (lf 16577781927) (lf 1062960572666839114) (lf 16577781927) (lf 16577781927)) (lf 3522833)) (node (node (lf 1279055281468424204) (lf 7084360458003596869660) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 17248559289) (lf 105015307042866) (lf 17248559289) (lf 17248559289)) (node (lf 16175194287) (lf 16376365116) (lf 16175194287) (lf 16175194287)) (lf 3359067)) (node (node (lf 88859811084653856798556166) (lf 131948912148520) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920488879339913230) (lf 127557443248232) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16712130743) (lf 109964249628744))) (node (node (node (lf 9597722763) (lf 109962706092076) (lf 9597722763) (lf 9597722763)) (node (lf 63225610002451) (lf 7379562420672666271798) (lf 63225610002451) (lf 63225610002451)) (node (lf 778331) (lf 828739301277106188) (lf 778331) (lf 778331)) (lf 1958079)) (node (node (lf 1204243) (lf 123158724870216) (lf 1204243) (lf 1204243)) (node (lf 136352328261812) (lf 1135030259721961548) (lf 136352328261812) (lf 136352328261812)) (node (lf 136905372803273) (lf 8707691956389057855526) (lf 136905372803273) (lf 136905372803273)) (lf 3162411)) (node (node (lf 270351) (lf 7600923335263932383260) (lf 270351) (lf 270351)) (node (lf 127008023060679) (lf 127558315311208) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507192107241) (lf 134156258082924) (lf 132507192107241) (lf 132507192107241)) (lf 3309929)) (node (node (lf 32438747504683) (lf 7084387488397454164012) (lf 32438747504683) (lf 32438747504683)) (node (lf 16174882961) (lf 6272523563778688778248) (lf 16174882961) (lf 16174882961)) (lf 136905641238713) (lf 9664299024)))) (node (node (node (node (lf 1597575) (lf 8855301925681393827856) (lf 1597575) (lf 1597575)) (node (lf 59927477723149) (lf 8855337969871575646252) (lf 59927477723149) (lf 59927477723149)) (node (lf 1108007568553951430) (lf 765686707470549000) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16846250171)) (node (node (lf 81000834017453136398098436) (lf 138550143057966) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 134702591025331) (lf 900825483691229248) (lf 134702591025331) (lf 134702591025331)) (node (lf 1990887) (lf 8707908114877520871436) (lf 1990887) (lf 1990887)) (lf 17248952545)) (node (node (lf 3691175955) (lf 136353804124246) (lf 3691175955) (lf 3691175955)) (node (lf 68723570860077) (lf 1044940126038065160) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224444023324234301610) (lf 1098987172675502130) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375425)) (node (node (lf 8191210140627507527822) (lf 9298239962830412316700) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15638012103) (lf 1044940128856637490) (lf 15638012103) (lf 15638012103)) (lf 16577880275) (lf 3187075))) (node (node (node (lf 4764803079) (lf 105563585773596) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852390) (lf 9298023799943902789678) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1558312547588464666) (lf 134149545885704) (lf 1558312547588464666) (lf 1558312547588464666)) (lf 139104664527069)) (node (node (lf 5301739535) (lf 12214435894) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669479) (lf 927851479636213832) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892455) (lf 1062950677062189112) (lf 1892455) (lf 1892455)) (lf 3293449)) (node (node (lf 10537361547) (lf 1134992876326158364) (lf 10537361547) (lf 10537361547)) (node (lf 1581247) (lf 115458116935692) (lf 1581247) (lf 1581247)) (node (lf 1080994218402152620) (lf 134154512957496) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3195211)) (node (node (lf 352291) (lf 100060658843688) (lf 352291) (lf 352291)) (node (lf 1053962173398212802) (lf 122610312069190) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1117027414004498612) (lf 13087719478))) (node (node (node (lf 79791760605864921497911300) (lf 13825065000) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12953428113) (lf 8855337974269622157364) (lf 12953428113) (lf 12953428113)) (node (lf 139103322218715) (lf 1044916486806503436) (lf 139103322218715) (lf 139103322218715)) (lf 2105591)) (node (node (lf 1224996691971784716) (lf 12885524544) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35737953542185) (lf 9150566955237920948296) (lf 35737953542185) (lf 35737953542185)) (node (lf 66528037642343) (lf 16376283284) (lf 66528037642343) (lf 66528037642343)) (lf 3490077)) (node (node (lf 121506572230797) (lf 8264952078723155656732) (lf 121506572230797) (lf 121506572230797)) (node (lf 1728707) (lf 9932628028) (lf 1728707) (lf 1728707)) (node (lf 16040911023) (lf 8707908146763358076998) (lf 16040911023) (lf 16040911023)) (lf 3375457)) (node (node (lf 127005875298439) (lf 1117005965339246632) (lf 127005875298439) (lf 127005875298439)) (node (lf 16040714439) (lf 129757137592428) (lf 16040714439) (lf 16040714439)) (lf 16577781943) (lf 1135020368882270286))) (node (node (node (lf 11476787339) (lf 119858310889516) (lf 11476787339) (lf 11476787339)) (node (lf 133602945179827) (lf 1116992771199696950) (lf 133602945179827) (lf 133602945179827)) (node (lf 1827035) (lf 8707691942095406694412) (lf 1827035) (lf 1827035)) (lf 8658067569)) (node (node (lf 14161191059) (lf 13825065036) (lf 14161191059) (lf 14161191059)) (node (lf 102816351084699) (lf 8265123242996786741326) (lf 102816351084699) (lf 102816351084699)) (node (lf 1117020816129425608) (lf 1044956070969933862) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3326251)) (node (node (lf 188431) (lf 9150449837458353291292) (lf 188431) (lf 188431)) (node (lf 127008023044231) (lf 16376127636) (lf 127008023044231) (lf 127008023044231)) (lf 16175194345) (lf 3309933)) (node (node (lf 102816082665643) (lf 8264979109117012951084) (lf 102816082665643) (lf 102816082665643)) (node (lf 131955221397648) (lf 7305541231908302716936) (lf 131955221397648) (lf 131955221397648)) (lf 1153058410315284664) (lf 123154966773776)))) (node (node (node (node (lf 873778601320824964) (lf 8265042144118633463824) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1417387) (lf 8043708252224643252268) (lf 1417387) (lf 1417387)) (node (lf 9076798001593970114710) (lf 8707664918298619166728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1711438235534573676)) (node (node (lf 86321394720901) (lf 109963242962996) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416622741) (lf 9298059838636526469184) (lf 12416622741) (lf 12416622741)) (node (lf 1990851) (lf 91269397708838) (lf 1990851) (lf 1990851)) (lf 3162371)) (node (node (lf 14429642899) (lf 136354072559706) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311925) (lf 134153237495816) (lf 68723839311925) (lf 68723839311925)) (node (lf 68727060930605) (lf 1099005864373452850) (lf 68727060930605) (lf 68727060930605)) (lf 3506497)) (node (node (lf 6509830173) (lf 1080958476085461032) (lf 6509830173) (lf 6509830173)) (node (lf 127556839325832) (lf 105015708975160) (lf 127556839325832) (lf 127556839325832)) (lf 16309182643) (lf 3416479))) (node (node (node (lf 11208302727) (lf 123155772080156) (lf 11208302727) (lf 11208302727)) (node (lf 11745452175) (lf 8265069182209072152622) (lf 11745452175) (lf 11745452175)) (node (lf 121510733439131) (lf 8707773004689676255240) (lf 121510733439131) (lf 121510733439131)) (lf 1139548161054703836)) (node (node (lf 11745239183) (lf 123157516910646) (lf 11745239183) (lf 11745239183)) (node (lf 7010591510958326464662) (lf 1080973869248512072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6912794663) (lf 14094073916) (lf 6912794663) (lf 6912794663)) (lf 3244301)) (node (node (lf 14698111123) (lf 7379472334386467536924) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 1044940126306500620) (lf 1581121) (lf 1581121)) (node (lf 7584211051) (lf 1099005864776106040) (lf 7584211051) (lf 7584211051)) (lf 3391821)) (node (node (lf 12081004676) (lf 105558217064488) (lf 12081004676) (lf 12081004676)) (node (lf 8634058124478159274122) (lf 122609641013322) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8121147479) (lf 13826023502))) (node (node (node (lf 900799099506311300) (lf 16107044904) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105564794618000) (lf 1135006070465986612) (lf 105564794618000) (lf 105564794618000)) (node (lf 138553499295962) (lf 6789149493632830849036) (lf 138553499295962) (lf 138553499295962)) (lf 2056439)) (node (node (lf 1187983) (lf 123158187999296) (lf 1187983) (lf 1187983)) (node (lf 106115288719541) (lf 963883575726948428) (lf 106115288719541) (lf 106115288719541)) (node (lf 62129453998121) (lf 134155989057640) (lf 62129453998121) (lf 62129453998121)) (lf 3473695)) (node (node (lf 121506572181645) (lf 837755297698627612) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834058006599) (lf 122608835264582) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856946281) (lf 1062970471895367754) (lf 62129856946281) (lf 62129856946281)) (lf 3490145)) (node (node (lf 126456052375686) (lf 7379481350381815316524) (lf 126456052375686) (lf 126456052375686)) (node (lf 15101190345) (lf 1062977062656868447) (lf 15101190345) (lf 15101190345)) (lf 8121147497) (lf 9664004112))) (node (node (node (lf 13624500363) (lf 138550008840236) (lf 13624500363) (lf 13624500363)) (node (lf 133602945163411) (lf 8265006138411358617658) (lf 133602945163411) (lf 133602945163411)) (node (lf 1585337444088922144) (lf 1044912086343712780) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 8658034785)) (node (node (lf 14161240211) (lf 16107044940) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078634) (lf 8855446081551400173658) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315742795) (lf 1098976177022189610) (lf 7315742795) (lf 7315742795)) (lf 3440943)) (node (node (lf 1319063) (lf 8265042150715703230492) (lf 1319063) (lf 1319063)) (node (lf 8486466154191170060422) (lf 134153237741606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17248952557) (lf 3441009)) (node (node (lf 129205167038635) (lf 864785691555921964) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410953375891) (lf 8707493781512778776584) (lf 120410953375891) (lf 120410953375891)) (lf 2056315) (lf 6641530507245635469328))))))
set_option maxRecDepth 524288 in
private def p28941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd4c1c0437d86a60df21bcc35306f10dee1a9837a87770d541dd43bd86aa0ef2204c3570811105e23c8416883311e420c448588ea121222ac47708a9114623b8450889f11dc227445388ee114a6bec3551af93a1e1a98e86846312cc1184e5586ae395270ec4b51c39370623c8dc09b8f0cec6e34e9b8d62077c263839e9c17134470546dd8dba05ea74cc4ad09e6125c2d946ed8f221bb2385c7910e153a5e0fb82fc9d2b04e40b04e9383b2076c748c00b091a0712747c23f00ee0822375ce030dd53a360b0813b08bd3a2e294852d0941044e0a181129d1300fc025839e9d0f012c26883809d0b031c061801e9d07004424981c29c8f391c4294e8185a220ca203c357080d39fe0158e57091a070a73ec4c71b3a39ee00581de9cf304b40a54e77833e1d8c0a586d98e461b6273ac1330c0e10da739c60f05fd39c60438df3029139be10182fe9cdb10bc21289128a93152c2a484a08f1f1e443c74e6b9cd62144169884c9cd70b5416e88b29cd3028c0b44e67898e13ca646c4b3045a070a4fdc3c1078e3232203c59f080d25264fd897712ce0c244a44e65826e02740b0452f8d1614bc31c4e6388f217541b7841c880f04042034e4f91c62344184887c94170e7c1e8838093f7393c505830b13f508c6017823103850c0619c83009cc300ac01f805c8def1c5437b4e5f9186218416888e29cbb03dc2044e5b8052042c72cc01500b9395e01f81de9cab11dc23c84029ca7133c26586709ca307dc17f4e4f862a0c845414e4d86ae03dc2034e4b8c1e0c026ebc68b1bad0d4634783509c930d5c2034e47916a0b4446a4e458966070c29584a08edf12ec01b84e500b21ade3b787550d6d36ae26381da8dfb36ac37e4e43816a08ea181c3390605390619c860f060538fe09c81669c7b145403f820a9c7719d43114e39894e139271bc5570aa6128271ac1b700ce07ca719c39f07ae0e0240dc81b12f6021c5074e3190861fec043887c991332241e08c949c5f0f4c1df4e2d9b4a1aea6c4cd89115a2264169889c821300c40844e2b8cbe19542fd4e29867216442ca82fe8e571d5439546f3896a16ca374c5850aee19c236dc02f037d1b2e01781c68c37125424b861a8d63134435846a98cca198432f81d5058e063c1244129866e1a6c0d88350822f068c341846d0a8a0cd405a82f10eae1d743d487830db61bf43d386cb0f02389c11d80d701b215a42b581ed097a00d403380210a0212940f986f50de61d543c586a90ece1ba4004848b03a2045c2e2817b0ca604a42ff83029c4f151419a80b50471389633b86030a3a18942b48e238f3a1e7c3be43498cf20cbc0d28323069138862a2851f0ad10d1e33d83469c3f11b4341847e8c83028c04e86410086007a70ec2a51c2517c66fd86890ce117a62f485f10ce1386e03681f09c2f385c70cc51f0a422bba70bca1d0a3a289a70ac29f1c2700c40e24e118d6a1c9a6eec32f1bb9383e011835a9c1b0d4c02280cb0701382e025824503b9382615786b084ff007c6c5827f0585381e09d81370771381623c853d003e04d40cb4e038f521bf2700c7590da71e7c3694ddb8b82376a6ffc56b1bfb36ac3a14dfb8c16182425040af8a1a156a056c0ad001a02ba6fcc511076e18442504df7866e0d426fac4ad0bde13ca6f9c17301ad37c6306845b0c7937be09784389bdb15142b54deb8a8a072c11d4de980ea0ef26f3c45b0c7d379623681a51bba11fc38f875f8ec21d7a6f1c4af1bc308ac6efc02f038537760d2834a9bb70ccc0e58545047605dc1564dd98672185c6ebc5490ce1375623b83390c3219c20b5c59f02020a1a0b4c16902fa05aa3ccc4bf00720d9a35ac7990d6917f630786708bf317f432b85f89ba7051c0844dd189161dcc3cb87649b97009c6e54dcf8a0208542924dcd81d601726e5c0e3015537261ad85271b871ca43bac78b0ee91bbe6e186ee9b8f176409282c29b8b03ac03047358e6a370e3cb87249b831764092841a9b7f17942f5867082271834228410d895e0702032c113001e0432031c0650016018a6dbc3551b6d36f626382b51b77011c0ef4db99b6204226dbc51500fe0eea6daccc5054232aa6d9c61705fd36c607980f1032d369e27286e59b4e1b926d7c4b3038535de23d855907b919060a98159013a065c0788d768c7f18fc32a86409aef02a400f815302b235da6c2c29d1b091db6109876c9b5b194c2b587a71b571ea43bd4da98f2e1cd2397c4b503891a86350872e800b03d40874001800a000425e81ce9b4f1e5c3b54da58f2e1bba3b6c005000614040f846a58d4a1db26d1c0f70215368600c810a8e631a943984d9f853e06fa6cec4af0385366e1cb84f49b331aac37a4d978cee15aa373c7990dcd1cee2c384f48d571aac39d4d958f2e1b926c9c78b0de5364606d8d8f8eba36363c186ca8a7b047c091801e8a7314f424785389b17048408e801e8d63012c0ef46af865e0d222ddc5450d0611bc05a81a308fe1d5c3ae86b10d5e1d3c36587810872035c1e285688b6b16ec24885b49b1336246c582cf1165362e4718d8985b20b2c4614d87885e108448b4d8581ea360e2ca82869b0305fc0c381669aff0f0c6984d7d826e04ec1de4d3387860f1c6994d4d830206240b34c7d9a9a0f1c63e4d7b8cba196c6bcc0431aef011c0cb4d75805a04426b9c1a5068d) (ReplayFast.packedGroup 6 0x4e40cb4f8d82720c0a7b2cf6506b53ba628582088c0f181c7744f8b8272392a7a3c5950b6d379628e8677033e3c6c6f28ea49e7f066c33b80891e8d13ee3b28f3e89f313e424684fa9f1319dc0d18f389e2f151405a86d10daa380c6c687811e2d37ce0cd86cd0dae37ca7c3c19b0d063ce27c2c0b703363e0e78d8f819b1e035a7bfc1f706053df601a81d09ef7067c78d4f798c06189208bcf19022d3dde32f85d30bb239342284f758052017a7b9c0f505053dc6092841c8e1f1c3c3b44ea58cf23a92227c35706aa113a3a5c6770336147c0438e428d5b1ab43a54f6f809e0362548c6050c062a4275dc51f1d7537963ae864b1bc93db609784369ed702447b4c6c30e593d9e32586249ecb13947b1c6a50e4d3d86332863c9ebf185c0ff83029ebb00a4737801e9eb700a47acce6f00b93d5e09d845902cd3d56247849b0b6d3d4e25a81c09ea306fc0e0800d091e08227a7c4ad0b6d3d363c08566829b1abc0a686d70e3d3d2e05b80d69e9312d42db4f478a3a3c7a78ac12d1e293d162a28deb0dfa15a27a1c135026e007a78ac3191e293d062c98e4c8e8b1d443a24f3f8ef615a2754c4df00a63aa279ec1391c813cae2a280b50eae1d747018d8d0f02389c79580d68b7704cc30385ba9e77195c32f863c8ef31b0c3bc4f399e323a72785c67b06463c2a79bc68d1e6b183c31e4f338ba219c2798c3a31e5f151c1e645998b3219c2796c54704713cae10a85689e5300c40e34f27804a0252792c61706053c8e30684570c793c861968c809e3f02d42a28e429dc70c947714ef986323be278ec66704913c6e33c847e9e331d743c08d8d0eae380c05a85451e2f37b43c881e701b13bfe1928efe9e2b181417a4f138a16081a788c67b1e1f1abc3128f0d8f121c62785c1a101163bca784c1a51d413c1e0b98ef29e0b380c36244398c0e0e8c21c4f039b160b12780c0b9079d3bfe0ce8ea09dfb186422a412b8256052a700c19f010e3a74700875d02e6363406b4efb88d2114a77cc12d1ced3b1e2a18ec69def02dc1e7838d0ad53bd601680a89de71abc76580d69de315147698eef9d7e15a2768c51d0cee04bc30183a30c4a3b4421c4eed8db21e92775c1330c0e0bd2774c13308713b9e01f81dc9d4b3a9423f4ee5898e0772771c67b0d5d3b8625981c09dbf04ec2294edd8a860f3276dc05301b13b66268837e9daf04bc76ac60308713b4638a87a29c03067c7004ebb8cee3b4474e47ab8c0a1eac2a281ef0ef6380c3888ebb047115b60a2861908a5159e2b686450acd3b4e0ce8ece9da31d643ae87890f023b32767c6850d5d3b36312864b0ad13b2e366871e9d9300ac0e24e019d3a38040a64ea18d0e3a82763c0b707993b163c0856a9d8704b40a64ec1829a380423f4ebf8e421e1a75ec02b1ce13aee0b982f49d73137c75bc5430ad53ad623f8eb38ebe1e12758c0eb00c53abe26f8dec9d5b151c11d4eab8e860f3a754c0d90d9e15aa753c603086d3a9631287890eb13a8e74e8d8f01b13a863578e9f8e3e3a5e3af847e9ceb00c4738c4af038936460d1808b1b2211fa737c03b007a065a72fc03d057d394625584f29be737cc0a6417b82f61d9a721c0d70ad21b3e36787869c5f009c0538e218026017270dc36b083937e605b80d89bdf00ac0df4de58f0215a2389c7130ec5376e080859f0511375e00580150221045e19c81168c8300b43204d73833639c2505c35514151ebe1aa8e2e84ff0cec13f476f871a1dba3d6c2d51bb51eae33b8e208f530cbc6f247a786723a5a3cfc46f1ce91e7619e8e6e8f2f182c6eb4791866a390a3c5c33d1ca11e0e7358e5e868f0cbc1a347618a06386a3aac46f1bdd1d4e1aa8df886970cbc1a54239866a08e20f9c1b703e507d60db81f483e306dc0f8447f88da11fa156c333055907460da81d0839f06d40e7423b866a08ea11bc335046d1c8e1978d72868b0cbc1a24343865e0d0a21cc46f08710f3623983cc8d5b1c8c35647218e461c82389c7230e251c3e391870e8e0b1c8c38246cf8e461b3a0bdc76102f51b5e3b086d68e831d843a047498ec21d2238ac7610ea51b363b086cc80131c5400446c38e2a1b0a35cc7150d711b063aa86c08f031e0c3c047478f061d1a380c7830e011bee3c186fa8b1b1e442c647078f221c1a3c4c79f0f391d463cf87508e7f1e7c39f46f98f3e1be23b2c7a90ec91d3e3d4874e8e9b1ea43a647438f521d0a388c7a90e211c263d487088e731e2c39c46bf8f161afa371c7970dc51a7e3cb869e8ca71eac32947698f5e194a3b3c7ad0ca51d963d386528b1b1e242c6448b8ece122a371c76509151b863b4848a82f71b840bd46df8dbe05ea356c6e302f5002635680088d4f1a9c00446a38d46002234fc69f00110bd619882f4886f11bc21b440f88e2103a1e7c473079d044e23b81129ce70ce47394351866e0d42725c3391c9539761ab8e5c9c1313447044e9d8346387a6eec6871bb9381e1aa8e069bd30d546f44db3867236ca6cfc0311b3d092619e824887bb11ec1ee444d88ee11321dfc355077d0ee61aa83b8876f0d541db42c186760b02162c33b05890b1e19d82c688070d5c201430586720c1217fc33905fd0bf619c82fc88170d5c205440586ae10121bfc35306fd107e23c841e883b11e420e441b88f2106a15fc33b057d0b0e19d82c28703)) (q (ReplayFast.packedGroup 6 0x51c1e18094837303bc07a869f03722e6a806cba520e600c40e284a321352eee0148ba5201a41d25d2c29f17492df623c847b006e00d45dd8e8716f92e96152865b0cd217d45d281930cb6061433482991bee0b0c3c1501187264042846c20f213e2f345bd86630cb611d423b8031038e423284fcbcd213b00c4646509b977e425c5b750998b2a0a74812509787860e3c1ad50959ed20d6a5e6cbcd16f52c1e23c847b07060e4c1bd8041160d2f360c2818d010605845dbc47508ee1182356c6ad07992dee5e68bda897711e423d84bd09762dec7438bb6979b39545e650938a1614d2848c59501ea0a741444365807212fc1b2508f8cc6196c23a8477211b18e422f4bd5891a2f52845c47708f601fc28a83bea113165414450878c3a118a5e8c47508ee117a5b7cb6f20e62f42842c6630cb618f2841c5950b713cb605c8f2ca10300c40e3507ba0f611fa83fc22b1b3d41f6762834aa0f73acc2b550798d0a0d12762cec50e392d1e7868622964b2c9470e8b46a0ef00fc83ac0291b9941ce23c847720dd41c607a81089cab164c72a506f81ee1012836c4b3045a0702835c4b31d9141a60158c8c9e5312cc794506788ee11ec832c509076d3c1e346845d1f490536044819b0cee0c94783814ca0c718640a28302a0c30c9418c88c69e1f19ec3018f0e9db3012c76c505f8d2217ea2fec68b0bf941767b184e2a0b70e3c25390598bc2079427250578072073a82ac4c506f91136306844ca0a7142c29b50518b0614da827c5090775413628a83bca09708f40ee504980d20f14048504788be04ec2345045827611521d4c06909fe0ea2821c4bb071a00dc1b24e358a02085471a5041855e077a81fc60f0c713df625e8f7c87530f141d4503d855e0a1a81dc38520730f1c1ad50378cbe195c81ac5af0c713e5e2ec8f96a067004c1dd503183fa050417e4f47853a3d1a817c593205b10ec72e502b803202aa581cfc7160540a60ce814ca04f03a405650258c6e12c42dc5023878213fc2934fcf89623f3a3cac7210f294086340834aa03f123c80ec49b0b61406e1cb84f09ee740647b98b76a0330ce419d90189ee70ce419d82991ee540662ca829b0509402e2808524a013004c0555007892e124427b4ff9801e00640544ff384b613d27eac51d1c853eee020805e9d27003c00c8bcf81d202a25d3c33d066e099a5d0c38706b52d2602b86b709c51b067e886f50d823f4a3b8c5931c9109be5a48ff704dd1dbe2c984a0896f057c054426f96920cf419d8e9304de12dc5a9900916ed12de14f8e1d174d09be5e7826f17423eec7fc833b067a07640ed900b0066004c24a84b70ee22e4c585802303d23fcc3b7477186720cf41068fd506760cdc803802303d2016435c87711cd638e2808c1e900461cb435c8058a00f083c584822b160600941168b19161e0f1c7e886ef8dde0d6a7f9c33b066e39aa5e7c33b067a2f3a7eac38707262c4a0e3c4b5054a071a137c33b067a09bc5e7d007179d2f5624a853a979f0cec19e81d91773002c0e1426f84de08b45ee426f97423f545c48ff917723eec58b8389006e008c19d833d03b2076c8058013092a12dc5cb826f17860ef45e7843b17a93f5610f833906760cf41038ff304092e8625384a917c22f748048ba11712089c7ea500986760cf41508e929743129c5f08ba1203240245cb9011175d40661528b6aa0230a3c8085017892a14ca80ac4b10b62126c2995013896218dc2d84fc38cba19ac2fd49a79f86269a808c33905e6226a807c00b201b0054087500b86720cec19e81d9002a0a2c24b81daa0130ce419d833d050a0a0c24b801503c129b6033809084df14040dc833906760f04036835b0e4a1b8c34f827104de29b2803c48d03b5401628086e29ffb3ff447c500386760cdc3c150018a060ea27ffc28d05cd3ff6480842911f91a8e39886a29ff71f9c16987ea9ff30cec19e84d1009607827fbc33b067a36aa7fac4ef0be53fce24a801303c13fc62848de89fdf0c344644fed87a236da1b0c4bb06c13fae21d8de89fd301b428183aa9fcf164c2d84fe58202167c1454fe38a1214ca7f0c77b0ad51c1638287689fbf1c0436f4fdd896a070a7edc207040a3f66247800d03853f5e074825e9fab0ce419e8f1294930c2c5244fd380ce02527e8c2f30a0238d27e7c5930c6e16e27e6c94f129a0c344ac4fcb871a12ec01b83669f930e1c25d8e389f8f0cf419b80eb0b0e099a7e2c5931cb93f0e42582d111392dfe19d833705cd2d265bf8e1d16913f06015872e9f7f0ce419d8285050612447dec00f03893eee19d833d1f7300fc0ec4fb78a8a15a23b2c3310c0a1d92779c1a11de53ed64a88a590632290a2cec401083d16662ce85988c4b18143124fb389b6159a7d8c4d51edf3dbc1cf4faf8a1614ca797c0b91e5d3eb60a2861908a13eae34985f6817b02ec05e801e9f531a4c7d24ecb9d960d2a7d3c5d7058d3e960d584849f47068c7a54fa18b8e046c1564f9f9b16007c13a82c29c2f150c2b44a259f3e385c5124f9f9c2e2c042918aec9f3b35c42f08d409f372494477842b1225357e217842d11e532266448d5e9d6f137475b4f998a3e18a27cbc125083d3e563018ea49abf23ac21488f2991310cc213891681ff32241e183c71abd03ee07f80fb032d3e4e290892a9f230e7427c4f8f8672) (ReplayFast.packedGroup 6 0x45261399030a28f07f404051459a7a0f1c63a514392e629fc18c8ab0a2830c344ae513f89920e0289ec51d154944ee0d2819f106d44e61c78391186544de1958ab4a26b23ac21288f2a26710c42118916a2633dc4644512f80320a22896c4c906f144a60d784849f3712348944c8999123e6a297c5a70a5d43b687a90eca2570c1c18e831f12d138ce71984c9073d44a6247855aa24f38a43795125895242e2891c31d063e26624cbc31d063e265a890c50d077501c6038806f032d447e005800d019944762878208a23701ec0cb511984e6392c88bc1870585445628f852114bd444e216886e84db09b4435511183963e82887c7490e3d443626084f493c3125c24d855a927724ec49c830b13c124ee18e83071275442e16182c102420772884c1410411436686c887ca20f04e4882c2730601440e33086590c71440626084f297b7141429b45558aaa2f6a859c42310e9351e8598d46a1ff0cac49e50fd90fa10c443750fb854218e217ac30d05e943e6016810aa1ef106c20b812306f943d61ab8353082d43ce13b82c2a1e3370417350ef87020124163499f89b613844cf50ed8a7a107286cc42f10f11d1620e90d9082d04ce0998745087143ae22a8187083d3bb63118eed029543a61928944a1cf19d431450e588b63b7a871c089127d438600c80150199284e21c8a12a1bf09cc6e350dd824a0b1a86dc6590cce17ca73bce7708fd1c3e19985c70e1e3e8286cc11f0811435e1398e4a9d870e8c1e44e9f833e0c5476147238d0e3a7c391478d8f121e3286ac393182d434e6d88126a1a30dac2ad4c719a6631dc1e08c7086d312fc1b450cf828a04f42044d8f824a0b1202fc01500bd355e62283891aad034e6c780d2a0af12fc82b50cd9ac20f0c64b4347833a0c941a350cb8ea21c620b6c0fb081105461c883851875053e0a7816d02a140d63308659206943266ed82c6a18f147c55350c58a3e14845614e11a18a24a258ec04b03b9016e708805a93a7147c29089d28dcb12f458e86e509c543162178922987b30f41c38c46a18721e4214c42910e943061e08e0ea17f0f141e650bd886621ba716c9eb0a3a279202bc6b700ad029e00c80a6812f29b47168f308127025c0018092a173008c85c50bb873a018a85cc057216f384470750b582720c0268ec2f31a3931ee1e08c7aa1670f0c64050b180e602aa6b1cd630786326a25dc023072600d458e84bb00ad42be01380aaa15b069c0b0505da0ba0d6a850c9c3065a24d284bc01304112efe2538bbe8d83085c36047af8a1a1eba13fc49f04fd37262548dc8a10f1744850505b804a425a81dc02520753e6633b8f989de31a1477847ab862e1eaa736c4c1210d39567368e5497a3068c5e845fd867217f2811c4bd20b53f4625490229e63084c7e8443981723cc2099c133087142ae1968e009d43068c7504deb866a37aa852c215214942a61908ed29efb079c7be459d8ba21672771c19d1dc53d5e0d58f568f3b185c3ce4761836e1d82391c6870e45429e0158d9c9737129c5cd50a580ce14040f850a388760ef2850c49f0a7a007c1b8841c9ee317647b8509f8982130c338509b8b2a0a5c2db504b898e412a847c1f720c5039e00c800f01ce0574054508d80920dea845c50d077d421e28284ab09414216264837ca0eb01140cb5073885a1fb2833c4bd039d40362cc8288a00b11ec06081969ecb0d4c2688dfa8f831f042504f63833a06843ee4ef7860e0c2c4ab4955860e0c2c4aa4e559b0e24926e9c51500fe116c1de4be98a8602dc38f871d0d9a1d243c08ef701b12f6e2a884a097a302d47c08e9c8f531a1c3d44bcd8a3e19dc2b44bc9816e150c1e74bb783621a6c2424b8580fa110c1de4b7d80e6082a5bac6890be52dbe0d48df696d30b4c49245b38b2a16ca5b2c4b516bf0a840e04b25896a2c925a6c4b51bc12cf631c8462964b0a840e24b0790ba108442c476981d6398236cc2a11f811ace1578287002a410226bc4b505363b2225dcd950d6512e60398208838f22a421488a4837312240dc8e5516c906e624481b9038e08c45ba41c78a32423c0e34489838e06e40af8bb6837306e4592446b836e129480241c796d200c40dc846b038e2f6a235c22b16790cc607a8299051212440e241b98372419c0dc8b6f16be0cc4235908b169a129401283c7160e2df41ad446b96d20cc60dc907321162e145b78b5f094a00941e381b909760e3c1ad87290eea1cb436187251b4a122432d846b0cd211dc0db8067042a140470e84d71c6a02446e48fd30a4a1b8c2f9833105e22a4409683190336157c2b084b902961b643b44489a0e612241c784a5004a0f1c8458b85042a372430e8bd096fb140410a8067078e00945be4b879ec638e225dd08b09762e1a5dfc38f1ec912ee5b78501042a129401283c7036e00c45b7847708f612ec5ed84b5054a42142dc858b0936122c1df86bf00322efa26bc501036e12941ad87250e521b8c3ba84d70a492d7e5ba8e1d17d12c1e583838716bd2efe6e98fd296fb11d423b8b7c977703ac5d2c0291cb2043a5cdc3931c1d06e65e69073177e2dec5e6909f211a06e427f806920e60f1c0128b6f094a11d423b909b16fb1cb439486c30eea02542938147210d2c7625e803503ce073a0dcc02517762c745be8bc9174a01a480687250e5a1b0c01881b90222))) (q (q (ReplayFast.packedGroup 6 0xd54258920c8b1f16442c9858f0322106a09fc13f003d28fe51f824d144148568d78670a427063c20f4efd828a3bf2308c6110c2a12826d0c00d1b4148461268a74a41f00c40e1520d8a121282905c02502621cd41ad52098ae619c2903c29900094816239846f00da140c1d65203892a14da900c69123ff17342f951fd802a042a8fdc23304c504c6239846f02610e9e3508362874b11cc23784ff07490d86239847106c104c603483a680d7369403581f302621a7a8fcc4ff0755404601a90108a8f02e42a351f79d9212347734723834a1c8a8fac5a30b5215528f9c33b0b9e19c2826c07f209940162099004a3e3012c8f8502b89d6139c2504d79801e40aa0f0cd7903c1438e04590e2a3e313441be51ef80a61f928f6c5d5083947ae2cd85970ce147a626381dea3cf066c3f7478d8f1a38ea2c8c5910b1e19c28f2c4b50b71478e301861ea3c30c8c3574edb83423b6a8efc105020e3a12756c0b91d59477625584f0a3b7172c2e484a0a2bb14ac8ae51d98d2a0b945b74e8b8d223a2c2e485a30be93b2e0d08ecaa3af173c0928a7708360b1c1708ddaa3ab13bc82f4ecb9d9603628e7c4e9239d474e30686090cbe2dd42d4874506de37ea8e8c031037d0ec61d883dca39f13b46fd46fd89ba19f405a8ded0dfa37aa8e6c3991f75472e2e6841ca393151405a8ea8a38f0de489691c5899a19c28d5c0b9235526be26d89aea38738f412451c18342467278ecf1d058d0116022837aa35715142b486fd0475151e2a38f2f235608ea382c473066a151c382823aa37f3b2c06b501d8962407429a51bd8b26100a8ddc5431ddd46e624684950a6946de0948268a36b06240b251b38302062405190ad229e041c05e51b18a220eda864c1251ee2370453a90c8a35f13ac2738dfaa35b3cb479791ab8e921c0a777c6851dde0d121cdc4c5073613d28c8c4ab092a141c2f484f2a31f088c829517b82e60f32499c30d126545de82390ad08d1450e1e98db6a1e70b4445f49b9926a270c18c89b8a1cb45dc8a1507189be159a82dc4a720b540ee254903a9e8b057c8c84f01853241c2297c6090a5d38ce2e990f29b1f151c7804b1d8c1a439253bc5d91b1d29d62688b1c8b3b047c2ce46ad88e61ab2538c3351e8929be8bd8e32936f26dc5388a6f154929c616882dd14ed29be16a8a7085a70b4c53a82d505ba29ba53aca7505a22a72842c3d7210915be2b7918ea187430c43e51a790aa240416e88d6a33300ac6d75167884221d2376c1eb0dda1c6a4f9c50d076d25064ff89f3128143ee260855aa1ef0dac7b850359cba116c6d149b581d615e44da4cf985ba24924daccf9136a09341f389e11f36196433383ed2252443422b918721ee1d1489a49b58cc219644da91990cce26d48c791871abd26d667c89b5206a198432c86390b56440412b80e921f6469c3c1824d22ce1434638918323531ea447e51a7a06a198432c86390b5644048bd91a72352048471951a9824a469a265c4cb03b5469e333829b0585469621089149d6b1a0c75a8568936b08b467c42d3937a272c16989b4a33318e42d58d5ea32f465c8c24e8384e639ca67cd19921f646547418cf89e2b1304681c4af09e92fb627f85011a0526fe5fe81e517d926de4e889bf05a626da67ccf1504c1304667c8c4503ca304267cc1e903c633e28d1cc2919de12ec69e51a1895e440287dc6610cb243ea4e6c9bf0f5227328cfcc2319da079c694517989920f5c2ad4949929227c42198945928a45e28ced1971d9d2fde5fb838717f935661c983891ab1466e27084df125146662598bdaa32f3afc759500180da4002504c9471411044e089904ea32b06b41a8519383ce32728b3c39f07c6459a25dc1e7097546460168da2a31f13048c6c4ab09e9462e33086590c7240d42d38548a0f71a0c83d51878b562dd2578c4e109be2bc28acc6590cce45fa02dce0f0046016a87bd08521ee0054204459f8b3e45628bcd18712e527c64f8896b13fa0c5453c5135a26644d289dd1792275462633086590c793b163428ec51da5461e53f8315140d27c68c38321061627c28c3c93f061225728a6d14d1085460e8c188e2a27744ec46f49f386160c844f94a7b862a29ea4fcc66f0cda259607d8404928f27e44a3830912c943de33384c921ee44b25b4cb69117d357e6af88ef086224928c2c6850695460e21788de9d671a142b44c859d66159a4fbc389190925164fb8963061225128c0c5ab0be945fe2d585f6a2fb1a142b28ebf1d9d27e6190830b13f127de190830b13ed442673991091c9542f685e8878a2f70d4c1cf5179a276067441f5177a2ee0c341928962a2ef2a4c1858994a2eb07dc7c6517387921cfc3ac4f158cc2196431c90350b4e38da389cf7b0e263c5277dc13f1df545c68b8830d064a259a8b8c99906162a52868c4c921a145be32c848508ae45b628683d3076d3b060d180891d81074601c81d0a2d71474312516982fe12128b3c4c90ab54596188831312f1458e22c8ede8e1b1c04386516186562a4a8afc5050a65457629884a0a2b71e2430f40d381a611fa8acc1010811455e3f287eb05b21fea88bc273222e0c021b4c03906d13fee7fd87faa2ab455418f83250ffd4556402831d1025454e189895ca2a305fc162514f820a0582875c6610cce43aa8a6c83705a620ca8a5c31114f1) (ReplayFast.packedGroup 6 0x6c00887c30f7e0d543de4653a60211347d492f8896f3a5c3c2444d8ca64bec97c874707d611343a383f107ca194c97d801b002212dc0548fa30fa61ec43e783550fa11ec6329842325f51d1e32992fb1ab64bd4226801b00220fb4054815f1f463c1c1ef924706ae33543d983550fb614743ec435586aa0d5c1d18cca8d5b0c948144653889a127c249835725aa194c0af86ad1e0e16c466b46ada5aa4bfa329c44d003600445e7444d889a4bf422692d508fa127c249849d09324be43e040c187e60ff406083dc889b1f14226865325aa4bea329c7c9093e007400b84930036127424c801106a60d541ab84310f821ee487a84190f6e0fac2de865f0cce061c0c783330f8e0fb422a83dd0cfa1ec43e187bf25ba1ef41d180b70a863b743a386530c061ab43e547d78cf63b2a3eac35f1b1d1ece3eb851d0fa9113622683eb1ab511366ad83ed07be007400b801b00220d541ab87b10f7a1efc6478f07089a1ecc3e180890746321a647c0170022007400d87bd0f8e0d5c3e59247191e14740858cd4a60310943e452ff8f9210bc3e252fd885e1f2297dc49f0926127424c87c09ab7108c3dc47d388461f4a647cfa307d60f7c9238d5b0f860d5c1d187d50a3a0f0c6474d5b86aa0d5c6ad83c7190d356e1aa83571ab54be621087c4a5ef02245e852f5803a005c00d80110f791ede1a983571f2e1eda356c35306ae10640c7835521ea199c1ee81870cbe115408a92d51f2e007400b801b00221f0c3db87c90f7e0ccc21784310f8a1ee41f58f0707da1f1c3d987bd0f62150c09783a3033602dc35652f38c0619ec31152f18b9e3eaa977c18d0ce14bb62c182688e6b173c16043a98e6a0ea2975c13905f90026004873d075944ae2c18532949344ac52444b78036004425b526f84e60b0415f865f24dd430625490c0a16f12a410a85251b86383a02cd0b700b14ba632f86550bed45fe344917ea2a311a407f44bfa2a237da0e8c4bf03a14b9e8408168a5cb197c31c52e3816a068c06b4f8183463e0423f444d88ae1132970c5430a423ad296fc1a31d694b7623987bea5b705f46fb52d983520d427c2c0871f094b5e1728128889b0d541ab844c9df33be47bd52d58b9a43d27d1c4591f454b4e0c3817f02c94b460c082489f4704ec2274f059f463c147964d77819635da967c27324814b3609a810502c94b2e28e8eb4a2570c947e64a499f9a44ac52452c985ba2392963c4b10a6d4b163068408a58719c42229288a58318d43178670a09f0f4482752bf88ca03fa8a3c141228d4af65ee83c7167d18961868624a577118407f4ea5833e3a923b7c35306de1dbc94f52b98a0a141c3384805864220124d6c42f1359208e411842f10414ade32a85a0a56b173c959c6890bf504060808dc0a563047c94f52af8b26102203bc07700f2145a956c6670cb217ea955c5a30b52128292dc69524b54aa64728313118d4a9e1958a84a54b17342ec82eaa07f1a3c81f52a3896a0a942dc52a1899a17341c04bbf804a2efa94fc5cd08354a7694e8cdf054232d294ec29f054a34fa77dcefb08c94a6e2178aa088030d4c1b7811f083610042505299894e12f482e46bb824a0e0225cc2250971121e1198a748123009403380910d761b0c6d2872d03e2121c1ad52978c6e488a5becddb1b8d2dd634486390cbe2dd2114c50b04522df294ac61f1c461592949c86f0fc2014c42350dd8bb243725c3c393170e2e6a948c43b0b3d4a3e150829b1b8d416625e9058a1c700d48715245a48a3a1a057c3d3015d38562578e14a51b099c134821f04914a2e015805ca1c7078c02c480da1c62032275c4eb23b54a268f58408a50f01e41ea83b8a50b00c40855283892e12442785281888246c293fc58709f149f6263927b895e1cea93cc3d106f948562c9843b08113db63258f6c9da70c2c76945758d1215d490a5277891e126c2dc4fcd9f9a44ac8b2895a9e6711e479952758b320a2a7eac6771fa949ce2488532a4e3090c0ee40db882a0e0206ac0d502de036a937c187060140a633d812f205139468dc8e50a2d719dc8b5526d8d2a06b46fb522f8d2a48ba935c48d092e16e284bc1db03b2125484b526986523aea933c69516dd32166428e9c9a17355410a8d0aa4431a5491052658b0614e2931cdfd08713a5e3418e9682db032c8f5816ca4c3367c0b4511b840a01dc88d525f839602d42a287911e0a0362336c6610cda196484f8df4a4bb16ac2fc525b85c649662e785faa4af10f42015255892a126c144910a8f7b1ef400f525392020b6445052518a120ef2869d0d3032d493e25484a71ae12bc62d8849709e5273e57889d109b6273a926c2dd11c1492e480842511f1492624a848f09e5491e24e84930a6549166e086b0a4873dc453a8a76a483173c161523f84ea0afa91ecf4302c13f5e1158fd689c712f4271523b83421fda8aed15d0c7148e62808526a46f00c46ce5235836e019c34f4f6b9ed6383a919c0eb04c53bbe33d851f1ece3bba918c5cd082d48be1728df68aaf0cf42ab8670a45b069c0518166828713141bc413f828604fa915c6950bf548a614d8300a44f371c912c59f1b81488e2588532a4430b8c5b7521f859204a290dc2df02513bf60a28efd080e486a90ec1452437186418047a58f4a1c8435752198b9a386a3cac7950bc5485e25685b0a41b)) (q (ReplayFast.packedGroup 6 0x3aa256dcadb142e283c28e8a1a95b7431455f852315b547ae1dd83b90a22114283ac5cd0bf506160c290749eb306147ac51c7830a4c828e2c185255546460c291c48b0306142c04571830a15c22bac1850ae9446e0c292b8a1a70614961509f830a4a22806c18525813e3e0c290d29ebb061488d4f5b830a49d22abc1850aad25960c289649cdf06148064071830a01c2729c18523d516460c285909bb306148e341e1830a07826dfc185232136e60c291f29b63061484f46e9830a1ba22fec1850bf916660c28598975306147c740fb830a03ea5bdc1851eb92de60c28f5a96b706147374797830a1e5a5aac1851ca519060c286408bd306142f445f1830a17c25a8c1851b7d2cf60c28dd891d706146dc48a5830a36c2338c1850ce1065e0c281968cd3237c21088da8cc7476c2fb465b8d2647fa23cc2c90f5111de24b849109e911d624884f288c723bc135c42111d5061613581850cb611d423c866924a509ae5bd847508f211dc72a826b0b56117a135c26b08ea11e40dcc8a9084222920c9c22b0db506160c281b8831b399c163418583260614997818d095e37840b082a116f6198c32d847508f211dc66b8463080a18e40078c8c832712bc9978b7b0cc6196c23a8185031a11dc08681c50016003c017906d043e058418181930bde2cf20c9c19305d33b941278e66832706140c6816116f6198c32d847508ee2cf40c9866921120b1c174825909e6122624b85b684d709ac5a8428f8032082a135c28f051a12241358e1d16a912265bc8b5b091109ae0dc84ad0bde09ac0c98669021a0bac17782c704b2399a5adce1517510a3e99b8e1d16a20a3c5ad4b51851a06e425781c5001e4cdc331818d0382087c18190891c3a2d4299ec7e705961faa99dc28d02194ce600581dca66f06e41468e7516f14cd674481dea17703ac85d533390a60b5c46a5331898e13d2997ce15091145068a08982a3fb002c8fe532da0222e6a929c5f71ca9402692988d680c3009c8048060a657108447c53298936124429b447b844242c20b6c55908f60cf40b65327a63e17da8a0d14112d541868308835061a20da3a3c2df0fb2445c16186550e8d4c9634a87472481482621688fc8b031604904532385ca4652710c00d1c414c860138f58a63f16b42d284a0a63b10bc44a531b90ba4c662178860a62f29d47b8531581ea0a740875313a0c60a2a96ed2dd023e1062988c0871f054c3e2e685f6a61b180c3e7530b8d0615aa984c3bd07b94c1e05a8ea2a60b12b42dc5303895614d28b3d16710f141d60249074a60313b427484a0a5ff02246f95105828a186488252fd828a18647d6840706013bce0438ef280ff01fc28a82089fa7441c1398d8b1fa53fc67f883bd0a2218f297dc5430a4246723edc4ef0fb54be6064801ea5eb0c8478452ef814a027429e4ea383463a8a96ec4171ee2174414352db898e1314026801ea5ab183431c43578a860d5a967c6770a3a3de2955c4c7095a17ac6df85910a261282931c29b1f7a42228e2c4c92389004600892aa89d70044275515d80224572308c0110c2104fe008813ea47b004491e4f4380223d0a8d9c0112365473e00891cea3a700448e951af802246ba745c0111d15476e00891daa3bf00448ef4f0380223c0a8fac01123e940ae008902aa31700448c5455580221552736c0111cd902f600880bc9f3f00447cf4e37802238da7aec0111eb9152600885489c8b00447224641802219022f8c0110be138160088e049bf700446fd4d8b8022362a29ec0110a79007e008801e894300442504347864a0d1c92bcf0d0c4d491e2a1851d0cee180c1ab87a30c3d48fe22c8bb6838f071c4565005a00a415291dc4ef2417173482f51b583164bba8c0c1a10695189633d862494930cfc524466d8cde19b28bdc3c32415163e23c858e9db702dc76d516585c24b3a06dc4cd01b5453e2cd9256a223069491d50f58056070a83ec11d247d3a160088e849cef067c73b470f88e21c3a13fc5d304fd40a618391649feb04d48a74fd38cbe0b1a7d1c1a10d8a3634701871d0f2219141a54e438116148472147bd8d061ef2791c68d1e453d360cf8e1e9e3f1c7c1a146eb804a3f4a0f5c1cb1bd61bac0f54f0b89ba15aa759c0b71d953a5e2a191969cf3069475a47bf83421a143df49fb816e27ea6e4c1a1230935fe7a687929ac70b7426e87c49ab7063c1244d0d816e3c2a647c543034a4672643c60d0c752fa616082bf0cae1d1a5a3c58709e5154e2a9824893f71a0476547db8f7217e42e782e68c4f18a432186268aeb00442ba47d98cbe195c96d83008fa708f413045718ae215fc2c847d1830246d23e7c67b168e0d123e5c31f13111f260118dc88f8f0c6452940d3833e022406947c58d0a41f23e1c4ab0a651f061c4838718651efe5f491848f7b068c78f47b98d223fd23dbc54524c63aca3d9c6951bed1ec634491808e8f05fc6fb46538726343224fc5cf058901660118058893b35fc63944998cbe18ea249c9fb1ac5113e1648b6e889b1a645b743578e921c541d1917b1da90d5618c8e7886a705f4181401da2b61d62008c01d00224b5497e401d86a60d5c008841902fe113487a8657090a1f1200dc6930909005e16691108023127c249849d09321f04226801d0022194c98092f91ab6042c34983df090a05f4227801d002e) (ReplayFast.packedGroup 6 0x19e400e847ea7f745dc73453f98b9a4aca87fd1f1098a29dc1bc50e981323602799cf330ce10fbe4f583ef13c52836874886c9297252c87f8a0ca7ef1a2c31e4a27944e281a5dcc1db177207629cad1db272a18ac33853f580fa0ee204fd28903b9026604c809f003d21d643a886ca7e73dc421353f19752082a9f6c2d110d1444e8898878927316447a743f185ae0b7445643ef864a24e212ac58704a9097630793a284b7183433842558b120fc41f7825d04b60954213907527d9109e21388788f631ec49b450e990fe0c344354a27a1d2289a50dc105020e007a43ac87f064a20b2213c875084e21ba49fca1b064a24fa4a5c31f063a252a12ec25b04aa0fc443c82c904ba096c12a93ef8f5221b29f6c25507e23a2a85ec87d05ba21b2745d0bd10f91ec674585cb0f614fae0e481db16ab09bc5aa5317a62e43729f4c8d505ba23ca9f3c1870102362a4a7d39f129e0c8c4ac4f8f9e863e3a9f2c315129d4f8e184832112bd4f862038cd6929b0c24190894ca7bf0c0c09e933705fd4f7625893d2a7b710247cb470581721c129ecc891039622fa9ebc8a502154f560e58eaca7a716442d853d19baa119a12ac58304a94afe4e292bf14714f3e9e782d705b6238a9e7d3cf11594df62ea937ca79f0b7444e53cd8672065a9e5c0110c714f2625a931f03814f1e32b82c5058e0a4c1774ce583ce33929e2c2151a114ec614685b4a75f362c1764b4983ce2d2299cc1c1037e123499c4c6798ce084c6375391891a125c2d852bf839629ca542c513040d25a6542896912b60c5c4bc4cf9a486395263dcf711ca92d7e67c88de84ab161c9d882550b9e1a441078b5f038212d42f94b5f8b9e0b842fd425581d2083c12a81c1096a161c9d885f904ba0b9a1f4c3c718f509569c882a10526083c6cf93b105ca2d7c2c3869107e20fbc1f485f30cbe09540769363257e0bfc53c8cc4a57f083c6db8fdb1d2a0c049aa93a7028a4afa9c8cb5f0b0e4ec41f883ef04ba083c2fc8e1d0b5645dc72392e726aa4ed49d34b5f8b0e03ac10793b10d220fbc1f493af27764f049c885cd096a2d7c2fd53af84aa03ac10793b107e20fbc1f48db71ea24ebc15091392722306410b89f6a75f17e415285ab22ee03fc90453918d2217cc33593ae85ef0ce417b9390a75f1a442f99201275d31962ec812518c931a670390ac98cb0b1414990dc98bb325c5ff81e718c92fbe10b821318d22fbc0f38c5ca78730d41c98d5098d3085c1098c68a7830de41bd8bb9891a2ee29dfccf5186a079c6a853bda77a085c1088d06a77b34ac10a8d00a77727dc329821518314ee623092d508d14ede0e081bf091e00341dd4fd9876e3f641dc53b59a560f1c63753b393ee306410b87c0a7630fc41f78d5ea75f197c6ec53ada1ba47c47b853ab909621449d4c2d910c14e9e55e8f09152d25a6184832312d14e968308844950b0c84196831515094e860268f4294f34e8454f831714f14e8e3458638a7430c8c1848a88a73f0c6c193832912f14cfe294852d1bf62fda093c5cd024d421e42e933f10b1167628b84a08803421c200859c8c27185c3099300a73b12ac29b539b895e377a9ccc6670cb217da080c1011b8d4dfe26291ec967b0ce43388b3d26fd4e5e335819108394e4e32f9392a72b476c2f94535a23614d29c9c51726e94e460cb80f9266d15c625885710b714e3e7298e4896fb2df46e046f38b221bca9c6c18506fd4e2e00c80cca7134a240ec5387834e058a0f0cb5503c147ae8f580fe97ef4dd433849f797ee0e4c4fb4efb9df6007a9c2c6891b7120160df81c1001620129c1cb5503bd4e0615b8670a5bb0ad40cb416b82d64b729bfc61309413cce79985d50941034e0b980d2a6fb0dbc26950b1805e42c29bdc3e11d0d302e66e839318154de6729937781f63922667c3c3199d314662c83c118a13e4e2918f92998f46441be4c05980a30241c48cc6980b0e4c1c38c04a6eb175c2e984a0a6e7144433853718bce17b4338536f8a16128225cc4b9091e377a9add35b18fd4db619688e4a6d737ec9b14d5792ea0c545404d539a5a17846a94c3b87a2381a60ccd5707260e1c61d4653a6d6194c60c536b870e0e2460d4d43811a022c40147c18f82350a29dd11b201a14ea9b4d3630cbe1ec2849c4b32125201624681de900320144005367a6b214d29b2c1c904de166415d911b094101c62ec812500e23e7a9b1c5ab26c31a2431c535f8cbe19542fa5355a6be4d544b5535f86460c844c1535d82ba055c0cb480586462012400c801065a2062850d0a106420c8c49b4d439a860e4c616535b87262fd2140c28109414d668ed85f0a6af16442505355865a2a7a82ec4a720b94d4e0079336969300d425e8b48a6a301d4055534fa0be17e425891daa69b03d400f534b81ca03740cb41038312063c0815349a1120a1408e84f0a68f020400f534583fe145a9a1c0f9024d13c624f82c5098613c29a0c53d08314cfe2138852a66f166414343bf88960efa997c57722190efe28883be889311248da46ed8dda0d2a7d1cedb05a2072c7d15321a0c6167a3a3c2730e8d4b0e3468457090910fe208843d087e19c40c29084a58319d4324c6490bc54ae67428248a5570f447435289808e010c0cb527584ae0bb2929c435081547fe53b8406a3e700ac7ee50c58032043a754c0b70a86)))) (q (q (q (ReplayFast.packedGroup 6 0x524e1288cf8a92305bc9654ebb85b624b41948ebb0ff538c6a43947b275e06fc36d8f5303820434006848f0966524ca488e3107c6333c4804e319c624b641344e31908638c41938c6ea92712cc26e8f9d18ea085c6a95491838212cc7a9947b291f24b428f8d40a91b0dac1fc548ba4924e72a44c51f196d521ea3d931a909b2184167884c935b26b445654858406097a88ec241223912de25b8566a88b0f8c1344899a88a22741688898a90702fc2a954818b9a459a944d2891dc94956772801524a936ee3588dbb239551fe3c0946ea8e717ac2f29472a8f73d4ca3d547da4da097aa3dc10d0bf151e642988f305b6227a786cdc10d62105c20c84cf1b753bbe6ee8f0d1ddd30961c88385184951de95994758b9a2c1aa39c5f10b224c12a38c337067a097a9d7cf53275d51be28f8566a8db490c0ec8a7503b6048c8f6546b87220e3c6135469908e21f416d8866a8cf131427a54659182147c462546381fa0c0aa30c5cd282d0a2607c8288a8bf161c134544787a24fca9d7c10d1fa717e46af4e8d85b6511a54ac5870bf12a0e188832b15290c06746816884c33ac4075830105da098412f833d1bde0a4c87a848f1b3e1b640158e211cb209a473093af1d0a0fac6328f1d041648747e981b315050c061308def0526367c36c82e1060139fe1f68a6987d609a23dcc0e1004d0c060158d9d1cfe43d424780eb282a436c12f833d1c4239641348e8524020924105921d060205f454142618db21ee40758260948f291c1868a689507259466b497792ee2a0c18c8ab4a8ab515454f832b12d5098610f802b1cc2017401e803b04c20bb41778c6505263c74133945f00c50986015805d007600f40208e611cb2018c10f86d9239642ec86d824904ce16243ed829f271e335a12fc25f04aa09823dcc33b05da03ac335833d00c61ee4133545f87d63952a2ec0ff2725516e63d82eca8b316aca0a936298ab0f1c62a545795862a5c192897aa8ab0c7c18e898294ff29fc1898ab0a8a73a142a9542388422462526c02902b605547ac49538b9a26d434490b10ce104ce5548a35155e04cc54147cb8f9629344a9832514bd2a9e29594228f971f2c553832b12d91f2e18e87caa7274cac47e4977a2e225da10dc08d043544560c39114804f009c993ce21015539be33393929aaf22b4a18884a94130a244f08e6e81f303e49934947928e355c5045451914a043aa27c6930d1a16d292cc69324b151362118858a8970bbc1738693287f173c2f9540d909a0b2c42845f58cd619742fa4a17933a286426e8a16999f0eec6384c5198a20f1c66753cda87e2282224c44927fd295e6c18595135f03f407c93cd0509138645684e11352137452b44e189c226ba4e7c9cf2819512628683bca88f0b34461544585ae0b3445954438d1217d2a20cec9096a17e2a1fc2d711ad096e347825aa6e727842c8450d8a1a4dca6facdf50d1e18ac6d8529f87fe4a7aa1ec1a71d2950ee999889ea7574f3c9d55439a70a0b9aa1bc62d282950d66dc938294a70cb41908a52a867144c2879370a8630b5444c542f8676173c88d5017891a405aa16c5390d124e7c2f9542b965e0f1c5d14d2f871e0e146975429a8321f0aa13c64b1e2127f68ed917e927f24fc4fe54258d2617ca31dc6890c752fde19d8bf69df70b44462413f81fe04fc23244538e8a395209fc13f08a6020477d54238a624e52a10d12107760ee430a9370a83f26d4806541d9c92335aa0dc45b02d14b160fd92c4a7db4fb4423524d90be49344945419892a123c27a54178cd22c1c87982d1084222ea9f6d3ed10d946968d28922a82b197c32a85f2a827107420b811f242911d624b8474a823213c186886297af2f5c42a540f9aee0fe29cac68927294ff60c181608b6316c47f393fca81b271456084dd157d502e9f48852a73f12c4318911b0a6d480e2469202a64b0fb47fe52c583aa1282939d3751e053fa624d92729cb3003c72c4ccb98a60f0c6654eb38cf63aca6ccc7611b323fa28e9c27305fd44560bf81609de70c8477950b78c124b12716c3c7216d253688a8e2c9277253449d494ba73e252a4a6c31b12993ae63428eb8a163473c8e9433180620cc2112c225216112e611284b8a127089c84940db85c64c92024c04901b52d560e48b54a813133c338476f8ede472a94ac67725293dae0118f6aa1930cac77650b78a0242da777c3231ddd01ae0db806a9cf3150c73c4eb78cfa3ada6dfc5d9219114162828dbe8dcb079c37250bda17a211a140c13d050109ae216826aa80f362c1614b5f96be217289bd13712ed501624a801303b9500e16e8894a8030b74486467f8cfe2ad29fec5d1082d2da65b488de9a630f04698428185020c0a993c0fd032d3bde8308ef689d723f446589030e2620ea273c4e70d2213ac9934bd791ae0b4445b4b3997ae0f1c59c5353a6a607124dcc3c7185124ce4dc89329def4ff446949bb93763bdc528831114fd3bde77b831d148d26ee4b98ef712c526e64dc8325061626ea499c937126624d2953c27905f946be31f92d508c1450633a85e2850307fc14083008f8f1f1c5205029a0524a9a61fc53d08351c8e3919141064a0c2c544459d8a9216725fcd1af274508361068bf907822ffa106c3c7078630fa03dc07b041929664a88a4b064a29629ffc0fb213d4ff618593a4803b) (ReplayFast.packedGroup 6 0x46442ed4353a37239ec6d7427b8aca071c13d847506a612b473384f309860a6c1608eef0f05431e28f92d09ddf395490b937f02fe0d421a9c3490aca0d4c777827b038e3674006922b249213540a7929d04160824937903f04a2431a968d46505aa24b2863d31325a21484863531392520b5446052d1990a1fec16a87e6a53b09ec77784af09e6131426181c7246e0a9c6ce800f08ea39542298a77262548ae8028782a1574dd4160500594ee3952777c27b122b12bc733427ba73609ea288c421122909ee6ce800d095e071c0a794710a2209ec2f285a5053639f471b8ddf1e8a4f24980820b098a48743a2826a9cfb51f4131427b8a2236740079237095e51c40e392e927320a9c6ef827b0d2a49b42fb8db904c6476c1018f5a84f714449cc8ddf04be09a42b29237038e0a9c6ce800d029e09eca0c820b04e6361a13dc353246e071c1538d9d001a333c8bb816909d64c0413d820a89d707b428a820301fe13aa6efc6d70d2a49b46fb92d104c514461a98d9d0016071c6679471098e39f477282451bbe4f249478b510a22185422f945c9bbf0d4c91b8e7d0b9e071c66792e90bee445c34a826922ee05a44b48cc49b0f10b47234535a21636aa1a9d48b038e12ac94e856528e214d427492e927324d9c6ce9237001e0a9c1a9853927324ba42f8938528c10d4e28586951bee50bc1a98f5a922b20f43f9891521562462671c0b7262115969de85650dab12d46ef45658aca4ef436a8ce3029e071ca358eef1fba003425a8c6728e20e7c8028d8719620dbc88e8fe7082232cc6fd86330ce1401663393691fda31c4481948911fd15969de86d5029e071c2b2946b1ddf23c46af85ab11ea09ac77785cd245623522b2d3bd038e1b540a7839f0aca3954802901ca77b338c65c53af80463002981c1e719d940161b583f9232a4eba36acce328e2071c80284ad0daa36749cd829b001a003c6339303249211d4279820b0986131490e8452a6073d142d2820b243a495e2048cb08dab40142569471038e14d492491a10daa394229ac4ad0bca17ac2d58534a00b3674006939b24ae319c0a793032492082c802903f275f1ea48c1530399c63674006939b24ae319c88e800f28e24c0c134869519ae17dc2e6938ea607071c6678ce322ee32ca92bc1c7095e495c94ec4f9283227f49815257a91612bca3892e9273213a49b3850b24ae4a7434a926d1bee098c0c08552a53b097ca418268a4af39f49c28538a2fb23c48acc4dd11e5441e47f90c78a3e240a802ce11085e523a7b3d3011e8b143c2898b509c333dc46dd4ce3a10200c46d7814f1c323b3c63c842f1a8234dc7088f450a3e18fc4964c159a0a30540f38ce29d9f350410b8d2c9c6331d45f981e718bd319e9de8c6718ed386691b90810bf135ce8638aa281cb062412440dd81ba03944524ccfa2fe1a242d592e48daf09a46b9825e829f0d240e3814f0dae38c470c8b5f1246249426e82d5117e1d1c4668ecf199e249c18b8d509d9f465496c87f7107e021c18a8c7f169a354a718c6d7029e0d240e38e191b5e00c449282d5117e38c49478e549c63248c26e8cde9c331b5c0a78349038e248c49284dd253935ce06f824898cb371c72a49ad9abe39541cf8dc70d611b5e0a78349038e12bc2798e6709861b5c14d82c1135a24944e9c2d5117d26b626a8923124a22fc33e85c10bc61e4c3c089ad0acd1b5e0a784af1cce0d240e386d7124a0b5445f8c651ca91b5e36b89d2999f386449149d3924635044d6c52111f91b5e0a7948a8dab18ac3188f331ca9053e0e3814f0bf216ac49386d511de108c48985cd0bf61a5446f832322711b560e3814f0bf216ac49389230a3e16941a486d51fba420414d800b001e33543b884091b8e487474d88cd062e4efa36ac5f90acb16ac29c414f869251c40e384d5135a248c493851f13a61b540a788ef0846244c2b387870e421b5c66a856523b2237c87983231d9e29dc7b88dc72486066488881d3200a04ec2cf46d789aa071c2b281071b39159628f85670f0a1b3436b883f065a35cc2b2926d0fed053e4e989ad124e248c26a8349038e053c8ec88df21e638c446691d911be248c66788fc9c63184c8834ccf864645aca3f87a0829f135441f814f11f91b564d685388acb237c89d942722f9053e19686770a3e02340a786d50dae1e043d18f670ac9274e4d689271246147c29c8d41210232da4d6c1c722fe173448989ad084623ba4d6c1c722fe173c2e585c922b20d242769301135a43cc46f9323245e098c0c0936b0a1639f412449ad838e45fc2e485cd0b5632e42d58e4d1a6d0d2698d81c710ba217c4d685f90b562c1c43185cd0a3e17ec34a885106920c8c92b49ad90be071c4d6947522fd26b626a885d038e274c2b387850f0e1d7c39088631ef60d2441591d910a1071ea3d90d91c6251ec66793ab275e094c4d682db2862490c0e349ad9caa26b4921884ca75f51ec66788ad10c20b344618e312756094c67c4ccf9c6251ec9d783e1199e10bc71882550fee23f404586db1ea631e2667c901037e1b6c0e0800d091e12cc6674e31a8f64364a3d8e31292722a4a43c42f115938c6718947b1c213aee12883e324860e02718d47b290e38c416d82cd118624949d58ebb25b2524c16d8843064e38043fd4ebba8f6521c71882db124a0b3446193ab1d76)) (q (ReplayFast.packedGroup 6 0x3bec43149d19382202403781010d2604349cd8d9d246e12bc667800d265e161c134941909ea06bc89491db098e377c1058e9527a12706094806e901301bc0948e7e90033c1c29c448585aa22da1a9c853047f10c4430422582be02b2080c06f020209540948225047e0f9c1f683531e0e14e42428783249a469ca0583490a423062242c06f0252097c12a853907da08cc0678c67047a468ca358ada86a70404037812907da0f9c1a9878328160d247b89132869347c41a44353820201bc094825f017e06bc11f83ed07ce089412a947106a614e4994868d090a18bc8098daf0966002c01881c11c6e09ec29d82a705764e0a1a9c06f0252319c6db8c7128d6273c54b897b064234a211fc0e902010896080806f04aa0fb427c410180de08fc094947104d2097c34b83eb0a9e3e942c1858708b208941a98783226a3704080909e86a7319c8268c7128d6239a112c23f00de04a4134869728e2097c2a78fa508b235e484f83eb005e089474291351e1a092211fc06f06a604a4400823f015a20249d58783241e00c478090371b42501a4b4ca77226920268408ecf18f108fe037812904d20d4c3468f2307d602b4404863f090608fc9d5878328160a9c9129132847f01bc094825f0a9e51c4633823f27fe32c2404c06f1e4604a412f854f0d1a51c47ee8f53001e427c658878328164a3c899435386a62006037812925d90d4e506806f025209a41f28a9506a642846a989c1101227444ed8d0d13ad0d4e037812904d2283405683e507d625a41a9878327d2469c7808800952b42044b4ca0d00de04a413483eb015a2a7454a835327561e0c9f482a704e625a489c435380de04a41a94a9d80de04a41348a0d015a0fac850913928164ed44e24a9580de04a41348a0d015a0f941f58f5305360d4c3c191a727d220066e391392782200404589f686a7097c633946b047a0d4a506c06f0252517a4dfcca5189e085466149ad8a864b2a45cc1d304bd0b3e16789a890470dc402647d9a73212b4886456587e22a7416d8a4a8a2319c46d8855a838f15646bb80cb238501be2b2806f038e1f6428885f90b56459c889884704be4a3c14d839f27da0dbc358931f233e1e7450647d98aca01bc2888695290217ea3d9d145027e26e41e381e719dd16b622481968acb01bc889923700de51c40e3851109d2459c1cb8e1923963dc40bf818f0f66097c9f68cb9263e3d142a9451180de4362275c87d05aa21a2273cdb109410d2653b8379211a1334162427ba0a62f6c124415d8582012415f414f8ab201c6065824880df0d246af81c700de081ca38827b0692053c12a839f0a223a242c186b114ea4a3c6e390df04a60a640388e4f263501c66e3829921be4a3c633802f015a01c40ae863f2306431c662406f869201bc6af4353a6aa467a037c34900de395209fce31137e07a40f18c6280df053c13d83e10b1215e42c1839f00de51c41a48255038e29dc1b7837106a64c6c63384eb0f062dbc6fb8199030215940188da10386368c2478c3f0776197c81b813f09cd159666b82a708223f946ea859e89d712d4840859127a612843cb841119aa2fbc65f435386924c6c0a7827b073e3fb41b78a7707c216242bc858300de51c41a481c706a62dbc3c18e311d9e12d47ee90810b224f4c007941b24ad0d4e2c1825506a61e0c6388e311046021c41d43538b1215e42c1947104aa094c7ed8353207e37dc234819901fe15b42738d37196603dc84f44e789ce24021a9cfdb0b1215e425a829b06a62cf2037c14f005e09542bc8589044a02b40558b6f00de13aa103c23d212e097c3a38207280a0812288d37b073d13ae124825e89cf139c16a88bf0fce22e44628ce31065139e42e87df1056218c7c2885686a73f6c3ec825e8693053c0e38353069216ac2d681c32102003c13d905f0b9a173c3b8941723b211a46694353829e071ca388a951fba1b54840800f06a6417c2e6877119610d4e34885e509ce446c7a28c66869317e413dc587029f071c1a4814f0aca09ec1a984eb1abe395470884b505364a3c1cf89ad0f060dbc2178511203a4d9a288c5a7232a4b6425082630ff6210c3ce8e01062a2342275c35304f6053c0e38e2b0b5613ac92d85cf251e445c33490c71e1113ae1a986d5038e16ac75d84eb25ce47648bb826889d751c40a7856504f64ab471583531fba002c6c381c70daa16ac75d85110b9a17ec34a842d1c8e4df49e486d7212639f4134917709d514460a7856506a6071c2d5941724da14426c3d4351d361a546c350c786460c244694bff97fe07a464b4ebba1020d4e13d85f906a640141a981c7218e0a9c139827b0bf215941a482b91abe395487b8e63073e3a247278ebb07f1393e8c182dd1c9e3312863c35304f617e40e3922b14ee0a6464482c1057e0e7c32b817f009237dca22435384f617e42b28349038e1e0c9898353054e4b4466b90c71fca167c831909319c14b462fc91951abe3954a46839e86a709ec1a483530aca17e49898783038e00c40e18daf25a24d9e8638c10a5a312442fc863f06a240dc81a817f2373106c72a43538692159413d85f926261e0c0e386b124560a9c1cf8c891e1a3f941a9909725390d4e3588353218e46e294ec35102fa3902915c27b0bf2071c14c89aca12f08f484b51b99f3a30644794eef916a0b544794e7b8ce2) (ReplayFast.packedGroup 6 0x29061cf83f907ae0dac73d427ba6ca09ea07ec287050a03f472049e3927629049f289e2990f1a3422b8c86a3630dac6bb50659a9a36049d081668ba7125c2e9910a80e341949288559236201c2320c1c904de19028d8c01303bd0c060d483009f87195c7e151a3872e0f7251ad4031469467e14382810509464e1cf83df0701458674282668ac719f42b148eb806223aa868d0d1082d454e1b784169313262445651379256210419288e0a083150c2a2888a949f04dc0404a45801a0ef24aaca4512aa293a81ec00f207a125c8205123946e3cbc555405f801e017a141c339050542160208399210940a60d58160951b002c738453d820e14f48864a83a3be35fa4ccc64b1d69259e0d4923c86272a0c4cc831312cd258e4b1831122c1257e546895e9f1f041c7c74fcd8806335a7dac67d0ad13da600681c49e03375c475938b022135d67b48b9a80f706ac0b38e3f00f5292e240911b0a65290e88691fc934f0274052801e900f072413789a681bb35d406e880692a3290c525830b12a10426780810901e20b1a6bfc18903020582544c3d9073d0bee15882b305f646d40cb49839f6a2a248a9898295130cac1888a88949319f426e8d7f0bc52626891913693032b74195898091a74aa4183831f11a51f1e3e38fcd149240a23e3ca490f8e3f324afc9890626257a40dc2fd030e206a546c32b06222a328c2c0c525f12576183895c952f095c17740f981f23d6a4bdca97063a25ea24cc65709313e9e7d382eca3030cdc12593728227044c83250158c6e40526c3cb851b0d45c62559466a2670cec12182b5221b056c0aa81969bb743746ed8dc0a18b00348624b1387220e1458950ff9b8244d286ac0810a79433e0338f6aa18f238c4968325108542ce9d69134a1430db41ec83d1268d425e819826685f7065c17d8288a1274c5c89a508d829e099a549d2b904cd06369ba818c94ff09241334a47948e29fc18f8307152526564ca91849fcb195c7f250879b82395244dc89b115e0c3444e4a47948e29422cdd0630b3e0bfc17e859b219d420626e8566a0c313746f65033829e0fe27f2c65f0cce3cca6edc59f20c6376a7eac08901a93afe2a18fd4932b3afc2b34963932a0c4c4b14fc38cbe199c3358f32935f26bc1434fa384ae018a7c2c14f0d6235da7a2d3211fc93b3ea2b93a69ac30f0c1e38d609ab30b7442145ad824a17642d68f969a1b185c8e94d099a1a149261ecd591879303e86a8d08851f144c17c828f1eb529ee0f281e9181d1156308845492db4f8c53d896c944f3b3c5134efb8782322a410c821010e261a64cc5e119313b3e7678ab1065a25ca767c3230642265275dc1a326213a3612f8579049139fe1d784609cfb37ec31c4e4f842229b240dd03105fa062496d40a7801e029a406c80d1035355e7278d57106d393e190936c9c634cf43f24ddf8b2a1cd26e1c37906f612548194d4387220e3c5fe44eb89d6211a49fd355127d20366a1880c935326a43ef4daf886224026cecde91539361e1ea81969aaf0c8c4224d53918e0b444584d39a43a117a609cc4703ca304a698c3d101fd34be0af8ef494b3515452c4d2593722fca686cdc306b533e60c793e6954b22a455288de98e731cc1e38d3899c7215445082db1201318e7c6906323613056720906327e92cf60189206954b0b644924a9d9a6234e254ac19b0fed29e60d1819f0fb921364268e8d1aad1ece2c187b2945323dc6c78888934b23f42178900920b4a6c55247b38b0e1ecc037824f134a51b44829134934b1a449568e2b1b724faa482c7b30b0e01bc1cf88bb849e29d2403cff91ae91ece40387b30d22161c2fd85cd255a38ac6dc806f04b2093c12a89a507d60f94723944d08461fcc44688db11763e8c48249a584b25182403c7b30b0e01bc12c824f0aba28a42c3946b100e0fac42948078d22161c2fd85cd04aa421c428839f07c251dc1ae88630f5219ec40389a513aa46048878d8e8f67161c2ae87b307d629e41f5806f04b2093c3c1940b248644ca53cd46b10a628a65148cb5232630023d9c7b300de09641278cf90f0528a6037946b043e08ac70e8c15027e35047168c2a8f6701bc12c85872636460c11587b32351276e052809d1e052746a08885093971cd440449c19ca6100a4dec591242d26a63f582dd0ff525dea0088d8815325dc054484d909a355a4d3c1050c8125de03a82010a2d15962b289bd13520b644e54809913250344d3479d885e22a236ad061274a239418588d2820345c44bb406f80de040436a86930f3a276a3ecc0311b5d1b564048a28820351c44e887d90daa040403789c104d229e434992591c5617ec1f393ed0b9a3764697886e94f32744514c10121f9283626f8a2893a301bc1f691b70fb301bc36a83eb04aa040494989c10fb249649f68c27071e21ba3ecc10100de0fac87e46d580de1b543498101101227042c3941904d21f641f3912901d2274450693ed21fe3dc4859886e941b31c443849d18d2651c46db83bb076e1b5c009844128691b56404927e82031b5403781010d2627444edc5f90252160c13491290c6e14e24e8c06f0daa1e76255857d025209a41f694190a6d1b56080806f0d2627442fd85cd0b964ab42fc8fc324b2202436a8fdd1ea64f2414d81290016003c667825f06fe4e3c3ce93b314f2391c69249d791ca))) (q (q (ReplayFast.packedGroup 6 0x95c6cf4c059056213c18a884681bb057c06e4bf18582165425045118a1a14425f5d3cd10a92b568e7936083e714040f949bd96a226f24e5c9cb275527de9cc910093e3009484a8f2693c723f40d288d6934337f4797496180c601ba4adc4c5072e49e24a4c0fb2429251e22c8fa487eb09541fa494581d20ff211ed1ff1e89081e11e82071ea1089e1138ee1141a0954038403b80760332038c2b7128a08b4038858304d20b9480a8bb692770e4449d49458b060ff24a0cf0707f901c6116858300e124ee1c28c3880e301c497682e504f501c61fe853924060fdc97682df04c6321c0388a0d1f09200677a8d2f1f49132e056880107f905260cd808902910c266b9852312b50ad615a80e906121174856893b0926269222ec3e707da0a4c8594309856a03a4856813b222a35fc0d382ed069e0c2422e89b50c724ffc32f91b888bb42b4823816886130ad40748d7f0612069c1768251127a0d3c856813b1d2a05a412a83ed08ba132c87e896106a50c2614982b50146095c17690ad222a35fc0b4824d04aa06f410f8309136a117449d89e314ea0f741cf83f292772b5470383e319110c2615a825705da44241f383ed21650ad65f8893b05be097c14989a117e20ad44da893b01d202fc4f882df227618fc12a80ed13ee25044a483e317d60fa44a2830925c2251a5f5cdb708864b7436b494984aa0fcc5f5894907d12fae1e8913092830b7c4fb8941137e081c86e8ffc97734f146a849f79c9639cc3078187040e4f1c31c49a197e227c486c493b856a18fc4f882ed0d1e4ee215ac9f117e20a4c15a82df04a203a486c931b177224ec9df8beb1fb648742328cd892c327dc5f58adb277d0ad65f8829313e20bb407480df01da357c1f182b521ba39521dfc21514a50ad612f82550d3a0bb415a89a1032e0efc4b049f1835e27c434d80df180a26d464393ff19ad301607483ed17e209546028adb10a645f466e4c05980a44e46a18217181530161f690fc93e30fb40d782ed01be27c44da868d190e4ffc87f49f197e20bb41f683e704aa0a4c4f88c4121ba4f046024c41a3e230124f8c9f115b6330a5f8c293049a2fc41f6927518774c5c72a4bf184ae0934149909305d92ace24783ba94fb195c95b4943928622a205ec1a702ce041408380bc93c739bc163496188d203fc4d2495b8a422aca4a1c1a5113924f688a8f5d222a2ea249dc2551f2609548834309928624ec4b0830912dd24ee18a832114f9176e49d895b127a278a2cbcbf1078e307a208c411099a165c2ed405780ae1392618c4f9283212ac2b7942923b64032607c4751e9d2b5e7c58d38817b02f48864ad5827604d46be8c3b09364f6a4f8c9f1127e29ee307868d0c7125762fc92b30b712546982862d16a1252e4a8894b063a257252ac0351845285e56b84dd15a9112e15589b286f701f422591b486f30dec748837892f725ec52a4a0d8966463a4fac07d0775112e22583bc928728044a1830b13e927de5f589f68f8329ec62081e319ed122624684888ca7194c3e049f7a7864d6c10a8c0e8ca7194c10889f6934309149c0494ba29625aa434c65d1ec10fbe4a5886907dd267e4d08a17133e2832221c44327e927be6a58c3103ce33ca4f3d0cd1ac23bea49ec9ef062224f24abca5113ce0c844ab4ce59db209240a7912c87d30fa46a34c1799ca305a649cc9314930f1c6b645c18b8229224adc95b13c537562f484f8934326844cf899c8437148c10d4ce9a542375c0aa818498bb3754159921c97eb444480e88de888f111c1dc4beb97de2fac1088c5c97d7343c67481e71839294e5fa8c7e929f00945f5416b9ee205aa434ca53129d09b61368868a03b068c3f54f6386463c42141c283266d39461f58538856f0adc8364df58b0631861168538856f160c15b822d05ca09a25facbf503ce3182053c0a721f10ade15b822d25d90ade72892070c6e2edc116858304c60cdc6fa82eb09620fe4829939f056e053a6face51240e18dc5db822d0b0637d4258826305be169c7b1933526de40ca7b1c22d240539461168583203a481a6fac3371bea3942760cf63106d2bd6236847108e62bd2069c0d31d81155e00891db0aad496e2d29300a4af19d430f41d783ae3e7a928cd81083543be6e090ee9fcf4e447f384548997076c265861b281148ae18688cca44b14ac9ac50f3a1e6237a903c58304f5040e1248103257147862be934ea2a735fc5274ff186763fc2631cdb718c530566db8c149d5f1a0c75745d58baa454a8efc69320e9096e19b825aa3a719ec8f051c3814650f28dbc11f253d0efe03e83be822f1a0c08b4723867e1c8a8ccc5952691442605193fa880312442004fbf9f7e4d4a7f8c68b267d01d603a8ff0a1ab1a249e5428fa23a0a3a6adc27726ea0b1471b8d5a9ad332e46b481e5194139ee0c3818f21a939167a1816692b70c9c49d830f12b50a161439463050925b60d5923c928325b44a04e4199f20b0a13dc22d0fb209ea038d04d00e1290628591091e2509ee116853904f6321c34692032652390419b84b31c8a2f6c007909f19ad09ee116948b04f641b490193290a7212cc8cc8dfb04d20cdc34782df1481105620a8196851f0a3c338427ba0da08b4901853926520a9c2598e45001e09a48298bdb240614e419b868f253a0d447ad818104f6098a720c22d04d1) (ReplayFast.packedGroup 6 0x4cb468f404b80ba30841128c6d14fe348406e804b07510f2e02e8c21044a31b453f8d2101ba00cc01b80351a2e33ac1d4c6b109a2371c1c083cb075109fe0de81bb03f209fc96243a99db20e0c9558d19075243021cdc383071213d42628d1680bb03ac02e8d1f044a31b453f8d21078e03746898e6119d612f40f285e1177d01761128c6d14fe348468a821700ba0f1c85384af0736345c254802520762e763948b7f812a087c67f405d84aa157453f8d21044a31b41e380dd1a2601742578d1f004a39840318ceb0706079494c405d8b0e037401581c304b209542fc802b01ba344c02e8e611cbe1e0a112c0e90456037415382251a3529fe11680dd0d7f1f6415340dd8d7e41b453f8c21072234846548e151a3e129435f8a7f1842008c06e8e0f0e52367c83f8d15041e087c636809519fd03765ce83c718da037468d4b7b8466079c8334a7f8d7e03ac5d28ca881c3038499349db87060e1c7dd8d168d7f0a7c654409580ce364c35f87751c6a025418c9238929f181418c8ea490d30d6c707894e8b1f009462d43ffa892006484f413590d2056c09a822d009a3c1c2c780a3014a02744ed93f907fe18cc7aa8d5f14fe199c3358d7294ff01349fc8f5508023d221ffcf3b21da30fc53f83ff134a3d546ce4a7f803e01041b887b307f9276e4ed865710d208b479d858f02b637c48de815f1961276e0268f07256639522c7c15b045a0134783858f1e764acc63989a48b1f21a40ad813525b208b40268f070c5a163c95985a90b464ab49c285cd0b96467c9c986691f164ed43d488a90cd20c1c466458f90d218cc22d815b026a08b47838e55134a31c48b6858f1e9121a60ad813525b208b40268f070c7e2514a219493230626944348c71276a374c1838f3d0f522332434c15f197114be9138e5488374314732415b82b604d496c880888230f441cf436d93b63604162415b809a4ad409a8155a5b24eaa09ad2d9045a0134783936906da04d46328782826b0db4026822d26d23c1c632804d045a4da478389a50836056c0aa836d054e18cc22d804d045a4da4783852f255e006409a822b18e242b46af94491cb210441cf452f82aa32c220dc15504563d721b6c15b08b6167c14d822d128a055402693691e0e395420d8285a5de44520adc155045605a20aac22d25b23c1c083810502aa4624434815b01460274403815902a62dec3d98a7e82b708b40aa863f053a3cec6c082c3009a4da496c8783045a31cc78389a482ab013411693691e0e116c142849b02aa09541b64155820e0414297801f1e0e013411692d926d2056c6af828502aa116c305848f092a0a9410f91031cfa145c6bd83b907c6425a297cf07009a08b496c9369020e0a1424d90350c16125410082a50532440c4a2851707660fe4126910b0f0634da142c45b009a08b49b48f07050a0954297836d8f66018c52683990cd6114a142c04d045a4da47838d5f050a03ac1cc836d272e29321b6c04d045a4da47838e54850b3c1c026822d25b24da40af8d5f02aa04140838b7f07f20e7c85083d106da007c0fc828496ff057c22d804d045a4da496c8f0707c609341db8285873e29d472a89a514ee1e0c638422fa2220d2a026c04d045e01345bf8587014602941428ba71e0e057c8c48de71bd212b47338c0f05464b6453fc3f9230a29fa6f4c105181d2dfe2c3804d01460a145d38f0716fe379e2f2868907fa0fe48e791f50ce12dfe2c3804d014602941428ba7095a027492484f9220213cc73384e725a60e747248165030206a453fc22114fd251632b92e4850b379c0268587050a2b549248de90b0e0a1456a8475009a028c6f38f0707f20e5c6bb82670d1e18e432f8452850b01342c38f07128901362578587009a03ac75e822d1f223c9c031404d8b0e0a147b0804c850b3bec2c38e7100160034007828516fe3d862628d9a850b3d74a0d92af05093d760c593fc850b161c60785ef25b2168c2f281690c5a18cc88a86711b6238dc0088ee50a1e127c1428dd696ff3d743448b7f0cbe199c33585cb244a18e25bfcd7f28363c1c34485f7045a2dfc88193612892473c1ee83f29ebb4454a0d85871e0e13cc23a84c308123d72026cefb222a506c2c38f07037601342cf829312ce13cc2618f5d883e39524b3c22d199d01362c3804d1cce131c116936a809b05a488a8d7f0b0e3c1c02689671e8648f485681831e8a0a9c1168f5d1f4e13ca7aecf2707f93d16319862d0b5636c42794efb8b0e39d470a822d1df6333c27c4a93843e2a4a793d1cf26c53bee2c38e1d1cea385477d822d08b63c1c1cb8ccf09e611d426184529df708b431f44e78c6618b42c884e69d23093c7724e4b8e8a3f32724c189026a4b6a703cc711349375e4e58cb09ae7122425a93569adb33946bb4d4b8c7e18f424484b51bf52b9e238846f15cd351e95c826284cb38dc13247798ef21baa105c0f1269508161058205092a143c19e85f0954340aca0a4a079c92359a4b9ca07154202344b949af81d601ba17dc2fb135d1ace248848d0d65350e31b93dc981703ac0158fba96f3061c0d4833716f2058407091c696f3061c0d4833718162de269cd1f300dd049e6dc812699ef105c9cb867119e710f49ff43f584aa018a1f9c3f507e533761d186c50e863b1a620d1970e3e1b343a490bf01ad30e628492c69817)) (q (ReplayFast.packedGroup 6 0x19dc56e41f3833606743f541d18c56155a0e7c0d90d9e4c2a073c2e504cd038671592ad0a2d000e7f5843b09364a1c20480e701f500060e8800319c212a40008c0d040e32840e78de319be07cc0708cb8839f000c6708c5b039e085c66241cf8006338462d83c710e20004606839100063384254820f043e08ac0e78ca6840f0004606839100063384254817b194e081c107822b039f073c62d420782f6329c000806f01c2000c6708001181a0e442548c5b042a073a0e8c02300023032017c02f01d208ac9a841cf83a233120bdc21f040d01ae235806b0c0205ea0abc393094e073a001c157000208b40378293000230340018cdf17361cb43618023059241b46da8071044e033c1c64003800208b40018b7704110e367278ca6852712cc1168003078614dc2848cd084134e74282806e83e70e5482c86b721c5073e85c80071ed5000e0e78ca703e6316c115800283e7160c6708001181a1574716839303e5000e2c18ce1039e329c28084a90002303401182550aba378c0178cdf00060e4c67241cf800230342c38cdf0726160c67084a90046073c2ae821f040e3284372929904660f1c25c8c5a839f07cc2c18ce1000230342ae81e903ce12946508209117633241c681ce841332e42c18ce1000230342ae8207194e0e4c71680e118b507ce2c38cde807f12cc29b4001a176337c5bb802b191a338400080eb007e43d41318269091e12441198eb107060e643dc8cc918b640ec39287271b4a1a8435290a5194e3a3c1038ca10f32408c2068cd719720d349bb403fa176337c0158c8d19c21294107821f045633146538c5b03e600fc0e8c58f078e07420f9c22b18b6087c6538cc5041e42ec66f802b191a338425283991992163c1e38091207500fe0158dc50082332485d838719bd000685d8cdf0056323467084a50aba09541fa8383039e0004001c3c70782316c9a88cd0800300ac6468ce12176337c252855d07ea0e0c0e790f5091e000c6538207194212f401f8cb903ca4174271858f0ed612e46ca8233000100fe12a8e210412094c13040038056323467090bb19be12942ae83f50706073c6f78d1700061d8465c8db50526084c01f900b05e61dcc6d281f28ec3345c0158c8d19c242ec66f84a50aba0fd41c18761039e09541648cc50426402c3b98da50eda08cc12f869916de38ba68bc02b191a338485d8cdf094a15741fa83830a023396684821319891d862808c5b0b1e085468441cf841e087c1158ca718b6163c28083c71a11055e1188c5a81c300bc11580e926a233446f18cdf046233849278cc502ae15740708c0d07260f0427f8de319be08ac01181cf1a1208cc10984b9194d055e662802f045603a49a88cd11bc6337c1188ce104c608cc0ab8393039d055e11580e904d20d345bb8c0d1c5e471c0ab8cda839f0f048608725039e36946508207194e084c3b041cf8e4a365401184bd006a079c94c855d23f6073a351c0370d463f2a1eed0eb208a0f7432f921291a70dcc918489b91a6226a022ced9029e01146724d1582520ff2675ce870581029e11580a703260a7c1158ceb02a605648e3806e857f048415f4407880e0bf2689ce67249242aa67fc863125a0b544624ceb867a0cdc7eb4ca998da2dbc22686591a8d31b6746826898cb079c6d38f7c880f0ce40be8189027223aa0b5c16b080d090612090fa882b10543384a5594aa33b22cccf8f27ad0bee2cc82fa987f4ab49ca4c218a023744805433386660cbc4f64bbf91a20b7446345d384ee174a5d3c4af26612e8611981dc8baf172c2eb82ea8567195c1598282973b0e8c7638dfd1d6d2dfe41d88cb0616235a268c5ab09a127f654685310a5627f2546c5ab15aa4da253fc5ab17f1276e34491ae89a31344116945889a308b456a44cb9fca105a251c3c722490f2e14f80648737093403742cf845601ba06ec22d00dd01761c890e280b708b4265404b8b9e510a01fc04b01ba016c01f926700ca32a201fc05d007e345402586db1dc231b410b8d2080bb012c01f80dd28d2344a02dc03f0096016c0868d1e80b7012c01f8def01ba1ecc06e8d13009600fc6f78c2103d20e4c25386db1dc209a46368d21019e0f1c02d403f807e08ac636403f9a2a0174610803f019e012c75e8d1f0056083c8358ec91a42128c1e3802513b60b3a0e8c35b01230254394403f809601746108ebd1a3e00ac10780dd1a2607440f2906b19d634848fb803f043e0f1c1198dc519fe0e0c04841d1809601746108ebd1a3e00ac8358ec91a42128c1e38025073637140e880410e4e2e8468b439b8096009402e8c2120d634841e38ec90946083c68a8383059f2e741ad41d18d4a1b9c0258ebd1a3e00ac06e8d131b8a00fc0208ceb1a2e0e1c0e882cf1f91017602e83c70735017610f805c873708b46904225951a3b9202eccff0042083c68a822d1a4212a404a872917360d6c68f84af0b0e0e6a025c04b1a2e0f2c02e8c2114fe34841128c6d078e037468984d11a3e12940f4838d00b11346257804b1a2e0894636805d1842008453f8d21078e12a41c48e0f0e5232a49078d15041e2dfa025c04b09a10ea625794668097017461080dd1a26012c6758a7f1a42089463683c7075206f45d3873b898a1cea5d3c05d18420374689804b19d629fc690822518da0f1c1cb83a889a3017406e806e8753) (ReplayFast.packedGroup 6 0x2f841078b8d00bf03ac280826f097a0f1c01281b506720cec19e833704ce15742928c210a0a1dcc2c58383070e369402f8fbb02c1060e04b818317ca2c7c5f0818b878e009413781c90cde065419b88b50aba4a320c1c20f019e2c7c5f2826f078e2f840abc1e702ad05861458bab1e622e4a04bca13141e378ca38821f045a083c012826f039219bc0ca865d067619ac19b85871f8e4a3406781910bee387480c81611a0613145898e47173e50ac5d18b81012e2e420b0c18303160584332833b066e0fb450b880917ae4d8c8bb8b38942f0ce419b8b9f28562dfa0c8c66f032a09bc0e483370b0e4a34a38822d03221d1c80184f91cc650ac9924a1386760cdc5084a0f9bc60cec19b8b311ee62cb45078a11853e0b9a507d471043e2ca4179826f06720cec59782ab1366078c5814a0d8a0214124efcff72511273e316863316a914d62638534939336c42fd49c7853e04324e2c29f164a003c844466d9c2a2dc466c8587000212bc14f85ef0cd9268e47380530fdd19b674c866d2492139a4d0c4c502a1084e109821718d524f6257873a91870fac23a48bb8456409a45ac39303ce4a6243ac41d1ca9206e8a78cd68fb306a40b047b9843e09a23d6c19d20411eae01580411b991db609e881a8ecf12cc11683ff8a124142150c43b22da0ffa14fc2a1053e00023a3c4af168d1c360178cbc8e1309841038062885703ac710437f806a079c01183931692148485c437d8a3226fc10982171895094619a8fdf1bd506b6195882c817302e412b810d01be02e43b0834f040e0f8c075825104ae06b412a8337073e29d40df81c1001612347cd838105f64a9486e876b05d502e610383ed04aa10ac49180eb04ae0df405c867d08560dfc10383e307da094442e88fd121222449ec85212355194e0f69062885710bc05cc37f040e0f8c1f68251035a09543b38901112a2434492892910c2148405c868314e2230c3a382df06a223443d5892c87170ad43bd437f840e0fb412b876721b10df616f806e856b380c38487ac840f0e2c103926d06fa194c2158251040e0ad417182c901d2095c0868ee11ea2474499c81bf03820034247870d056a03a4075825104ae0954477888711d223c443788b50d0602e40e58a7106fe2fbc60b8ce68e1b095432d83bb18a22afc55b8a3914e64afc55c80b91bd61c347d0465390a60df621582b501d6095c08681bf0382002c246837d187910ae12b8b6487171d9c103c2b501d203ac93f8875040e1db445d893d134210ac48085210ace194c1c5890c8ca72ff43dc8652885721d415a8207117624f44d0854504a219243bf87850ef61c2c3a48e030f5a1f6447b8a29116e10ac796835d11f207b40f78f970b36232a1c5c7850e920e2c6c749a184a20d64444493d84ae43f2469c31722d522ee42a87d986b2081a3b6c20704aa0d644e7420790a6081c12a917c889f03ac1dfc2c900dd081e43a80e901d649fc15a825104ae081c2278ab7141e271451c8ac11d6e0efc3bd444f821614841d08a19142226744ef89a11d6d081e10380e924fe095c473886f04ae023464b87d918ad081e473876d040e10e67838838840f20e443a820704aa095c07480df0eda2b6c29c869b24fe0ad412881ad089e22ec49e85430ad21e143a48439147a13744d144398872251c469493d959613744e348d3942e272245dc3370ace34f43c287491eae22ec5088a1313bd22ee6a88c970422343c6cf893c90eb09544788255086224a23dccc330a36084460d43bf9c060efa3b6c2b507e50efe7568f2d03920dfe10983be856b0dfc1f3846304ae03ac03782b505ca0d3c2e6876b821a2d942f942b5a4fe095c075806f069e09543b5853907ce037c12881ad066e32243b68b651b3e0ad23b6c2eb1ee24c5c1eb82fa8ed71dac1f38d5e8ed706b41a8825705ca3b840d683510d1e0dfc1f380df066e1dac2f391f50b52096c2f893ff11a6118a3b5c1ad06a20b943478257128a04342f9476785ca49b2329c4df0a4231121bfc3e704ae444c075825700de1d9c07483370ca649fc5b28d9f27660ad41bf476784ae0f9c12a85390d1e0cdc90193290966128488d84270ca6357a213ce8b0b9a109a329c25701d203ac128926d05ca0dfc7a8810d0ca51d86075825700dd0dfe0d6834f01be0cdc1eb82fb04a229d412b8b65021a06fc0e0800b091a0dfc95290dd0ce250541754755851a0192324c67d1e15190e32186488dcf12846fd911b0c7901e603c9185077503ce07990f882170f04085420ba5623704143410b8a32042c6b08c8a821735746668bc3005a057c08580f381e6082c7fc447b81d211ea287c15f1b4234ba224c18b0891100624d84008483143c120405d80460172372c0cb1ad9086e196821a8567199c15945c596ca34e2021c04324e1056e164815a876303141d8413d827a4a9a223c19f152901f603e84468a370954506448b9d3a1d5c7018e2717a21d743c086831f6e16ec71a8d930a3615142b584a50f2206d425e86f10dce02d47518f7d066a11b43af87670b8a122a08bc1a3022d02a605480ac8d6f12b4a394601a4aa36aa2c7c4ad233114162548d0889c70ce49ef444982fa112225cc33f1ded0f3612c9180871b355c43a4293845a3942113c2e12485082622c92fc829302dc09783a302921b443a1874f079a192c3aa42078cfa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x303c3458524952b161c2f784f889a73cec26986e694e72fdc14142a1905a06740cd880a8447160c1fb8223211a096468a405f80be0a824e4c05f13911b9e02f86e68007017c001441580be1052536c05f28a1166602f8598949b017c61f4a4b80be35ca521c05f19e5139e02f84e6947b017c6a14a3980be3d12265c05f0995144602f8510937b017c4de40bd80be02f217dc05f05f5252602f8948943b017c61848eb80be23aa4a8c05f12a1285e02f8ce8813f017c04f4a1380be3752147c05f051d14f602f853c941f017c5214a0d80be292a2d6c05f0b59282602f910c93c3017c78040f980be03e24e0c05f1b0d26fe02f8aa69367017c4e0496580be4d7235bc05f0d6d256e02f938e8513017c144495380be293249cc05f12a5244e02f9432916b017c9bb48a580be2822434c05f2859143602f850c9043017ca0f479980be4dca3cbc05f28411de602f94348eeb017c9ff457180be15c23b9c05f1e651cb602f93d28e4f017c9c646f380be1bca386c05f198d078602f81e08dd7017c9b846e980be4e2221fc05f087d14ee02f853a830b017c0c246e380be3d62368c05f23891b0e02f91908b03017c2c0457580be15d2360c05f22351ae602f90d28d67017c84f46a780be3d6a34fc05f12c9164602f85908ce3017c6ec466f80be36c2335c05f0dd103ee02f80fa8ccb017c5ad465d80be1e5a2f4c05f0bd117c602f85f08b87017c702458b80be2d422b0c05f1149157e02f8670832f017c0cb442388c6108c489450180be4de227fc1392451133e80392168977017c7b3446ba3a20a7c6fb440d80be278472943aba526267ca348c26870b0c4401a437d81fa39ca1b3c1d504bd0d960d08543016e31046e4433999ea078c61a41d7899e075a19bc50b225503ce02f80f284fb0c34465423b80ca12ea11ac19d11ad073602f81a9014a38120dac5a70b5e12820a5d24123d104660a3806501df16d400040d1801e09f4a03406b804a2832034c3d11b85017614f86b30389016614f82a680730e141c88c2c806b00d460184bb1cc200d460190bb006a300c01584bb198200e41c18387067100e66608035180600e4627822b23e6331201ccc9f097600d4601802b239a32ec01c84bd00b206d419b8cc30952009402e903b09fe01a439286e30d3e1a846d4858b01de0d9c8fc840d24a632fa02ec337198612a402c802506b61ca43ba872d0d861c946ca86a1193e12f401a8c0316ae2d6401c836706ca01ac10a805c80d732948d6821f20ae37bc0f28db480bb369401284bd095214046e790a50dd629b423592352472157c2b082350336170c08c806a80b30cdc66183c1078e199201ac391066e330c254837d189e0f1c70787290eea1cb436187251b5201740118035197a13fc03490491fa20eac4f880d1025e052c368874f1d4d00d619b8cc309520df462783c71c1e1ca43ba872d0d861c943508da500ba008c1d08035193e05ec65290a51b9e29b491c8233016a15142a3867714ea08ec65d8e0320863f8201ac337198612a41be8c4f078e383c39487750e4a1a846d2805d16ae2d640da865d198200d40f18cab138e0a7c10f8e71194a002c28090a51b9e38d491c895b039a1514302867719761b8c6d685c30f3100d601a8337198612a41be8c4f078e016232ec337198612a41be8c4f078e383c39386a50e4a36540f384bd20223df471c8cab0552177414f82ea86fb08ac0278183830601ba02ec337198601740bd837d06ff2d34000405d993e01741bf865d19810dfe0118337198612a41bf88b501160f04332c70d189d1976107804f138e01ba02ec337198612a42ae85211c1e1c943968d950d72197402e8caa8cbb00d410784bb138e33045bd82628a4b017c49c44bb84aa03ac6018525066e330c25484bb041e033c115821f189e32941e390ce8beb344c3c144bb89760cdc66180e9078e313a25dc337198612a412a80cf01d603a46018c4f0a4a21a43928da50bea32ac10989c70466330485284bb194a05ec64f45f584aa03ac601852501d2313c05c8337198612a406785f51ed626fc0bd8c9f006a078c25145f584aa033c19b8cc3000e019c2518ca503c61f4c64f452587060e4c1c48cc1075232ea282d16d07a6115c1f9444b80be15ec618433d89660ffa19bc33720d2300a19dc82114390ce67dd8cba866f013c155c22d03e601ba145c2451dc9084e12f80b904c508461098d110422326a137c8af064a20c20f9c29f1dc106562bc9178832312f4632418b87da11a20c1c29f0db505860d482e682af07cc7604097895208543bc900a80bf017c116947080af00d401184a7097a0e4c02b405fa8e2025c13781b5041e058402f8157175e2f7458b84a9004600d4115821f20322cfc95e8b89172e019c3608095028e1a9c5b580ef00620a94088415780be058480c8a13043e08ac0c1821f0456083c137819505160644586818b019e055a0c8c26f265a2c24587819116150a2e1378b19265a2e8a0cad42b078e2ec40ca8b8a80bf058404b8e1d20321b6402f419597320646179819080bf2dac115802b043e083c25381831696065402f8bb0832b2d3c1798b53032309bc19c833b03ca112a0c1c26f06720cec5988b2d16522cbc15582f303ca26ca0b0c16104562d0a0b0c21f012e493c0c18161032217d48018ba283230cdc13041618056) (ReplayFast.packedGroup 6 0x14006848909ee0f441ef8f9715d20f1c5e944f788860eec6db8f24891300cc817847308e212246e08ac4891300cc817846f08e211b41e88f97159e2b4422c806482d700cc6c2909100d211bc238816b09123eb435a84f7159d12262bd803282d700cc6c29091262a003414e8595091239342ec86bd0a0e00cc6c29091262a003414e84890d7a05ac82784ff08e611b457146bd806636142ca9091091243dc72644ff83ba0f1c5ec448988de11c42368fad0d6a0f441ef86bc80d301a40199091053a16546c293150016003401484890b9e13fc2dc860f0d124e1428683d3077513fe01984b1095a2f7c1c98b1a89130e0c14e85951e8e3d3c24484b124f23062034c383006601a40ee83c709fd1af67cb8afc8d6b11cc23784711b822bca27fc0332122361427f857b8af6003498a457b853a16546c28e4d0bb204942bd83d1083915ee1f985078776513c28644ff88e611bc7d68ae715c213de1e88f9680d30e0c14e85951b0a40bc002802909ee24ec6e0806889ef4c147a7850512a10e9e00383a6899f15ec8c6448b8cde13da242c63718c1104e239847107da0f7c4c58adf011220920b1c459027606ac0b143bf854a00c42418a6c86771934239846f02ea05c4323846d158e2b2422c8457156e25f456680891dda2074192825715310cc6256873a83bb07745998b23006611cc2368b3b166e3d042c98fc5082640b459a8331204a01945a08a0908b20efa198cb23054a00ca0eecb2300660cc4399873916762cdc2c9902d166a07749028b41165612c431b9013204a142c7d782a323c10cc6591833b06622c9c83b8b04877f0f041ec8ae2877b00cc25885831fc50da6258857b073a457c1b443a5a50212042af43698af6133c3e1815f8a0e162a079c15f01e50d86238846d15d10cee239847106d105e64a98e5a814f11cc236825502f20f841f58ae30116209a02dc693261d00ce0198be7014e0cec02d8b44867b18648b1405b8b06016a19dc33b179600cc5f3822d00660cf45f3433b86762c84053803317ce0f0c09887371b52160c398872506622e6c5de917117c50cee0538eb082f311cc23683eb07c208b451040a780662f9c259846d045a160c11883ff168a029c1ef83e318c205e458e833b00662f9c259822d07fe2f2c11883c3168905e6328846f02e205e4323846d15d6288c4148e4315fd029e0198be704622d14259822d07fe160c239846f014e0a4c7838361143e2b84046898c86c300cc5f3822d0b0612cc1ff8231168a029c6438292814f11cc237846d15ee28845718539011a2c744c7403386c200cc0538bcb005e2d1401283390e520f1c2548fed171e085404a8bb2814f0d84254917b168a03a4053436180660e0c49e8be306c20e4c59043618706302c019cbbd00660d841c38be286c32ef401990bb07122c8201bc025067100ce01b8b2100661a8439283a520762d12019c02b08e611c41b1836100662f8c1ce8dc4874b00dc59080e3014f029c000403788e611c401b83630e661ce41d28b4503ba00bc5e543a588e611c401b83630d421c940108339895240e2198c47308e200dc1c4836283bb0f041d241dba72648ec4d2413387d6018a033d0bb00cd027e1ce83fc80cf015403382c9089a097c04f87832756174c93782c90f0629dc72c928b057e135c198941c813f056c164844d00aa018c8ea85f91c5648ec2e7889913ae0fac5fa90f30cf211fc3ac84ff0f12354c3028623061a19a2047c4851201019e02a8267059206a41318df70caa195c933812925b200ac10f8f8d1c421b8c781813b19fe019c16a87e7116e230445f88bd116216ec4414067952224043fd8925112a247c245892880ab03ac0d3825501d201541df815b049a095c0338dab0dd2076c09b813b092a2f5c80b83bd14b9019e1df805504ae056c4eb824d00ce135412b89f917ae14742b3877b1c061e143af822d095e0ce404783ed21e6387c0b78341116637ac442408f84ae27e428e8e4713423fca033c3bf00aa095c4fc815b13ae08b4608851d17ad015605c80e9034e272c1df824d045a01549e6822514ba019c0e2848d091e35f404f4067849a069c005803103ba39a488a8c69092a270202ac3bf139609340ad81a704aa0b240de8055174e277c73383ed030e490414c910880ab069c07483bf236606ec10f822d1396093453a815b041e033c0a38b0f234e29ac5ff8b13057209cc14c8197247a04ec0198133188a343c0108067011e1af435a8c1900a904ce12a924d09ba137ca0583e307da25dc0998e7916bd2c4e9758bbf162607a461a8c1f05e63072589cd511a3a343a587c2c924b20b241df815b0bf22c3670e910894bb08340f489e6939703a40d38255077e272c16484af14ba4eac9248d1303760a64732927293970efc0ad80e9059208b46088a6b093e29740c789ca94d7095492691a70a3a4b244964a5d893e1cd488a89e98532384a4e5c21f034e0b2424881bd096a272c9e7935f1f1a0a224a6c94d13d229742918a6a954f2ea414449f984aa238412a82d11181016e074805a8d3f2a9c2da43db8d3e26cc1ed83f70a9e27e48708404961737248878bc8961306848df4b038252099a49dc38f12752b760c2905495b716ac7a94acb8a3e3ad255fc0eb15730a7c037411f8b9a156470d836b1aee047c35c92308f5b1a043ca87ac954f)) (q (ReplayFast.packedGroup 6 0xa1c07e8019051d08a62f782ee841703ac1cf80ed01be0f8c0c286bb032d0806919806e83bb210c41b82d910610736256866f09e905d625a80050b2a0a6c2db4171858a04d41b3416186ea0dc41f94081845a1712039c5b7000b16a4002862b00e614a48ed858080e7001431586370b4616ac344807301ea1bac2af93f90b9626fc9068b1d237a3ca46694073800a16a40b8400581023cf43078005044201cc6e5911d0dd601ba002c6891be202047c5859f0b56168c1058f3d0c1e16a478381611b0a001480793850a9200a48fa824114de0fca0b0c0810b4604e430785a91e0e42b40b086eb23ea15241fc4161810204e485687d90d1216ac2d18f351e7a183c2d4813502ea4acca4291da8103020409a816100dd05d62f2866b04ca25420b0c5ab1f81033617381d50dad0206066862d010238740b440cd8d1237c406691bd0bde179c2d185a90b563c1c37591f51c6e15240b0826704c20b9c0d380df07e60a241cf8e870d8643ba066c5e70d1237c42d185a90b5605d417380cd23ea38dc2a4816184263c1c12b83f8819b168c3448df10bce1d142d585a902ea05841738f070abe17c431690b106e60ddc05c81dd15b6106c0668775039a49420eec25307f505d63a281251b7e370471b859f0abe3d941634007800e09420b5c00709f5057e00387648263001c36e4113800e1b7a07ac58b0a4903269a69406818b03d415940818b5208ac2d586ca805b197c12a8d79015a12345ea853b0bfa08a495c8249005a1f42038c4ad0b221282019c4ad098a406a003c007169a00ca034ce6d00d212542619017060a18ac2af40699cda12b48ee815f0941001e01980710102001c24180a700d22d8a053c43b250e2522038c06916ce001c0628457090201a40ee803302260f0c0988da90e4a416c0388b63095a161c21e89bd0cde457c2c380a70706340a062c1dd08de044c1e188fa814f01a40ee8b6116e612a48bd400788da23f4053800703ba11b404480c904aa03141f08359103d03260ee83c7010201a40648032822701a45b040a783ba11b40038987078e02040348033014e03262428b72814f001c2368473131e0f8405340c588e611b44c78ae30112209a053c35912fd02060348b6680e301a45b6400780d205a40408033000e18dc0628033000e0204034816b00e218dc8bb83fc80e318dc25882550afe15342be85710e5a01c4905400788da001c0648069014e0772003c06903ba11bc236800715d6029e1e38b72800f02041f08383028e0774328864d08e211b422d800706762ba45768aef06d6029c5e39295094e45ea053c1dd004a11cc23884a90672147c8bd872513e20e9c5da400788b602041f08383028e01a40ee802508e611c423683d1014e12a41e38339144a1c9410786a113e2001c1b18b5c814f01a45b9408180d20774239846f08da2bdc0408ae307e60f1c053845b16e607740ba8032814f0fcc239846d15c611bc57b813b00d2077427f9387014e0fe2040c46d08e601a40ee8ae307862d82034c1dd006611cc236806902260da41e183c7053a2f1c84c84b10c6e2e542348ad7175a0204547833705e62e0a040c11300d20da414e803303ba0f0c1e38bc70c6e411c2348361010205ac062c3e118c10206258808108aa0dcc1ee40818c6e12c47f385cd0b2610f47e78555018a162c151853d0abe417c434808104020c12064d209157903160c780c9018a0f6450d91cb0b690da6089846d11f90d861b0846f08da044c2398af700d20f8419d8aea86c311bc236811315a60d64575429d83ba0f0c5e0411380d200cc239846f02260f7c1f5833b053a2b8219dc1dd00660f0c1e38bc7090a2f02089c06903ba00cc08983c3078e2f1c5e08637175a0cec1c78391178a0da458a433b806618dc034926521322e5425881dd08e20cec1f292231f5e40545068db3170617341798a868227044c23783bd15750a767ab8360822711cc089829387ce23da089c11300660e44209845900ca0a8c14e8129243a0a4a209c0690ada2edc7ab8293a3fa2dfc7ba8b10822711bc47d406988de01a408984ff11f60a4c1decf5700660d861528064852701a408984ff08e611b457183d107a601a408984ff06c200cc23682931f8a11141d889a50b9a162c8768029082224ec55e429387a201a408984ff06c211bc23684170832197c0c384511235044e0198509060a12c408985931c9a3f1422287730a9205c61168bda822700cc284830500d2044c14983e102e10c1625886310afe14ca149c03300d2044c1e9829302d6142425883bd0c561dca0b5c47108da05ac56841138a1212c4089912a852700cc1f28171845a30e2034c03300d205c41ea83be82e301a4019902f03ba11bc238846d02e22ba457e816b078e0ebc56883e1252e2f4a0b8c06907a20f4c019902f03ba504c9188657147a2f4c1e389a480d301a42368473121101a60348033205e05c42098419031e0efa0b8c4132502110c1498483090205c4943916d08290a4e01981dd08e611b41f98ae3078e2f4c31b81758a12029c9114171888636dc940830503ba1934239817502e2191c241848108b2115c0c2870d05262f4c1e3898515162b9418c8eec88270774239846f08e22bcc57a8adf08b20d642098ac482d711c4236835915d101a60ee803308e211b46c2829d212201a40b5902f2132) (ReplayFast.packedGroup 6 0x239c1af88fd25ae071a1afc47d241107be1f588fd03b611f41f088f703de0b944d241ef84aa1fbc05b81db0d3209645b788711076094c0438ebb11123c1448181ed03de4a7446541db88de0b2421f835f03b511be1af88fd11ae377438f875f11ae0d7c47e868704aa1fbc0d0847e887f0d7c90488e686bf09543f788d703420d7c4808855234e408438f86cd08dd0d7e12a87ef11ae0fac47383e511ee11c42e685cf11f222dc1af843f10a911c612a83e511ee0fac238858711ae1fbc05b835b0fae11cc4819187114111ce05b81a11bf21f5c6c689030e3a3c1c1a1831d107511c62c382c924b22f5a237c3eb11ce3b6c1f288f688db150c05b8bcd1de6240c783883a88ab03ac1cd445191fe23dc46b8c8f11f911167898ee91482183c00c8a72887f02dc02982d11db63b2c36286451d5506161e883f308864a042418481030a1c3221ec1a111c1106e8d392f117ad0756246849503aa42aa20ccd53109d105e2d485568827447c4f040718aee01c2204c0eb1cb10ffe03281a714d90fee0d0838887bb173c139926f222e093429a8e2a878338ac1f9893b23be1a4c33840e59efe07dc07243bda2fe1a242d5865f098645721d3c40d081103ee87080fa874b160c1fb80e307f10e4e633909d00050e3e12a8212871319ec3d292f2870f305c5dc4381853e37ba155d2ad0f0509ee7378e4084732604456407381ee164c039411382261c0411c41d1845a04a41c0826303a209ec25885370a120aac6bb41d1845a098c09483810d1e07442858509285e3e120e8c22d04c61a3c1c384b103a10e1e2fc837786ee34541a88181045a12ac131855907fe468a1c0c0b907f10dde05c837702520fe21bbc2b707ed0da6044808b10590ba62b386cf1fa90ae624f8808813f0ae431b809f0b064ca47e98c871a6e397465c42b98c6e027c2fc8583135e09ea145ca611d2e299a04fc57d013d09fe0328002813f027c31a862f0cde133a0efc1d304fd01a603492830b463fa2078c37701e224540238e9081e30a2c07880471b7a131c0ef82bd05723eac15384c7008e077c092836903710a2e02391e9008e0a2c2568377008e0e042f582e887030af42af84c700e2144c2868377070208ac67c43818b2212b426382bd0abe37ec1bb837f837647921bbcdbd055d03c66de907701e201ba1bac3df074903c670e8dbd008e3b9412784af1cce131c0ef82bd0bee2e9c7d5824d01e200c400f904b1bc233e415c8125048a0e5c1fc83b1076612848378a7c86d3011c772828d1b7a09141b48cb906e70a3473a4369898e1adc34f4363851a0baa03bc75327ea0ee44f98077032d0d8646b8903261a23ea1adc9a310a90cde0328034859f186c33742c3a3de212a155c22d073201ba10bc22d135d07cea1c82ee839f19bc361839e813f027c0bdc0eb0555037611681f2813f038c116848501ba0adc2fc809f00dd038e1f682b707da08b40948a6881bb121413d409591561474457409190c6217c28e885480c33dc46e0843f0b3e4c5c0b693ac804b068c0e74003800632dc83480dc8007009400182cf189900960018c4d01c60d6c1158060800700940018c01217632d41b08336800732ac012804f0586000c65a84af0b0e13d42628cad07120242001c217078e009425483611736000c394899d012a079c0bd436187260e1c60087ab195905ee64e817b19450d6e1c1835b06fe31321adc025066f00ac0018fdd00010b0e1c193af012301bc001c20f045a08ac10f8cb71956313465184a900060f1c048400389520d6c1e383c1189a32bc659800319610ab60e587910c9e0ab215dc5e50a1a01c20b8cdc707021334675415ba592218a040c6870cf219fa025d0f310b900b616492d9005a020404c804b0aea173c404404b859200b4002808101324b64025880882ab0554a218337128905562be8bf881331ec42be8a7e81030204164815b135d020616492d902b609a2016c02d1e0e0b2422d852f06c100b60aa809906c20b2496c815b0102097c134868b0a9e157c304802d0c7e05d42d782c103aa1b9a016c0810d16153c2af92d91fe205c40ea802d1b01020679d808109310556164815481330b2496c93ab06c2056c16482c301020da404c882105761afa04cc1a725b24b3424c8363013205a40838e4486d309540ad82c305924b644da851b0dad0b0e1b082c902b63c1c161845b0a5d0d9e31686330abd0b0e0d392d9259a18fc79d911906ce0b14161909102d222e404c4367824243a21b1c00b002622e4781436185924b643c1433b86d6032c2ac85ac8673096403743378a524782182c51f1ec50bce5e683291c463e62159c1f704d10abe853806e853b08b42ae80cf053a12cc131826907fe0adc03781290732503a151c1a3033620fa14ec0cf03e62582088c35d1aed01ce01884b5054a4a8c0398110851f22d466b42898982095468142879142219c29088aa84cb48c42c9874484a308ac013c6db053e08ac12a80270f65081e2c3905e840b0b7c6df41c79b5e239a0a0c1c704c503f61f68206817f02e414b82ef052e16a47de829701fa16542d485e7017e0b9c1578ddb045a1a24002822904c24224307830320c6157c0a08555211603a40e2800b14de44fc49d88e700ca314207ec2970b2a16a42f3821f017f1a2407e82af04be38dc05f8db90492183c897820481fb))) (q (q (ReplayFast.packedGroup 6 0xc941a387170f9e0d8428f8e030c0a21c44659063211e0f7c0f688891e5a23da04fc08711ce025c47f809f025a031204fc09f11ae215404388e7000e240c1648055234e2fac5eb80ad0fde1a4c2d29259128e4c0425d88fb1a1a09f41fd40c5812e23fc04f88d7010e239c1f687ef034237243e2871f0d9a1d241ef88f7016e0f3c1ae8fb0815b0b2420d409f810e239c1ef88f7000e027c444824b10e2025c47f89030cee147c70b877d0f12478c91f88fa813f021c47383ed0fde02d404b88ff0a8a08cc04388e710aa001c481867707be23dc04f923f11f6180c09482c905c622dc6f581cb0e06380c382870f0e921dec2de88f9145237b41ae84d504ca196a04fc08711ce0f7c04b88ff0a8a08cc42a89010c921bf43c288b70e9228a41ae84251ee223e2043c08711ae027c0038903018a09344448855038e0c7c18683251142232c41d91b30272470c051922d07ce23dc63180ad228e1e1429e87490faa23e20e3c09711fe027c0628855049a22242a2808711ae0a4c26f8eb91d8a1e1c41d872100aa41e2062c08711ae027c1c1809711fe001c48186770fde0684062885500c60d6c1338beb17ae137c75488f7019615640e38c33174e4a320e3c00712060c3419288cb107605be09c82730f4d0316043809f0fde025c47f88d71b921c5c38887bf11ee06841c18007120619dc42a835b04ce137c76586ed019615643e281730392092432581ed03ee0bd44654087813e025c47f8007120619dc09480b90fde092c0438855111205bc26f8ded0ef6380c2188deb12020b8c45b409f9b5e001c481809f107621c4196809711fe147c0e380c50ef9071e04b88ff10aa137c003946f1205027e04b88ff10aa137c003890310e2027c46b91d91142071c3be946e838f001c4818329012e23fc28f80c58f12189a04fc007120621c4191809711fe147c29c809f0fde0f9c47b8543179a4674075878502de1d241e7835d02a1027e003890310e20c8c04b88ff0a3e06848e0864b0609021e04b88ff000e240c33b824b10aa47244444007813e239c904800710e2031446b809711fe3c1c41d90a90e3e0c840e387ef010e37ca0e3c00710e2031446b809711fe3c1c41d90a90e3a1e0404f88e707ce23dc75c8854813f027c0038871018a235c04b88ff1e0e20ec854871d0f021a141ef83ed11ee11b43f74007812e23fc42a80071202137406291a711ae2694783883b046a1eb43278d62800f08b406281c717d6001c036c13504fd001e0e38855012e23fc00388e709be0314130806d000a17bc0328391181101b606281c717d6228442a809711fe001c47384df0d12083c46b868526c24b5430788fb11960c1c83c871f0e2e1c7438a87110f02181c7758eb900da4004281873d0dee37b40f841c7853e259a0bac1ed1c4e2222062c855012e23fc06284dd09be240400388e6818b05d41a682c9012e23fc0e38901000e48bc17180b906b6031445b87ef0496222405a81ea838f07bc0628257038d07be14f8174838f025c47f867d018a092c44481ef11f216fc0e341ef812e23fc062824b111215140ba85dd05d61fbc0f7877b1c061e4471381c903da376a0f7c09711fe076e33e9060838f071c3c9878120c1071e04b88ff0cfa05d416485e282eb05d409488fd25b220ec04b88ff232a1fbc7c38889049603142d589a482eb04a496c868f012e23fc8ca91af053a1fba096c54307be23da04fc9a5000f001c783809f025a232a003c83b000e0fb447e81750b5622840f788d7063a3c220bac00707da071c0ba93230189071e11689da82eb235c00383ed1076025c438832103b614641f18450800f05d44658007038e038c53d40079076479c3f7809711fe16ac4508065006a0c9c18e887111ae092c42a8889016a001c7c388fc800f05d446585ab114220ec0328035063a235c19388710496222442a85a90b46025c47f80e31e4623ec097812905c622dc1be80071226045408d876f11f105d60ba812c838f025c09688cb013e20ec47e89db045a0adc43892f503a2235a04fc60f005a00147c693610c76146c11682b7013d04b6096802d11fa071c8ec87a911ad071e09681c711f907be12b80c4838f0014344932b0b9a42c42f9855f009a071a096c09711fe23f4341883b025a07bc2d588a1062239da0f7c9db107623f404b88ff045a21c418a8e010fde08ec49c939282eb038c0ba81db83b6228456a945883b70a34032800082eb20ec2d588a100ca0e12062c6db038e05d434788a110e2076c1a681ef064e0c3c41d88cb0c1e3e2c74a80c50abd07be8e8803483b71a3c04b88ff02522dbc8ca88fd10761fbc1938e00838f41b47a9910282eb21c445088d70636025c47f868517d60d1438e878104d221548d480ad812e23fc1f683e711ce3ae447b4097838e076c12a87ef0aba094c12c885510e209740ba85830db637bc99c8f5114a602b49df8097070d05d60ed825910e2094c0f781c711421a641878327119620ec3078f8d02ea15cc2968529088909760e381db04b204320f7c1c71142076c481825d03de096442a88710652043412c82530706157402786db1dc24ce47a893bf14a638b41c340ad828e021c056810d2672294a0f7c1c703b607bc12c8dee84bb0954031835b03df240c0e388a103b6096443883291ea630da0bac25d02ea3e2a0e3c1db03de) (ReplayFast.packedGroup 6 0x162c08e829b1b05047617f83e303dd040e00a82010bca17ac0c6810309d2442c2ca930104fa0ae413383e3023a3d7c0c38225093d04764528601023a0b1215cc5e5031a17ac15c84be8403063410042b98bca17ac0c68ee70c0201bc6fb817d1ebd09f62f2818d02060054274829b2215040e0c684ad26621cd414d818d095a4cc427a87350bd607342c7860f24d500562f2818d095a005413e81031d624cc4037839b058a092c0c7928c8207378c081427d9c6e09146ef41898196468a081c015217613a4081818d00de062411684ad0b2a4c0471b827d24c506260c6806f09d2040c25685e5095617ac1609241048a1b4467c859106fd040e2f285eb031a12b415d850d048a2fc200ac2330bd606342568e1d1bc61714107822d043e093412584b1002a3c5499884f5039a506494684c50312063c6bf824705fa040c72382b90b561b5401c41038bd6063465981c702061104167424785363efa081c2cf0daa10d46378d231a5634041e28d98802b171410f824b1c3a063400a84b3031e091c00184e9095a162c30885eb0b2217942e2818d05720a6c0dd810308060e5c1324015895a13a42e2824b0bd647a41228dbb002a162c2c882bb0c22102c70e8de30b8a08b425d8c5117ad12ee0c68cb08967063425682490aa638dc92d85930b2a375a258c0630ed23f040158e5928a6496a255c5a31c6e17c2114d2ff1e3d06360c68a950bde12b411485b52722407c27983eb095108a60c68a950bde12b411485b709562edc1f58a38895706342f784ad045216dc25484a18b0e4922114ca950bde164c2d384a10bde230a0c6c5ef152a12b425583eb15e22a5425583eb0bde12b484d868d04520bb451c9169031912ae54a83970bde516a254c4ad1caa3f0c03881b50b4e1314260825b08a5128684382ea80e312b49c8901f00e213ca24cc6330b69122605b85431bfe3b72242d195234d11ce2a2867d0ad511c60c28c2488df281c6b380f719b5098e126826288db053400344518a3a001a224c6131c551116234853919290d5e1ab87851c2d0dde9b0863f15aa50da149c05510bd03be30e80ee80e31614038426384464ba49b0422384c646342638377044609a2131c689088a098c149850b0d8214242e686e507ed0a4e22282630bf218ac14944458a5614c45264417882e250221fc005009a2dd220bc587000a1a242c185f3000a2512159c2b3029d084620b821119050d1634a834480d315f4034441b94ba31c220bc2111a15105625a829b2105100641b8d5910550fee0c481810dc50f3e1158268876717242488497288617c49b589fd0add0e9e1d983f8829703c40a543878b9216821c2c00b0026074c781437b907e233418c892686df043ca0e43618dea1cac01b435fa18629dc275434b9d6203ac6708ba5073a35c414f8d410ed233f40f28f9d0bf221821a3c0b905dd017614f805d001640f21a2d1db0bf503ee07d83a6862b37bc3d9430f85ba13746b1834b0c9e1e520c1c7211da502be77190cb1dad028632e860f0bfa152c86a409b81d60c3c04d80af01d609541f6822d08d24c6c70889a5192613743e089ef18e60a7c4c4409b8306028404d80af179d060e0758182815f03a407580af061f01bc14ac29f05dd02be12a83ed0d3a08b41269109015e40141778295187502be1f683e3034e03ac12a878305da269472a80df00620984722839f18e23d0c1b780af2502105215cc2b927550636924818c85ef090c53a42f597f60f1c62142c38d1e37c215bc54f25710abe2cf8058853b0c7418d882c85271a2420b427d8c2e4d12130c1231045015e0f3805684bb172c4e441c98caa072209bc187026d0906286837a8477062422442358ba210020f8c9c7055d034600c80d083270a7c0c941ef8aee09020f5c59914d9049e093855e83bf199c86840f985ee03e20e4c6611485071e25684e6826f04dc7244175853e077a05ec0bd215904b614f81288257147404fd4272339025e42f886109b6214a028d19b22f9005e161889e800f001c481801711fa014446b80971dfe20ea04bc0071206014446b812d064621c404f830d119607dc444801713c623f404b88ff0f761ea470f811702561fba096c05111ae005c78488fc8257015442a40c58cca373204fc09f00a2235c00b88fd10aa01543d4409f800e240c02888d7002e23f404f831f061a228446587a902720bf41398bd6813f005c3f7805111ae3a8447e4087814a201c0ac8a6c80a30144438801711fa001c481809711fe02e43f781a30a3e2b2c325801c810b0cb40cf851f1596192c752405184ae21540038903002e23f404b87ef11fe092c7c48888802f005c1648129012e021413480071206027c41d88d71dc61c643c487171c060c9404287ef012e23fc33b83fb0c4623ec30280511195021604383ed11cd005e003809f1076005c0624051812e23fc831908f02e9005e04f883b010e239c08c83ed23ce1fbc04b88ff000e240c33b87bb07be23dc2a180b70e9621c442a92d711420cac09482e3049622dc4448deb1e2e497c37f87031c0604ac028870b0e9237cc3bd8017179202143518d968233027c41d8007023204b4480809f1076021c47380071206025c47f83df07da23dc3f78543016e1d2c43888552436092c45b86fd111104b604f883b000e0316481808711ce025c47f88d71dc6)) (q (ReplayFast.packedGroup 6 0x21fc01c882d1ef61d8c3908ee30172266c4ff882d1ef61d8c3908ee30eba1e040cf825510f64b2c6f2851d0a8641c450083e3127d026e4a78f7b0eb21b4c74f82150e25024e50a830515b1015612a8308807300e455f404d93ae0c3420c40398072006c14f81ee807303ac00d809b00720a7c02680552272214c5838161073d013601c809b01d6028c1078147019e34a46118c6f009a0f1c10b8d2a809b35d40494039813600e402a829f002a34b201cc04d0136028c05c824d003600e40bd83970176360422f931b160e089c918843b07d22f5c4e6403984aa03ac04d8853075200e205ec3e9000d026e051813f002a095404d84f9017a07f40d38e3f01be006c09b41fd853e4ba47c6413783fa14f40e640bd84aa04fc026809b014602f46c0828901be02e400d8d03098a04dc1f983b10a7a096a09bc01b08bd02f612a80eb014606ec05e81371a05098607f8006827f026c00d829f054a3f4a04dc0b9027e0e5c908809a827f04fc02680eb014606ec06f80b9034e093400d8e15095e087c14c92eb04c2096e13e805504b509f633481510f5248aa135c7351a250986a36826120ca170c22f8a4f08760ed4265413f81d60e7a02bc0eb019e0a7c09f89b90402015c8a24161814606ec05c81a700360e5c9088161247a026e14f82a5026a17e404d425b80362c1a0f7c1352211078646a87a911dd06be00d8d5e82a3508c49341438a86151451f40fd90ae3cbc42440bb960e472c98d401b803609ac1c7401b817603f40f7801b17ae469c92c80bb07da03f45eb82550501006e0f780fd0526202412a83ed04fa11dc07583e7017613e40a181e1035e006c1de8a1d13ae054412d851d13f10a4e12a83ed04fa02ec140c1eb09f109f60f781e101760fb407e83e701d624ec1a483c10f0507be00380eb01d202ec0f081ef02f60e5469241ef817603ac07481e103de0e4461341e1800e05ec0f041eba4b2173c00a8faa83c307840f58481017609f4140848d092a172c33180150bf50a061f680bb01fa095468192591c8d09f606f81e103d612041f680bb01d206bc1f3825518e24a04009825d0876340c2fc83bf196107860f5848107da03f413580bb01d206bc1f380eb04aa09f41698c711a4a4a0422184f903c2451410081e710a509f61f680bb07ce0d247b8913483d703f41f680e9017606bc00d940b038d049e7aa85b525860eda05dc27d017606bc00d869307da03f40308a10817709541f3826b04fa1a4c05d840d035e0a02009d28108860ee48b69287032e004c00c8126817706bc13e83ed01fa0a4c0068013003202ec0f58b2504c907ae12a818d08ee335c1b782e103d50a4e06e80e90526063400382b999220f1c6b5429384fa1a4c06e826b01d20fb407e83e701d6095414f8379289624ec3cc87971c3a47947838c5112f600d2140c0df116909f607e82ef08ba0bb2135c24d01fa11545b2829f138e512a132c29f2895050e0a1833100b5096e42f851d02a1091e16c890c844b218c18f884a8403317c1e38cee83df07bc1c88bf283df0e0c0e381ef0706112c0e341ef88e234ca0e3c49d0ece31ca01fc0eb18e60e94639849d0a12018c11683e1007d066601491fd1b99040e081811d802a0002081c4af1c2a384c91b822d24ce04a401880151b46333c2348d66812b025400340718a2a154a019c831106e0b2c41940159c3a00cc0818587002a468492481c700e1040e0c68cb2806700cc00a93ab00660a6c0814033802a01c400a84ad0b0e13cc0c683510986440412d811d025206049248033001a12a40e24033802a161c92484ad220200cc98483f8823b06343b041038b0e00540c684ad0be9023e0478854802b161c00a406991ea23b41c488d4802b063426a80150402040c0348257025204740cc885d117e4f643fb892311220b342a288a90f2216ac70189270ef619dc6f640258a8a02d40124199831a01a409480150402095c0f78199048e13a40088b07044a4692123c1ef04d506662f58069031a37dc0c08199025200542f284d52832143412380c12349091e2a891a283df17ac034818d1bee05fc2f284ad26fe366c20e411d8bd601a40c68df702fe05f409480150402499c12b81031b56179408e85ab03de496c7af8247072e1072123cb07234a089441f88cd124e0c649ec8cec844b10843f989191f1222320f7c4ad09ea4dfc0e6c26b084504760c6806924ce09fa060d04120f501a600a8267023a01a42f584e90cc20aec8e783ed0402040c0e680c117ad0736116818d0399047600a820104ce01a408e822d000e17942f5818d01d20f8c2888c70839b001c0748c70823b0054133806907da040c2f285eb10122f5c2d5925b0a1a0306100822d04ce03a407f8e1d22ed01a608e801504ce03ac08185eb095a4cbc27a81cd283201a426281ef0c1a030472389d717ae00e40a886d50a3a0a4a060c5eb039a040c00a8267023a12b499784f5283207bc262806901d617940c68247018211040748224818344a42319231236e1ae406041ef898a03ac2f285eb031a0b3c0e385ab225209944048c2508c504762f584ad023a13d40e6860f03de49aa123c18d184907be00a8201043e07ba112ce4718e2239a0f7c4ad023a13d400a826701d608040f781bb0ed907be256811d0bd64cbc0818246823b00541338103040212b427486130502) (ReplayFast.packedGroup 6 0xe417e83030b660ac4715406d80aa03b406f821f00ba00540748011017205ec01b80eb019e0b9c52b880905fa1f1c89c8d2b14aa33b46118c6f1a52079c251405d806e037c04d8cdb01d2004400d917680731f1c01a401180aa00dc02e8a9700ba00e42f3868902f603ac036850d002201f431e860d148a2c9203ec62d06ce073c282406d8072001401b806500ba02fc05c801b00da01f401a8461243a2dfa036c039000a00dc34480b902f618f430780e901fe2dfc19b405d806e02e402e93ab00aa04d401b827e80bb00e402a8135017200dc00a92b300ca173c4048002807305ec02e802d0036276c02e80370071017602e806d07c605ec00d91af0d12357a036c055017205ec01b80930c7e440c94081f300d903061db83b9091e3da2049c00702f603a4249405d80aa05ec01b8135087e2a5a02ac44f000e017402a817b0c7e024c060805d1972017402a80b9006e0b9c17786890b9e017c66b4093818201f60bd80e918a1017605c801b00aa0174002803700ca01f404981370069024e02a805d000a01f4049829d1e11024e02a805d006e01f400280cc80bb017400d89a480bb043403e805d0f52024a02ec10d035e0f8c03e801b024a017483c871d0f02050c29091bb0ace2be426e89d48287006c43c405d824a04340d783e3003621e403e80b9006e006c12a85210636250c02e4137853a255a092c10d0f5201f2086c07d00aa02e401b801b005a2a94784829d03ba03f61908866819b219c97a88308183037c01b809a80fb001c01b807d01be026e01883fe80fb02e4436825511c2148402a817b01d23164628808d106e336422d835911aa0f8c7ec405580aa001a02ec28b14a101564d78037021a0174074817b00aa279a02ec03701d205ec26a80551ea6124a02ac055017200dc173801b00fa0f8c6db805c80fb511c1f9405d817200dc17382550426037c07583e3073e0174105807d13ea4914038405d84aa084c05c80370992033202bc383030a24ea02ac0ed01be095400d8057144a02e40bd803701d619b4173809b0382124402a82b100ba2a9c1f793be80ab00dc7a9817b04aa006c02b8a2501d6312401b81c1091a095400d8057144a05ec3368f53249e015405c82e70b9e0aa407685dd01d6030416390dd030e03f46b8819119f903f61c187271831030601b8f53017205ec12a80e90fa6084204dc01b10b9015e23c8057013603a4930409b817211e400d866900ae006c82381a7017200dc06f8197024a0b9a02bc25501720c240bd803707de03a4640808d02c225e202ac037068d00e605c93aa806f05ec14f80eb00de015401b85ab0036357c01b829b00aa00e400d9195227616ac075825507c6026c1cf80e9242205743c19183134a384498d8685061e015a04dc015006f0a7c02a861d007203ac0679195135e083c04d8137070605ec1f1863f018203f492780e9043e00dc60a81431a4a45140f7820103ce006c98d41ef81d648441cf414396fe340461190cf18dd00de07580cf18e200dc6838c77219e30a201bc0eb17da149c3bb872b006e383c5f940fd87c605ec0de820f0072006c02a91952276095426a924909e603f4074801b04aa31c447f89050f8a1ea40a140fd876e10ec2ea8e548183015409b817b07c626bc04d80390036465489d822b090a0954926801b16be387c3ab87430182124c12a924d074209340f784dd01f907be43089771e5e28d2060c24d018104de4d781af013701541d983bd0135028e29084b68137497402ac039026e07bc05c809b014601541268937003644ec4978545259620ea0f7c137042e02e44e18039042a24cc0f74215842a04dc05c82171386026c02a87a905920f744eb421781363bfc05c813710a1085609b9319013507be784809a826f01541268136831744f455a4137813600e40518137031602e43d481ee831700e404d80a3026e015412b818b03df006c89d868308fe1d743c0888503b6238a0c5c2dd218e3c2209bc09b007207bc09b88971dfe20ba09bc13703de028c1648039003602e489d809b00aa151400392cb1d6a41ec78489d70a32137c25c85cf0ba6437c068914922ca23d4882840b030e03a41f1818b23d507be01c801b017244ec051809b03de151447281fda596001a0f7c0b9110904de04d80a30f5204dc1f18039003602e489d81ef146e28cc4d68a3083df026c05187a90d0600e400d80b9227611fc3ae87810eae1d0c701813707c605ec1c185dd01d637b4074800709b21514965912315560e849ea8ead0322083209bc09b01461a0c01c801b017244ec23f875d0f021ea409b8a9f0d06006c89d847f0eba1e043d48137145e15149658ece826f3abc44240a38136095405c803911c2095489b8f08813702e400d88df0036249c0498039003644ec04d883f064a027a04dc4510127095400d892280ab006c12a80551246015401c809b0172006c513913b04aa289446f86850d5e467438e864b0f02024c838809f13b1026e02a8039003609541f180b901d244ec43c8a270136289404f89730889026e5588afb25f62bba02ac0b9026e028c01c801b04aa44ec0b08085065a3dec04d875925ea2a0437c805515463e5410d86531559058600d913b04aa04fc49a89750a3e20ec9658e1f0a861d744b7878107c641c44b5413f86463c2209bc03901720e3478488e48147)))) (q (q (q (ReplayFast.packedGroup 6 0xd221adc58306b50db606e812886b708b402c4351993231e21a4c58301d207462c18c61045a160c06e81d100b10d1e2e690ec868738dc00d43358492006a142c285083d0cc63218e3a86430b6c26e86490c9e450218dc4672052117a187ca59066d0c26122801a860b462426942ff800a3d52034c05d05d500460088068806f004401b42f9802238c2170c011074d005e008801685a700441fd42b380220aca167c011079d088e00882228597004420b40fb802203ea163c01122c10b0600884128577004487042b780222c0a0e8c01103a1050600881408543004415042b180220f6a0abc01102ad0aa600883aa852700443dc428b80224a32144c01118d9039e00880e685030044654427d80222a4a117c011045d09a6008880084cf00445fa425b80224bb212bc011088d09560088d2e849b004453c40a9802202a211ac011135108c60088ef48453004494942278022455210dc01122ad085e0088ffa842b004483941b3802206ca105c0110ff1081e0088810840b0044409420180221f920f9c0110fc107be008880a83c300443f441af8022203a0d3c0110fe1067600887fc82f7004440a41798022205a0b2c0110fbd058600887e282bb00443ff415180221fda0a1c0110fe504ee00887e6826f00443fd413380221f72093c0111005049600887ea823300441fc411380222062085c0110fe903b601781e900e5038e076805a81b7395489a80e300220f7c92580031e8234d42878f411a6a120c63882a5024d01ce617803500e630da050c28d1ea501a610f908c80b30044134405580aa09642e2405584b2160c81f868b04aa0154034918b00b22514050806f0056396471087691e061a9a050c29f00d309641298583207e4e8c304860b15420c5417582051caa0fac89a405584b2367c02a406385ae4ea202ec06907ca23a4050806902520b8c1648119014201a409482df113e018c12c83e504a600444298697252601740f380db0b0e00ba06dc329064e10e447a405d80221fb404588871d5a151c38183a30d9a23b402e819b128e20e2031c1290022018c1f2858304b206fc0c981c1001a2acc10640d78022018c3d940cd835604ec22c80cd1eee0592066c16702ca4b34320836c80d30334008806905922582066c259014101a603488d501ae03342268c891b821a641298579040a4c5c62e859e81af0334171844c819b028412c80a11abe0b8c128869900220334949839304a615e46dc8a8505f2036a066c0a11abe0b8c008806304a220345f940a191aa01a606b88ef067e0044034815702160b241f2810d014204cc0668d8d0e3a0d0c8108a5905c223ca066c1131071028608683e5067e0044034815702160b2406685cf05c220e405083430e3e1b34092811306b504967ea81248143160c050894a819b01a441c810b05920f94086813700220d6c0668ab6826f042c19f82ef021a00440348157059204dc114830b119104de34b858321ae3cdc0be806180c244d2034c0d711de042c19f8295021604341708068826700441ad8ab71d662b0a034c25103423c1c19f88f5113e0c7c7ab8068821b00443f6410b81ae004408688ef0fda004434083e5067e1774a0581331d960d6c340833f0bba502c76580111612022c94981a12042160c2c3824f10a63b2c474810b110d04ce1f280b711d104966fc8ab682171c5c701871f0e923ab479781e70742042c69e411380fa23a2086c8f3040e173c2ec913481af11f46af85cf0f520b24103405d80ba035a076c01523bd03ae177813481d300441fe40af833a1ab40578325078a3c3a04cc01107ed025e18182fd05364d7a028ceef10a500fe0288096805f001c01f83c718fe00bc085403f9aa2001c01f8c7f07860262067c01102f102663b38d44807f08c46a8403b8076095471090af01320fd42c183e1019e31c401f83b912a610ec65840cf817e2694055c58907ea0e7405f90752725026604c85870af2162422680ba8077001c074809907ea0e7406780ab017e0954710824f0076395407583bb091e3b22075c58318e22a74977896481d302641fa839d2881033e12c85790b1202ee9d588091c5636e2055c3e107e9026622680bb04be09541fa80cf1c4239643b48a77089a02643c1858307c202ec05f802b056e02ac6db8e06819f033c04cc0bb089a02fc12a85830d2202641fa84ef07c241d41288bf522ce0544334939301d20c8c63183e881d3054433493930a460c8c7848f110c0a233205dc0bb01bf095473040cf817e395205dc3f504aa4a2c1f0803d0456093c3d5821f1cb2033c0de802b089a02fc06f869120ea17e43b88e1d19621eac03380ba81bf02fc72a82551c4202fc2c1924323da4d0420e82350f06197c2ce83b90876071c4d240cf873a0fd2066c9fb158102fe12a81328173273c773409b8932024e7aa8a4a80fb02247a5406d866a044a02ec0b5016e28ea02ac06f04aa113472d40378032003495c81f904d1006e1338011806e017402a801100362c3200ec999003900de03680370172004403e87c7028a017400a80e902f6006c075809314b224ec3e583f308ca34c2049c0e9002202e40bd803700360f8c06092bb0f9501f602e8e1d006901b602e801500aa02e401b801b01d601b4908839f127650ec0f0406d81da037c0cb805d002a015400880b9006e087c25a8e1d00da) (ReplayFast.packedGroup 6 0x18cc08c8b8500920f5403880050126031414f8b6f0035015e0068212809318cc05d8049001a0a7c5b7813500b101260068005017618dc0558367206e399c319862d16aa06d40628483014e01241ef829f1d6204a402b940b1e1a036a024c00d0906115c00280bb0c6e02ac1b390371cce18cc3168b55036a026403b82bd0092395c1cf40c5801a39fc08c40bf801a016205dc633000a024c055c00d07a602ac8b640b98c66120c8b780548157115c08c4081801a3c54509407f801a03a2035c00d071a2392034c00d023100ee1e8827a801b00ec14f800d000d01767378366801b15e4006858900ab1644049803323c9003602a8251001a160c2c380691d62046c02e406980761f6c14a405d83fe00ea02ac2510076160c0068589069a09642358c5080771ecc003803b017e01547588399073a0034128858318e203fc02e8c7b0f050176098846880ab017402a80bf13490176055805580aa00ec05f800d04a2160c8a8400d80ba00341f080d680bb0a7c006854d00d60f541e8869107ca0f84758806904a2160c02e93f301020154129834d0452219c03f82fb00e621c42cb826d10fe4bac0d6408180d200341f083e507a201749f982e680bb00342c383d107c23ac4040893b00b9020612c82e680d700341e8806b04b20f941f0820280d700341f083e500d23a2a006c06b053e4edc12c806b053e0304040800d0776185489082ef05ce1a442f48797287d0206035829f276e2c94738825905de0b9c348943e80d701ac1dc842b0f6501ae3d9819b04a236dc831825900d23ac401580bf00760e0c040806b16fe071c22180c480d709442c1855d1a0231bc69593b500d502060cd82591b6e418c2c1824f0b0e03ec2c485791d620e6401d80bf0056013c05c810109ae12d42c88e1d01be3ee44db808101760c1206fc0df01a70afc6e6408196d226dc10b914d0102034a080c03b017e160c96a84691a9d03160d980c4817300ec05f82510b062dfc05c92d502020d4423485e1149102e601d8b7f0056135c39784b51c3a06fc30683a7017202ec83e90ab057e0ed400f40bb84a2160c10b914d011202ea0dfc03b0da903ee01d80bf04a2160c2fc81311c3a11a401a80fb16fd066e12387b280d308340348251041e160c11191f3042101a6034820f062901a6034820d041e09442c18381053e271c0e081bf091e00341dd83e107a20f549dd805d100a0a22034c20d041e09442c1858703360e0414f8b65038206fc247800d07760f841f283d1277601a490081cc8337083c06b83e10336091e87a848f08560eea0cdc20f04a6066c111c20f15710836107807f04a636dc1f0820f1c7a413430c83e522863fb42c4858701ae080c375943f1421080e89882ec83ff017417341ef9146091c46c417182e21ac20efc36d041e096a0e7cfc321d907166158e1d0005009e1158027059d06e60dc812901d106e6758833882ab19d426e81550c9e192c3c685e282ab19d42b5877f0efa1e3c3c48330826300142fc411b841a279a07ec6c90d8a1c2c70182ac81f7315466c40bb98a210ec629406d816e3afa019c005006601b40aa83ab04464da4081805904c6006a036c29f0067001401981d106ed00ce002836f26c2182c304860f0596019497494151542040c1738ba723ae0e52002c5a90b560714018800f000a1a241ad863d216e334a002c0330b56001419b403380da16a42d180330b56152405d8e37000a20c410088ab115222047c3884a817701b42d185a9006615242aa85ab000a115c41882011156228c0038307114d01b603685a30b5200cc2a4834280db168c2d480330a92155408c806d0066040c2d185a91c6e16ac333895d000a01942a485550d1206c422b8013107603ec0c98cca80db168c2d585a90066199c081895d000a01942aa868900da06c422b80130a9206c471b855508ae03ec04c83270c5a02ec36c81cf0db22c94005919281770e0c33386370c3a064c3a281df210a13f46038c510f923352036c0330b4616a42a48555023100ce31685ab000a1bac03280030c5a1bac01981290d12157c2e68db90b5216ac00281b900da0c9c188916703fe2c1c16688b080db20fc210883c806718b4344855f0b9a02ec2d491db0b5636e42d1837d0a2a3bf48de81ff023601b43758005196200cc07e889c817701b431686890abe17342d5800512aa02ec21089ba817716ac31686890abe173408d858b0dd6115c8de80bb1961046e2d5800500c901b62d4862d0d1216ac002806d053a07fc160406d8c5a1a243758db90b5216ac002806d03fe09fc0198311118d01b62d4862d0d12157c8ed85cd0dd636e42d185ab000a176c1be81ed0a2a080c77e806d064e00cc13f406d905a277419981ef054227b45018a05016a046c097813100da1d447b64117822e11fa183ccdd00f907fe6dc855f09c607fc8ed42c1860e0c7441a419b862a084a0c0c181058101f60cd807c8757074454642ff85fe49da1d4c1a111a906262ac8188874f160c9fb434b86963122161c2c305533c1c1a4427d9d620aa203bc50900ed088613e805880f7088403d43a5853e1daa1d1c349235d0e6e6ad90aa872b206c66d4393967a101a1c8d37517e10e3e28082bb12b50e3628e88e0841b0e54106437f824a014c4284379822e3a7210dc21b04fd0dbe2c180dd04450d6e1ad836d86da)) (q (ReplayFast.packedGroup 6 0x67c3418e1f1e3215143ae878126164bdc3ab8e030f2212f45c34147828e22a40cf80b91c3e1d64369820506aa081a0a3c20105e222a43ce80b3017215140cf8e1f0eba1e046c687571c061a0c71392e30f223c647db930b1c6a12f425286f10d4a10b427240b382ce051c05c834900ca02cc23481b11456061451641b1828e019405c80b108d206dc0d8824b13d506de12589e483630d240c2c51d19b1059e3ce88ad00662274454819f0172387c3b18721028e059c1378ea082cf22747718204816302e4058820f049d02ce0199492816322a40588e9d0eba1e04059816714be00cc4569081135502c60b380b1115102ce4548167001202c61028033290d008e03a8b1c80131a0c0d18e9d25be32140458d910eb61d5c3ac8f2b0c9e192c2a185410a7e3e043a786f90e7e05cc05880b300460f2425381b1086e0eb4004873d0d56061437082710b1906c60db8218830b1bdc0fa821882cf22a428f8201034600720a4c4df00a600bc85d807281eb00ac0e240f38b8e05aa077c23300ad038603285dd01dd017e02f81288087063c02182c481a7005c19588388157092c0ca405f838602ac172805f07be001493592770d36015409a824b1ea502ae02f83df03621a6c08182e5284a196c86d85d70b9202ac66b839f051e38341c740ab8bae403c8c9405f83262edc02f82e5000e040c06e81b10d36019491f8e1d0cb60ac415c405f80ee0b9400380dd0d36001400092770bce31441e98b850abe110418d40059e0e00141e580050252387407080050d1a115c1ad805f1e0e03cc53d8d4905722dfa02fce5d1f8a182431c405b8ac24a12002c0e1000a016c22b82af19ad016e07080071e0e012431b8166800b038434680ab030a016c002862d050e052401a405b80b6061400180e106b61a3466b85f700be034c62881dc81a703841ad84571e0e3a4c0948a7b080a2df46c4405b830a0384055835b08ae120c3468f070cbe199c07a8cd713661dd4359805b250e3a4c62880d2830b038405584570d1a063466b81850cce4a944d9418581c2115c055818d19ae0d6c241868d0c72440c30481c90476392c1cb83d915b9059e45d8c508263040c93f40ab81c20d6c0b38131032601dc241868d000e00cc89a8c510092061405583d5128a33da098c1310006073c0eec1292011073e0b38003026204a41ac856482933c1c094821b07be038422b81cf115a000c80481dd03de0c740a48aae839f3c1c094821b07be038422b8003201207740f7814911ba0b644534167800e0d6c783816711760d6c62841c380563ac20dac3d7227d059e0708049015625141ba40e182ce00cc3468d4b053e04a4070801a82cf03841b6801a81c3059c11680e082cf18fc346863d0c16070c0da8167025200cc70e829b196607543c141c380661a346a5416780661a3406e829f1a9503865db80be81a73c1c0b340678b6a35ba027c4dd1a7d00ae01581c30db2084415280028057070c36c80e1009e00ac3b480d2809f073c03381c30db2013c735812904960a042f082a905aa098c424802502c90aa6053813b004a220a140c9d310b908467e081c281c3135c0e14067839e070c36c802b009e1cbc14081290496019c26882aa80cf070c36c81cf0502092c3b480e124ce019c43040e183861b64140812908d2070c36c84b5039e0a0400a824b043e04a40e8804f05520aac1a2821101c10aae49280df026e4c1c44a42a98056070c36c84b51c3a0a043d5842b02520aa42d88e5485530d1c8de8cd28503070c0e7802b0db20b4c39784b50ed2087c00d80150426154c1cd82aa84230ebc03441cfa3e6070e0e181990001070e0e783810056070c2478769085610246e680bf00ae3a14140803d03524fc20e7c001045600ac3b4821f0f5610ac20480cf03322eec6c08d4d053e06f40e7812924ce2dbc32b8874839f006c10685530cb2084495681cf1f4a3952120c68f25b204a41d1416799c609fa03ac0bf02ce012403a416780660b0c3478f070552251431c80690c120f44229407585523cec8c482c30d1e06a403a824102cd0a8610780be853b067428f811a852723d428f827c8517031c00d41fb83f6154a144c23300350a1e256848a801b0034184427d801a23c2008c00d002109ae006826a806f003401b4095801a025213dc00d05c109b600682b284c7003442f425b801a0b1a12cc00d10f500fe006803e84a7003421e4251801a0ada048c00d0121093e0068286848f00344a64223801a2452110c00d04f9085e00682928427003414540e7801a039a108c00d13ed08360068220841700344cf4203801a13820ffc00d08ed07060068996837f003423a41ad801a13c20cdc00d1c2105e60068f14829f00348d04141801a469209ac00d0ab5046e006820a823300344674101801a224a07dc00d14c503a6006890a81bf003449440db801a264a06bc00d124503160068178817700344ba40b9801a22aa053c00d1181026e00688408133003448e4093801a238203bc00d013101c6006892a80b3003458040498092016414f80b880930164094800d0156012402c8457250e413419a401b801a006a02cc00d00b204641e88049015618b40028071013648a40a04071801a0464024821f029e0f440748015015618cc0028093053e06ec00d841116de10ac06290a32682395202cc00d0156) (ReplayFast.packedGroup 6 0x46a046c0a3000a01e4099800700f6409c0f9829d24ca023408d805f026e326c0b2801509ba325a051c07b03e601e4099811b02a2095c05c8007014600cc0b284dd026d02e603c813302a201ec0f9811b010a067204ac34903e601e4099811b000e409c0468521192901ee08d8095033a01ec0b08079026602e40a880c7002e03ec092832501f103ee08d805f026e486c0b281db071604ea063c079026602540ce832b0172054408d807b02c20594063812501f3114477840c780f204cc195811b00be04dc16d81548173046c04a819d0cee01ec0b0854500f204cc1268f7b0eb61d5c3ae878f1c061e0405c80c703c2051430c830303da03ec00b816501f20c847578ded09b208dc09d8191026e04340f2814681f701ec04a819d00f204cc12680c703c218640a2830303da3dec3ab8e03220a04ec07cc11b02c215140b281cb046d031e7bd87590da60d5205cc07902663bfc092409580f6058403c8133023600140a882571c3e1d743c08033026e076c0b2407b812a067484781e100f601e4099800504ae054408d8e1f03061d8a04ac095018d02c60928157013d025604a810d00f204cc003811b0a3a0c648b587a10f0202c408d40958236001c28e809502a201e409983df034e150c84781e1063245ac05c87a1026e1e042b184dd02c9031e84781e0817301e409983190236017c09281570255025603c81331dfe01ee125812480f303e4019819d00f201ec063407980f203e4019819d023601ec0a88683049648840b0800702ca04ec2a2851d292229c203cc09501f200cc0ce807b02a201e400b811b03e602e434a805705e610842a18143023e069a05cc0f9006607cc0ce8079002e0ca403d80b881f301ec079c0e102a102c68388164812b01ec10a815080f7025403d805f000a01e42da819d023637d4003851d1ade1164085924707be069a04ac07b00be04dc218810c80f700140ce8079002e049418f809500f602c43e782c916fa0be204ac005033a18140f08603021648fc03d407980f2054404a80f30339025603c815101f20252068c24b02c1025600380790236147409280950eb21e24312807b03c101e607d8007023600140ce851d0246034403c41238236476490d824b026e04ec0b2816109ba151415a877b0ac503ee003811b03e6148407d80bf23b2486c09481370276059416485c081f705440f980f3033a04fc09280f9a3b20382079c03301c310bc09b4079826e046c003851d0cee01e403d90e703c21e6c3d0842f0f020544218810d07be069c2a185630bbe057a058c11b08a2050c05880d18d2601ec0f0860500f2046c33b86210f461c543cf8947021502c6212813680f702fc03c8125023601ec05881391efe17fc30e8047000e0d6c28e8d550b6a03443e7407b80f2046c0b08545018e001c03d8e25021501ee09c8f5f08b201ec83140c780f202e609280b19e120542052c139012d01e608d845100f20544133801d023501e6092830d03c20c8c0f9831f002e046c0d580070a3a011c0b080b100f23a547ab8ff5020e042c8c287b7034d01e600381391ebe046c05280b9230a01e40d387b7067a042a05cc0a5002e11ec09e40b182360c7c00b832303e60c340f0804702c21514003851d03560cbc33b8ba90162029404e92ef1b16050c104813b0b8e042c301816a816306ac18681e11752046c2a2832303e6001c28e831f002e0cbc33b8f570216180c05881230242050c079813a816306ac74a8a1b053240c2023c1ab0272423c3d38f7f02de07dc2cf82790cbe19840588ba90492011c358934305320a12058c0c7134e2a0a04ac11b02a2099c70f407d865600ba033c07d0d9e3ada00bc0b1012a227402f88ad0402001405c801700ce0f7c070895914be299403e86cd0f0a3adc4d840e1802e02c404a889d00be0384456406781f2227a00bc0b1012a227402f80050b6a019c07d8fa3002e080c93f8c4681f702c41ef8095113a48fc05c8005115e001c4519247114d019e05880b9012a227402f800501f637d41ef8247115e001c451924700ce116445340fb90ce02c404a889d00be00142da835b01f20a4c00b834a81f302c404a889d00be10c445640958162001445780b9012a08042368830812b025405883df0162001445780f901f602e410081a1067e027c0b3851d17d503ee10081a101f604ac52d40f9914602c400288af067e02fc058833f000a226c05881ab012a057434980f90592059c05c40f982723d7c2249175216a3e3412e81351b720a0c15d80f882cf059c100415d840202e40ae816786ca001a0aec2010162068419f900900da491c0418f57114d025642580b9040202c400281a102ba080c1f88095132905760588005012a05741008dc90e3a1e04838889e82bb0b24058833f03d622620a3c2e301e902ce715801525d102c60588867115202cc0b3889d27561ea2059c0b302ce22740a388a9006605740d782050f523c2418680d1040d05760a38881115202e40b3889d034a387c3b187211b923a84059803311360346164917503ee202432f86550cc203441c289a700aa0e4c9af91150c2649f425781ac816722a405c8167113a069470f87630e4202cc0ae8ea11b920614019826e830b0fc44984167849622040a3c201017222a434181a31d3a3c6442540b38f3a22b401980b3115202e40a393070f3a))) (q (q (ReplayFast.packedGroup 6 0xdc44d38b3d037605d40b4801f2522454a009c093000e01ac472801300db01e40d1808c80d700cc03540138026237a035d183002701ac009837f11a901ae428809300d6137c0098007000a23d428e817b0cee01b44b58fd50d8e1b343c48785010501b6003800500262144049806b09be23d428e86771d6201b43c287a3010715a4325861e80db05ec1d4800511ea1b3438a806c80d7004c0498007000a01ac0bd88f507521474013856712d61e1436687151d6201b606a80d901060f0c0b98ed5153611641ad82f480d70d6400340278a3a0ba2009c013000d00662a18bc91bfa365a009c3df01260014472806d11ba001403680130032214428e90810efa1e24301925680332ad40c58aaf155219dc1ab4013804e00140368013010a1a4c6fa846707be01ac6b38405136600643d780fe80d7119c8de808b012a02240358c94812b0314089851d1ac9022e05d897912de491c4b84013800a37d4349806d03563ea41ef8013004e022c70e8c50811701b434981ab07be3ea40098005011609942fc408b9bea13b46f080150925021634980bf0036038c10f829f05ce3dc46ed8397048a015432d406d812602140ab800500f2239441b808900da0f7c46c408588b221447d4894711c619cc32a83df1dbe0e8403c809311b213742444075830223aa02bc00500fd00b609880be8047083c004c0070012008c01680710066066a016c0790012008c06b81a304b2022c78d85231f061d6405a80b70e7e040407483c9074235dc03f836b0281008e03c800904b2022c002926500e2148c011809b204e3c82011c009005a037c12c800500e2148c03c808b004648fc04c860324ae1e8c3a0835904fa0f7c76180e88047002401680df04b20014038852300f2094c04991d306461c643c490e6801301e4004802300ea015c04a80af010a20dc46f80c7000a2392042c00900ae0254057807500f2008c05c8925107e0214063c677065a4bfc3c287a31d9902e60048057012a02bc03a8023204e01e41b4800500be49944218f2100f502be43c886d00be21f202bc07500ad025619f80be80eb002428e852110f2001443f405780f2008c1b490270012015c1a4885d09ba07c464b4057800a49942ee807900460da48138c951936119c2da8015192e13742f08c77052e320490e8c04804702fc0118521012a177405780750172001491f89210d3649940d4807900ae218c5ce890f02da35aa05cc69b16de0a7c058c0050b6901d602b8009015e249c161891b25b20d2404a80230a4201e4045885d09ba42045ce878512121b3406a805311de01d40c4819313cd02be04a80230a4201e40458009015e48fc42e90810efa1be43c480b111a62332058d06303da0862057c0950046148405780b90c0602c492b87a10f02420442b40b9815e025433e80230a42002448d89071c2e216c3bf877d09ba1e3c3c49257243e4b02057c0950046148403c808b001202bc48d885b21021e1436680d500a60f7c47640af8c06025433e80230a420024057885d2102456c3be40af804602542ee8521015e4b3c3d087810ace0f7c01f40af8d36008c0d483291bee028e14f8016812b008c290800900f202fc02b81a9012a187493280a3124a218434d8df7247e247c057831711a204e4058890d0196065c1ef8b79007e49fc4798053188902c633b852106ad02be004892500f2052471288f30a860f7c48640a38012008c05f80950cee148403c808b23b2005c194821d0df61e84314409580f6017c042c033124d01ee49680051249008e0048879004621f4016c05f017d008e0048879000a21fc28e884721021df43c480bf0cee48fc8f18876801301e4011808b0346025403c80230116002401693ef001201ec03c8023011611f401982c310fa211c43b8433173a21bc43990c300ea46c203dc0790046022c3da800903461a0c4328545259621fc12f82c310ee16ec08b886a8047015c23e806900f61484011808506d635dc1d0807922e63a72011c07b0012028c057891900f6148403c80090d06008c4888e9d1f024b7c3ab81730c961d3c21b40af8a4201e40d18f1b24d204fc3ae801711b61e048ec88592102245a051c07901461d343ab8e9c814701e403d85210d063a747c092df0eb205dc327873f07920e84088840e80f701e40d1807b012b21fc046c51d0039021623e807e80f7002403c847d00d201fc03a8bd110ca35dc019836b085221f2004c47d00121474290887f00664362004c47d00f20da403f80690f7a002441688651e9a1d6439f83c9074235dc1b591668013002403cc07900f60234042846101290216042819d00f204cc04682570236054470f875d0f0205940518125006604dc0ed80d0814702140ce808d02a20cfc01980b0810b046c046815100f204cc0578085014607ca046c005033a02bc03c8133011a07cc05c832b002e092c07d8160817300140ce80af00be04dc003811b0a3a01ec085807902663b4496781a70f420f7c3c08fb3021902be003807b021601e409980af024902c609282350f51028e03d810b01460674301811b0cee01e4099812f049a10848648143002e092c07081030d2a039c83a40a3800a00cc079408d800a067414e811b0cee01e4099832d00f6042c7bc87a10f02017c09b908102c901ee04680a3000a067403c813300f607cc14e832d0162) (ReplayFast.packedGroup 6 0x1cc18e831f108900c614a80330016028c146830e801b1ac4109400b838600341a7800b01460a341cf803105fe01540558b6480630a341a68001002300c48e8810f14da092c008401d8b6e00cc2dc400d83260e7c006801d00d22a241eb8212803b0a54006839f0016028c146800503561a4c1ef8fa9128e00748078a17284a49ac7e290f1232500760d580a3051a085c6bf91151d2a006c173944b138a3c72006c39f0016028c14686b114ea0bbc00691331f5201a42088260801b002c051828d003a0bbc009839f1c120bdc00682c9009201a4208816915ae1ea452380bc809306ac34983df02c61dd4922401195120aea005c011069a002c051828d0099003e02c832b01b5002e008800f01160e7c008834f001e02a4051828d05d600045b2872f043e002c0248ddb0369012625a86f30092017203ac927065620fa007c0a3051a00441a6800f009b47441258074801f0e7c051828d00220d3c05382e3006602bc125821f006a336c397800f1b0601346d9819500a901365db804c814f028c008834f051a0bac6a58bb70162087c01a80a70b36421a058c28d015f3d4c66d40118152028c146801105de0b9c2e78108802302fc00980a901460a3416482ef006600441cf835d006a0c7c18e81c1044e2c2c4c840a981460a3403280a3051a0e7c53a80a904963d4c00040a9873e382c051828d052a00042f680548117017c04540a792c610bc189404d809a0dea052ce8902e1027e0298008812b12e40394087837e00dc0ff402585920d7c04a824b00ce021c4928025026d0136033809b0d0601340048f3900f1026e04d847d0281026e23e842d04fa01a421780df00ce002490c836b21ee04540bf80a7003601e405a804d0d2a040c6fb82c901fa3dba04bc27322ca061c17e4091814a04f400d81bb04b60232023c24b00cd007601980eb017d00260238033001221741318863009a024400e4047a63600260048047049602a2023c009000a004c04b89d1044a218c1318079000e0534023409780f2068443182630122027a023c82b008e006a038c0330252499c125821f0d2a37dc0be809700ce01c404d883f108a3e2403c407180ce070c038837b01da11a4693407180f23e1c0388ef9023102a605480af00664c6a057c2630152217402680670a8a07f443140ad854601e2054c00700f2017c002806704c6024443188610a8a3ed479f86770efa20ac3c4923f23c6216a033c067109101b61868ea080cf019c0198897000e006c033805f020201b4448406780ce2252042d1d9002d019e00385dd00ce4c744484067810a014c443806707be222a033c10100f2006c0338b9d105e48fc4474085810a22442ee931c810f0a0416a82a8810b040405480050bba13740438eb124fe0212043c0a9002e021c16d80050bba03d406e85b5000e14741a540a9800e021c00d812905be0b2408088830a3a1702043c005112d01d603a8a8911d5016e60981e903c633ea026c1a300f1012e2a28e030ef611cc9858924808739542298e630baa10ec73d4037802a13a427681d10206006c1cb808701664e6401b8e1900861a4c3318779015a002c05440438206006c01b8243010e04740d9805a806f040c00a9399006e021c00d8033023a010c025804d046201a4041826d016101361cb81030036047434980e304d202b2025c043020600549cc8037072e021c00d811d0096038c12a80ac8097040c01980bf003602cc00a9399009a012c00d80bf006603948728d2c809b004c3d48f0901ca0132021c0870206006c05f811d09d213b42e7804304d607ec980827700c9021e043811d020600549cc801b1bc639d45418212810f04741cb8103003602fc27482431c32021c056c39d00de092c08e80af015a01a400880cb016e020c0a580f1141d02de1ce806f049602bc059878b015a01a46bb811d002a00c401993990162173c1c280c904f60ec4980906f070d02c6009804b009a3c22056c39d00de02cc3c5824b073a01bc00a821f273202cc0e884ed0d26198c28b8fab0b9207ac08e8033002602c4056804d18fa40b46a440b19f561724041902d1a6d02be08e84ed13d102761928388806f00dc00d4099918a22fc77f8832812b098c06f82d5014d024e0e28cf103ce34fa046c179043e49f4124408b806611a2044d47924ce50ea041c1c7000d01fe19580ec80f700bc0769302807f0a9400b402780fe009c041812d00d5009e044806b00260e0c23e803f00f201ec06f81a1000e009c28e8843003e2652044c3831d6201ac0028089059204a40398013003e056c19284008113020c1c18eb1053e0712041c38324fe01ac758807f007e020a042c5b5188d020e0588c4680ff08fc029c05300f101ae1c1807e803f02fc0098063002e007c1648783281625a40358dc71b82167c0668d5e80d73ac493f8ed91275007e0098063002e0a8485e878300d60414083801f02a602740ac89a71b160a2c0cb401f8026018c00b806b0f06007c16480831b0238cc70e846e8107004c031801700d60a8485e8783003e0b24067801b020e04147428a090242362c0fc8a4f167a06f40ea8b47141501ae0098063002e0a8485e8083037601aa041c2a1045642f2035c01b0f060b246bf806b12da074c1c28667042501ae0098063002e395400fc2c9054242f43c18dc704ea29dc6e08f712486)) (q (ReplayFast.packedGroup 6 0x3ac403940298146009200ac02b002900960e18014800300040774023800200b2010c00110e5007e00081f2803b000412c401b800202a200bc00110590056000806e802700040504011800208a2007c00121b1003600090c28017000499d4009800202fa003c0011431000e43f80018386001c00581c5043e08ac1168001013e0024019800d11ea000c93380b88007070c0e2801305120c7c0108373000500260e181c5013e09f4004927f11e6137469e8c751a0a0044058842f11dd00360e180070016071404f8009043e08ac11680010066005c47a8013051200340078c6f1a563404008c3612149003e04f8325061a20e400a88c8801b002400b8289002600040e180070016071404f80330076087c11588ef001a05e493e8067041a024c0538722801b00040e180070016071404f8009002e004c477803311ea09f433b822f0e3e1d7c144821f045608b47bd8839011a3fbc010400b8386001c0008009001600349998077011200cc098883900fe23d2006c0010016001c00688f5006606e4a05400d8076002c004821f0386001c000800d025202c4009940b1c8e173c04b88c9016a0c3403180ed0092019a006c00b0012087c0038001001a011c098801700a200440e18be900b2016a006c0132816043472388ef012e01b4464400b8012070c003820f004e014c01980730016008c933805f008e003c03c8075015a1a0c8e4400b83860024013821f0456001c00080170512002c0718045001a024c033893a801b002401380170512070c029800d00e5005e003810300e1002e0e1800900a601cc0138033043e001c000801305120b44005808d085a48ac493401583564bac59e8e948023121c898400d80260d0400482d100661b540188065012e22f44eb809d1d01002e01986d5013200c404b400780020374002813124fe00541448e150146020493d821f00ce3ffc262805d031e472c9f04001800e0054000800b06e6001a005c011001600340948001000e00dc26a820f008e002400b822300ae2fa403c802503c6151402587908023087c005800d000e00dc0948747007608ac04384c5098600dc0218d3a801b0044003837300190046003800b006e00540068011009a00ec10f84a1029e0a24052820d0f0603dc69b4011800e002c01b8222801b0474003400b800e3854003818d0001001e003801b001a0044014800b02522dbc9338dcd0cae00f402088748023001c00681a900360044003800d010a002c094839f1caa0dac034400d8036066400d8755003600fc003800b02520034115824108d2007a006c00b0036003401d91fd1b422e840558034803700ac0058007003a499c96c801b2762000200ec02b0072002c003822d001200bc115821f000212d400e8497093638a41c880610d2a00cc02a83cd07a6106c4af80bc80c3022c00140398386006e0058007025208b4004802f045601c401c805917d2000c00480690036023a01cc009005e002c10f807d047a35a2017c007008e121c1cf401f80121f0404140178122035a006c047000d002e116800a800f001c1168005001a38742fc400d800e08b41158017222a35fc0e18033000a17e4956839f082a49040064017802e087c003822d006600142fc806b1c5200e200bc289007601341168007043e08ac00b8093038600142fc92ad00b200bc10940178512004c004803b009a087c11581c3000e08b40198005016617e402c8061005e025436a807a800f005c1168005045600ac0348009000e006e208841a802f08b4115801700360f7c7ab80050056002405b841b000d006e1168017003608b400b80050171005e00f801680230a34008401d851a0072048c23301350236048801680e301c400b4067811a019a04bc097002d0226146808880ab0a3402a40b9851a09fa01cc28d007102de14680c0816b0e1403340b184660942057c33b00cd02ae0eb801681530a341104045808a019a053c13d002d0296033839b002d024e0338a83002d022e146884c80fb0a9c00b4077851a51e2035c28d23c90196847806680c73e7c00b40618f16019a02ec6a900cd016614d801680af0a6400b404d837a005a024c0c300cd00ee0dd8016806b08cc0ec403183ee019a00fc1c3000a002410f822b037a06ec018801f0076007c00140318012087c009803508021e0c16e803101d900d60dd81bd04560014004821f006a00ee1528299012600be1cf8e891d3600ec052402198de00840174035800a000a017cc6f1a0200bc69593b5214a129437740318616431c74188d08047004c16b80088037018c009400580161c2400d8005004e017c035400f801e0964125809a800b002c02b80a30016006c0028193069e008c02f80311c3a0c02018c05f051a17cc95281cc8047006c051828d001600141a7834d05d6357c0308fa4800b008c01980050016357a011c01b0062017c0058023069e00d421383a4806b028c14680650036092c03380a3051a00c402f800b11ea008c13e803513060cac3e6812706f225fa018c00b11ea09f40518031043e00240249159005d0126004827d051a260c11c80d309ba449c6234031804620b4105807c8037002c051828d00620a5400d804900d500c6018800b01460b2413e8295059623d4009831f20f21c6c383829080931a4c03b944b0ab20152018c0a3052a00cc0098031013e) (q (ReplayFast.packedGroup 2 0x1400a400180020d240148007000649fc00d400780460012001c033000500060048349005200440038015000a13541a6834f000200741b1800d015e3dc41ae80190041001e0088349003a00a4013835324fe001c00282db0026013a008c0090692040c0028015001200a41a48103000a499c00b832b0022) (ReplayFast.packedGroup 1 0x5200040ef800300490006014800101ba000e005800480030024094801f001e002400083490206)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28941 : (runProg 6 (evenMask 217) (s28941,get4 s28941 0) p28941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h34 h42 h44 h76 h82 h84 h88 h94 h98 h102 h104 h106
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u41 := (R u44 (R u42 (R u34 Z2138 34) 42) 44)
  have u46 := (R u44 (R u42 (R u34 Z2147 34) 42) 44)
  have u58 := (R u44 (R u42 (R u34 Z2150 34) 42) 44)
  have u10 := (R u44 (R u42 (R u34 Z2151 34) 42) 44)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s28941 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4757,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1059,Z5365,Z1059,Z1059⟩,⟨Z2125,(R Z6736 u10 10),Z2125,Z2125⟩,(R u63 Z3125 63)⟩,⟨⟨Z244,(R (R Z4952 u12 12) u76 76),Z244,Z244⟩,⟨Z1280,Z5660,Z1280,Z1280⟩,⟨(R u104 Z2494 104),(R Z6990 u94 94),(R u104 Z2494 104),(R u104 Z2494 104)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5027 u12 12) u76 76) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1496 u94 94),Z5870,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2707 49),(R Z7423 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3540⟩,⟨⟨(R u79 Z744 79),Z5155,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,Z6302,Z1817,Z1817⟩,(R u88 Z2900 88),Z3829⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4872 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1105 88),Z5393,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u44 (R u42 Z2243 42) 44),(R Z6817 u58 58),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,(R Z3199 u58 58)⟩,⟨⟨Z285,(R (R (R Z4970 u12 12) u76 76) u102 102),Z285,Z285⟩,⟨(R u82 Z1329 82),(R Z5721 u102 102),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7067 u10 10) u58 58),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3318⟩,⟨⟨(R u79 Z555 79),(R (R Z5050 u12 12) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1514,(R Z6027 u58 58),Z1514,Z1514⟩,⟨Z2769,(R Z7632 u58 58),Z2769,Z2769⟩,Z3619⟩,⟨⟨(R u15 Z766 15),(R Z5206 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,Z6482,Z1871,Z1871⟩,Z2961,Z3877⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4918 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1159 88),Z5521,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2329,(R Z6878 u46 46),Z2329,Z2329⟩,(R Z3229 u94 94)⟩,⟨⟨(R u79 Z335 79),(R (R Z4988 u12 12) u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1389,(R Z5759 u102 102),Z1389,Z1389⟩,⟨(R u113 Z2621 113),(R (R Z7125 u10 10) u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3378⟩,⟨⟨(R u79 Z658 79),(R Z5079 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1618,Z6095,Z1618,Z1618⟩,⟨(R u63 Z2811 63),(R Z7687 u58 58),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3677⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u84 84),(R Z5266 u84 84),(R (R u82 (R Z912 u81 81) 82) u84 84),(R (R u82 (R Z912 u81 81) 82) u84 84)⟩,⟨(R u34 Z1930 34),(R Z6615 u46 46),(R u34 Z1930 34),(R u34 Z1930 34)⟩,(R u63 Z3025 63),(R (R Z4100 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4935 u12 12) u76 76) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 (R Z1230 u84 84) 88),Z5562,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6921 u94 94),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u88 Z391 88),(R (R Z5009 u12 12) u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1424,(R Z5791 u102 102),Z1424,Z1424⟩,⟨Z2667,(R (R Z7172 u10 10) u58 58),Z2667,Z2667⟩,Z3465⟩,⟨⟨(R Z718 u94 94),Z5130,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1786 u33 33),(R Z6139 u10 10),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2870,Z7815,Z2870,Z2870⟩,Z3763⟩,⟨⟨(R Z969 u81 81),Z5328,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 Z2062 104),(R Z6706 u58 58),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u44 Z3091 44),(R (R Z4735 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z4782 u84 84),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z1072 u81 81),Z5370,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z2134 u106 106),(R Z6745 u10 10),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3151 127)⟩,⟨⟨Z262,(R (R (R Z4957 u12 12) u76 76) u102 102),Z262,Z262⟩,⟨(R Z1286 u81 81),Z5671,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u49 Z2518 49),(R Z7012 u46 46),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z506 u76 76),(R (R Z5032 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1502,Z5970,Z1502,Z1502⟩,⟨(R u113 Z2732 113),(R Z7441 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3572⟩,⟨⟨(R u79 Z748 79),(R Z5164 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u34 Z1822 34),Z6338,(R u34 Z1822 34),(R u34 Z1822 34)⟩,(R u104 (R u88 Z2905 88) 104),Z3837⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4894,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1112,Z5415,Z1112,Z1112⟩,⟨(R u44 Z2248 44),Z6827,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R (R Z3203 u46 46) u58 58)⟩,⟨⟨(R Z295 u102 102),(R (R Z4975 u12 12) u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1341,Z5730,Z1341,Z1341⟩,⟨(R u49 (R u34 Z2547 34) 49),(R (R Z7106 u10 10) u58 58),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,Z3325⟩,⟨⟨Z618,(R (R Z5054 u12 12) u76 76),Z618,Z618⟩,⟨Z1518,Z6042,Z1518,Z1518⟩,⟨Z2781,(R Z7640 u94 94),Z2781,Z2781⟩,Z3635⟩,⟨⟨(R u79 Z787 79),(R Z5225 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1894 u33 33),(R Z6492 u58 58),(R Z1894 u33 33),(R Z1894 u33 33)⟩,Z3002,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4922 u12 12) u76 76) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,Z5531,Z1181,Z1181⟩,⟨Z2340,(R Z6883 u58 58),Z2340,Z2340⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z344 79),(R (R Z4992 u12 12) u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1394,Z5764,Z1394,Z1394⟩,⟨(R u113 Z2632 113),(R (R Z7144 u10 10) u58 58),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3394⟩,⟨⟨(R (R Z693 u10 10) u46 46),Z5086,(R (R Z693 u10 10) u46 46),(R (R Z693 u10 10) u46 46)⟩,⟨(R Z1630 u24 24),(R Z6106 u10 10),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2834 127),(R (R (R Z7722 u41 41) u58 58) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3686⟩,⟨⟨Z917,(R Z5272 u84 84),Z917,Z917⟩,⟨(R (R Z1948 u40 40) u46 46),Z6624,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R u127 Z3045 127),(R (R Z4116 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4939 u12 12) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z5583,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6943,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z5013 u12 12) u76 76),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1442 u84 84),(R Z5803 u102 102),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2681,Z7305,Z2681,Z2681⟩,Z3501⟩,⟨⟨(R Z722 u94 94),Z5137,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1791 u33 33),(R (R Z6156 u10 10) u46 46),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7841 u41 41) u58 58),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3773⟩,⟨⟨Z990,Z5337,Z990,Z990⟩,⟨(R u104 Z2066 104),(R Z6712 u58 58),(R u104 Z2066 104),(R u104 Z2066 104)⟩,Z3106,(R (R Z4739 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4814,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1084,Z5374,Z1084,Z1084⟩,⟨Z2229,Z6777,Z2229,Z2229⟩,(R u127 Z3162 127)⟩,⟨⟨Z270,(R (R Z4962 u12 12) u76 76),Z270,Z270⟩,⟨(R (R (R Z1314 u10 10) u18 18) u58 58),Z5700,(R (R (R Z1314 u10 10) u18 18) u58 58),(R (R (R Z1314 u10 10) u18 18) u58 58)⟩,⟨(R u113 Z2527 113),(R (R Z7026 u41 41) u58 58),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z510 u106 106),(R (R Z5042 u12 12) u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1506,(R Z5987 u94 94),Z1506,Z1506⟩,⟨(R u113 Z2743 113),(R Z7488 u58 58),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3589⟩,⟨⟨(R u79 Z752 79),Z5171,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u44 (R u34 Z1833 34) 44),Z6402,(R u44 (R u34 Z1833 34) 44),(R u44 (R u34 Z1833 34) 44)⟩,(R u113 Z2943 113),Z3861⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4907 u12 12) u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1121 82),(R Z5455 u102 102),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u44 (R u42 Z2256 42) 44),(R (R Z6835 u46 46) u94 94),(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,Z3214⟩,⟨⟨(R u15 Z302 15),(R (R Z4979 u12 12) u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1370,Z5749,Z1370,Z1370⟩,⟨(R u113 Z2572 113),(R (R Z7112 u10 10) u41 41),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3341⟩,⟨⟨(R u15 Z630 15),(R Z5059 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6058 u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2797,(R Z7663 u46 46),Z2797,Z2797⟩,Z3644⟩,⟨⟨(R u79 Z794 79),(R Z5234 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1912,(R Z6526 u94 94),Z1912,Z1912⟩,(R Z3012 u106 106),(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨Z153,(R (R (R Z4926 u12 12) u76 76) u84 84),Z153,Z153⟩,⟨(R u88 Z1216 88),Z5538,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2344,(R Z6893 u10 10),Z2344,Z2344⟩,(R u63 Z3244 63)⟩,⟨⟨Z364,(R (R Z5000 u12 12) u76 76),Z364,Z364⟩,⟨Z1399,Z5775,Z1399,Z1399⟩,⟨(R u113 Z2636 113),(R (R Z7151 u10 10) u58 58),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3451⟩,⟨⟨(R (R Z697 u10 10) u46 46),Z5105,(R (R Z697 u10 10) u46 46),(R (R Z697 u10 10) u46 46)⟩,⟨(R Z1655 u94 94),(R Z6120 u10 10),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u127 Z2846 127),(R Z7730 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3735⟩,⟨⟨Z941,(R (R Z5283 u84 84) u102 102),Z941,Z941⟩,⟨(R u104 Z2004 104),(R Z6664 u41 41),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u127 Z3056 127),Z4560⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z4943 u12 12) u76 76) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1254,(R Z5599 u102 102),Z1254,Z1254⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6974,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z5018 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1447,(R Z5814 u102 102),Z1447,Z1447⟩,⟨Z2694,(R Z7342 u58 58),Z2694,Z2694⟩,Z3519⟩,⟨⟨(R u15 Z730 15),Z5143,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1800,(R Z6162 u10 10),Z1800,Z1800⟩,⟨(R u104 Z2888 104),(R Z7852 u58 58),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3800⟩,⟨⟨Z1046,Z5353,Z1046,Z1046⟩,⟨(R u104 Z2076 104),Z6718,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3115,(R (R Z4743 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1099 u18 18) u24 24),Z5380,(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨(R Z2237 u108 108),Z6784,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3166 127)⟩,⟨⟨Z275,(R (R Z4966 u12 12) u76 76),Z275,Z275⟩,⟨(R u82 Z1322 82),Z5709,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u113 Z2532 113),(R Z7035 u58 58),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z525 15),(R (R Z5046 u12 12) u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1510,Z6022,Z1510,Z1510⟩,⟨Z2753,(R Z7611 u58 58),Z2753,Z2753⟩,Z3615⟩,⟨⟨Z758,Z5192,Z758,Z758⟩,⟨(R u104 Z1851 104),Z6442,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u113 Z2953 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4911 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),(R Z5464 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2319 u46 46),Z6853,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R Z3225 u94 94)⟩,⟨⟨(R u15 Z320 15),(R (R Z4983 u12 12) u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1381,(R Z5755 u102 102),Z1381,Z1381⟩,⟨(R u49 Z2596 49),(R (R Z7117 u10 10) u58 58),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3359⟩,⟨⟨(R u79 Z647 79),Z5074,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6086 u46 46),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2803 u102 102),(R Z7683 u46 46),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3665⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5247 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1919 u102 102),Z6590,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R Z3016 u106 106),(R (R Z4084 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4931 u12 12) u76 76) u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u88 Z1223 88),Z5550,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2378,(R Z6899 u10 10),Z2378,Z2378⟩,(R u127 Z3250 127)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5004 u12 12) u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1407,Z5785,Z1407,Z1407⟩,⟨Z2660,(R (R Z7168 u10 10) u46 46),Z2660,Z2660⟩,Z3458⟩,⟨⟨Z708,Z5114,Z708,Z708⟩,⟨(R u42 (R u34 Z1723 34) 42),(R (R Z6127 u10 10) u94 94),(R u42 (R u34 Z1723 34) 42),(R u42 (R u34 Z1723 34) 42)⟩,⟨(R u127 Z2852 127),(R Z7795 u58 58),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3759⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z5309 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 Z2010 104),(R Z6695 u46 46),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u127 Z3063 127),Z4700⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4948 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1267,Z5653,Z1267,Z1267⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6981 u58 58),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5023 u12 12) u76 76) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1491,Z5833,Z1491,Z1491⟩,⟨(R Z2698 u84 84),Z7395,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3528⟩,⟨⟨(R u15 Z739 15),Z5147,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1812,(R (R Z6168 u10 10) u58 58),Z1812,Z1812⟩,(R u104 (R u88 Z2895 88) 104),Z3817⟩,⟨⟨Z1052,Z5360,Z1052,Z1052⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6723,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,(R Z3121 u108 108),(R (R Z4748 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4758,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1064,Z5367,Z1064,Z1064⟩,⟨(R Z2130 u106 106),(R (R Z6737 u10 10) u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3127 63)⟩,⟨⟨Z247,(R (R Z4953 u12 12) u76 76),Z247,Z247⟩,⟨(R Z1282 u81 81),Z5661,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u104 Z2495 104),(R (R Z6991 u58 58) u94 94),(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R u63 Z3272 63)⟩,⟨⟨Z455,(R (R (R Z5028 u12 12) u76 76) u102 102),Z455,Z455⟩,⟨(R Z1497 u94 94),Z5954,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2719 49),Z7426,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3542⟩,⟨⟨(R u79 Z745 79),Z5156,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1818,Z6319,Z1818,Z1818⟩,(R u104 (R u88 Z2901 88) 104),Z3830⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z4874 u102 102),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u88 Z1106 88),Z5408,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u44 (R u42 Z2244 42) 44),(R Z6818 u94 94),(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,(R (R Z3200 u46 46) u58 58)⟩,⟨⟨Z287,(R (R Z4971 u12 12) u76 76),Z287,Z287⟩,⟨Z1330,(R Z5722 u102 102),Z1330,Z1330⟩,⟨Z2541,(R Z7070 u10 10),Z2541,Z2541⟩,Z3319⟩,⟨⟨(R u79 Z556 79),(R (R Z5051 u12 12) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1515,(R Z6031 u10 10),Z1515,Z1515⟩,⟨Z2773,(R Z7635 u94 94),Z2773,Z2773⟩,Z3620⟩,⟨⟨(R u15 Z767 15),(R Z5212 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1873,Z6486,Z1873,Z1873⟩,Z2992,Z3878⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4919 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1161 88),Z5522,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2330,(R Z6879 u46 46),Z2330,Z2330⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z340 79),(R (R Z4989 u12 12) u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1390,(R Z5760 u102 102),Z1390,Z1390⟩,⟨(R u113 Z2622 113),(R (R Z7126 u10 10) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3380⟩,⟨⟨(R u79 Z659 79),Z5080,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1627 u24 24),(R Z6098 u58 58),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z2814 63),(R Z7702 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3680⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u84 84),(R Z5267 u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨(R u34 Z1931 34),Z6618,(R u34 Z1931 34),(R u34 Z1931 34)⟩,(R u63 Z3030 63),(R (R Z4104 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4936 u12 12) u76 76) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5563,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R Z2397 u106 106),Z6929,(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u104 Z392 104),(R (R Z5010 u12 12) u76 76),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1427,(R Z5792 u102 102),Z1427,Z1427⟩,⟨Z2670,Z7295,Z2670,Z2670⟩,Z3467⟩,⟨⟨Z719,Z5134,Z719,Z719⟩,⟨(R Z1787 u33 33),(R (R Z6147 u10 10) u41 41),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R Z2880 u40 40),(R Z7817 u58 58),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3764⟩,⟨⟨Z978,Z5329,Z978,Z978⟩,⟨(R u104 Z2063 104),(R Z6707 u58 58),(R u104 Z2063 104),(R u104 Z2063 104)⟩,(R Z3093 u58 58),(R (R Z4736 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4788,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1074 u81 81),Z5371,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2135,(R Z6746 u10 10),Z2135,Z2135⟩,(R u127 Z3152 127)⟩,⟨⟨Z263,(R (R Z4958 u12 12) u76 76),Z263,Z263⟩,⟨(R Z1287 u81 81),(R Z5672 u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z7013,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5033 u12 12) u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1503,Z5978,Z1503,Z1503⟩,⟨(R u113 Z2733 113),(R (R Z7443 u58 58) u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3575⟩,⟨⟨(R u79 Z749 79),Z5166,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u44 Z1827 44),Z6342,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2912,Z3854⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R (R Z4904 u12 12) u76 76) u84 84),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u88 (R u82 Z1114 82) 88),(R Z5422 u102 102),(R u88 (R u82 Z1114 82) 88),(R u88 (R u82 Z1114 82) 88)⟩,⟨(R u44 Z2250 44),(R Z6828 u58 58),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3208⟩,⟨⟨(R Z296 u102 102),(R (R Z4976 u12 12) u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1343,Z5731,Z1343,Z1343⟩,⟨(R u113 Z2568 113),(R (R Z7107 u10 10) u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3326⟩,⟨⟨(R u15 Z619 15),(R (R Z5055 u12 12) u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1519,Z6043,Z1519,Z1519⟩,⟨Z2788,(R Z7641 u94 94),Z2788,Z2788⟩,Z3639⟩,⟨⟨(R u79 Z788 79),(R (R Z5226 u84 84) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1896 u33 33),(R Z6498 u94 94),(R Z1896 u33 33),(R Z1896 u33 33)⟩,Z3004,Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4923 u12 12) u76 76) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1210 88),Z5532,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2341,(R Z6886 u10 10),Z2341,Z2341⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4993 u12 12) u76 76) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1395,Z5766,Z1395,Z1395⟩,⟨(R u113 Z2633 113),(R (R Z7146 u10 10) u41 41),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3395⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z5087,(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨(R Z1631 u24 24),(R Z6110 u10 10),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z2837 127),(R (R Z7727 u46 46) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3688⟩,⟨⟨Z922,(R Z5275 u84 84),Z922,Z922⟩,⟨Z1977,(R Z6627 u58 58),Z1977,Z1977⟩,(R u127 Z3049 127),(R (R Z4120 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4940 u12 12) u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1235,Z5585,Z1235,Z1235⟩,⟨Z2401,(R Z6945 u58 58),Z2401,Z2401⟩,(R u127 Z3259 127)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z5015 u12 12) u76 76),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5807 u102 102),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2684,(R Z7331 u58 58),Z2684,Z2684⟩,Z3508⟩,⟨⟨(R Z723 u94 94),Z5138,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1796,(R Z6158 u10 10),Z1796,Z1796⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7842 u41 41) u58 58),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3793⟩,⟨⟨(R Z995 u24 24),Z5339,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u104 Z2073 104),(R Z6713 u10 10),(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z3108,(R (R Z4740 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4825,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1085,Z5377,Z1085,Z1085⟩,⟨Z2230,(R Z6778 u58 58),Z2230,Z2230⟩,(R u127 Z3163 127)⟩,⟨⟨Z271,(R (R Z4963 u12 12) u76 76),Z271,Z271⟩,⟨(R u82 Z1316 82),Z5704,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u113 Z2528 113),(R Z7031 u46 46),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3296 127)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5043 u12 12) u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1507,Z5994,Z1507,Z1507⟩,⟨(R u113 Z2744 113),(R Z7577 u58 58),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3596⟩,⟨⟨(R u79 Z753 79),Z5187,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u34 Z1834 34),Z6414,(R u34 Z1834 34),(R u34 Z1834 34)⟩,(R u113 Z2946 113),Z3862⟩⟩,⟨⟨⟨Z88,(R (R Z4908 u12 12) u76 76),Z88,Z88⟩,⟨Z1129,Z5456,Z1129,Z1129⟩,⟨(R u44 Z2259 44),(R Z6836 u94 94),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3215⟩,⟨⟨(R u15 Z305 15),(R (R Z4980 u12 12) u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1371,Z5751,Z1371,Z1371⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z7114 u10 10) u46 46),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3351⟩,⟨⟨(R u15 Z634 15),(R Z5061 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6067,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2800 u102 102),Z7665,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3645⟩,⟨⟨(R Z810 u76 76),(R Z5235 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1913,(R (R Z6531 u58 58) u94 94),Z1913,Z1913⟩,Z3013,(R (R Z4052 u12 12) u76 76)⟩⟩,⟨⟨⟨Z160,(R (R (R Z4927 u12 12) u76 76) u84 84),Z160,Z160⟩,⟨(R u88 Z1217 88),Z5541,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2345,(R (R Z6895 u10 10) u41 41),Z2345,Z2345⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z375 u40 40),(R (R Z5001 u12 12) u76 76),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1401,Z5779,Z1401,Z1401⟩,⟨Z2645,(R (R (R Z7159 u10 10) u41 41) u46 46),Z2645,Z2645⟩,Z3452⟩,⟨⟨Z702,(R Z5106 u102 102),Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6122 u10 10),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2847 127),(R (R Z7731 u58 58) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3739⟩,⟨⟨Z960,(R (R Z5284 u84 84) u102 102),Z960,Z960⟩,⟨(R u104 Z2006 104),(R Z6667 u41 41),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u127 Z3057 127),Z4572⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4944 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1262,(R Z5608 u102 102),Z1262,Z1262⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6978 u46 46),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3264⟩,⟨⟨(R u65 Z437 65),(R (R Z5019 u12 12) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1452,Z5823,Z1452,Z1452⟩,⟨(R Z2695 u84 84),(R (R Z7349 u46 46) u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3521⟩,⟨⟨(R u15 Z732 15),Z5144,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,(R Z6163 u10 10),Z1808,Z1808⟩,(R u88 Z2889 88),Z3810⟩,⟨⟨Z1048,(R Z5354 u102 102),Z1048,Z1048⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6719,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,(R Z3118 u108 108),(R (R Z4745 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4859 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1100 u24 24),Z5381,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2238 u108 108),Z6790,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3175⟩,⟨⟨Z276,(R (R Z4967 u12 12) u76 76),Z276,Z276⟩,⟨(R u82 Z1323 82),Z5712,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u113 Z2534 113),(R Z7036 u58 58),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z5047 u12 12) u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1511,Z6023,Z1511,Z1511⟩,⟨Z2756,(R (R Z7629 u46 46) u58 58),Z2756,Z2756⟩,Z3616⟩,⟨⟨(R u15 Z760 15),(R Z5197 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1854,Z6444,Z1854,Z1854⟩,(R u113 Z2955 113),Z3873⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4912 u12 12) u76 76) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1154 u24 24),Z5465,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2326,Z6854,Z2326,Z2326⟩,(R Z3226 u94 94)⟩,⟨⟨(R u79 Z328 79),(R (R Z4985 u12 12) u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1382,(R Z5756 u102 102),Z1382,Z1382⟩,⟨(R u49 Z2597 49),(R (R Z7119 u10 10) u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3372⟩,⟨⟨(R u79 Z648 79),Z5076,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6087 u46 46),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2804 u102 102),(R (R Z7684 u46 46) u58 58),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3668⟩,⟨⟨(R u82 Z907 82),(R Z5257 u84 84),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R Z1920 u102 102),Z6596,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R Z3017 u106 106),(R (R (R Z4085 u12 12) u76 76) u102 102)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R (R Z4932 u12 12) u76 76) u84 84),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u88 Z1224 88),(R Z5551 u102 102),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2384,(R (R Z6900 u10 10) u58 58),Z2384,Z2384⟩,(R u127 Z3251 127)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5006 u12 12) u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1409,Z5787,Z1409,Z1409⟩,⟨Z2664,(R (R (R Z7169 u10 10) u46 46) u58 58),Z2664,Z2664⟩,Z3460⟩,⟨⟨Z710,Z5127,Z710,Z710⟩,⟨(R u34 (R Z1735 u33 33) 34),(R (R Z6128 u10 10) u94 94),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨Z2855,(R Z7806 u41 41),Z2855,Z2855⟩,Z3760⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z5312 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u104 Z2013 104),(R (R Z6700 u46 46) u58 58),(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z3068,Z4708⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4949 u12 12) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1268,(R Z5654 u102 102),Z1268,Z1268⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6984 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5024 u12 12) u76 76) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1492,Z5834,Z1492,Z1492⟩,⟨(R Z2699 u84 84),(R Z7396 u58 58),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3531⟩,⟨⟨(R u15 Z741 15),(R Z5148 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1813,(R Z6280 u46 46),Z1813,Z1813⟩,(R u104 Z2897 104),Z3826⟩,⟨⟨Z1053,Z5361,Z1053,Z1053⟩,⟨(R u104 Z2081 104),(R Z6727 u46 46),(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R Z3122 u108 108),(R (R Z4749 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4767,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1070 u81 81),Z5368,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2131 u106 106),(R Z6739 u10 10),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 Z3128 63)⟩,⟨⟨Z249,(R (R Z4955 u12 12) u76 76),Z249,Z249⟩,⟨(R Z1283 u81 81),Z5662,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R Z2503 u108 108),Z7006,(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u63 Z3273 63)⟩,⟨⟨Z491,(R (R Z5030 u12 12) u76 76),Z491,Z491⟩,⟨Z1499,Z5955,Z1499,Z1499⟩,⟨(R u113 Z2727 113),Z7431,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3543⟩,⟨⟨(R u79 Z746 79),(R Z5157 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u44 (R u34 Z1820 34) 44),(R Z6328 u41 41),(R u44 (R u34 Z1820 34) 44),(R u44 (R u34 Z1820 34) 44)⟩,(R u88 Z2903 88),Z3831⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4877,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u82 Z1108 82),Z5412,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u44 (R u42 Z2245 42) 44),Z6820,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,(R Z3201 u46 46)⟩,⟨⟨Z290,(R (R Z4973 u12 12) u76 76),Z290,Z290⟩,⟨(R u82 Z1334 82),(R Z5723 u102 102),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u49 Z2542 49),(R (R Z7071 u10 10) u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3320⟩,⟨⟨(R u79 Z557 79),(R (R Z5052 u12 12) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1516,(R Z6032 u10 10),Z1516,Z1516⟩,⟨Z2776,(R (R Z7637 u41 41) u94 94),Z2776,Z2776⟩,Z3632⟩,⟨⟨(R u15 Z768 15),(R Z5218 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1892 u33 33),Z6488,(R Z1892 u33 33),(R Z1892 u33 33)⟩,Z2995,Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4920 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1162 88),Z5526,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2338,Z6881,Z2338,Z2338⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z341 79),(R (R Z4990 u12 12) u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1392,Z5762,Z1392,Z1392⟩,⟨(R u113 Z2623 113),(R (R (R Z7127 u10 10) u58 58) u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3392⟩,⟨⟨(R u79 Z660 79),Z5084,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1628 u24 24),(R Z6099 u58 58),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 Z2815 63),(R Z7709 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3682⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R Z5268 u84 84) u102 102),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1934,Z6619,Z1934,Z1934⟩,(R u63 Z3031 63),(R (R Z4108 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4937 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 Z1232 88),Z5565,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z2398 u102 102),Z6930,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u88 Z393 88),(R (R Z5011 u12 12) u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1433,(R Z5795 u102 102),Z1433,Z1433⟩,⟨Z2671,(R Z7296 u94 94),Z2671,Z2671⟩,Z3498⟩,⟨⟨(R Z720 u94 94),Z5135,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1788 u33 33),(R (R Z6148 u10 10) u41 41),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R Z2881 u24 24),(R (R Z7838 u41 41) u46 46),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3765⟩,⟨⟨Z979,(R Z5331 u102 102),Z979,Z979⟩,⟨(R u104 Z2064 104),(R Z6710 u58 58),(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3099,(R (R Z4737 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4789,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1075 u81 81),Z5372,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2189,(R (R Z6747 u10 10) u58 58),Z2189,Z2189⟩,(R u127 Z3153 127)⟩,⟨⟨Z267,(R (R Z4960 u12 12) u76 76),Z267,Z267⟩,⟨Z1288,(R Z5679 u102 102),Z1288,Z1288⟩,⟨(R u113 Z2525 113),(R Z7015 u58 58),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3293 127)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5034 u12 12) u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1504,Z5982,Z1504,Z1504⟩,⟨(R u113 Z2738 113),Z7458,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3577⟩,⟨⟨(R u79 Z750 79),Z5167,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1828,(R Z6346 u58 58),Z1828,Z1828⟩,(R (R Z2935 u41 41) u58 58),Z3859⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4905 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u82 Z1115 82) 88),Z5430,(R u88 (R u82 Z1115 82) 88),(R u88 (R u82 Z1115 82) 88)⟩,⟨(R u44 (R u42 Z2253 42) 44),(R Z6830 u94 94),(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,Z3209⟩,⟨⟨(R Z297 u102 102),(R (R Z4977 u12 12) u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1366,Z5744,Z1366,Z1366⟩,⟨(R u113 Z2569 113),(R Z7109 u10 10),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3327⟩,⟨⟨(R u15 Z621 15),(R (R Z5056 u12 12) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1520,Z6050,Z1520,Z1520⟩,⟨Z2790,(R (R Z7642 u58 58) u94 94),Z2790,Z2790⟩,Z3641⟩,⟨⟨(R u79 Z792 79),(R Z5231 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1897 u33 33),(R Z6503 u94 94),(R Z1897 u33 33),(R Z1897 u33 33)⟩,Z3006,Z3885⟩⟩,⟨⟨⟨Z139,(R (R (R Z4924 u12 12) u76 76) u84 84),Z139,Z139⟩,⟨(R u88 Z1211 88),(R Z5533 u102 102),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2342,(R Z6889 u10 10),Z2342,Z2342⟩,(R u63 Z3239 63)⟩,⟨⟨Z349,(R (R Z4998 u12 12) u76 76),Z349,Z349⟩,⟨Z1396,Z5767,Z1396,Z1396⟩,⟨(R u113 Z2634 113),(R Z7149 u10 10),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3397⟩,⟨⟨(R Z695 u46 46),Z5103,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u88 Z1649 88),(R Z6112 u10 10),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u127 Z2840 127),(R (R Z7728 u46 46) u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3716⟩,⟨⟨Z924,(R (R Z5281 u84 84) u102 102),Z924,Z924⟩,⟨(R Z2001 u40 40),(R (R Z6660 u41 41) u46 46),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z3050 127),Z4149⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4941 u12 12) u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1236,(R Z5589 u102 102),Z1236,Z1236⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6970 u58 58),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z5016 u12 12) u76 76),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5811 u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2687,(R Z7332 u94 94),Z2687,Z2687⟩,Z3510⟩,⟨⟨(R u15 Z726 15),(R Z5139 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1798,(R Z6159 u10 10),Z1798,Z1798⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7849 u46 46),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3794⟩,⟨⟨Z1023,Z5341,Z1023,Z1023⟩,⟨(R u104 Z2074 104),Z6715,(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3110,(R (R Z4741 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4849,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1086,Z5378,Z1086,Z1086⟩,⟨Z2235,Z6781,Z2235,Z2235⟩,(R u127 Z3164 127)⟩,⟨⟨Z272,(R (R Z4964 u12 12) u76 76),Z272,Z272⟩,⟨Z1317,Z5707,Z1317,Z1317⟩,⟨(R u113 Z2530 113),(R Z7032 u46 46),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3297 127)⟩,⟨⟨Z512,(R (R Z5044 u12 12) u76 76),Z512,Z512⟩,⟨Z1508,Z5999,Z1508,Z1508⟩,⟨(R u113 Z2745 113),(R (R Z7587 u58 58) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3613⟩,⟨⟨(R u79 Z754 79),Z5189,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u44 Z1838 44),Z6419,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u113 Z2947 113),Z3864⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4909 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1141,Z5462,Z1141,Z1141⟩,⟨Z2295,(R Z6837 u94 94),Z2295,Z2295⟩,Z3217⟩,⟨⟨(R u15 Z308 15),(R (R Z4981 u12 12) u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1375,Z5752,Z1375,Z1375⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z7115 u10 10),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3352⟩,⟨⟨(R u79 Z645 79),(R Z5062 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6071,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2801,(R (R Z7674 u41 41) u46 46),Z2801,Z2801⟩,Z3661⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5237 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1917,Z6571,Z1917,Z1917⟩,(R Z3014 u106 106),(R (R Z4057 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R (R Z4928 u12 12) u76 76) u84 84) u102 102),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 Z1218 88),(R Z5542 u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2347,(R (R Z6897 u10 10) u46 46),Z2347,Z2347⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5002 u12 12) u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1403,Z5780,Z1403,Z1403⟩,⟨Z2647,(R (R Z7161 u10 10) u41 41),Z2647,Z2647⟩,Z3455⟩,⟨⟨Z704,Z5109,Z704,Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6124 u10 10),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2849 127),(R (R Z7732 u58 58) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3756⟩,⟨⟨Z961,(R Z5288 u84 84),Z961,Z961⟩,⟨(R u104 Z2007 104),(R Z6690 u46 46),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u127 Z3061 127),Z4640⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4946 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1264,Z5615,Z1264,Z1264⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6979,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z440 65),(R (R Z5020 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1471,Z5824,Z1471,Z1471⟩,⟨(R Z2696 u84 84),(R Z7351 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3524⟩,⟨⟨(R u15 Z734 15),Z5145,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1809,(R Z6164 u10 10),Z1809,Z1809⟩,(R u104 Z2891 104),Z3813⟩,⟨⟨Z1049,Z5355,Z1049,Z1049⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z6720 u94 94),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,Z3119,(R (R Z4746 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5386 u102 102),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z2240 u108 108),Z6791,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3177⟩,⟨⟨Z281,(R (R Z4968 u12 12) u76 76),Z281,Z281⟩,⟨Z1324,Z5715,Z1324,Z1324⟩,⟨(R u113 Z2535 113),(R Z7056 u10 10),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3316⟩,⟨⟨(R u79 Z550 79),(R (R Z5048 u12 12) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1512,Z6024,Z1512,Z1512⟩,⟨Z2767,Z7630,Z2767,Z2767⟩,Z3617⟩,⟨⟨(R u15 Z761 15),(R Z5198 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z1863 104),(R Z6446 u58 58),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u113 Z2956 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4915 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1156 88),Z5471,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2327,(R Z6855 u58 58),Z2327,Z2327⟩,(R Z3227 u94 94)⟩,⟨⟨(R u79 Z331 79),(R (R Z4986 u12 12) u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1387,(R Z5757 u102 102),Z1387,Z1387⟩,⟨(R u49 Z2598 49),(R (R Z7120 u10 10) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3373⟩,⟨⟨(R u79 Z656 79),Z5077,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6088 u46 46),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2805 u102 102),Z7685,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3670⟩,⟨⟨(R u82 Z908 82),(R Z5258 u84 84),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R Z1922 u102 102),(R Z6599 u58 58),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3018,(R (R (R Z4088 u12 12) u76 76) u102 102)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4933 u12 12) u76 76) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1228 88),(R Z5556 u102 102),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2390,Z6917,Z2390,Z2390⟩,(R u127 Z3252 127)⟩,⟨⟨(R u88 Z382 88),(R (R Z5007 u12 12) u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1412,Z5788,Z1412,Z1412⟩,⟨Z2665,(R Z7170 u10 10),Z2665,Z2665⟩,Z3462⟩,⟨⟨Z712,Z5128,Z712,Z712⟩,⟨Z1765,(R Z6135 u10 10),Z1765,Z1765⟩,⟨Z2859,(R Z7812 u46 46),Z2859,Z2859⟩,Z3761⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5316,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2029,Z6702,Z2029,Z2029⟩,Z3071,(R (R Z4733 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4950 u12 12) u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1273,Z5655,Z1273,Z1273⟩,⟨Z2454,(R (R Z6988 u46 46) u94 94),Z2454,Z2454⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5025 u12 12) u76 76) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1494 u94 94),Z5853,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2700,(R Z7397 u58 58),Z2700,Z2700⟩,Z3536⟩,⟨⟨(R u79 Z742 79),Z5149,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1814,Z6288,Z1814,Z1814⟩,(R u88 Z2898 88),Z3827⟩,⟨⟨Z1057,Z5363,Z1057,Z1057⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6728,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,(R Z3123 u108 108),(R (R Z4750 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4780 u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1071 u81 81),Z5369,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R Z2133 u106 106),(R (R Z6742 u10 10) u41 41),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u63 Z3140 63)⟩,⟨⟨Z261,(R (R Z4956 u12 12) u76 76),Z261,Z261⟩,⟨(R Z1285 u81 81),Z5666,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u49 Z2510 49),(R Z7010 u41 41),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3274 63)⟩,⟨⟨Z502,(R (R Z5031 u12 12) u76 76),Z502,Z502⟩,⟨Z1501,(R Z5960 u10 10),Z1501,Z1501⟩,⟨(R u113 Z2731 113),Z7432,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3566⟩,⟨⟨(R u79 Z747 79),(R Z5161 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u34 Z1821 34),(R Z6336 u46 46),(R u34 Z1821 34),(R u34 Z1821 34)⟩,(R u104 (R u88 Z2904 88) 104),Z3832⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4879,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z1109 82),Z5414,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u44 Z2247 44),Z6826,(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R (R Z3202 u46 46) u58 58)⟩,⟨⟨Z294,(R (R Z4974 u12 12) u76 76),Z294,Z294⟩,⟨(R Z1337 u94 94),(R Z5724 u102 102),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R (R Z7081 u10 10) u58 58),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,Z3321⟩,⟨⟨(R Z562 u76 76),(R (R Z5053 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1517,Z6039,Z1517,Z1517⟩,⟨Z2778,(R (R Z7639 u46 46) u94 94),Z2778,Z2778⟩,Z3633⟩,⟨⟨(R u79 Z786 79),(R Z5222 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1893 u33 33),(R Z6490 u58 58),(R Z1893 u33 33),(R Z1893 u33 33)⟩,Z2998,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4921 u12 12) u76 76) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1165 88),Z5528,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2339,(R Z6882 u58 58),Z2339,Z2339⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z343 79),(R (R Z4991 u12 12) u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1393,Z5763,Z1393,Z1393⟩,⟨(R u113 Z2624 113),(R Z7142 u10 10),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3393⟩,⟨⟨Z671,Z5085,Z671,Z671⟩,⟨Z1629,(R Z6100 u58 58),Z1629,Z1629⟩,⟨(R u63 Z2826 63),(R Z7710 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3684⟩,⟨⟨(R u82 (R Z915 u81 81) 82),(R Z5269 u84 84),(R u82 (R Z915 u81 81) 82),(R u82 (R Z915 u81 81) 82)⟩,⟨(R u34 Z1943 34),Z6623,(R u34 Z1943 34),(R u34 Z1943 34)⟩,(R u63 Z3037 63),(R (R Z4112 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4938 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5581,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6934,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u104 Z394 104),(R (R (R Z5012 u12 12) u76 76) u102 102),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5802 u102 102),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2678,Z7304,Z2678,Z2678⟩,Z3500⟩,⟨⟨(R Z721 u94 94),Z5136,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1789 u33 33),(R (R Z6155 u10 10) u46 46),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7839 u41 41) u46 46) u58 58),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3769⟩,⟨⟨Z980,Z5336,Z980,Z980⟩,⟨(R u104 Z2065 104),(R Z6711 u58 58),(R u104 Z2065 104),(R u104 Z2065 104)⟩,Z3101,(R (R Z4738 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R Z5373 u102 102),Z1076,Z1076⟩,⟨(R Z2215 u41 41),(R Z6775 u46 46),(R Z2215 u41 41),(R Z2215 u41 41)⟩,(R u127 Z3154 127)⟩,⟨⟨Z268,(R (R Z4961 u12 12) u76 76),Z268,Z268⟩,⟨Z1289,Z5683,Z1289,Z1289⟩,⟨(R u113 Z2526 113),(R Z7025 u41 41),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3294 127)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5035 u12 12) u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1505,(R Z5986 u94 94),Z1505,Z1505⟩,⟨(R u113 Z2739 113),Z7486,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3579⟩,⟨⟨(R u79 Z751 79),Z5168,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u44 (R u34 Z1832 34) 44),(R Z6347 u58 58),(R u44 (R u34 Z1832 34) 44),(R u44 (R u34 Z1832 34) 44)⟩,(R u113 Z2940 113),Z3860⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4906 u12 12) u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u88 Z1118 88),Z5454,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u44 (R u42 Z2254 42) 44),(R (R Z6833 u41 41) u94 94),(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,Z3211⟩,⟨⟨(R Z299 u102 102),(R (R Z4978 u12 12) u76 76),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1369,Z5745,Z1369,Z1369⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z7110 u10 10),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3335⟩,⟨⟨(R u15 Z622 15),(R Z5058 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6054,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2794,Z7657,Z2794,Z2794⟩,Z3642⟩,⟨⟨(R u79 Z793 79),(R Z5232 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1911,(R Z6522 u94 94),Z1911,Z1911⟩,Z3009,Z3886⟩⟩,⟨⟨⟨Z141,(R (R (R Z4925 u12 12) u76 76) u84 84),Z141,Z141⟩,⟨(R u88 Z1212 88),Z5536,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2343,(R (R Z6890 u10 10) u94 94),Z2343,Z2343⟩,(R u63 Z3241 63)⟩,⟨⟨Z353,(R (R Z4999 u12 12) u76 76),Z353,Z353⟩,⟨Z1398,Z5774,Z1398,Z1398⟩,⟨(R u113 Z2635 113),(R Z7150 u10 10),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3399⟩,⟨⟨(R (R Z696 u10 10) u46 46),Z5104,(R (R Z696 u10 10) u46 46),(R (R Z696 u10 10) u46 46)⟩,⟨(R u88 Z1650 88),(R Z6118 u10 10),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u127 Z2841 127),(R (R (R Z7729 u46 46) u58 58) u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3733⟩,⟨⟨Z940,(R (R Z5282 u84 84) u102 102),Z940,Z940⟩,⟨(R Z2002 u40 40),(R Z6662 u41 41),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3051 127),(R Z4556 u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4942 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1251,Z5598,Z1251,Z1251⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6971 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3261 127)⟩,⟨⟨Z406,(R (R Z5017 u12 12) u76 76),Z406,Z406⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5813 u102 102),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2690,Z7341,Z2690,Z2690⟩,Z3517⟩,⟨⟨(R u15 Z728 15),Z5140,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1799,(R Z6160 u10 10),Z1799,Z1799⟩,⟨Z2886,(R (R Z7851 u46 46) u58 58),Z2886,Z2886⟩,Z3799⟩,⟨⟨Z1025,Z5352,Z1025,Z1025⟩,⟨(R u104 Z2075 104),Z6716,(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z3112,(R (R (R Z4742 u12 12) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4856,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1096,Z5379,Z1096,Z1096⟩,⟨(R Z2236 u108 108),(R Z6782 u94 94),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3165 127)⟩,⟨⟨Z273,(R (R Z4965 u12 12) u76 76),Z273,Z273⟩,⟨Z1318,(R Z5708 u102 102),Z1318,Z1318⟩,⟨(R u113 Z2531 113),Z7034,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z524 15),(R (R Z5045 u12 12) u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1509,Z6018,Z1509,Z1509⟩,⟨Z2750,(R Z7604 u58 58),Z2750,Z2750⟩,Z3614⟩,⟨⟨(R u79 Z757 79),Z5191,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z1850 104),Z6438,(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R u113 Z2952 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4910 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1151 u24 24),Z5463,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R Z2318 u41 41) u46 46),(R (R Z6838 u58 58) u94 94),(R (R Z2318 u41 41) u46 46),(R (R Z2318 u41 41) u46 46)⟩,Z3220⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4982 u12 12) u76 76) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1376,(R Z5753 u102 102),Z1376,Z1376⟩,⟨Z2594,(R Z7116 u10 10),Z2594,Z2594⟩,Z3357⟩,⟨⟨(R u79 Z646 79),(R Z5072 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6079 u41 41),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2802 u102 102),(R (R Z7677 u41 41) u58 58),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3663⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5238 u84 84) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1918 u102 102),(R Z6588 u46 46),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R Z3015 u106 106),(R (R Z4072 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,(R (R (R Z4929 u12 12) u76 76) u84 84),Z164,Z164⟩,⟨(R u88 Z1222 88),Z5548,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2377,(R Z6898 u10 10),Z2377,Z2377⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z5003 u12 12) u76 76) u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1405,Z5781,Z1405,Z1405⟩,⟨Z2652,(R (R (R Z7162 u10 10) u41 41) u58 58),Z2652,Z2652⟩,Z3456⟩,⟨⟨Z706,Z5111,Z706,Z706⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6125 u10 10) u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2850 127),Z7794,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3758⟩,⟨⟨Z963,(R Z5290 u84 84),Z963,Z963⟩,⟨(R u104 Z2009 104),(R Z6694 u46 46),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u127 Z3062 127),Z4648⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4947 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1265,(R Z5623 u102 102),Z1265,Z1265⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6980,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5021 u12 12) u76 76) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1490,Z5828,Z1490,Z1490⟩,⟨(R Z2697 u84 84),(R Z7392 u46 46),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3525⟩,⟨⟨(R u15 Z735 15),Z5146,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1811,(R (R Z6166 u10 10) u58 58),Z1811,Z1811⟩,(R u88 Z2892 88),Z3816⟩,⟨⟨Z1051,Z5359,Z1051,Z1051⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6722,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,(R Z3120 u108 108),(R (R Z4747 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4864,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u88 (R u82 Z1103 82) 88),Z5392,(R u88 (R u82 Z1103 82) 88),(R u88 (R u82 Z1103 82) 88)⟩,⟨Z2241,Z6816,Z2241,Z2241⟩,(R (R Z3198 u46 46) u58 58)⟩,⟨⟨Z284,(R (R Z4969 u12 12) u76 76),Z284,Z284⟩,⟨(R u82 Z1328 82),Z5716,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u113 Z2537 113),(R (R Z7057 u10 10) u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3317⟩,⟨⟨(R u79 Z551 79),(R (R Z5049 u12 12) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1513,(R Z6026 u58 58),Z1513,Z1513⟩,⟨Z2768,(R Z7631 u58 58),Z2768,Z2768⟩,Z3618⟩,⟨⟨(R u15 Z762 15),(R Z5205 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6450 u94 94),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u113 Z2958 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4917 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1158 88),Z5484,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2328,Z6861,Z2328,Z2328⟩,(R Z3228 u94 94)⟩,⟨⟨(R u79 Z334 79),(R (R Z4987 u12 12) u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1388,(R Z5758 u102 102),Z1388,Z1388⟩,⟨(R u49 Z2610 49),(R (R (R Z7122 u10 10) u41 41) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3375⟩,⟨⟨(R u79 Z657 79),Z5078,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1606,Z6090,Z1606,Z1606⟩,⟨(R u63 Z2808 63),(R Z7686 u58 58),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3672⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u84 84),(R (R Z5259 u84 84) u102 102),(R (R u82 (R Z911 u81 81) 82) u84 84),(R (R u82 (R Z911 u81 81) 82) u84 84)⟩,⟨Z1923,(R Z6608 u41 41),Z1923,Z1923⟩,(R u63 Z3024 63),(R (R Z4092 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4934 u12 12) u76 76) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5558 u102 102),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6920,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z5008 u12 12) u76 76),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1421,(R Z5790 u102 102),Z1421,Z1421⟩,⟨Z2666,(R (R Z7171 u10 10) u58 58),Z2666,Z2666⟩,Z3464⟩,⟨⟨Z715,(R Z5129 u102 102),Z715,Z715⟩,⟨Z1770,(R Z6136 u10 10),Z1770,Z1770⟩,⟨Z2860,(R Z7813 u46 46),Z2860,Z2860⟩,Z3762⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z5317,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 Z2061 104),Z6703,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u44 Z3079 44),(R (R (R Z4734 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4951 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1277,Z5659,Z1277,Z1277⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6989 u94 94),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5026 u12 12) u76 76) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1495 u94 94),Z5863,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2706 49),(R Z7422 u58 58),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3539⟩,⟨⟨(R u79 Z743 79),Z5153,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1815,(R Z6290 u58 58),Z1815,Z1815⟩,(R u104 Z2899 104),Z3828⟩,⟨⟨Z1058,(R Z5364 u102 102),Z1058,Z1058⟩,⟨Z2122,Z6729,Z2122,Z2122⟩,Z3124,Z4754⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28941 ok28941)
