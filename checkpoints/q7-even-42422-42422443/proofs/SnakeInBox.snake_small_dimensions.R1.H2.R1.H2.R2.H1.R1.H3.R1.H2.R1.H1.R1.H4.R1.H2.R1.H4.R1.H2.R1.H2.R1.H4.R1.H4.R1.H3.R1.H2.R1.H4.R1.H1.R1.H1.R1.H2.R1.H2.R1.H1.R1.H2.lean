import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s20108 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 56628003282983) (lf 122605479165972) (lf 56628003282983) (lf 56628003282983)) (node (lf 59928820162573) (lf 891803991053746214) (lf 59928820162573) (lf 59928820162573)) (lf 16577896691)) (node (node (lf 11476770955) (lf 927820693310341136) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 122608834707526) (lf 1482805) (lf 1482805)) (node (lf 135804116164807) (lf 909830486070214716) (lf 135804116164807) (lf 135804116164807)) (lf 1153058410180968632)) (node (node (lf 14161207443) (lf 123155772080156) (lf 14161207443) (lf 14161207443)) (node (lf 94300641405253634983526424) (lf 6789203534629336137736) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 778327) (lf 2105597)) (node (node (lf 85837127537679366701088780) (lf 138552156323916) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 56630687883271) (lf 909804095912099852) (lf 56630687883271) (lf 56630687883271)) (lf 62129454227497) (lf 3522871))) (node (node (node (lf 1335435) (lf 89619861536784) (lf 1335435) (lf 1335435)) (node (lf 3825541129) (lf 122606687453222) (lf 3825541129) (lf 3825541129)) (node (lf 113813078204559) (lf 6936804531906789441586) (lf 113813078204559) (lf 113813078204559)) (lf 136905641320629)) (node (node (lf 112710479093899) (lf 8265060158517142978576) (lf 112710479093899) (lf 112710479093899)) (node (lf 7852171285) (lf 6376063056) (lf 7852171285) (lf 7852171285)) (node (lf 66526963769369) (lf 1044946171204288580) (lf 66526963769369) (lf 66526963769369)) (lf 68727732084845)) (node (node (lf 10537312389) (lf 16107044904) (lf 10537312389) (lf 10537312389)) (node (lf 103916399583387) (lf 828737105475076104) (lf 103916399583387) (lf 103916399583387)) (lf 942181) (lf 3293449)) (node (node (lf 121508719730829) (lf 7896026217641687826484) (lf 121508719730829) (lf 121508719730829)) (node (lf 7047159879) (lf 6936723450620822208532) (lf 7047159879) (lf 7047159879)) (lf 7181262891) (lf 3457353))) (node (node (node (lf 4765048839) (lf 117658683621416) (lf 4765048839) (lf 4765048839)) (node (lf 61026049810447) (lf 1004418177973239864) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843434513) (lf 97863783284786) (lf 62127843434513) (lf 62127843434513)) (lf 7986667575)) (node (node (lf 5301985295) (lf 13690830872) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 134155384815704) (lf 1499191) (lf 1499191)) (node (lf 53332555817037) (lf 108858899562566) (lf 53332555817037) (lf 53332555817037)) (lf 9445872513900345000124)) (node (node (lf 48929945346069) (lf 1008923970718318632) (lf 48929945346069) (lf 48929945346069)) (node (lf 1423205656064114740) (lf 891787498916200456) (lf 1423205656064114740) (lf 1423205656064114740)) (lf 1990851) (lf 3440925)) (node (node (lf 1319063) (lf 8855446073854818779212) (lf 1319063) (lf 1319063)) (node (lf 50033081294923) (lf 8560136008302017871892) (lf 50033081294923) (lf 50033081294923)) (lf 7584211051) (lf 3391835))) (node (node (node (lf 79790579942186610048679940) (lf 16644333688) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16107552912) (lf 6375997508) (lf 16107552912) (lf 16107552912)) (node (lf 16309215443) (lf 909828285704781880) (lf 16309215443) (lf 16309215443)) (lf 113643749955258445950943288)) (node (node (lf 9731956877) (lf 1008923970718318616) (lf 9731956877) (lf 9731956877)) (node (lf 1107986675685277846) (lf 8117233999950018412552) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 139103053766861) (lf 127550597431384) (lf 139103053766861) (lf 139103053766861)) (lf 2056439)) (node (node (lf 6107389979) (lf 117659824472116) (lf 6107389979) (lf 6107389979)) (node (lf 17248526521) (lf 801717704855011340) (lf 17248526521) (lf 17248526521)) (lf 7047274567) (lf 3424553)) (node (node (lf 15100813469) (lf 1004384089891045384) (lf 15100813469) (lf 15100813469)) (node (lf 8634058124478159274122) (lf 801732000385220646) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1974385) (lf 3342691)))) (node (node (node (node (lf 548875) (lf 3506553) (lf 548875) (lf 548875)) (node (lf 10847144912192706764806) (lf 122605479264276) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 59929625468941) (lf 1044926379995103270) (lf 59929625468941) (lf 59929625468941)) (lf 16577880243)) (node (node (lf 11476885643) (lf 102264245534736) (lf 11476885643) (lf 11476885643)) (node (lf 4094074931) (lf 1044943972181205062) (lf 4094074931) (lf 4094074931)) (node (lf 999917328870719638) (lf 103361341423676) (lf 999917328870719638) (lf 999917328870719638)) (lf 8255135803)) (node (node (lf 1220629) (lf 8265060165114212745244) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 801715505831755784) (lf 16711622837) (lf 16711622837)) (lf 1827031) (lf 17248952545)) (node (node (lf 85837127663781805736230924) (lf 123159664394326) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1035945575865442498) (lf 909804097791148044) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 8121032745) (lf 3522875))) (node (node (node (lf 1409392645) (lf 927831143100301328) (lf 1409392645) (lf 1409392645)) (node (lf 10920940896786378440712) (lf 1004411579963850794) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1071978770998050958) (lf 9002839868166017318962) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 139104933028021)) (node (node (lf 702640716170477700) (lf 8265105194513416765456) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134702591025331) (lf 7248535632) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608357357961242) (lf 5906235460) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 68727329235005)) (node (node (lf 1677910035) (lf 1135002771930857512) (lf 1677910035) (lf 1677910035)) (node (lf 138001260109979) (lf 846751502642413576) (lf 138001260109979) (lf 138001260109979)) (lf 1892581) (lf 3375377)) (node (node (lf 8117414157133615939724) (lf 8265105214304626065460) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7047094341) (lf 801722102901522452) (lf 7047094341) (lf 7047094341)) (lf 16846250155) (lf 3359055))) (node (node (node (lf 13355786375) (lf 12080144436) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 122608163520572) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62128917192781) (lf 9003056040948131495986) (lf 62128917192781) (lf 62128917192781)) (lf 16712130743)) (node (node (lf 11745222795) (lf 16107044888) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855654) (lf 6936606350433440595976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605853) (lf 111057922818122) (lf 68725718605853) (lf 68725718605853)) (lf 1056891)) (node (node (lf 48932092846101) (lf 1117015860944044072) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685107357) (lf 990866690986868744) (lf 12685107357) (lf 12685107357)) (lf 7315726437) (lf 3440927)) (node (node (lf 1826971) (lf 9150548944137946316878) (lf 1826971) (lf 1826971)) (node (lf 99740291233316286277107722) (lf 891794095449096212) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 7449927727) (lf 3293533))) (node (node (node (lf 9195012228) (lf 1008919577168183374) (lf 9195012228) (lf 9195012228)) (node (lf 63225878454323) (lf 6376063044) (lf 63225878454323) (lf 63225878454323)) (node (lf 8929206034056095482002) (lf 101162318168120) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 113643749955257345633878072)) (node (node (lf 10805715085) (lf 1117015860944044056) (lf 10805715085) (lf 10805715085)) (node (lf 31339772813353) (lf 6567788562548890320904) (lf 31339772813353) (lf 31339772813353)) (lf 16980386013) (lf 2023647)) (node (node (lf 14698127515) (lf 136351522422836) (lf 14698127515) (lf 14698127515)) (node (lf 2105529) (lf 8560117989505461846028) (lf 2105529) (lf 2105529)) (lf 16040927463) (lf 3309867)) (node (node (lf 1368227) (lf 122604673859592) (lf 1368227) (lf 1368227)) (node (lf 44535388921869) (lf 828753596807315494) (lf 44535388921869) (lf 44535388921869)) (lf 13577380161132323242064) (lf 3309933)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 1004400584578973734) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120960038027404) (lf 8560118005998136262698) (lf 120960038027404) (lf 120960038027404)) (lf 68727597867061)) (node (node (lf 15944059559947) (lf 119856431841296) (lf 15944059559947) (lf 15944059559947)) (node (lf 64324987412501) (lf 111057050402890) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288983) (lf 9003002003250161090620) (lf 6510288983) (lf 6510288983)) (lf 16980598971)) (node (node (lf 83417800140907063963435012) (lf 12080021544) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33539064422427) (lf 828737102790721544) (lf 33539064422427) (lf 33539064422427)) (lf 106389051217826615441096736) (lf 3187075)) (node (node (lf 121506572230797) (lf 131956025983066) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486466157489704943750) (lf 1044912086343876620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1117024664621465828) (lf 3350935))) (node (node (node (lf 565253) (lf 1597464) (lf 565253) (lf 565253)) (node (lf 1342130966160039946) (lf 97862910869554) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 53331750412365) (lf 8117414167024857743410) (lf 53331750412365) (lf 53331750412365)) (lf 16980549861)) (node (node (lf 918820095354028164) (lf 327704) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 103916265447573) (lf 122609640243282) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510733373595) (lf 134148203872324) (lf 121510733373595) (lf 121510733373595)) (lf 114852675792889672658288700)) (node (node (lf 5838921751) (lf 963869282075574312) (lf 5838921751) (lf 5838921751)) (node (lf 1126003273486385306) (lf 9002857859474782650376) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 1876131) (lf 3277077)) (node (node (lf 270359) (lf 8265123229802647207990) (lf 270359) (lf 270359)) (node (lf 7046995977) (lf 6936804515414115024916) (lf 7046995977) (lf 7046995977)) (lf 68727060930637) (lf 3162451))) (node (node (node (lf 13355901063) (lf 13691805772) (lf 13355901063) (lf 13355901063)) (node (lf 11745419407) (lf 122608163618876) (lf 11745419407) (lf 11745419407)) (node (lf 7583965201) (lf 891813885987291192) (lf 7583965201) (lf 7583965201)) (lf 2039929)) (node (node (lf 13892968591) (lf 963869282075574296) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957911) (lf 6124985639985762959368) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718491165) (lf 127550328864848) (lf 68725718491165) (lf 68725718491165)) (lf 1007727)) (node (node (lf 84628054144109948558278664) (lf 112161863598126) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16980091061) (lf 1044909887320686600) (lf 16980091061) (lf 16980091061)) (lf 7852630117) (lf 3178789)) (node (node (lf 2214830105) (lf 8265123247394833252438) (lf 2214830105) (lf 2214830105)) (node (lf 129207314784459) (lf 1044916484390453268) (lf 129207314784459) (lf 129207314784459)) (lf 16175194319) (lf 3408225))) (node (node (node (lf 2885787659) (lf 1008926176385433690) (lf 2885787659) (lf 2885787659)) (node (lf 11289920813158069854226) (lf 127550328922180) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 16443482261) (lf 101162318233656) (lf 16443482261) (lf 16443482261)) (lf 141303956283625)) (node (node (lf 3422724115) (lf 95667980976156) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136297) (lf 747672310840082440) (lf 66524279136297) (lf 66524279136297)) (lf 16980353229) (lf 8658067569)) (node (node (lf 1286173) (lf 131953610063926) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 846753703007846412) (lf 614467) (lf 614467)) (lf 16040911047) (lf 3522863)) (node (node (lf 6778429481) (lf 74773166751752) (lf 6778429481) (lf 6778429481)) (node (lf 59929625469003) (lf 7453331373773036159014) (lf 59929625469003) (lf 59929625469003)) (lf 17248952553) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 2751782921) (lf 122606687223846) (lf 2751782921) (lf 2751782921)) (node (lf 44535523139655) (lf 93464394498090) (lf 44535523139655) (lf 44535523139655)) (lf 13724918087124272316468)) (node (node (lf 81000833945388945089052676) (lf 138548129792016) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7852204085) (lf 111057922941002) (lf 7852204085) (lf 7852204085)) (node (lf 5973401625) (lf 1098987168514752580) (lf 5973401625) (lf 5973401625)) (lf 16846250171)) (node (node (lf 10182836931262867980292) (lf 13825065000) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 94905178124558541550600218) (lf 7748461248061741924360) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 123709958095008) (lf 3285391)) (node (node (lf 121506840682637) (lf 136355548954736) (lf 121506840682637) (lf 121506840682637)) (node (lf 4765294601) (lf 76973062422540) (lf 4765294601) (lf 4765294601)) (lf 136355549880548) (lf 3260741))) (node (node (node (lf 1105927) (lf 1335336) (lf 1105927) (lf 1105927)) (node (lf 1053937981793255562) (lf 122607492759602) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7583965263) (lf 97861904138290) (lf 7583965263) (lf 7583965263)) (lf 8121147479)) (node (node (lf 1140973575) (lf 138546786926616) (lf 1140973575) (lf 1140973575)) (node (lf 1098981675520925874) (lf 127558314950744) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9224371956933029675162) (lf 120953527566404) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224522429)) (node (node (lf 14429642887) (lf 981896874993221672) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860085) (lf 1044909887320522760) (lf 68723570860085) (lf 68723570860085)) (lf 1892515) (lf 3473689)) (node (node (lf 188431) (lf 8043744298613848326220) (lf 188431) (lf 188431)) (node (lf 7047159817) (lf 9002839851673342902292) (lf 7047159817) (lf 7047159817)) (lf 13429788193594314408012) (lf 3359063))) (node (node (node (lf 22541666230281) (lf 15033720928) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071952929991475342) (lf 122608834625604) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12470404365078690807826) (lf 101162318069816) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 66528306077753)) (node (node (lf 10035389073414974177288) (lf 981896874993221656) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135802102669463) (lf 666607516205088776) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305051) (lf 120953527566416) (lf 15101305051) (lf 15101305051)) (lf 2105595)) (node (node (lf 84628054252200188107194376) (lf 100067638165556) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516155) (lf 666609715228344332) (lf 516155) (lf 516155)) (lf 827461) (lf 3309861)) (node (node (lf 6509830169) (lf 9298167937122211463254) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478226456770) (lf 765703201487142950) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16040911055) (lf 3514795))) (node (node (node (lf 2885902347) (lf 810727101253746704) (lf 2885902347) (lf 2885902347)) (node (lf 8929061901273753084066) (lf 134148203995204) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 134155184259220) (lf 103359999148092) (lf 134155184259220) (lf 134155184259220)) (lf 9445854497302812360888)) (node (node (lf 10403094675) (lf 112160655638556) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119897) (lf 6936741458422261956616) (lf 66524279119897) (lf 66524279119897)) (lf 9298167940976811278492) (lf 8657969249)) (node (node (lf 51129237020685) (lf 117661435084876) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 990868890010025996) (lf 1728707) (lf 1728707)) (lf 15503777959) (lf 3359031)) (node (node (lf 1315106070263562244) (lf 76972189843468) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 59928820162629) (lf 8560136018197622521894) (lf 59928820162629) (lf 59928820162629)) (lf 7852679251) (lf 3178869))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (node (lf 56628540137479) (lf 1004411578487455764) (lf 56628540137479) (lf 56628540137479)) (node (lf 59929625468997) (lf 91265371340838) (lf 59929625468997) (lf 59929625468997)) (lf 16846332147)) (node (node (lf 13624254603) (lf 1008885487810969616) (lf 13624254603) (lf 13624254603)) (node (lf 3825639475) (lf 1004418178912763974) (lf 3825639475) (lf 3825639475)) (node (lf 118211661586583) (lf 103359999246396) (lf 118211661586583) (lf 118211661586583)) (lf 2056315)) (node (node (lf 12013756563) (lf 131951865233436) (lf 12013756563) (lf 12013756563)) (node (lf 12416639157) (lf 6936777487219280986120) (lf 12416639157) (lf 12416639157)) (lf 778319) (lf 17249018097)) (node (node (lf 85837127663781805736280084) (lf 123159127523406) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127008023109831) (lf 909804096448970764) (lf 127008023109831) (lf 127008023109831)) (lf 8121098345) (lf 3277113))) (node (node (node (lf 1335443) (lf 89619861667856) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 1099000915765919782) (lf 7046897705) (lf 7046897705)) (node (lf 131405532717199) (lf 828760193340211250) (lf 131405532717199) (lf 131405532717199)) (lf 16980549875)) (node (node (lf 86321394720901) (lf 8855355968876922372112) (lf 86321394720901) (lf 86321394720901)) (node (lf 93091568025198314593337364) (lf 14965997648) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120901657) (lf 111057922768964) (lf 8120901657) (lf 8120901657)) (lf 70926889558125)) (node (node (lf 12147990677) (lf 16643981352) (lf 12147990677) (lf 12147990677)) (node (lf 138001394393259) (lf 9002839845076273135624) (lf 138001394393259) (lf 138001394393259)) (lf 942183) (lf 3244301)) (node (node (lf 6936696433977169445004) (lf 8265060178308352278580) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5973270537) (lf 747678907372978196) (lf 5973270537) (lf 5973270537)) (lf 16040943819) (lf 3162443))) (node (node (node (lf 9597689991) (lf 136350381572136) (lf 9597689991) (lf 9597689991)) (node (lf 11142112669538808283150) (lf 122607895248952) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6510223437) (lf 1098976173398556722) (lf 6510223437) (lf 6510223437)) (lf 16712130803)) (node (node (lf 9731956875) (lf 13825064984) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796967) (lf 120953527591004) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 1044943972181147718) (lf 68725987057755) (lf 68725987057755)) (lf 1153060609606779068)) (node (node (lf 31337759301641) (lf 1008926169741606952) (lf 31337759301641) (lf 31337759301641)) (node (lf 11658900734477227950108) (lf 9002902895471056437256) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 1990819) (lf 3473693)) (node (node (lf 1319055) (lf 9150593979034708475980) (lf 1319055) (lf 1319055)) (node (lf 58829979639883) (lf 9002857866071852417044) (lf 58829979639883) (lf 58829979639883)) (lf 7584211047) (lf 3473755))) (node (node (node (lf 79174032212100) (lf 16912769148) (lf 79174032212100) (lf 79174032212100)) (node (lf 1466419) (lf 14965932100) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 101160975990840) (lf 14430134419) (lf 14430134419)) (lf 113643749955258445950812216)) (node (node (lf 9731956873) (lf 1117010363385823256) (lf 9731956873) (lf 9731956873)) (node (lf 1107986675685179542) (lf 8559955857719852957704) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 121510733389981) (lf 2056431)) (node (node (lf 10537361555) (lf 119858847760436) (lf 10537361555) (lf 10537361555)) (node (lf 1548449) (lf 828739301813977100) (lf 1548449) (lf 1548449)) (lf 7047274535) (lf 3457321)) (node (node (lf 1319057) (lf 1004393985495842824) (lf 1319057) (lf 1319057)) (node (lf 1679437) (lf 6936804525309719674918) (lf 1679437) (lf 1679437)) (lf 62129856946281) (lf 3178861)))) (node (node (node (node (lf 9518817189505810874372) (lf 3187075) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 127005875364007) (lf 81370236518420) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939109294114947084) (lf 9003056034351061729318) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16846315699)) (node (node (lf 13624369291) (lf 112159850332176) (lf 13624369291) (lf 13624369291)) (node (lf 64325524299827) (lf 1044957722384859206) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553951382) (lf 1098981670956695612) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980599027)) (node (node (lf 15944596496403) (lf 8265105201110486532124) (lf 15944596496403) (lf 15944596496403)) (node (lf 136351858475188) (lf 801715506368626696) (lf 136351858475188) (lf 136351858475188)) (lf 1827023) (lf 2105585)) (node (node (lf 86322065875085) (lf 131955757547606) (lf 86322065875085) (lf 86322065875085)) (node (lf 963883583311200390) (lf 9002920912068589207564) (lf 963883583311200390) (lf 963883583311200390)) (lf 136905372803303) (lf 3178813))) (node (node (node (lf 106501) (lf 1008895936393117712) (lf 106501) (lf 106501)) (node (lf 32438747488267) (lf 93464864358442) (lf 32438747488267) (lf 32438747488267)) (node (lf 1071978770998018190) (lf 846774591044419634) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16712114405)) (node (node (lf 7526974222789667537028) (lf 8265123208911926280208) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915996995733) (lf 134148203995216) (lf 103915996995733) (lf 103915996995733)) (node (lf 104576584825608357357895706) (lf 120952453726276) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 68726792364093)) (node (node (lf 1677910023) (lf 819754091852234792) (lf 1677910023) (lf 1677910023)) (node (lf 846779546229620890) (lf 8117414143935113560072) (lf 846779546229620890) (lf 846779546229620890)) (lf 1925349) (lf 3457297)) (node (node (lf 8117414155484147122316) (lf 8265123228703135580212) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5436383241) (lf 801722103438393364) (lf 5436383241) (lf 5436383241)) (lf 15772246187) (lf 3440975))) (node (node (node (lf 11208351879) (lf 12215148598) (lf 11208351879) (lf 11208351879)) (node (lf 11745452199) (lf 1004411581171810364) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395921) (lf 846777890384609336) (lf 53331750395921) (lf 53331750395921)) (lf 16577880279)) (node (node (lf 13892706443) (lf 16643981336) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 630578719186059272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057741) (lf 111057922883658) (lf 68725987057741) (lf 68725987057741)) (lf 1056887)) (node (node (lf 31338296188937) (lf 1135030259721961512) (lf 31338296188937) (lf 31338296188937)) (node (lf 16980091067) (lf 1044909887320621064) (lf 16980091067) (lf 16980091067)) (lf 7852597349) (lf 3473695)) (node (node (lf 1237135) (lf 8265123242996786741326) (lf 1237135) (lf 1237135)) (node (lf 120410416455883) (lf 81369766690836) (lf 120410416455883) (lf 120410416455883)) (lf 7449731119) (lf 3342685))) (node (node (node (lf 9664798854) (lf 1008923975214694486) (lf 9664798854) (lf 9664798854)) (node (lf 63225878470707) (lf 14965997636) (lf 63225878470707) (lf 63225878470707)) (node (lf 16443482323) (lf 1098979471933440056) (lf 16443482323) (lf 16443482323)) (lf 136905775554793)) (node (node (lf 10805715081) (lf 10469310492) (lf 10805715081) (lf 10805715081)) (node (lf 31339772813337) (lf 6789149491433807593480) (lf 31339772813337) (lf 31339772813337)) (lf 15101304989) (lf 1958111)) (node (node (lf 14698111123) (lf 138550545711156) (lf 14698111123) (lf 14698111123)) (node (lf 140750106329248) (lf 828739304498331660) (lf 140750106329248) (lf 140750106329248)) (lf 16577798375) (lf 3359023)) (node (node (lf 1400995) (lf 1004411577682149384) (lf 1400995) (lf 1400995)) (node (lf 51132458688581) (lf 8117396146029278461990) (lf 51132458688581) (lf 51132458688581)) (lf 13577380161132323209296) (lf 3342701)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 1004403883113906214) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758972044) (lf 846770194340085802) (lf 13758972044) (lf 13758972044)) (lf 13724936103172250681444)) (node (node (lf 15944059559941) (lf 123154966773776) (lf 15944059559941) (lf 15944059559941)) (node (lf 4094107701) (lf 1004418179181199434) (lf 4094107701) (lf 4094107701)) (node (lf 66526963769431) (lf 108857020432452) (lf 66526963769431) (lf 66526963769431)) (lf 16846315739)) (node (node (lf 10182728842672787832836) (lf 12214255656) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 67624059232299) (lf 7305739390291907379208) (lf 67624059232299) (lf 67624059232299)) (lf 106390194929471084095537184) (lf 3195139)) (node (node (lf 88521223348365) (lf 131956428636256) (lf 88521223348365) (lf 88521223348365)) (node (lf 5436399685) (lf 76973062357004) (lf 5436399685) (lf 5436399685)) (lf 131957033582820) (lf 3547567))) (node (node (node (lf 9463472261) (lf 123158389325848) (lf 9463472261) (lf 9463472261)) (node (lf 1342130966965346314) (lf 122607492530226) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 62127843434573) (lf 8560136024794692288562) (lf 62127843434573) (lf 62127843434573)) (lf 16980549813)) (node (node (lf 918820095555379332) (lf 98959536488472) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 134702859493557) (lf 1099000918718709842) (lf 134702859493557) (lf 134702859493557)) (node (lf 138003407855819) (lf 127550328864836) (lf 138003407855819) (lf 138003407855819)) (lf 114852675792889672121417788)) (node (node (lf 12282159251) (lf 1008905279020367912) (lf 12282159251) (lf 12282159251)) (node (lf 1126002723126591642) (lf 891787497708224520) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1925351) (lf 3293461)) (node (node (lf 270351) (lf 8265105217603160948794) (lf 270351) (lf 270351)) (node (lf 7047159889) (lf 828743699860488212) (lf 7047159889) (lf 7047159889)) (lf 110016824881924623630630988) (lf 3277139))) (node (node (node (lf 13356032135) (lf 14362632278) (lf 13356032135) (lf 13356032135)) (node (lf 16040452263) (lf 1004418178241675324) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192721) (lf 101160439021624) (lf 62128917192721) (lf 62128917192721)) (lf 66528440393785)) (node (node (lf 7600842263877932630150) (lf 1008905279020367896) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669491) (lf 6567707497755597504520) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839492374438441861196) (lf 7248478288) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 974959)) (node (node (lf 84628054252200188107210772) (lf 123156980039726) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091037) (lf 74774039166984) (lf 16980091037) (lf 16980091037)) (lf 7315693637) (lf 3195173)) (node (node (lf 2214830097) (lf 9150566962934502342742) (lf 2214830097) (lf 2214830097)) (node (lf 120410282221707) (lf 1098959680724205588) (lf 120410282221707) (lf 120410282221707)) (lf 16175194287) (lf 3440993))) (node (node (node (lf 5033271307) (lf 1080987066810892384) (lf 5033271307) (lf 5033271307)) (node (lf 11289920815357093109778) (lf 127558314950724) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 16376365266) (lf 1098979471933505592) (lf 16376365266) (lf 16376365266)) (lf 136905641238713)) (node (node (lf 5570207763) (lf 98966515908636) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136281) (lf 8560036922513145774088) (lf 66524279136281) (lf 66524279136281)) (lf 14832738461) (lf 8658067553)) (node (node (lf 15944730714125) (lf 136351656640566) (lf 15944730714125) (lf 15944730714125)) (node (lf 680003) (lf 909804095509397516) (lf 680003) (lf 680003)) (lf 16040911015) (lf 3162419)) (node (node (lf 160532187643908) (lf 122604674023432) (lf 160532187643908) (lf 160532187643908)) (node (lf 51132458688525) (lf 846767994779959334) (lf 51132458688525) (lf 51132458688525)) (lf 140753663541480) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 1004418176765280294) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929465358) (lf 93464394596394) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13724936101522781798452)) (node (node (lf 9887797105876965343236) (lf 7600869285471334072336) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4094074901) (lf 122609103372362) (lf 4094074901) (lf 4094074901)) (node (lf 66526426882073) (lf 111056043720772) (lf 66526426882073) (lf 66526426882073)) (lf 16846119099)) (node (node (lf 10182836931263069331460) (lf 14362001448) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 103916399648939) (lf 828737104132898824) (lf 103916399648939) (lf 103916399648939)) (lf 1153045214564941984) (lf 3293443)) (node (node (lf 103914386137229) (lf 138554572243056) (lf 103914386137229) (lf 103914386137229)) (node (lf 5973352519) (lf 990868891083964428) (lf 5973352519) (lf 5973352519)) (lf 1925227) (lf 3293509))) (node (node (node (lf 1006706695) (lf 548904) (lf 1006706695) (lf 1006706695)) (node (lf 1053944578863022218) (lf 1004411580903374904) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5436465169) (lf 1098976173398458418) (lf 5436465169) (lf 5436465169)) (lf 8121147447)) (node (node (lf 3154255887) (lf 11677319192) (lf 3154255887) (lf 3154255887)) (node (lf 1098979476296319124) (lf 7248535640) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956933029609626) (lf 134148204101700) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139104664395965)) (node (node (lf 14429905047) (lf 1008918473160097832) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860061) (lf 74774039003144) (lf 68723570860061) (lf 68723570860061)) (lf 1990891) (lf 3490073)) (node (node (lf 778263) (lf 8265105227498765598796) (lf 778263) (lf 778263)) (node (lf 12101532535098593296392) (lf 846758098370002964) (lf 12101532535098593296392) (lf 12101532535098593296392)) (lf 13429788191944845590604) (lf 3408215))) (node (node (node (lf 1677860873) (lf 15033983072) (lf 1677860873) (lf 1677860873)) (node (lf 1433745) (lf 111057050353732) (lf 1433745) (lf 1433745)) (node (lf 12470512451469747699730) (lf 891813886658396216) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 66528305946681)) (node (node (lf 10035389081661512728588) (lf 1008918473160097816) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 135801968418983) (lf 7305577260705321746440) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832853197) (lf 1098999263142838352) (lf 14832853197) (lf 14832853197)) (lf 2105591)) (node (node (lf 3959660571) (lf 102266661453876) (lf 3959660571) (lf 3959660571)) (node (lf 516151) (lf 6567788564747913576460) (lf 516151) (lf 516151)) (lf 16443580645) (lf 3326245)) (node (node (lf 6509830161) (lf 8855446081551400173658) (lf 6509830161) (lf 6509830161)) (node (lf 8043708269824413548682) (lf 6789203551122010554406) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16040911023) (lf 3539297))) (node (node (node (lf 5033517067) (lf 85771570872336) (lf 5033517067) (lf 5033517067)) (node (lf 8929043885775664726162) (lf 134155384815684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16376365204) (lf 1044938474622844988) (lf 16376365204) (lf 16376365204)) (lf 1153058410315284664)) (node (node (lf 12013707411) (lf 113260167282716) (lf 12013707411) (lf 12013707411)) (node (lf 66524279021593) (lf 765686708007419912) (lf 66524279021593) (lf 66524279021593)) (lf 1826911) (lf 17249050873)) (node (node (lf 51131384569877) (lf 123158993305676) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953940561512599404548) (lf 1044912086343778316) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1908841) (lf 3424567)) (node (node (lf 160535408967684) (lf 1004411577950584844) (lf 160535408967684) (lf 160535408967684)) (node (lf 44535388872717) (lf 846767996659007526) (lf 44535388872717) (lf 44535388872717)) (lf 7852679219) (lf 3277173))))) (node (node (node (node (node (lf 90119) (lf 3424633) (lf 90119) (lf 90119)) (node (lf 10847144912193109426215) (lf 1004413777510744084) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 51132458639373) (lf 1044926379995037734) (lf 51132458639373) (lf 51132458639373)) (lf 16443662547)) (node (node (lf 11476787339) (lf 98965710602256) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579221) (lf 108858027212870) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 990895278289190972) (lf 135804116066455) (lf 135804116066455)) (lf 8389615707)) (node (node (lf 14161240211) (lf 136349911810076) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297269) (lf 801715505026449416) (lf 136901614297269) (lf 136901614297269)) (lf 1843423) (lf 17249018081)) (node (node (lf 85837127663781805736280076) (lf 131955220676686) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211393151111) (lf 8117477196528920117260) (lf 118211393151111) (lf 118211393151111)) (lf 66528037642281) (lf 3359035))) (node (node (node (lf 7158066364012550996100) (lf 10939924496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766601) (lf 93464864260138) (lf 7046766601) (lf 7046766601)) (node (lf 1071978770998051014) (lf 828760193877082162) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16443662517)) (node (node (lf 112710479126669) (lf 8265069165716397735952) (lf 112710479126669) (lf 112710479126669)) (node (lf 103916265447603) (lf 120952655151184) (lf 103916265447603) (lf 103916265447603)) (node (lf 51133398278219) (lf 1098989367538040900) (lf 51133398278219) (lf 51133398278219)) (lf 68727329366109)) (node (node (lf 12147925125) (lf 16912449576) (lf 12147925125) (lf 12147925125)) (node (lf 102816351084699) (lf 846751501300236296) (lf 102816351084699) (lf 102816351084699)) (lf 942187) (lf 3293453)) (node (node (lf 8117288054694580748428) (lf 8855355988668131672116) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7047012361) (lf 8560036929110215540756) (lf 7047012361) (lf 7047012361)) (lf 16040943787) (lf 3293515))) (node (node (node (lf 10134560903) (lf 11678277678) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852390) (lf 1099000916973879352) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7583965261) (lf 1098976173398622258) (lf 7583965261) (lf 7583965261)) (lf 16712130791)) (node (node (lf 9731956871) (lf 14362001432) (lf 9731956871) (lf 9731956871)) (node (lf 65424767508531) (lf 122610311331932) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332555816989) (lf 1098987168514900038) (lf 53332555816989) (lf 53332555816989)) (lf 1139548161054572732)) (node (node (lf 31337759285257) (lf 1135026961187029032) (lf 31337759285257) (lf 31337759285257)) (node (lf 1423205656064065564) (lf 909801897425715208) (lf 1423205656064065564) (lf 1423205656064065564)) (lf 8929278100447367282850) (lf 3522845)) (node (node (lf 1269911) (lf 9150666036628746534988) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385855918146) (lf 81369229721620) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 7584211023) (lf 3539291))) (node (node (node (lf 79174032212100) (lf 1008918477656555596) (lf 79174032212100) (lf 79174032212100)) (node (lf 32439284441139) (lf 115455096930372) (lf 32439284441139) (lf 32439284441139)) (node (lf 16309248211) (lf 990893079265935416) (lf 16309248211) (lf 16309248211)) (lf 113643491687329514818043960)) (node (node (lf 88520417976457) (lf 1008926169741606936) (lf 88520417976457) (lf 88520417976457)) (node (lf 1107986125593821334) (lf 9002677715489687502856) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 139103053766813) (lf 2056415)) (node (node (lf 10537361547) (lf 123157382692916) (lf 10537361547) (lf 10537361547)) (node (lf 2105533) (lf 828739302619283468) (lf 2105533) (lf 2105533)) (lf 7449927751) (lf 3162411)) (node (node (lf 15100813457) (lf 1004403881100640264) (lf 15100813457) (lf 15100813457)) (node (lf 44535388921925) (lf 828753595465138214) (lf 44535388921925) (lf 44535388921925)) (lf 62129722695761) (lf 3244397)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 1004423673115541524) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849485) (lf 6936804527508742930474) (lf 121509793849485) (lf 121509793849485)) (lf 16309182643)) (node (node (lf 13624500363) (lf 113259361976336) (lf 13624500363) (lf 13624500363)) (node (lf 3557187605) (lf 122608834936902) (lf 3557187605) (lf 3557187605)) (node (lf 1108007568553853078) (lf 1044938474623008828) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16980599019)) (node (node (lf 15944596496389) (lf 8265123215508996046876) (lf 15944596496389) (lf 15944596496389)) (node (lf 1531963) (lf 9002812823478508863496) (lf 1531963) (lf 1531963)) (lf 1843297) (lf 2105569)) (node (node (lf 103914386186389) (lf 136353804124246) (lf 103914386186389) (lf 103914386186389)) (node (lf 1035941177349128326) (lf 76971720179724) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 136905372803301) (lf 3244349))) (node (node (node (lf 4630618117) (lf 10939072536) (lf 4630618117) (lf 4630618117)) (node (lf 58827831894059) (lf 97862910771250) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092016033906830) (lf 846774591849726002) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 136905641205941)) (node (node (lf 918813498284261508) (lf 8855446040869469945872) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702859460787) (lf 134155384815696) (lf 134702859460787) (lf 134702859460787)) (node (lf 121510733439179) (lf 127550328799300) (lf 121510733439179) (lf 121510733439179)) (lf 114852675792889672658419804)) (node (node (lf 3691192343) (lf 918833285130780712) (lf 3691192343) (lf 3691192343)) (node (lf 1126003273486450858) (lf 8560136001704948105224) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 1990885) (lf 3490065)) (node (node (lf 8117414157133615890572) (lf 8855446060660679245876) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7047159877) (lf 8560090972305744085012) (lf 7047159877) (lf 7047159877)) (lf 68727060930667) (lf 3457359))) (node (node (node (lf 13355835527) (lf 12483584058) (lf 13355835527) (lf 13355835527)) (node (lf 11745452175) (lf 1004413780195098684) (lf 11745452175) (lf 11745452175)) (node (lf 7584096337) (lf 846777890921480248) (lf 7584096337) (lf 7584096337)) (lf 16577781975)) (node (node (lf 11745222791) (lf 16912449560) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 630578719991365640) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555702301) (lf 990902975944425546) (lf 53332555702301) (lf 53332555702301)) (lf 1056879)) (node (node (lf 48932092846089) (lf 1135039055815114792) (lf 48932092846089) (lf 48932092846089)) (node (lf 139100906021021) (lf 74774039101448) (lf 139100906021021) (lf 139100906021021)) (lf 7047258181) (lf 3490079)) (node (node (lf 1826967) (lf 8855446074954330406990) (lf 1826967) (lf 1826967)) (node (lf 129206509478091) (lf 1044916484390387732) (lf 129206509478091) (lf 129206509478091)) (lf 16175194347) (lf 3318163))) (node (node (node (lf 9664798852) (lf 1008923977362178134) (lf 9664798852) (lf 9664798852)) (node (lf 11289668611578937106450) (lf 120952655151172) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 14832787605) (lf 990893079266000952) (lf 14832787605) (lf 14832787605)) (lf 136905775554745)) (node (node (lf 720655664502898824) (lf 1008892084880736284) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279136309) (lf 6936723444023752441864) (lf 66524279136309) (lf 66524279136309)) (lf 123709890863261) (lf 1153058960071049438)) (node (node (lf 14698373275) (lf 117659958689846) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 846753700323491852) (lf 565315) (lf 565315)) (lf 15638257863) (lf 3457327)) (node (node (lf 1466531) (lf 74773166686216) (lf 1466531) (lf 1466531)) (node (lf 59928551710789) (lf 8560118003799113007142) (lf 59928551710789) (lf 59928551710789)) (lf 13577380161132188991568) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 122606687125542) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120960038027404) (lf 8560136020396645777450) (lf 120960038027404) (lf 120960038027404)) (lf 112434676557187077582389300)) (node (node (lf 42333143965709) (lf 131951059927056) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538930286613) (lf 111057050468426) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332287348761) (lf 108857557303364) (lf 53332287348761) (lf 53332287348761)) (lf 16846315707)) (node (node (lf 10182836931263069331474) (lf 12482723880) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 67623924949035) (lf 7453313342881852227592) (lf 67623924949035) (lf 67623924949035)) (lf 106390194929471084095471648) (lf 3252619)) (node (node (lf 103914654638229) (lf 136354475212896) (lf 103914654638229) (lf 103914654638229)) (node (lf 5973270597) (lf 1098955282677628940) (lf 5973270597) (lf 5973270597)) (lf 136355080093924) (lf 3178821))) (node (node (node (lf 10000343173) (lf 136352529055768) (lf 10000343173) (lf 10000343173)) (node (lf 837765199679471754) (lf 122607492595762) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535523155985) (lf 9002857882564526833714) (lf 44535523155985) (lf 44535523155985)) (lf 9298276040563618513076)) (node (node (lf 1171471) (lf 123151745089560) (lf 1171471) (lf 1171471)) (node (lf 134702591025301) (lf 122610311200856) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956933029675210) (lf 7248478276) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139105067245757)) (node (node (lf 14429642899) (lf 1080962874132037672) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 74772159954952) (lf 1548349) (lf 1548349)) (lf 1990887) (lf 3375385)) (node (node (lf 221207) (lf 8265069198701746569292) (lf 221207) (lf 221207)) (node (lf 5973352457) (lf 828743700665794580) (lf 5973352457) (lf 5973352457)) (lf 13429788193594314408036) (lf 3293523))) (node (node (node (lf 1122313) (lf 14362894422) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 990895278490615868) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 101160975892536) (lf 1728595) (lf 1728595)) (lf 70926621122617)) (node (node (lf 1187857) (lf 963870381587218456) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 6789068426640514777096) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839366271999406604316) (lf 134148203937872) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 909375)) (node (node (lf 84628054252196339615170568) (lf 131953073193006) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 139100905971869) (lf 1098953083654438920) (lf 139100905971869) (lf 139100905971869)) (lf 893029) (lf 3227941)) (node (node (lf 6509830173) (lf 8855446079352376918102) (lf 6509830173) (lf 6509830173)) (node (lf 129207314800843) (lf 9003056024455457079316) (lf 129207314800843) (lf 129207314800843)) (lf 16040943823) (lf 3473761))) (node (node (node (lf 2885804043) (lf 1117015865977405536) (lf 2885804043) (lf 2885804043)) (node (lf 102816619602099) (lf 7248535620) (lf 102816619602099) (lf 102816619602099)) (node (lf 14765670548) (lf 909830483788464188) (lf 14765670548) (lf 14765670548)) (lf 141303956185273)) (node (node (lf 5570453523) (lf 100066027552796) (lf 5570453523) (lf 5570453523)) (node (lf 31339638497305) (lf 9002758780282980319240) (lf 31339638497305) (lf 31339638497305)) (lf 16980353181) (lf 8658034801)) (node (node (lf 18143888187405) (lf 131953878499386) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630403) (lf 76971183210508) (lf 1630403) (lf 1630403)) (lf 16577781959) (lf 3277107)) (node (node (lf 160535408967720) (lf 1044957718224109576) (lf 160535408967720) (lf 160535408967720)) (node (lf 59928551710733) (lf 846767995316830246) (lf 59928551710733) (lf 59928551710733)) (lf 1990771) (lf 3506545)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 122606687289382) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929432590) (lf 1044928579018293290) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13724936103172250566708)) (node (node (lf 9887797112474035109892) (lf 8264952072126085890064) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7852236853) (lf 1099000918181838922) (lf 7852236853) (lf 7852236853)) (node (lf 8120967257) (lf 111056580591684) (lf 8120967257) (lf 8120967257)) (lf 9298289549712696230074)) (node (node (lf 10537312403) (lf 14630469672) (lf 10537312403) (lf 10537312403)) (node (lf 103916399648923) (lf 8117396129536604045320) (lf 103916399648923) (lf 103916399648923)) (lf 140752589668512) (lf 3318163)) (node (node (lf 121506572181645) (lf 138555109113976) (lf 121506572181645) (lf 121506572181645)) (node (lf 7047094343) (lf 1098955282677858316) (lf 7047094343) (lf 7047094343)) (lf 7315742795) (lf 3342661))) (node (node (node (lf 2617319431) (lf 100066497314856) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 1004413779926663224) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 97862441107506) (lf 62128917192783) (lf 62128917192783)) (lf 7986896951)) (node (node (lf 5301739535) (lf 12080021528) (lf 5301739535) (lf 5301739535)) (node (lf 1098981675319574676) (lf 14966161496) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9224371956382669815962) (lf 108857557385286) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1153060609606975708)) (node (node (lf 963870385950048390) (lf 1135019264605519912) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570810909) (lf 1098953083654275080) (lf 68723570810909) (lf 68723570810909)) (lf 1925315) (lf 3375389)) (node (node (lf 86441664369572614215221262) (lf 8265123241897275113548) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12101532535098593280008) (lf 846758099175309332) (lf 12101532535098593280008) (lf 12101532535098593280008)) (lf 13429788193594314358860) (lf 3424599))) (node (node (node (lf 2751602697) (lf 16107462768) (lf 2751602697) (lf 2751602697)) (node (lf 1974447) (lf 122609103093828) (lf 1974447) (lf 1974447)) (node (lf 12470512453668770955282) (lf 891813887195267128) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 66527500640313)) (node (node (lf 10035389081661512728584) (lf 1008919572671741976) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 828762948696850582) (lf 666607517010395144) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16980353243) (lf 127550597431376) (lf 16980353243) (lf 16980353243)) (lf 2105583)) (node (node (lf 6107144219) (lf 112162266251316) (lf 6107144219) (lf 6107144219)) (node (lf 516143) (lf 6936723446222775697420) (lf 516143) (lf 516143)) (lf 16376463589) (lf 3162407)) (node (node (lf 10805813393) (lf 9150593986731289870426) (lf 10805813393) (lf 10805813393)) (node (lf 8634004080183119200394) (lf 6936777503711955402790) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040714415) (lf 3162467))) (node (node (node (lf 9597722763) (lf 9664004112) (lf 9597722763) (lf 9597722763)) (node (lf 8929061900174174208146) (lf 1004413780866187334) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103367511432038939215151126) (lf 103361341325372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1121531563521933496)) (node (node (lf 14161191059) (lf 117658213859356) (lf 14161191059) (lf 14161191059)) (node (lf 11511308765289750364200) (lf 765686708812726280) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 794719) (lf 17249050865)) (node (node (lf 51131384569869) (lf 131955086458956) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630279) (lf 76973062258700) (lf 1630279) (lf 1630279)) (lf 62129454243881) (lf 3473719)) (node (node (lf 1368103) (lf 76972189941772) (lf 1368103) (lf 1368103)) (node (lf 59929625501773) (lf 9002857875967457067046) (lf 59929625501773) (lf 59929625501773)) (lf 8255332403) (lf 3309941))))) (node (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 10847144907794660253702) (lf 81370236452884) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 59928551661581) (lf 91266713518118) (lf 59928551661581) (lf 59928551661581)) (lf 16443662515)) (node (node (lf 13624270987) (lf 100065222246416) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864371) (lf 122608834773062) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553951430) (lf 1044938474622943292) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8389615675)) (node (node (lf 14161436819) (lf 138548935098396) (lf 14161436819) (lf 14161436819)) (node (lf 16711622839) (lf 7305712368694143107080) (lf 16711622839) (lf 16711622839)) (lf 1827035) (lf 2105593)) (node (node (lf 85837127663780156267462668) (lf 136353267253326) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127007486173319) (lf 8560199054298754662412) (lf 127007486173319) (lf 127007486173319)) (lf 7584161833) (lf 3440955))) (node (node (node (lf 73733) (lf 918823943845543952) (lf 73733) (lf 73733)) (node (lf 57728185999369) (lf 122606955561002) (lf 57728185999369) (lf 57728185999369)) (node (lf 999912930287337614) (lf 8560118010396182773810) (lf 999912930287337614) (lf 999912930287337614)) (lf 16980582645)) (node (node (lf 112710479093893) (lf 8855364976076177129488) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716973740181) (lf 122610311200848) (lf 101716973740181) (lf 101716973740181)) (node (lf 104575551798932480008470554) (lf 115454224498756) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 68727329366077)) (node (node (lf 810733704834072708) (lf 810743593928343592) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 138001260109995) (lf 846751502105542664) (lf 138001260109995) (lf 138001260109995)) (lf 13060808272824844976194) (lf 3326221)) (node (node (lf 8117414157133615939732) (lf 8265069185507607035956) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5973352517) (lf 6936777493816350752788) (lf 5973352517) (lf 5973352517)) (lf 16846250187) (lf 3391821))) (node (node (node (lf 11208302727) (lf 12080930868) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 103360468910140) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436448785) (lf 9003001997752602951730) (lf 5436448785) (lf 5436448785)) (lf 16712130775)) (node (node (lf 13892722831) (lf 15033171992) (lf 13892722831) (lf 13892722831)) (node (lf 93694038668630720082395158) (lf 5460866824533992112136) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718605901) (lf 1044946171204337738) (lf 68725718605901) (lf 68725718605901)) (lf 1153060609204125884)) (node (node (lf 48929945329673) (lf 1080987063388209192) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107381) (lf 74772696924168) (lf 12685107381) (lf 12685107381)) (lf 1876069) (lf 3359007)) (node (node (lf 1269903) (lf 8265105228598277226574) (lf 1269903) (lf 1269903)) (node (lf 99740291179273090748661770) (lf 1098959680724041748) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7584210991) (lf 3277149))) (node (node (node (lf 79174032212100) (lf 1080976071694614604) (lf 79174032212100) (lf 79174032212100)) (node (lf 32439150206995) (lf 122609640030276) (lf 32439150206995) (lf 32439150206995)) (node (lf 14698569875) (lf 1044936275599687736) (lf 14698569875) (lf 14698569875)) (lf 113643749955258445145505848)) (node (node (lf 9731940489) (lf 1117012562409111576) (lf 9731940489) (lf 9731940489)) (node (lf 1515577) (lf 6272640657369000624136) (lf 1515577) (lf 1515577)) (lf 15101305037) (lf 2023663)) (node (node (lf 12550643867) (lf 131953475846196) (lf 12550643867) (lf 12550643867)) (node (lf 1515681) (lf 828739303156154380) (lf 1515681) (lf 1515681)) (lf 6912794663) (lf 3244331)) (node (node (lf 1843361) (lf 74773166587912) (lf 1843361) (lf 1843361)) (node (lf 59928820162635) (lf 828753596270444582) (lf 59928820162635) (lf 59928820162635)) (lf 13577312605488510992464) (lf 3260781)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652258) (lf 122605479493652) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14765629642) (lf 828755795830571050) (lf 14765629642) (lf 14765629642)) (lf 2007157)) (node (node (lf 1155085) (lf 117657408552976) (lf 1155085) (lf 1155085)) (node (lf 7852171315) (lf 1099000917913403462) (lf 7852171315) (lf 7852171315)) (node (lf 9076798001593970114710) (lf 1098981670956761148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980599003)) (node (node (lf 29139004497941) (lf 11677319208) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064487979) (lf 6936804508817045258248) (lf 33539064487979) (lf 33539064487979)) (lf 106390194929471084095537232) (lf 3162371)) (node (node (lf 103914386186381) (lf 123159932829786) (lf 103914386186381) (lf 103914386186381)) (node (lf 1035945575395639430) (lf 990868890010124300) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1117024664621465828) (lf 3277117))) (node (node (node (lf 172037) (lf 1335320) (lf 172037) (lf 172037)) (node (lf 1342130966965370923) (lf 1004411580500721714) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 5436465229) (lf 846774592386596914) (lf 5436465229) (lf 5436465229)) (lf 16712114357)) (node (node (lf 918820095555379338) (lf 10469212184) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 134702322573461) (lf 115455096979538) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003542139083) (lf 7248412740) (lf 138003542139083) (lf 138003542139083)) (lf 114852675792889672658419772)) (node (node (lf 5838675991) (lf 927840484519739432) (lf 5838675991) (lf 5838675991)) (node (lf 1126003273486450842) (lf 846751503984590856) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1876163) (lf 3522833)) (node (node (lf 270363) (lf 8265105215404137693238) (lf 270363) (lf 270363)) (node (lf 5973254153) (lf 9002812830075578630164) (lf 5973254153) (lf 5973254153)) (lf 68727060930661) (lf 3490127))) (node (node (node (lf 11208417415) (lf 13691543628) (lf 11208417415) (lf 11208417415)) (node (lf 16040452267) (lf 103360469008444) (lf 16040452267) (lf 16040452267)) (node (lf 6510223377) (lf 9002857885863061717048) (lf 6510223377) (lf 6510223377)) (lf 16577650871)) (node (node (lf 13892706439) (lf 918833285130780696) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 8117197971152999383048) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057693) (lf 1098989367538319434) (lf 68725987057693) (lf 68725987057693)) (lf 1056831)) (node (node (lf 84626873552489231146975240) (lf 98967723868206) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12685058205) (lf 1098953083654373384) (lf 12685058205) (lf 12685058205)) (lf 860261) (lf 3522847)) (node (node (lf 999887088542466190) (lf 9150593980134220103758) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 113813212455051) (lf 1098959680724140052) (lf 113813212455051) (lf 113813212455051)) (lf 16175194343) (lf 3375457))) (node (node (node (lf 1138699) (lf 1008926174237950042) (lf 1138699) (lf 1138699)) (node (lf 11289920815357227335731) (lf 122610311200836) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 16443400341) (lf 1044936275599753272) (lf 16443400341) (lf 16443400341)) (lf 136905775456441)) (node (node (lf 1204243) (lf 1134992876326158364) (lf 1204243) (lf 1204243)) (node (lf 31339772715033) (lf 747672310303211528) (lf 31339772715033) (lf 31339772715033)) (lf 139103322218653) (lf 8658067577)) (node (node (lf 8043618171440365453450) (lf 123157516910646) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 7453331359479384997900) (lf 581699) (lf 581699)) (lf 15638257831) (lf 3506479)) (node (node (lf 3557105669) (lf 122604673957896) (lf 3557105669) (lf 3557105669)) (node (lf 42336231399437) (lf 9002839861568947552294) (lf 42336231399437) (lf 42336231399437)) (lf 16175194345) (lf 3375473)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 1004411579695415334) (lf 3825541159) (lf 3825541159)) (node (lf 14765629580) (lf 93463857627178) (lf 14765629580) (lf 14765629580)) (lf 13724936103172250681396)) (node (node (lf 9887580933094851559428) (lf 136349106503696) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3825639445) (lf 122609103208522) (lf 3825639445) (lf 3825639445)) (node (lf 8120901719) (lf 1044943972181000260) (lf 8120901719) (lf 8120901719)) (lf 16846250203)) (node (node (lf 10182836929063844724740) (lf 13690830888) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124558541550665754) (lf 828737103596027912) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 106390194929471083827036192) (lf 3260675)) (node (node (lf 103914654638221) (lf 138553498501216) (lf 103914654638221) (lf 103914654638221)) (node (lf 7047012421) (lf 1044912086343942156) (lf 7047012421) (lf 7047012421)) (lf 136355549880550) (lf 3227973))) (node (node (node (lf 10000375941) (lf 10940022812) (lf 10000375941) (lf 10000375941)) (node (lf 1053944579064422562) (lf 990889780932476978) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6510223439) (lf 891810587452407858) (lf 6510223439) (lf 6510223439)) (lf 8121147495)) (node (node (lf 1140973579) (lf 136347495235608) (lf 1140973579) (lf 1140973579)) (node (lf 134702859460757) (lf 127550328922200) (lf 134702859460757) (lf 134702859460757)) (node (lf 8191345281055680184474) (lf 134148203937860) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 139105067049149)) (node (node (lf 12282159239) (lf 1008906378532012072) (lf 12282159239) (lf 12282159239)) (node (lf 33539064504349) (lf 74772696825864) (lf 33539064504349) (lf 33539064504349)) (lf 1892547) (lf 3424537)) (node (node (lf 221199) (lf 8855365009061525962828) (lf 221199) (lf 221199)) (node (lf 7047094281) (lf 828743701202665492) (lf 7047094281) (lf 7047094281)) (lf 13429734148749317144652) (lf 3342675))) (node (node (node (lf 22541129293831) (lf 14631067738) (lf 22541129293831) (lf 22541129293831)) (node (lf 131403384971407) (lf 108858027065412) (lf 131403384971407) (lf 131403384971407)) (node (lf 12470512453668972421186) (lf 1044936275599589432) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 66528306077785)) (node (node (lf 82209907356971112272592904) (lf 1008906378532012056) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135802102669479) (lf 6936642379230459625480) (lf 135802102669479) (lf 135802102669479)) (node (lf 105181121531399715726917660) (lf 1044956066809086032) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 115457138689183988937637950)) (node (node (lf 84628054252200188107210760) (lf 138550143057966) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1135011022429913244) (lf 9003056017858387312648) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 958565) (lf 3260709)) (node (node (lf 2214797329) (lf 9150593984532266614870) (lf 2214797329) (lf 2214797329)) (node (lf 120410416439435) (lf 6936741474914936373286) (lf 120410416439435) (lf 120410416439435)) (lf 16040943791) (lf 3490145))) (node (node (node (lf 5033287691) (lf 9663873040) (lf 5033287691) (lf 5033287691)) (node (lf 6863008549520194945170) (lf 14966161476) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16376283284) (lf 103359462277180) (lf 16376283284) (lf 16376283284)) (lf 1153058410315284712)) (node (node (lf 10134659219) (lf 102265050841116) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119913) (lf 6789167505832317108232) (lf 66524279119913) (lf 66524279119913)) (lf 139103053652125) (lf 8658034785)) (node (node (lf 33537050976269) (lf 113263388508236) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 76971720081420) (lf 1663171) (lf 1663171)) (lf 16577781927) (lf 3375413)) (node (node (lf 160535408869380) (lf 1004393985764278284) (lf 160535408869380) (lf 160535408869380)) (node (lf 51132727140421) (lf 8117414160427787976742) (lf 51132727140421) (lf 51132727140421)) (lf 7986913395) (lf 3539313)))) (node (node (node (node (lf 1204363) (lf 1335363) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 1044926379995160614) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717255) (lf 1044928579018358826) (lf 131405532717255) (lf 131405532717255)) (lf 16712114419)) (node (node (lf 86321394720907) (lf 8855247882485865283600) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325524299797) (lf 115455096930384) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510288921) (lf 990902974870536260) (lf 6510288921) (lf 6510288921)) (lf 2072701)) (node (node (lf 12147925139) (lf 15033172008) (lf 12147925139) (lf 12147925139)) (node (lf 138001394393267) (lf 8560117987306438590472) (lf 138001394393267) (lf 138001394393267)) (lf 876645) (lf 3211529)) (node (node (lf 121508719730837) (lf 7527091336166825705524) (lf 121508719730837) (lf 121508719730837)) (node (lf 5436399625) (lf 6789149498030877360148) (lf 5436399625) (lf 5436399625)) (lf 7315742763) (lf 3424585))) (node (node (node (lf 4764803079) (lf 112161125400616) (lf 4764803079) (lf 4764803079)) (node (lf 25841409253391) (lf 122607895183416) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412305) (lf 1044932977064804402) (lf 53331750412305) (lf 53331750412305)) (lf 7986798647)) (node (node (lf 3154239495) (lf 12214255640) (lf 3154239495) (lf 3154239495)) (node (lf 1098981675520925844) (lf 134148203995224) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1810525) (lf 1044943972181082182) (lf 1810525) (lf 1810525)) (lf 1153060609606975676)) (node (node (lf 31337759301653) (lf 1008919572671741992) (lf 31337759301653) (lf 31337759301653)) (node (lf 1423171021246464028) (lf 891787498379329544) (lf 1423171021246464028) (lf 1423171021246464028)) (lf 1925283) (lf 3391773)) (node (node (lf 1319067) (lf 9150566957436944203852) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 846758099712180244) (lf 1663051) (lf 1663051)) (lf 1957999) (lf 3359067))) (node (node (node (lf 2751668233) (lf 16107044931) (lf 2751668233) (lf 2751668233)) (node (lf 1974417) (lf 5369266239) (lf 1974417) (lf 1974417)) (node (lf 14698602707) (lf 909828285167910968) (lf 14698602707) (lf 14698602707)) (lf 113643749955258445950943320)) (node (node (lf 10035389081661512712200) (lf 1117005965339246616) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1107986675685277862) (lf 666607517547266056) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14832853149) (lf 134148204101712) (lf 14832853149) (lf 14832853149)) (lf 2105567)) (node (node (lf 3959644179) (lf 113261777895476) (lf 3959644179) (lf 3959644179)) (node (lf 1548473) (lf 765688907835981836) (lf 1548473) (lf 1548473)) (lf 1892455) (lf 3211559)) (node (node (lf 1319069) (lf 9298167939321234718810) (lf 1319069) (lf 1319069)) (node (lf 8634058123378647646346) (lf 801731998506172454) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8855513644349823500462) (lf 3309923))) (node (node (node (lf 10403029131) (lf 810727101253877776) (lf 10403029131) (lf 10403029131)) (node (lf 8929061901273685835922) (lf 108858027147334) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038939215052822) (lf 1098981670956597308) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1153058410315186360)) (node (node (lf 12013723795) (lf 119857237147676) (lf 12013723795) (lf 12013723795)) (node (lf 11511308765289750364184) (lf 765686709349597192) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 778331) (lf 17249050849)) (node (node (lf 85835946946058649289785356) (lf 136353133035596) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 5839118407) (lf 1098955282677530636) (lf 5839118407) (lf 5839118407)) (lf 66527500754985) (lf 3506487)) (node (node (lf 30239724216359) (lf 81370236354580) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132727140365) (lf 91264834371622) (lf 51132727140365) (lf 51132727140365)) (lf 7718199347) (lf 3342709))))))
set_option maxRecDepth 524288 in
private def p20108 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34362838d0c8a3b141428e46c38dc61b0a6c6c1e91b1935ae0ed8d6a9aeb16846ba4ced86ee33b26a1c60d1a8530961bb8c249a9715546a547e586b21f921eec37707b933c62728cf0885b142c216423583d608d211cc1eb047108de0f58236896b141c25a43e186ee0f821edc37707b50f661bb83d899d307b467444278a16109a212c50b084910ae285842a842707a4109420f83d2083a10ac1e9042908ee0f5823a84ef07b413b427b83da09ea234c37908d108360f4820c871f0dd41c7448f8a12123a246c5090919122e284848a84ff07b413f427983da09e213ec1ed04f90e461ba8390871b0dd41c6438986ea0e221c5c37507150f7e1bb83de890f142424344898a1212226d4c5d119d512f628384bc8973141c25c44b78a0e12da25dc507097533961bb8ce48a33141428c451b8a0a146a066c3750199176e0f585da9a3f142468f41ad83da06b26d3c0351b1e049a6d2c1531b471f4c39bc8070e6d1d8640387608ef7201c3bd4da1849a021411c4d9f8aee15bc33c40cd80a615e41c840c9819a03240124d9d8d1e13943604d9b82b6060a6ccc1d50fb6060c3a2c7930e892b86348832c8a2f13f428b4ad78ade16522e6c5cf0b9a1512567c7d3100b201c4024ac795ae2b3c0bd817d158d2b3e5708177159d2cae2b7859095af2b5c56481791655365e0238d95806a018a5c5c3ed080e2e2a6c9c6db0dc21af26c8c03700d9363e00c80628d871b743614d8d808e084a6c5c5770ae61bb23a9c6fd0ea53626380836a8e431f343904d8783d215bc1074d85817609226c1c1670351176e2d5808d0475175e2ed85d70a89360603882328a3b1c2428e4d7f9afe32cc1d28c949aff0ec41cc8cc2970b2e146bf8b7907da2e6a6bfcb851afe0fac5be4d7f87e22e165c48b8508062dca6bec6e10db219fa6bdc6f10d6135e61f983ef197135de016837a9aeb01ec119437b8aa60dea698c4070aa6167c1b68071005a34c23cdc7cd0f3535ce079802f054234846b8c731022d1cce3e68732972715e45c94d6f8e1a079c1b54d6d8e021b0a6b5c4fd0df2114c28a4d698aa21a9c2dd4d678aaa167c0388d4b046233f43a84d6581661bec3764d6386ea142c28483909ac31c346ae4d5f8cde19d4376477390161dca6aec50503ce14726adc0c701d93566110821917c9350e083846885970d6c1654d2f9952101c5c64ced81060f6a3b5c8170ed5332627e8515030220363e8873f90261cfa345c63b101902ce346868b0a8902be057800f016508460f4821087bb020c1ee4b9383d233b25c0cb81195e31b464d4b8197020fbc1f68b92970333242038b809a5b1a3c27286c29a4b05742554c6d87ea0fb45ba4c618b8e17aa214c50b01a210a2612c08307bd2e3e5c78caf080a2e4a5c7c40308122dd25b3cb8f19b2101c65547d78fb21f5a406c35b03fe171c12481b905991f963448161062d1d9634c87538b9a1bb238fc5070d361bb238ec6270d8106b6306810704f506ae0d581bf03591c562a781f88e231d4c406871e8abb14b429885471a4a31bc2ad8c7118aa31cc018855d16ce1c746a28c4d1a4e34840fd8d43176e0a041478d2f006e066c61287950f2e09f43888715061a0c6c3b287e5181e167c11985bb00de01ec3528c6118da10340584d2798e234b462a471d98aa31c469687590e3a1e6c62a836d0062349a697cc551a5e31c23aec7110eba081a340c6910dd919f634086db0cf9355e69d87549aab1ee440b87349aa708940fb4d518d4a10242dd4d4f8a4e1f8c40587dc9a9b1a9430d4d4b805607ea6a4c59d0b6d351e01980e70159350e0fd8d21051e350c5db4d45853a07ea6a1c0fb184935061b6837a9a7f167c2db4d3d8f2e34ee40087e49a7317841304d37832e03940544d35853a34ce353861a9a4b349462a4d2f80620db42a3837b1a5b0fe463147198e321fec30d455d805631cc2a385310a5a0db4203855d1a5e34b469081fb184a2edc140829d01f609f4626830d0636303c038859f1a6308cc3b287110f2a0dea697c40706da151c3ac871d0f360dea696c5470ab631cc14781fa9a57193c09d82e09a530ea46374d278a8e0dea692c3a918c5348e0bc809c8f471e8c4058750823303cc08c4d218aae0a840fd4d1f8c9e04ec2454d1d83aa06f42898747102e1f3a68dc3730bf203cc22e4d1983f6345e08c87318eae1fb43984d158cd619c43764d13825e18e40ab86671a231cec3ec88089a1f0d6c096863b059a199c3bc88171005343634784b880db0204054406b80da003403545bd8a0a14722dcc5bd0a3e16e2685c0f7024d34262ce83f10b751b1e040824b047103e6093801f01ee03a405440f781f203dc0e744298bba10a2362c6c50db21b1a673c1ed055e339a683c5fb04e1341628584289a071b5c2f58815102e1fba680c80b0f4533fe2b1820699fb202c3b24cfb8b3e08c23d9c7190f651dd638c87748ebf20343af47a58e3a1e9267cc80b0eb91d9e400876699ef1f54395c7f30e5533d609a8139004933ce09b8133004933c63478169097133be05d80dc99db014c1094ceb8a0e0f2c2144ce9854e03ec13d4ce781f6181c13d4ce582ca05a41ef4c75880e31d2671c39707620eb45a04c29876631ea610cc2918420a641418c3498530a4c6144c21984230a614e828918513086610828f189d26d622684391369) (ReplayFast.packedGroup 6 0x1862737c7570fda1852306c1070c1a09fa38cc7190ead39b669d85b49cd7398c04d4e698fde17aa733c071013939961878d818b3e3602731c7230ea9398601781170e6207e272fc56d071d39760a481169cb7395c0fc4e5983f6395e30c87ed0ead39562fd86189ca7011c1064e39893638e2728c3590d0e1f72727cde303ed182630586088d671a1c3594e4d976a0a846354e4b805e07ca724c1c50979360e0608d828f5b076c05e87ad0a2d391e0b6869b0971391637d86270cf535463798d508e0b1c1433d4db18186031401244eb89d61c146d84e4382b63906343831683cf079c28c4e3f8e0a16f23bac1db087e1dd271ec1db089e145a71dc64102620b3271cc12f0c7211f271bc77b0f0d38d6131860f0579275e3c087da91d30bcc096863b059923864eb88e9092e23824ebc4990946275a719c9950946231a47fc4c3099e23fa6c6c5851b19238e24f88e29c6304ec2474de783b2379a666c1d902ad238e24e849111c5327e31c866292db04b4097896c820b2e144038c9f080e3332080c1050202073a665cccb17320fbc65a4e2f8b0e0eea716c6f703b212846f34e2b82ce073a714c1670661058e2798de502c600926fec2390baa37f2707c5dd01a210aa6eac1311c1d16663448dd48b2f165c29485989c4f02540e9844b1b5233de67b80da8e971d2c06d414183b613f406e87290e561c6c3ea81410a2d389601980a89c47117c2454d4589fa12540978d450a2d388601e82089c3f043c0e881828f5b106c3d687d482c7058c08e81a48fcb09943f24e1d84ca0c5a70dc0fb04ed386609d848c9aa3144c6a886b09c2f1e0436b43d387a6385622f86e10971384e1bc8377096d38460dc80dc9c1f190416543d388be12dc24583d319e9382e00c812689770f2c25d47ab9c16055a37fc6ff0f5505ae0b581ce89771b6436e84bb1c1b071c6824e0b8e6e1d1a704c0370151381e22f8d1e8ec31d841144e0580161da2701c0a5082d380601a8d37004937fe6a885129bfb16ac682451d83ca14726fdc7bd0fa5146e5a5821b15dd13b63e087d083c30784276851a9bf3075c02c80dc8eeb02f406d471789e2105a094c12b025209c43ba87168633056c18c416582c60594012431986760c626fbc16903511d2e395874a9beb161c02e872e9be7058c08e81a69be3145c6d181589b3b367423781a69bdf192c3764d838b96106a304c6090dd91e960ef8d828e9b0f1c3d2874c9b53133c384c6f30a290c6634383188a371c2428d47a18f421f52233cda90796033c06584b708ce009237fc7bd08fd13be37f84ee9bdb016c06e4dc582d237126f5cdb30bd137a60ed805b093e379e28b8da302ad379605381210349378e3ad879c9bc3016c24f80df1bbf33dc28b4ddd8d120f042554ddb818210726ecc0370155375e31186bc9bab05842554dd38ade08426e8c12f02ad35763848d5c9b9f078428c4dcd838e03b26e5c15d09921a142554dc9897e14626e3c1e109d614626e2c3cb0975370e6a58dc19aae16ea273c1e509ce146a6dfc3cb0bdb05b434d84ba8bcf17b436685e69b7b07942de44ef89de36c26ddc72b01b936e62ad85949b6f061440685149b6b04240d24db38fea145a6d8c1e10a3536be69b80669b1b17142f54d858a2a1fd63eb87f49af315bc6c6472f81ba1cbc2f54d778f661e626a8c7fb0fa1353667b80dc9a8b1c6c3e74d37808601140e747f780161d320dec1bd0fc11cbe39787f69a6b17442154d25806602a4690c01700c534762e885f29a2702f406e4d0f8de63326267851298db1e243ed4b8f820e183413e4b678d62154435940f9806e03e240ec4fd1a39206e0ea8cc88d170bc434548198936344a40bc2f31a1d20562a88d4c9027155c69a48118aa23542405cb8f16cd201e1fa8d788ea7101c6bb468d8d1a1d4a400c35d1b090dee1b6837a8fe713fc69247d9805e34823e6c5571a891ebe1f38c6c8f2700cc69b471d8df61c72363c1eb0d8d091e1ae82468a2b13f428a42cd86b60b32124c35d0491090e1ae8242878f0dc41e342c986b60b22163c35b058d09161ae824488b70dcc22d445786e6115a22cc37308b1129e27f84a6895713fc255441b8a06106a3a4c7930e911e263c987888f031e4c3c047718f261dc2397c7930e5d06f63ec81bc8f231f643d7472d8fb21cb239dc7d90e751d6e3c8875a8e4f1e44393400b8f9a002a3e4c7cd0f911c963e687248f6b1f343da47f18fe61fc23d6c7f30f591e863f987a08edb1fcc3b647638fe61d8a3dec8070f791e7e403879e8ff7204c40847c190261f023d3c8130f4d1f7640b87dc8e37205c38d47bf902e1efa3dcc8170f711ea640b87a88f0b205c3c24779902e1de23f6c7ed0ff51f1e3f687c68f1f1fb43c747838fda1e0a3c6c8010f191c8e40087228a4f202c293470f90161c3a3d8c80b0f611b5e40e86d68fc3206c36b47df90321b5a3eec8150dad149e3ee85268e9f1f84293474d8fbe149a0dec74d03791d2e3a581bc8e931d3c0de47478e9206f238dc7470379002e38d800a8e2f1c5c00547138e26002a387c70f001536b620b83de9b5715446a2431786b20c5a18cc359063112a627f84a888fb140423e447f8a0211fa20ec503083926d622289b487930dc41e443c586e20f1222ec37308b9144e27e85128a1f13f4287451189fa14426d0c1eb1b41)) (q (ReplayFast.packedGroup 6 0x141c28583d90a660f6c00f8017001e27d41e38401080e298a1e3c59f0a9e14143aa8d3b078e3a8c53145058b3e00ac2a781f71a96153410d82810a0a1fa43928e6702e2049a282cea313de2864108825b1b2d105623d859f005627d42a783e3082a05c473387270e4a1fac3ac85b70b0e07da20ac3e308f6167c04c802b13ea153c2be84151cce1c9c39287eb0eb23a8c0fb82230a0a294220ac099082a11ea282c35f147d10562be89f50dd61b7c2bf84150be611c44fa86df0dd20d7c33c88e7133217944e7441587c6167c2a784151d4616ec2828aa6882b167c038802b0a9e1b940e686df0dd21f8c3f58cfd0eb6360411881f71a961534186823d0446086c140835706be1af450989e511b2011c20a457f878e2922282c5050a0e132447f898e8afb0f8c76a86e503920cd41988071005627d437586df0be615f44818e770ed2179455688d9146515f62cf854f02fa15f47518d69154e11c4556457d8fc61fac67e875b1b020cdc6a5447b813227d476a83c7144d106607d8126878729cc6a04099878602642d987190dd21b7c33b847b0b3a00ac4fa854908da10641b887510eb21e6c76b8a6714f6184c2fc8526883327d423d8549005607dc10d822307ea16741b8808f0dd61b7c2f98419082636ac4dc85f913a615fc2be89c493a7152475489cf878e298a4dcc46d14a60d7c52044198a922ab446e8e8308321f8c6808e9a8e330f0c23880988b6700ac23d847113ea2a7438c85b314991c662368a930bf215243538dab053a1c622d9c46d152627d42a4835f153a17e44fa8a3d0446196414c8e5a8a9b153c6a9447b93ea0f1c53b441585c208321e3c3ad07522a8a04cca0113ea28141f7802d0a9a350404c869f141e1e5c69d83ef0a9a16742d985e5141102665028415141e0f0c50289f507de00b42a68d410f2a340403983c70f3a1c9c04786eb0dbe141428385f31412104c2f284f9013227021c5c5090a160ec41c5804913c110562ce8a0e878710541e1847a91cf239c32c86571485239e560865d148902660b8843f01311c5621f80bd03b6377c06e46138a12142c2b18561142a033452c43c3937210544fa86df0a121ba428586770786297453d8a6b0cae184c2528a6707422a5c52c85350711184e53585050a12141c4e989dd092a239a1e1c6e9082a1b7c33b89b913ea15340168ecb0f3a1d6c4e783c30cae184c10d8715051e3b3c51a461393ea283450e89c9074a27ca1e1c61307852836284850b143a033454349cf93ea0eb456049c9806a26fe02380688c27153429185630ac2237401685090a163b2c3cc87ed0c261a9451080cd15192376284850b1446033454743c3880a00b42a6836d011e141c5068a9d15823b2c3ca8d0114de149c1e18411137d0f0e28285090a160f0c4e789c9092a237254bc5090a0e3b02537c5090a0e14942fa8e891d822aca506c02d0a9a3b2c3cc87ed141a11ca51cc0fb04f928362a685090a0e0de46a180fd08d217d430986190d4a0a3c51c49b993ea2ac45374415882a28345028a0f00e60fcc4fa85490b3a28040168d410f2a1e743cb8d010e4e34ec54d48d98c0e03ec157827c882b11bc04785050a12141c20a89b9152e29ac5338a5d14de129440388d8952f27d454b8ab1875a2ad254bc36d0ea61e5c69d879d0e4e1e546808407005a27d42a48ab1075a2a5a558c0730b3a2a6e1e480731a1126e604784150a0a14242838a9b158a2af45588a7707de129446cc9b9137a125446c4edd859e339a74bc5591d2d363e0088d8e94e71e74393809c93eb27d45394edb83b21bdc2898ed9959e199a6b1c12f03b212543798da50a252ae617d8818951701246b149f5957227d41ca8a8a9d9f3b3c2394ed787de35026f1cd411bc63a5a76ac5070a1602342d583e09da7181c13e4ed1802e02a24fac5090a160ebc1c5804913e9237e24888d291bb141428588dd0926237a767c5090a0e27ea766c5090a0e142c1c4838b0a66005c1f04e4f8062393c6a04ecb880a3502764c34f034d3b1e31986bc9d8b03cc2fc87f69d87067405747f58fea17aa760c0fd08d13afe24d89a893f70de46a149f793f603344fb4ebd80920e2a75dc69b02da0cc275cc59d1d17154c7454eb78e0619fa340c6fd0d0137360df8dcc8f6b079471f41178e661ed408b849b08b53ad63ad87d89d67092c1084e8980e60fcc7444ad3851e0a845694eb18ada0e32757c53b04753ab668b8d4a9d571b9c2f94ea99a9e3a8a753c31b047539de2ab829d1cee07ea68cc29b02ee3462752c5ab07bd3a8e20085e50b6d3a0e2ce85e51d053a8618d827c9d3701cc2ce8e9a9d3f16741e34e9d859e084a710c6910d7d1d7e2b18e208e271d7c3894e9b87ea0f1a74ccd711a9538c63278e309d2f00c40fd478d83f60d0c3c68754959700ac0138aca9d2b03d4144827303f63a4e3b9875088bb03d42ff845c9d23001c1394e8f8fda1f9a73ac40d1ce939f60198e7c9d1b004400f80aa9d17350469e85b69a6717e469948118b3e2042744c4a50791355e6ab85b69a1302742648d088ed339943b487251ccd1d1e3bd87469d0f03d43874d119a22054a742c07101353a0e1f385b69d03167c29347118e2207da73fc57900a6085273ec0651cf7005c0554e7980e639de3ac8725013939d62568c249ce701241c7407b80f616841e44e718cae) (q (ReplayFast.packedGroup 6 0x38ee0ff8e3a8ad315a42c94e83889e37a2098c0c1086e04c2740c5350a76177a73bc12d0c763782738c2e105be04dc1084e6d8dc61b7473641838de6043c26781829cdb13c435e446188c2122a733c6391ca134360e28d0c9cbb00dc09341ab89e606aa72dcacf0cc9390e37186dd0d7d060e0e885130fa61f4439b873f0306054a71ec5690b1d274e2ec89d29903368c0a84a5d9902297463e41398916121c09c838c9c330de41ba84869c0720bc418854490b7216442d85449bff014417246cb8d12058425446698b06162449046658cd21b2c3324df1868e2452287c6f30996143a6f4c4371119270e0428238872f33446548397197922b625189c28c8312f40e2848e86ff04b4456413182620dfa20ecdff0d650dfe1bf864108393796096849f0de6379a6f1c0f30c25378668886629bbf0c6c11b4da59b4a14426eec13b05c93716087833d1436133c3e987d10e6e1cfc0a881b50dbd36a636e86e70ced36666cc85149b2f0c1c33c4d7f83b2075c44146ff86b6190470b8e3a883b1bfc20e4d559aaa055a21cc439088a25da6a9c12d1bcd35160e282e49a8704b45064d3d8c7211fa69ac6f90a2d2eae6bf8baa9a6700c46a043c987922d32690c63b05e6199a4c6c4991319346621c844d1305345e37c844d1565342609d82e299831134449475d8eba1d42569c2651111205e24f8e3c8f4739b43aa43c9995e0e64660431d8946205a0d8c103063906be21e891e83132b4c572828d1619061e3d183c882b3061c0d7818882ab05640d88154830706d40c14cfb85422372678c04f0425063e1568ea080ff01fc0c74ce3971e0b92667c6f71505138627086bc9933014c108447988aa11e261bc611193d2eae5a88ce3166d0c7618e827c96df0764250863b025a1bdc28b87d30e6e1dec4028a0d02a60a443314b418dde18443314acb8942264a562c00f002e01a2560c6f703b2128428b4abd801a3b4255ac2f91221063e0c780a8951700dc5454ab3893e379a558cd3d06f52ab624d8dd0954f003c69047a18f42145a54ec2f305f6244a54dc96b0b62257254bcda50a2d2a4e07d827a951f244c49182f311612a360d080ae9517066c093801f01512a0e24e8a7d9db2145a53dc91f1162125448d4a7780923ac2537c49f11610f7620683dc84ab09542ef4a6796de0fb45b64a5d87de2dc2529ccbb199e0fbc5ce40ad806602b2528c12f1bcd2936024838c84e717ec07882729497005c11c4711804e1c42524c5ff1d2929160158eac948700ac74c4a4183b237c251fc1d91a8928f60eb8de0947713dc70148ad893e22b214fc29f1a6528d61f68eb88f5b10fc3d64a33889e37a24f2c1d513c91b1e26286c6945f039c7124a29805607da2d0c02f0b41289e0b08ddc944713cc6f2454d804e15323afc21f0ebd28860188aca943b0cec7214a1b83aa36a2271c4e31b891d4e1b687529433031c69a45078a0e33c246ec55911b9285e0388cfa942b0f3c06584269427193c70c4a118ad215ac3764a0f8ade3aca506c63b059528260b484b8915b017c1778ccc914f229c1d5839f1929229e5a08393166d229645388a5087611444e648a5914e229421c88ac914f113c2268437114d228e02681ce91432284227844d0886228a450ca09115a11144504a0988a2111c4e04a0585360a245d540c583ba03140e74a0395fa2b346b38b4c940332641478c368e230864388806093ef182413e49e5898a144a151c265054527862d5808d09ee13941ef49d38baa15124e2c6e31a0923fe05e84410b8a1072473c08b09620f7a46ec0311bc5234e040823a8fff1b7437186bc8f731bec33b416b8a0e05aa38cc1dd014a356a375c1df06d51ba6317867c8d8f057436346df83aa060a363c1d50309026628280988c2700bc68b81f88bcb066c6c845b38f72200a2d0c29703f115f601980470e310ace00f8011015103361a686c08133283404c83b911fd02663b48a810ed2285c02389d30ed215f452585e50dd61b7c2bd8099019a17cc4b382970b4103363b480cd142e15f45258047039a1ba414082b3055a0b84106823d049628a46b38a8c8afb15f446989e50a6a15ec2a786128afb1da44f285330afa29f42a78a8d1d061fac3ad85b3005e0a6c0fd45e58ed2179454646138132184c0178d188c27142428380ef01e611a44e245a186be239a1c5c19b1c1103364f2853711ba03343b4838a819b142428385f90bf627146a180cc8717285c46e854b13ca14d429986130af627843ff80990716234c54b857d138a29f41b985270b421b1c51447ff91ba0a842a58a0d1ce21ffc3ad89f693c3152c3fc85b3054227824fbc7d90b6527965458a59075a28324f1c0f31cb927867388a0c93a726e446945b3942e15ec04c838b0b66234a4e7c2cf04f6006474e40cd8a12142c06646138ac2158c50683ad0c25033651780cd14212716284850b1436033454149b9806601a247fc5090a1627ac06689e291cf14242858a3b019a284a469c5090a1627da3f4c08104711da6284850b1d791c6607380628dcb1b9475f88d28dcb124c25088d08b67039c6cb457f859e09e22bec5070a16020c1f0450587420e5c53544158a923a02102c2c304090f1e2fc8618813302644fa83c7082911ee00f8126882b3b3454683a115790f1e1e3838b93ea28041c5839714050f1e23d8099082a) (ReplayFast.packedGroup 6 0x8f4130409b813602ac1d483a7156d02ae04d8a71076629a204dc5310a5e14ac29480fd14ea026c1f1840107fa0f9c4fc8a6d14b6020c73a83dd184a299422b87b10ff2151c53483b50736279c52b80330842012473980ab004a33d4072816a8a8f06740d089ff053e291a22bc5f909fe140422b409b81fa026c52b839b14d1134e27f84fd09a5026e07e809b14ca151c4ff8dfb145b3ad43db454781fa151c4f383b514d1151e0248546944b020c012409b81fa29a41da89e70092026c4ff8547806a01a204dc7d901fa29d427f84fd0eb2026c3e484d314d9026e07e802f054229d453483b513ce14ac2a387510eb21d5c3aa8d010e4a1fb469d83c514b639d44fc8a950d4e291c5128e590946290c003809b01aa01aa512c0fd14ea14ac2a385250bf616dc51684511d0a026c512806f1d4d2a5630d85251b8503f62a383ab074e0e4c7878abb13e22a1453b803106f62abc6a085291db20124298852f09fe13ec27e87950f3a34043ad83c5152a10843ec8a0b006a03f4012808b079e0f5c0e789bd03ca01921bdc4ff0a0217e46bb837a89a71a942694d779aee115a787c3f9157529e603e80831a090f1628184ff0b3a0f122d0c2230b4117fe2ff8a789bf713fc28080f308b12afe02480688bff0e9c55f42718bfe09c223fcd351bf611fa786c6f90a2916d635385510b69045606081149d4b19243764ab983ae016455c4d21894634823a1c08d1d4905662c6858b0a89035e0eb810f012a05643a087430e6e1cac0a781b901ad3c2e43f805b116521e602f805d10f11236326848c9e1314cc29585949e0f182413c4e598aae3962782cb0b160e0e5458242138ade084a322c6030c021bb2064c11d02420322321c6450c861512781c707061236ca780c6390936199a77fc6470ced34f6097849b1a7936ce1a786ea98c336cc6304efd80be345a77dc6f91df5197e37a84531df61f4c3ea88050fe2197c36985ea9df7076c22985169dbf00841ef4ed9890601441c74e138c8e1232662ccb7198a2d5249ac5831269360e0f48258822b172c6c1811504911cc601781f90e620442026c389071e013468243d98b4e0f6218ec589063937d627a86c49bb71b8c36c85f29a871bd42268ed899c704ec5098d1f0af2338a684c4e903cd32fe27a86330d891ee631387b88f2316342c580b28237005c1ef41158f221dba04cc09913e9000e08d80030229328e2b68592853f154414f42558b4a0952230c64b08c132661798d429903172c6ed4c598aaa28a25f3c64f1a1115e62bc8c98822f03cc08b43d39c260f4a5c0c4511be904a6096812888cf384c2334b6b9dbe34d24e0c223042e30223d7cb8113820fe43d74b6598ce086c5f34b6396d62d941fc840116c52d965b2840718a52dae6348c5907f62daa5c4c6f70a252dce0ec8c80939b004400c80688f5f1ebc2008b72938327041f483fb194527065be83e5171126de4db8c93074232b24dbc3ad072a32fa4dac9c1136a273421b89b69df3004c00d80689def32341d48c789807300c10d8cd09deb0e541d683a7197d27064da89c1139b26d4221842f13993ba60238ee8835f06bc4904ef397fe086c65645738ae6083a5facbf504322ca26c2c6f91b0a17a212ac57304a93bc65a8821b15e1301e6038219169906be0d789189ddf318c58d83b718dd36960ec8da49ddb017c0ab4eeb83c60d446c447f7844208645f7404180821fda772c0f31c092bce7758ee50446085c5794ee59dca2c7a775c221044a08645f64ee98ae60842773c57304a60842772c21b15d53b8e2fd861a9dc317e430d4b2d9dc22cb410d8aec9dc308641128bf897d32c6c10c8be890e721cc221844d10cd21ce432844510e529be537891e9d132d1c10c8c0295df22dc5774c7b86a23a2245bc221116d2bbe5f38219162d25262ea8c251979146e63d851a916f085c57748b5916a127424f88b6916b22d4251894898f7089410c8c04980330045968b2507522c9a600cc01076e0ec463b4c0198f60eac6434ad9805e2b6201fc03f007a300276fc6f90fe902c6009802101613b6669a85830fe91db62c18cd08dbf057426286de848b0b343b682449bd71be46f546798c5219e276bc6290cf53b5624f88ca884f0f2c2134ed18382072c0764db7893a38ca636c68502ba13242544789943631b418c478186b218ec17682650dae1e043c48b85941a06d418b46bd89ba1af2403c1db1b6d04165c28105100e10242028ca2913710dc44d4db7812a13346db4e31971e38c2767c041041106ae09181aa99931bbc2508cc88efb0be425081828edb1db43be4ecd806602aa765c29b179d1ab63fd86ac94fb1bdc31c849314f93a8e13a8ea3065d39ee01980649507076c37b844f150533161cc8cc488eb2e3c46c84749baf003473d47a18dc61b746eb46418dc61b9c320441d899e10721ddc7a107753b061448c429d7f30b41478c8a858f04b416345718ae20e4275cc60704f532f6063842688c7118c24548a7914e2d1c65483991979238e5a38ca907623342470ca13110522b645688da9107238c47047ff8c621ffa440c883086e22021c6c04d07193ace2d282389d5b09946ea4ea98112073a751c1c505c13a8626d84b49d3b1bbc25084cb0a2539de08781d10dde184473b4d118c7204bc68886669d33011409e4e95899a206a744c6330d7d)))) (q (q (ReplayFast.packedGroup 6 0x16ae2268e2e8a93152443e805f10ed152602e805b1161151e3278ddc8a330ce4281c2650fca38dc6ea44fb880e100461c44af811a16ac11c43d9895e0f62276c28f053a0a845d344d989b20a3414d8c3489b32f0c1448bae897704b43a38c98830b056c19d8184897338c469544b79cca0a2467e87511a95080e3b985fb01e2149c38782031a0d12d629a852d0b2906ce2848dee81bf182413f40d981b206cc06f435b86b604b43a444ab8a2a13b4255421d843a087c333448f8896201a246c20f041a14cc52541138672044a242c70713a9120611a80851d51108e18386490cfd0ffe24f8516863b1bbc0ff831c87fb108c5ce8b7f07f22e52138c3ff07fa2df207ac0f504e1119607a8e9304e111862a781f48847108c1fd840719bd108e65d840119610bb61fc82ec812f00ac0fd8e63012d1086697840107f22dda20fc5330a5616421fbc5390a6216421f3c1eb1b050f76509857917cd05960b281a287af1c4c10343d5805205dc04e43cf8aaa355c62c42ed90160fec1fb8b9a8593167c2dd42a38c323a3c2db41bb88923c320afc75d03ed044e17682650c761a1c3778611079e1ddc401880f05462d0433086af0a9206ec3c38a1d062e057c2c4802f03ee1d6439984a3022506ee30886870dde099417683cf101e1abc35884bf0c76200c330857b16821dec1648a0d043606ec3c085bf0bc612740f389470e1617ca1e7c7790f0a2e121e6c4cf03aa35421c6c0bb0e950e26323848686c31f043dd416b8c56187c2a240e58ada0e22032cd6100c9026e0198a2480cb019428184fd1305019607280650db612dc70c816b06c2026c36e8485079a0e34439854507aa341406388a0879b01941b084db09750e36385806486c3263c0b5c70d00c9026e032870d06c2026c30285430a82019436e86db09fe140427e89d102d6122c68f81c50382072c4d888e51a0a0f3c67a86250c46187c51189ab13be277448682f9094639da0b5c4fd06c213fc03289bd088a276c2f8816a86c3026c30280650dba1b641c683cb079a391c25c8a09037e071428c809b0c46189430386db0a0213f423089d91376242c4d489b309a20cf451b8a5504ca26bc1b082e0879b019436c86dd013618141c683cb07ae150c2a084fd09b211c426f86250c3e219c2308cf510d6242446d89a3115a043c505438d884a108468240658136358445480650c0a18041c683cd10da122a1e6c09b0a5a13ec30f864502d615ec4e5438d8136019430288a909f6191420f89f880cb03944548065079a13ec1c6801308be27e455f8464879b0de41bb83750c810e364e984850a8e1a4c2a283d51a0a1204376406580ca22a46b0809b09fe13ec27e887110de11ac4fc838302d603944e98545071a191c784438d8916072c68285a70dd901964548d61013613fc27d84fd00ca21c443783dd071a0e0c20f864501ca15142d383cd137a11144ed8d1d1a2a3c22072c0e501350e36454809b071a18144fc438d9ac222a403284ff09fa0e341ee886f10e2274c21581cb018e22ac22389bd079a12321c6c09b0ab60e321eecd6100ca13fc27e83e7081e26f2032c8a900ca117c25a4065915235841e58065038e108c70a848e80cb0f2c1ea88a91ac2026c27e851d00ca1b84371860307ba209c43243dd86ee026c072854480cb22a404d845f097207141ee806501cb156c0b540659152039403249d5860e1baa4e2ce4b005e03c46b848a99ac2219e27e8501131112f60b6869b065d12de25e84b6896715b473944818dc21204210448f818e072c27d86ed091e0dd41c1809b09fa219c349855b0be62282247c48f09661092433c865088e20aa072c0e51431209e27d80e50dda12bc50c40e587ee039228ec5d9070610aa1c6c38d13fd01962158385070634141e5837709f622a427e8013104e219428e806508c90f9e1f38a9907ca29d2413c86510ce36f4228882691531a4c3768d050c960f542a243e787ce0fe452d44858a6a14e41c185468137358425b88a90136293423243d187a23a8204dc9d50136117c242454793a6109421583d5039612362468544896f12dc5348393150912de1cd83a714ad12164ea8547079612f428084fd096d026e4ea848501360f2c2a3c547097b12f4454c56d02d512f6739846588ca29a41d589f088cb0ed41d389e6813712144ea809b115212f40e384651a0922a64ea84b50a0213f424286e31a0a031c4548447148521b60e281cb138a12f2242c9d513f2121437386e3083e3924245448593aa291c0e58d05090a12bc239448582d627e45238485070613ec376870701361c2c2c7486b90da21aa523c16b13f20e0c04d848b0c8e1652210c1c7084212f24fcc489090e072c373842a939713fc27e89dd0a06272c2e88e3d11ca128c55b49c79dbe15120b5c16b138d27566b0898e938f2adc1d38a70931f13fc27e898e90db0e9c787486b94d229d41da840113ce00cc4fc44b7884a32f42e888a908a2275225ac4b5096e1b8c70644658a0213f44358503138e13fc4e8886d0dc617444e989d508ca111425a8a4389b626ea320c64108491a4e34986970a89286653683f9158527fe544839314e117fe063842a8a8f140c28084fd1376271c222844713aa286445443dd8dce107c247438d873a0ecc542416b87660ea453440fd88420e32072c3fd14e9026e04d85fe8157) (ReplayFast.packedGroup 6 0x18cc4174683804612ec00d801307ce1214031884b00ce07b40f481ff108e20bc132805915d112ee0f681eb06562b84426424183ae12ec18782408c67126c09781d700b21eaa123c0231086121441e424389422b0417986630fa5008e6b080228483019c0f481eb03fe016457340b180ca28c2011c24310b2008c27e883703aa07b40f5832b15c221340ad806706ba20ac187831307ce20bc43086f7094202c41738303109618ec33184bb04821f7a058c32b03da18ca011c01510b220dc0ea832b0a8614c429f81e90a72008c123868317ee1b3427880b1109e271c5ae8bfb07ea2fc2366c4dd06551a0e19584bf098a276442b424780ce091c0f681e90a8e214c12f885d0df226ec41c882f10c2085c10c821b1031008e42c883703aa07b40f5832b15c221341218067045a008c122c067048a091e341884a848b07b40f4854710a626ec41c882f10c2085c10c821b0dee2062011c013004202a4412883703da0cac34f802303d22f745ae809517f615546e18281051a2772055c0ab00cd090e195806703da07a4122825f10b220e441280bb0e5a1dbc12382430d9a16fc0ff884b0a8e26ec2208853105e21842bd8ab88e5b20e412f88251366019c05d883703aa1cb422780dc848b091441c49d98d1e35b2122c1ed03d60cac5708067047a07a4130885d03c6171c6c4824510562f5c43481ff10950916173806707ce0c0c4178861048a212a414c28f0bf63962122c1ff025a18ec12246338c660ae2411c065149d208664483ed18ed1a0e0ff88388657019c0f6802303d207ac009882104be2764195883910c607fc378882906ee0cb441b868313b6208c423833d021e27760938ba09053276441088630de2019c195883903fe097c0f681e9109a1a1c4ed8829108e09945ee49db80ce20e40ff85c706ba07a41f383f710c220bc2c2863b11d2287c70b432b93b60cac42549db9096019c4ec85c706ba07b40f485471072218c417884d10a61bc434385011376218431c87df100a161417d8f00937707b40f489ba90d314c40f4853903d62f5c10d8217182a21a460649d99042275612f885c865707b40f481eb065a0cac3708d4493a307041b549cb83be37da4ddc30705bd26ce02c88238a8614c429f85391c0520864d9882100ba20e2410c821104526ce4d9885910c61bcc03385430a6214fc29c88250176076c22780dd0e561f541ff8e029367019c11e8d5d04c121a61838590908b08f469c43e783da0c241f3482b908e213419b88369053211c43183391099019e41c884504ba019a220c6fd0be50f9e31782b880cf21144dd885d088220a41f3806710560fdc18483070036004c03181ed104a2134423884b105e099402c8b089057006c0f4801300c6146a414c9bb10ba11041af80668883358442289b3088220a441544419ac221144d98453088221a2033c01b03d2004c0338aee905310f441449bb84b62112410c05d00be20821f3c1ed03d60cac19681c70dc60f9a4d9c0d10bba0f9a4d8cc91051e30c20a7c1d700b2053a4d7c25f0b210dd65fe8219166105b60b6837483cb07946e44873860636ca197c6e10db60d1c439832e8cc718ec09687370ef620140a98c990cc622b60848e3484df0824291826e914f0cbc19585a90fd116ce78085b31a791a6e0ce80831bb11a6645385cb8d36172c1d38395167d056600a86950d32056234dc5cb16660e6c59a45cb87460ed41d78c9286eb07b40f5869b066500561ba8014885b1be445641318b9604c205ac0b5085919e637d867893571b8c36049a989e21c7239ec64905c505fe38d873d02fd263e3798512928f0d24375490d94a62e2c65283f516fd236e2c482f1150522b60ec8a9690eb1bdc4f248679b462e221bbc34906ed215617a82fb12d120d60ec8e9c90631c2c6d946ad8676366a297c6ad0fa11276173887086f30ba471d437586ea21541bc849510610de66b0852e86eb0dd41bc84890382386436d85bd093920ce1d98c96893b219c24e849f094621d224ec8671066127441a48518c9219ea0e4c1c90dd90b7e32482de86ef059c195401d872e0e4c1d48cc2802b22b400e801506ee019c073841311b62142485c5591c9d242614e829b17a5236e66588db193a0fd45bb48db87da236a472c0270aaa355c0fb48db880e2e0a456c375114d22ae10c8c0891531b8436c867a894b1bec76b407b894a01ea2b3c5671d9d216e37086be8e5f076c06d4541817613b60ed8cf70a29136627684d88a7b1bd405e84410b8a16143974537825e12546f3452f8a8214bc29e853710b521ce0df836a90e3077c1a98d8890df0c246b7486d812a0612435c49d1a85219e3238e188d670cec35941cd860e192417082df039a04dc77386ec90cb192416f8d9f1ce1209e0ef8ec8901f11242d88d84900f0f8c46e480398d60a4c64547e5853a13623e0c933093e22ca3ddc49f11791e060ea84c51b310eee24e8589077515d62ba86471ce50f4e26d83d28efb128409682f319991dde19e877c8ebb0a641498c8e8e8f19247224713833a373a231c64708c51c3637386dd0cfd108e38384228d5f2b2c4644693826a122a330c7011c4119060cd8e5c8c4b0c3c74882328c0b126c0978d551a7915c62e885708c07191c245460184422c9a2d5c44d1a6a1f4c3cf85aa8bc705ac77f45bb8b0e1be4226849f18c1)) (q (ReplayFast.packedGroup 6 0x3452284c39f0ec903de1cf80f681f30e7c07c4505873e1bb20e7c39f039d0d561aa8cbe87430e7c2d28040873f0e7c28289f4873f0e84284839f0a1629dc1c983a7150d212e1fc88dc908f1d6c74b418f8c0e063a1d0caa3108e212c1d089f4908f0e54284409782ee025a284c50914d51da66a5802b1cd514262858509073e3af43b448398a6a14b42c94825861219ea151c59f05450e7e423839f104a27d21cfc839073e2a1a423c84d13d20e54423478182ba1e02429c52d0b21213e12e8d86909b0ee41d183b513ea212e41c8a80820b23240828970908f0e844fa883913d60ebc52c423b803e08ea421c00d1c151906155864090830b0c07a483f806a049a41ec56f0b251da63b48a589073142428580e48ed30e6c531439f873e298c1cc89ee87430ecc1d083b913de1da4540482595460edc1ce88248a0b141441c83b1075a209641289f290731414284850b14d629641dc8ebd13d120b64168962873f0e4c1cf89e8905b2594261896a9057155c1478ee2904f1d6c0fd48258ed22a1a410c123104d207e49e84c3127106ee26081ba901f1b9c36e85d90baa065c33d450f8de628ca197ca2708621efc3e7850e85c30c0c1978ea305c21b644e8462d86123baa310c0331b5d065e316862100cd01b60cb806c8c3717ec2a886a70b3e186c3fc8cfd0ee61892320c0fb0c8114e629c813509111f962068a8c89c31a3c27047dd8c8e19ea3c8c6f90bd5192e611828d1769190e0e984d110d9006e00d883e8c6b006c41c405180a2228a2f1c6270df61af22ebc7011d8d02660fe8d8b0ade0262283c1df0e020d4c0b4850709ca36722e6c0cf0049151627886c48a87117c71184dd1a1914fe0ae81d5095514e62438a130c9609ea298cb53196a0eac66943f78d1e1afa1bbc68509861f743e7898e847f132c40740a789e605a411f83cb014e104200ac0150bc505ae00a816a8137005404d4165802a0592064c01501910cce00a879085bb00543214265802a274a116c0151b61058e00a816283e300542eb4189802a38020b6c0150b9902ce00a8d648157005405940a9802a33ca012c0150049019e00a854480c71b944b44041802a34542d4816a804300bc414401b8042008c00d81e900260104033882506be20bc03182ef0311019e02085430a6214fc29c806705de380a033c02102da02a4426804100ce008c1b2835106be097c431885d01561a1c2e386f103e2214c100c6470c5e19ea0b6c041108e0ba4010802303da07a40f5835f17b60a34132828f173e21345f7816d06ee0d2c42b883710c611c42648bea808300840f6801b03d2004c4258041108e0ccc16f882f05ea02ac12f882500c6062602c8aea81572184010802303d221741fb858506be2fb2054c34700450086010806703fe01062988539008207a477c833315e501062ca884b03da07a418282de8043008403381ff03da006c0f480131096211c2a3885306660b7c417886110aa126c020825f00c62fa2020c06703fe212c16e884d03d207b416f8861105e151c429881f040207ac42e83f70b0a1bd46088c2716d216cc11680710081008603381ff0046212c410835f0046211c0f481ed0a86006c298802100260b7c41787e500c620940548a8b00b202ac31a81889043008c0f481ed00ce07fc425802100260ccc16f87e5069e02a23f2c53103d214e407389af15e50b76033823d03da07a429c81eb05b90cce1af802285bb0b7473881c50dc20cca3efc0e7082d1eae3238eb68edf19446db424783aa091a396c63b11b51c4619a87e4839b1c1c0e643ff83b20ffa2ddc1d90b751af634786bc8263124409846ff80561f322d0c54f0b4101960328a068d9b0194530468380ca27b2319c065154912ee0328a2a88cf01944fe441d80ca2aa21f3c06515210cae0328a9e86230194555426980ca29fa133c0651541091e379841c848b07546e2423f89b6119a115c9490bfd060e19e818283e3140437f41ef889e28f20f0c1d11991041617c8b6e81570d4c011c015065607bc011825f104a13bc42c8105109e112c37e80ab0a8614c429f85391a5a271c410832b004607bc277885904be20940ed80ab03d209145f8410583de041441281e1089e07bc082882503c2076c05581e9048a2fca0f7c1ef10ba12ec055806703da07a40f5883903fe2f5c5ee831504ca211c1f389db0dea21820f7c85d0656008c43882e70e0212ec055806703da07a44258547090a21cc1fb823f045a08ac41c881f10a6218441788470dea16145fc8c330b660804020c1f103de09a41338040847f212c0f681e90a8e02ac0f58869048e20b4420849b182504160118a3b065502ae055823f109d02ae011832b020a13bc42c80ab0892275211fc023065628ec05541058156008c1958a3b109e18cc0f681eb06562b8442680ab01aa008c033835d004207a4277885909fa1be40828311061e2f7c620823f0aaa13ec5b08d47161200f438881d9147e0ffc42987db0a8e0d6c4254105909e14fc01180ab03ba0cac08281eb03d22f640108d4715fa086441c463393aa02aa082c4f507c606a467281048483031c68241e18046078442c40ab904a20e4011832b01561bf4696887109761a0c319886110ae13fc0b0806701760d7400d801300c60904417463380ce02ec173835d03da07a44308857109613fc0b0854710a6) (q (ReplayFast.packedGroup 6 0x156c24c849f05d6250449b81f18c3e118c1ee8d2b17ce082c0f88ed30a62164a468c7070cfd19f633e88d1134227ac54cc55d12f22b5c5f449eb8cfa1dba4d0c8b51636237e2a4892304be19a42cb8c6e90ff21fc49988b3089e016c5a348d7889a23562e38dea91a319f417b4855889e2d1a2d3c29916a90bde2d3885511960bdc45e467d95322a4458d867d1152234412f854891a315744f585928923124446f88d08923126417789a085d30bd417488d50922235a54cc8a90c9a2a5e383885d151a2a5654a82f505d222fa54ac8b105d6244a548c82913112a3645e891105de2562375c70b0dd52a2e626829d18e52a2607f827c950f1c1c3754a859c8e06b425e4a8383c61c1c1b549df93be12bc75d43fb87f631f2540c5db0851202e77b83a718511006616828d17790bb614e8eca84e3202c1768271197210045bc47698ed2338253fcba304362f324c6c29d051230ea062c3fb018925ce3a18428894f05742534437932610dc4c248c5953a0bbc4b944a38946263446544a3892e128c46241039d7203fe08180ff039d24d64b485891269169e4918ab51161168e2d185a70dda107a506c5a314190556087815494e33ba42ff43ef995a0fbc66348298e0e1f7227dca71105213ea538c03114e113ee5ad84fb17c10fbe1f78b9094eb14cc295859294e300ac0178b5894db1b8436c867690a714d4429426584ca10aa357c6af133129ae535829b05122eb2535cc33051a2f0230dc96512c2125445e41598e06056204bc29b012d14fe262853e85170a2c30d4165804605924ecc49f13b10eee22783ba8d2f075468743d18d2e0f424d7c701135d1a6e206869a88c704d423146f58dea3632534c64f19c5299e14d829d177110862108cb517320fec6694a0194023932532c41307c2136c20b4a6382b6387a108c533002e0842530cc5516360e6462e4a5b893e017c58d4a5998aa31741c98c6287370e6c629839518b528165028bbf051a30ba52bc63102d9279e1fa89e694630ccc518452f8de614bc28a41b38366141252ac3330dd9091e19d824687b72fcc10c8b268117022c1ed404f809e08424b7c6a7169d028e04f80a300490c764ca88c712de265c18e895290b307fc4ac482f90b2127c4174a4d8f7625924c4ca4d1312231a529c60f1be9262652684991311293e0738b1e92db25b40a948ab9de208944554a4d8922127c4624a479bb61afa2b8c5710be5290e110821715d928fe1fc840116d928f63d78413122d27d66ac8b1092f331bc1128b1a8edf1dbc76a8e3291db1e8c0fd439b874e0e6c62847ff8442085c57847a18ffe1e82419c099041d1e863d0816c871f15e42b68dff071d0f9638185ef0cde05621cbc8c112f212544bd40ed813e028c07642e589960e5a076c0a9004a073c08182e4818b0f945c340c3814a07747688dcd01da031406143919b9a356c1c844d18eca27d21cbc4d111d900761cb8833003a32541ce8cb290673bd41cd883294770e9c6944a3797ca086c62b45d38ba63ba2519c6db1d55040607b810108ed24c649883ab076a3062498cafb074e2bfa497c4a11db524ae1108b4c924f28cc5334131926224ac4938933026224ba519c3f518e928c637e86be94030a5c14c8bce87470ebc1d18a009457072c6824163863609e429d88d28187030c0b1464d8dce1b7433d45318a0a1424326411f823e0092240c53109022cec1d38b4c89030ebc1da8cae86430c842404a2798a6196465843238b520c8a512c0ff13d904f600b813c872301441c84323864608da49ec7071279287e028838e9433013c10646b98dc20c7c17246b78d6e1ae233cc649060a19e2508c6fb10b91a562678d628a7306b429c464d8d2a019a0d9c1b30c9a019a197c4cb065d1ae635c8504941b169c2824a0b96e60ffa09ec01f0279281e3048ce886430c840e749ff93fa1b8433c48a78102229c11a49fd8c5227e637d86be8387071c0e181a693ef06640c881ce93eb04f40e749f1989e0a845d842dd93e2322a059c2dd016527ce07d802481d303a407081ce85c73b4c13c813305c5163e4fa89f28ad703fc09e42e38e7a0b8c2b5858e8d531aac3548cde93eb3a0c21d898293e737a444941878b3a061a44dc89b113927c61508bbc93df2efc1508c8e93db182413d49eb8e0e215a4f4c5ef0ad11cb6396888486e316741b885510bf2353c6a4415982b214124f3c0730ed1277e5c785ed13f5192e325829705062ea24dbc25f0b2d24fe383867a9103220421d844f127d0526629814917890e5e4db83968e5b2594396895893bb08b407649db8efa0e9469049d983b2017c2d543bb8dee076c02e83ba85c309d41a382e087a3117c1e849d588be136c72349d386362e3a4e8c5591a65210612584ae850f0a1c420404f809e012c0e749c781d6073a1f5c18b039d01ee1f5807a936700d443449af8d220d2c36049498112073a49ec6491b2d236e343833b0799228e05e85c51701068e0ef81670692068a1cfc55503e901461cf80508c430e7c3104041873e0102436c39f1e0d21a61cf8d0a89030e7c24040df873e037a431c39f13ed19161cf864490c30e7c6d7485d873e3a92062c39f0189215e1cf8a108d030e7c3404609873e1822426c39f1c5504061cf810083130e7c0c44765873e34da346c39f0d191bb61cf8d5e81670e7c059450b873e) (ReplayFast.packedGroup 6 0x1c3638f82d309790fee51f83fb16e114e6509853887df1874674819487d3263438640d380fa034a062c0c507dd0b9617288ef099a252a062c0c507d1082e105822104462d2a04dcdd70135029e31a80a68cc70d243d246618696198212bc5a504ad07b60f689f284070bcc33141dd8522080a076c1dd01d90dde27f837690af127c505484b8dee276a423c5c10b86149a3f5c7eb1526308241ec96b11e6133c4b2447b801e11ea159c2b31cb91ba607d8a930dd209da419c095122d08ee11d8504905f25cc06848039106187212bc25713851fae3f58a6713e11ffe0168a7281f303e414c880281f303e440147eb852e0a4c14c8bc28fc3289c65647c181fe09da0cac90913dd06360ca818d0ec91b46368889f089e26b2368c451089a227232bce6f03e9026e31a8e8d0135185659e828f160914f60c9853c8803100414d828917510ece3688d8482cb077c0b2424383b2090a194c6570c29096612c83b306520eb41dc8b3486530ecc65683af1695072616882d3065207240e7421b84360a745ab82191815086e14e822504362bd23d5c21b15a117362e387e08197032c2e647a38dba26aa35fc6bf165919f633e8ebe87670ed41d383b316711e465ff821916691d762ab8e6f03f50fa665083e916f50db61b68373194d1c36615828f18fd1ba63058e288653073c1948a888d7f0a2414e8b0d044a31220d9c6db03651a76348886c8c5718ac4d8438d86ba0e32349c09501b119fe23b81ad09b119f614e8ec08c570a741448c468c3b187414e828918891876647828f185d06ce37086e703650bb67078b9301a10b7617682dc864f36a44f684d8847716a4193823b01bd185e37e8a46815702ac35f45b9956216e22efc0851291111e2218447112516de07d886285e30bc454745a787262b6a287c12d0a1d09ee193827a8b37240443d843f11f50566381863502b2218a2c9c19d1bb1162e48f844f10f915de2e88a7887bf167c7454087810e0f7a2a9c97b12ee10fc445453d823a062c02880248a63188c31880668a4309fc3068692894b1e8c0fb44918b0e26621d8c921124a16c448b43a992fa0ec44bb427b8b521a72027c099009d01ee6b0807a846f03fc13d41398272308a100c75d1515065e3858d1c808307ac02041258c9a156c2b440e58a0a215c2ef407b80f603943748125032e039403d8201123e22c4490892309fa1be4284858307fe31bc5a887cf153a15241708eeb04b62454492890f07ba171c733891a840304940728236832f01ec07286e9024a097c072825d046e152448f88b110fa35fc491890f089e2b0405d8d4c824b039403d86e90edd039610081970af603946318b470a92088448f88b11242076469a87d50fe21e442e3825b121d03960cb8597040218d4072807b094a04942b6850909220ea2284c91f089a2482252c20100f60a042a48b5310962cda0cbc20100f6097c2a48b530502097c2a48b47166e0fe42a985e104ba065c42387ea832f34fc6a48aff095e2d12072c4a504be29d42cb807b0d3215b40728197105112962a4858f168d1246383825b1506361c3248e71055a19ea067c42b019e374a100c20100f618bc54842018b2e01ec2f882010edd0bc646288cb05e222fa100c20113110ea63ff8be885d3066c05740d18bba034212cc8e304b22d441d48b3684b30edc1d58cb2846f25e411182e881a3034412c4211849612341708237042208d2246c24b09191226507824b1495121e4fe86e109490fc607f827e876301640eb853c8107020c20743a184322f8a171c61d0a42185a092c80f0bfd047e092811e85bf097445d420b98ce089458b41f184ba15e207cc29d1895038607080f882db02040b5c24f1d6504e61478c6a80f7082c03d8911123e22c424f8139152a1c1c21186490cf60b8c49b41399162127c58d854904be2c6c09c8c6f0762315209cc55d0b2615b4530407b80f6293445e896514b60b7c17788a90c9a1c1c42e895880f701ec09c825f0a922c6c16f85a6827301ec09c82df152a1c1c42841398aba25e441e8be880f701ec4c4882f0c8e07c43818eb70cf6156c2c5861f08d605ac09c816d0c06283451541f19312191c03d893f0c5611ac0f8838919462bca174c22116a101ee03d820b8ede0bdc58d8a9911bd07c668f8b93090e12242bb8cf080f707c403d8eef13121eac53782e90b0e082c58f42e99192127c4c9407b83e219f4338866b05d2178412f858b0c6a152458d8b1d131229340b584630b3614241d08a0d1da62c8457b8b15160215541f8828d0b6e2b543f1846f1a022c4403d8b1885d319f42ad81f10b2615bc2b682e917d227d41d7839516250ba648f88b11242113424f8c6284170ed463341f18cfa082c0f882df85be15241118b510f82259442a888483e319f4105863505d2156c338866b131229340f88a9485d30ba438384230cfe191c24842e98e0e108c33f864705d10b7e12f870d0e0e14c42ad866b0ad2141416f8a4c8e1b1ffc110822316a2156c41e453195e635f4383842304b620ca105c70d041621fc298870d041619f449bc5490f8319c42ad89e905260a5c141850b0c8a2ca456f8b0b063e28e2386c9110cfa14c4171c25f0ab619c433585690a0a0b7e2ad825f0b2615bc41c8a9515060b7c18f82e2841719f410585318e1a35f454b420b8c6a1f04458866b0ce2))))) (q (q (q (ReplayFast.packedGroup 6 0x39c3104125915e08344818d611202049447585bb0659049643d805b1ac2240409289070de60834481844d07fe1f543f8872b0fa61e7c24f88eb0b0e37e42f381ef077a1d4c05b85b10ffd08366b08901024a241c379826507fe1f54395825f10f6016c0ec825d070904966b0890103b223ac106805f024a097c43d82ed120a1bdc17d8ac115660e5e3ea81b91b750bb609286fd05da20dc313839711fa191c77f83330a090e5e41b82ed024a3584480839b041a23ac31383d911ea0e5c0ec83910e6a1cdc3bc87d30a2212fc4d788f71d5a23cc18483510bae0ccc4ff43d994220ccc49e4397824a23ac176883705ea0bbc47988f50cf20ccc508412591d63584480820d073607644818d350fa61cdc1bf88f5024a24141838746824b358448081d911d60e6c1068d350fa61cdc1bf88f513b20df40928a1311f9049647582fb1ac2240437b839b03b20e5c53e8a510b0a0164092439b9ac2127c48043979ac208344804391825e12647764389860e0f721c2ccef11e10bb64578d6112020e24481838510f6127c17643899202097c2e8838910f623ec05e81db0b7e127c02d87151a261bdc37987290e56241448387a90faa189c736841b0a2223e405783f300d62b321c4c25f0ba2166a1c2c8eb04be240c37c85bf121a0ffc2c387f4865b096c47842ed8df216fc2298efb0f9e1f543d4872b0fe217ac17688f10bba23ec38a83a511fd0bb622981d9017637b2106c20d12190996480820d84be113c43d41a98e1615c209ac05500f50496481825f10f5047e22a8d1e823b1bdc379899c814712840ec886702a50146009825f023e006c2cb830900a2210c093846311c5014608f801b06be008c0f1811d024a028c0c580510d31049608f811d00360d7c011801303c6277208fc01304b2040603480490039004e009825b02120b9c12f88b11242243c2e38d61123e127c0ec810110d604b4491830712250406226842c81d708e42824013823e00d401b81e300260e4401a825b023e15e408040138026003c00681250c8e193c0754125806a096c08f85790026003c006825f024a165c07588ab1a3e1dbc23681e6824b00d401b811f06d200340f181250c0604d46ad8eb08313127c466413588de19da092c037006a3b4208fc037006a3b441af825b04be047c2cb883906120c1c3398e131ac226241f7808a823f00d4009800f001a047c0758a1309462eaa08fc03504b600341838e13041a04064558d61131103ae08f830a8117097c196401b84be038c075801b14ee12cc1c28ca30b2e20e43da80690ab600d4045835f06120c1c12d86568117006c259825f0b2e328c2ad8828803703ac071825f024a022c4db8e3f0202006c09a8a13060e20e41cb8c630aba0bb209ac125020203ac4db83d907f606a41cd8281024a040400d80eb136e38fc071825f1c2604d429c81c50712156c30f8265158a26d40c4864a871326dc41481a987360a044db80eb01c6039c1af867307fa0e247098539038a13644d9846d03510ff64db83d9024a040407583fb9c7e0e5a1ecc39b050226dc04580eb01c629641af8673032a187407b89b30a721f0474c884c8737049408080eb136e38fc045825f0736268c49689a5119e267c0968efc87370f641af81250202006c07589b71c7e022c07183fb04be26d41cd8c6287b326dc1ec830915050fee407842a87b30404092895c820303ac4db808b024a038c073825f16c609c43d7835f0ce60c2418385a311ce1d940e7856b02020ff433e829d07f5040604580e716c626dc184830701d609c409287af04be168c473876501c6073c2b5825b1af219cc1fe84211c7e194430d8101071211b427d4101929e2164488408b84b63584045812501cb097c4be88c1122e25442dd897a8117049407180e704e21ebc045825b136e0394215855b04be15a2072c6710cd6097c1ec8a0d01c9022e12f859701ce1ebc13882e7024a03ac071864d0bfe022c38382e70202193445487dd10ba1342092c0e708261f7c092825f12811f7e26d87de92832b1453a83e082df0d7c438412581c610ac70780eb04be165c41c85690ab605bc01a812506120d7c6b083070caf08dc26c832d917a24444a789670b7625920b7c06901c610ac075876501ce105c12f8839139a165c3718a15084e383c279816f024a0c241af83071bfa08dc196412581c610ac12f81250b2d0b5e2ab865685230d24542427380d601ea107c29104e5074e16b820e8303074c04a8180927f2e4c50c81c51c25090e48989231162090c48f425585ae095249bc6f7126d08e62d48238926f1be44cc49278da6333a34ec6fb1c861a744fc490d889a240a222c445121912c65c884b119b911162218445132524364bd844d12f902261688089039d15ae29c856a84f7182413d85049213158c10446158aaa370462c43a38c3a0e8c30a44b193ce331a176c265136907a654082ec80a707a40298024811302241928eaf151103fe07f84b084ab0954282439987322f22477c6911351238e12c8e5f0d31237e3138544913f0d7c03d489d969e0a3c58446159e0a185444f828f072a3312334cbcd00e2025a258c2371d0227b2248c89d0cd21242045c4b101150e462b68390918b231414e890c918b249c52e489f960e0a3c5a1489d8cd2248a43fc0f114891e9649284cf123d1c7e4fd89df171d) (ReplayFast.packedGroup 6 0x13fc27e803108ae0cac1158d410f2a34041e283e7081a12b46b089bc8457115c19583e304561024294868284570fb41f38e750a660f8c2568ced0456031c76c826713ee0ebc201868288af00c427f84570a9e16ec032828f053a02c4320882288130ebc133440387c60fb41f380e701350dee188841d0c661b3420184d306931f1c3cc89d0805b0c4420e802d0c660dec19584090f961f1c3e4875b0fce1ff46a586ff10220d2414088230976274c058402d86221074366802d0aa2101c6a0879d0eb60dec19587d908da01921bdc6cd005a101c1bd44098812134a202c4670c66101436641178aae045a1e2c3ed078909be161828304dd107e26f8a0887cb2a6c4b343498d4a20aa0b3c1670692069a1d4c4bf03cd055e02d81d70fa61f5439b872b02ae06e4044415580be0bd40aa4317866e298a13dc28d1389095e2aa8dc103ed05fe0ad83168287050c0a2817e849f2d9410b8223180908ee460897f0752222a044c1d71bd9021607d82a709a2022433a8085013208ec37685b704ae0b4435c4085811216941278ddf0109095e33a82a70dda16dc34882a701f6134450385b70e1a09ea044c2a701f613441b3808906d21732044c2d10112177c6d0824d04ae17c420f41598bde0562042c675054e07ac042830706ce17ac3e083e504c117366748a070bde214a2d3c86b0b061134493451f8c8e388a0fac73b12d907ce3c5878f19fa1d5c0fa81f30a3e000411944e7853600bc3c6436588e232aa067c5d11c1e033a1b1cbbb177a0e9c5df40eb874a39a204cca0f0496005c04c80ea8647330444a41c584a6374a027c24b06460d8c1b281c5009d12c617c8c3689470d742e6425784ae03aa246c219121510e632d82e2822303c408844338ab200c40fb87590f361d4a217c01b16ca28ec51b44258af229c220ac493171100ee01d80750e1d0e6666a8c1b187a334c1458c8286df2ca45aa86a716a5095665a86a7196d08e65ba817718ed07a61b38d5b001d06be0d783ab073106be2d38adc81ff1d0c25e85da81c733f43b985fb0c49025e1b785610829007e0f48260801f007c0d7835f04b6097c06a8425001e0a041848303092217fc6438cdd00be15545a580e71ca612c45c884af183a01c425b8097187e0a9c53f400f884a007c0d7835f06d2096c0f1825f001e0c1c6b0808b0472038c02880ff080108e628d8579127e26245d5400f884a007c0d7835f00460da412d81e304be12441858c8719ba15540078c1d0472146c5a582cf00be30fc14488bc84730d7c643836901aa039c2f586691721003e007816b04720954282864f0946300a212c25f084a0da42198985085e139c4be443384be10941b484e70871007e1b4825f1b7a109400f425584be003c246823904a9007e12d825f0b2e0c243da86730c12022a007c00f003e2b1404089dc84870c241818242835f0da412d825f121e246449081af1ac2247c45881d90df21714173849f10d60ffc5b589230f9e0c1c3d4891319020e946a941af84be248448c81af0866139c48b45ff8bfe232a304c35f00a20b72301c62713f117fe12f88b11192230c45d88bf0dea1fbc3b587790d1517ae02884fa846f08dc26c45dd8ede191c4c4409f813e062c05480e88bb3194417145bf8fda204a2ddc555104e1eda2d1c2ad1da5166e14b82211cc115c632d86188ad70b0410a454f945a346a08bc7570fda1d6401782a10bf2045c1e3437386e63a1a039c55500e507160e381c489a31b9c26843eb83260faa193c281064d152e140867e8a7b00dc29e43778de60dda194c54b065102ae01180aa89c7030c071843719d61b8c271436189520d8471c434d8d2213d41a6871c891f06dc24744c980b2384471644a5824a20cc43e443784be109668c8436870f12945e543838a9e156465641a9885217642128383070e09042b681a904c1070e27981c2830f2f4c5e383af075a15aa039c3f500e631640c3859d07ea0e1426486148ad72b942a98bd48ad31bb403d4553803601aa21ec283087914a673d8e7d008601144fb44c792f6113c445443b913610ec22789a6886b1bc41a043c3805a0f0a218c553086a224c218888c886b10d4225898286430c844a584c712750c86260881e810b021412b82390dd907160e283208a1f1c0427dc1e306d5072630481c889cb00ac74242f784be24820e9c96912ca0bdc4b040998dc21b6c04c81d289a31b6c16989ec89731c1c1838850813b15540158293013a1d540fd44a58536320a23fc177024910fe173807a83f3155c0138299044207e221ecc4318760e9c622442d86ce073a159c35f0575038607082b28593038c4e3409d80e21d9c3918d3b1b02027419d82c8884f00cc03f8aa70f26218220dc95912d62594442850f11790ff65f3857909710fee56084a11cb50fce36d885a87bb097c13943bd8aaa12921c2c02b1cf228a2196c4e50d1e1c041a986c085ef22f425081d90dee18e4097832d12ce0bdc1c2847f14a20e9453e438588a6112421e888512ba257c1c2839b8b0a24421c2c0c70c7212840ec86f7103216cc333805506fa202438c84270fae04944f2896285ef194417b432d8ca20bdc196825f110a22f425086f714a20164488432d84be2214286843f12be259445e86f7032e097c442857b15722442176c01310d107260e4823684cb14b429489ce841b)) (q (ReplayFast.packedGroup 6 0x2a433e853901da220c098ccd5053a320a076c485052902a60cd8023006e064c0ce8df3014208b406480cb009601f429e81230396062c10687130152121470985cb1d1204c2054c30b12d2284c3728321168d028616d81930316048c389819b004600dc0e7813d061604ec05482d505b204dc16880ed014202041ca867d00c60e6214ac0850dd104f60cd84850326062c0e782db041a06742398295027a120c34c42958336064c0c5820d00460a5216dc1930316083409182db039e0b74339825885bb0c2c09d813711c50b6e0c9818b041a066c011807d052b14f434c42858926327c56784148313008c0c44015866e00520b1c3f502c505062c28140849b039c692424580620caa100c3ef040109064dd83d8846f0a043f541ed81ce109a0f4c9ed05b60c7a0d8c00f00d506a61f882bc8347025444241899c86188c52b41398d1e13742eb41358c8e150a082c861113d03de07380ae808700cc0da85e5008603da072cbff0ace324a053c5a50b521bb204fc5ef0089022e0d8813880ff00c40158b74802f097c213889e801b005c006879301ce01fc3b240898de6022424f8183024a022c06380c503b21434140887d014e0c1c44b86110b4e162433283fb112a2024221858f0fae027a053c5490de6031443e850d014e2f9c0fe80e5016222541ff85870ec21f4a072c70b04ba251c1fe40a78a9221f437981d9093e14344478391025e14dc39b8d17088602c42c787d3013f027c05381350a25031e24f80c68117127c044808b018f003c020408b893e02240c181250de603140ec850d110e031c221844d013e022c448887d09860dfc6d1898e818f02242a48de481130bac17a891305f20bd404480c703b2127c491887d121e097c490844d0b8e2dac2bd8422818f096c43e408985ea1bcc24f805b089e205c0f782450f9e1f5404781250f0a1cac04481b70372215c0848285052a068c7208914818b127c2278157102d022e31a84e30116225204fc97d04be222a045c0a70b1d01464c98999020a259a00ac15b1c39003e6b0825f00a2165c00a81ed001e031c12d82e70ede0294045809f0189022e1738051014a1dbc12f8597002a07b400780c706be096c0458303018b0934455408b8ede097c24881ed0616022c53582cf1155029612f891f1162248c49081d90b4d014600a81ed001e031c12d835f03c6097c1838309049a1ed4045805101ca029448f88b11242127c2268386814b097c0628445014a04944558b2d0bba0cf43dc818881cb20e43398236818b146c33982dc802b03943da81e901ca0c2418380c50aa6273400780c706be008c12d836903c6022c0288327035219b44c48a0d0a3a00520d4c309060e01445028103064d039600780c704b607a45628dfd0aa60d7c12f84911ac21dbc072830300a2022c646829b17a103963b7825f092203541858281183e2e5c6688071088a0f8c3b440c583d2154c007825b06d20d7c12f8241197a06a42ea8e73078a12440628d61082603921e2c02300290bb612f891f1162243c49081d911ad09362bc85730855027e181835f0046078c009809f05d907b6073806a81ef008c6c880810316064c0f68025114e093407b43a18aae0a6432d8e5703f109961328b2a8727290c1d08b0e8083010462a413589862242020cc631476315409a8b1b0036318c2ae8041194609847078d61114901060188d2718e2318c2f083930bde17c4020439387be303a020c135163615741c98c5d0ada12cc2ca80410fb90e56218857711410e362a9807a870b293c5b4437b83b2125c37b85170fa61ef469e87370c7237441d28cce864321e478540d3864224e40698944863f141418f8862830f0a6c14e818683630a6421e416799121a9464241638aaa0e12089c7710225050e69f8845142d04ce5da8bb3074e2eda074c1df02cd01b618d88d30102058c29d814304fa06c45448011026603a403641ff83fe200436982cc86b733643538cda86ab18d451840d38996250a025c04b01a50d261818a68831306244cb4065912e221c03288928657009c56c4323969e1a945a64311850611941cf41b5810238920a0c45303b61bdc02c84a105f62dac7168a410daa06e40da8140846b0ab435d834b08e9050e1268234805b00b40a14291805a128a134c02d071906f601681bc84cf00b4681422b805a0d6a0d9c02d1ca1063e016874a82fb00b438d4179805a1d22089c02d0dad033634880cc81630c8c22784511325025604a812480cf0f440d940658dee21dc250865103b20b0409682f30c7601943e98b89097e019c44c80b1024a1314448868f0bae221408781531bc21cd43078779135e2b4c64c40b190e20d541854067971212fc16086970986049444881691042221414881131111019631d82f3025a1bdc25087370ef6201466682cd043a21f2022c55b0c8a019a016c267005a1a0c1d786cc805b011402489b90059011613486cd072a099a016c02d02f20194238841d0d9a18cc202817900ca119c01687530f321f1c0228823016211bc19540b18d9a119c3a987950f6200b427f850108b2117407780b10b46063c1868d31097505e6016817d065611ac23386cd09fe13f4202863302f20d2426a417d88ce1b346fd87b30f321d4c20e404589fe13f40be86ab09ad010e022804307d500b6366837b062210742a8802d08ce) (q (ReplayFast.packedGroup 6 0x494009898b119235844c9849503b204bc08780150e6e035c0a940159332031c09283371192043c09386c9020a266c6b089930e821e1c36f801502fe26444b882630d1e0732093c1051336266406381250e0e004c4c588c91ac2264c24a812712ce189c09984c509c2264209ac8c90026262c24a8155124104ce0ec8513101a0c5a093c999020a266c08fc35111bd04164cc80c7024a004c4c588c91ac2264c24a83e30de61a5c26787cf0fa21e1439f87fb01a60c5c19d8687143a236c123831916ce17ec15140d38026262c46484950d2e1f4c39b8707025e25d4069896706120d1c17084fb12e2225449082ef00b23332069c0131316232424a80d70305031e38380d312ea031c4a340d39e06259c4648d611326034c06b80e99192004c4c584950081034e074899b1e06259c009898b05ce0c1c4b8851906be13cc069899081d303a478189670e0e004c4c5849d09ee189c4388507019a0c1c4c889750a0625c2074cf0312ce1c1c009898b119235844c9849503b20cd4543848505ce25c4074899b09ee189c06687a312ea21b475687110efe04240fa40e9867225d4063c4f301d2008c33140c5820a2482028cd611325004e46480c50026014405840c580262254062899900a2264c0ec8ac10faa1cac49082fb0991017e17d8920802703144cc80511326004c0078871133602244b3834f124212442cb82fb00be319c1c28445011e06aa062c0c500a2264c00987071e06259c044899b0c4e3bfa062c0511326004c24f8f0312ce02244cd887106a6189c1838839040101466e380139ac201444cd812513261bcc00980c513321abc0f087d30e6e1dec40280c70606047a063c0511336264c0928013018a26640f087cf0f0a1f4c402877b0e6e1abc37980c7023f25c4474863b0efa087449040c7824634aa062c6470c5e1c1c412401393260494028899b12ce0cf408787771332118c06b80c512420d7c1b18127107e004c44a805901622c9a062c133107e01ea028c05112ce031437d862906121f72062c0c51a12264a062c999018a01444b38125126e031c4b881350f9e1efc170813912ea26440ad8689098a047c2544135894221d47038990826312843e9887502722642063c4a103a2150c4c888750fa60d4410140c58dc21b6c0288c7b12cd014668480d700a2031c4c94051912a035c6848993024a014419a833712ea1a4430189370189035e17a892080a322544c9810f050202c406b8991026a117c68f805081af13143c089370c8e39141af8c8501ae13c44be412384c609d450e8974824337544eb841481af2484464805901ad041617a88c8812b02544be40db844e087c16640c18346257205ec4bf017a03041a9887101a613bc48e84c1123d030605e8dc70181034e0ef81691396008c0d340c1818212fc05e83e301a605a40ef80db041a077c03d8023113e069a06dc1df02d2272c0d28121020903061f1825f03ca03044a5894d0892252c45c81d904be253424f83b111aa096c49440c183ca132c48f40bd817a0ea417240bd817a342448f40bd899a049203bc91f00ee030405e80cb8896112417b887c818301dc26e80c110fa01dc092891f124a032c488833d017a1bcc2478e268197049448f892514361f5439587d10e7e1f4c3bd86f3018221f403b883b09b6245c2528e270c861a4c0db81b9017202ec05b8027122a3a541a382e1097a244c13188b1028a042c16582c70c7e0f5a060c077024a247c0ea825f12421374492825b121e171c11f80bd89b6245a03bc125123e075425f891d02ba01dc05e887d1162097c49086f909e2245c22481bb0fa21cfc06580c112220d4412140c19c3e0cd406040cb83c61c041b58eeb066a387c48840c1801e143a05ec0d500ee049448e815d123e075425f84f1122e1294057844b01821b2436786f70df2248c4908627017a1fcc3e187c50f7e1cac3a287cf01b206042888147116102f60ae83c1123217441208913017a063c09688b0817b02ec05e40c1923e13c448b844b123a05740ea883b097e206c28a87cf0fa21f543df87a70e56036c06c8775017202ec05b80271232243c417842910820efc5af84a7081616642cf8ee5045d01de48e8125124a01dc27c40bd84ba243a03bc3e3123e1bcc0ae81d5097e02f443e88b104be248403b844d07fe1f6c11580cb122501de12f89210d0a247c379815d03aa20ec22683ff093e12ac3eb80770196096c489890f05da0a4406085ad0b5e18f431f874c817b1a1448f86f3024602ec05e890f123210a41df844f0a7d048e48f80d50de6075422785150faa15246dd40cb923e097c49088b104b6243c1ae85c70196248c3838685060e13ec19a838914f60f3430784b88197076425081e106ee1f3c31c863b0f7e246c489811f18d902a6324862f060a1c12050c80303a5012e0b38c8a8047066c0c9819d1be6048c3898023031600dc10682db014201f406480cb045a14f402580a9026e146c09888b31266127c5d541318cfa04c429c8a7a826f220421d88a511561afc385813709a219da054c19b0046028401b8193033a37cc11680cb02461c4c054843b0336008c050807d0a7a0674064812305b604ec30e85390e3e11ca09dc19b0046028403e853d0326048c16d818b041a1c4c09b80ed074504de470830a8153066c01180a100fa14f409182db0e26) (ReplayFast.packedGroup 6 0x3c1908477035a1944053800f06120c842a9866f060e007c05987070bde358406940a79ac21b4456e8b0900422d3a046c0231cb9007e059801f06120ae478180a707ba0232053c70706d606fc07d8a831b2212e4454864d0662037a046c0b3003e0c2424380b3003e0c24541886f016202cc00f83091506023413884171182222c4c0855300b602d2046c0b3003e0c245418f0310de0a04046807700d60844577408d84c21524035823d1405007e00f8a8701d2369c03d401f81d2035c06d8d61060e0b9c07481090af60314067801f110a24444ac88bd12ca075c0968059029e1cd439c87370ed61de439587630fa607fc6898229129e257c0fe825d01a210a44b380a7011a03fc1e58dad13c220b46b5401f819e0b9c00f841a819f369c19080ce81d3003c54140d781ae1c1c06d8a8706d6210c0e080e91c3616dc0e2873c81d31c1c1b581bf150e11ec25c80fb152627b4305816b0661036e07d830701da33a434e8d611c3606b4421847b1cba14ec23982130cde03ec0ac808504c2034475d8a6509f1035e33e83e9074e1872069c0cf032a13644c481ad144a122a067c965110a1eec42a40b3809a0e3204fc55511d901f6181884e809b19cc2ad80cf0b29011659a81451789005e2f7809f010e0114026869900fa005c1f9407d816601ec35b8681096a097c12e836700fa034c06b830b151229a41c740d7860606a2069c5451d8501f62b684b5038e01f450f803506920c2c29082bc8167227c362409f810e01347848635013e15b434c408784be01aa026c04504be02cc0268087084e0d52059c58d13d1021e31a83330ad1013631a83330a1501161ee825f00d6097c31a85ef0166295438b80450dfa0d7c1fb86c507e601340698f090d320df406b8483010e1ebc445891712fe0eec274897a810f239c043842c809b17bc31a8a551e12154c23686990ada035c026811b11c5035e51084810bde097c31a8a550dfa178434f848b038216f42a4876f166e10842dc40d384be11dc23480191b1e238a022c5ef0c6a295437e85ef1e1218d402280cf8ada154c34c40b38a6a14ec29680b3096903366c9867a818f076c22783ff072e215a062c02301c1027e2f8809e81872d3c150889d15262b7200fc6270df621c41a98307003e0d5430b401f89de229445084f7019a007a05ac3231691028e4b4872d122102560c4844080bf06242f94055923e22c44888089124901462e286f90f5900ee2bc80ce806b008c7044015806a01a40c68842802701540b880150076225404a897d1192004c4c5805102e202bc24a844b171900ee01d88c90146017c4cc40a3802a25f402a80a31326133446481d10026262c24c84450a221f3c3c287d30e6e00ec17387071506096c09a892112ce0bbc317835112e2266c0918864814700ec06187b5133100ee6b088c900aa074400a897d0026262c097885f1326125426680a3016a266c34b86f30d2a1f4c3e787d1021a042c39b87850ff63744062899901a60d6434388db143a0c640ad833b103a2d9c72a803b0ff103160e884950d2e1f4c39b8dd1100a1ef43798d3d074a3c0205ac0a312ce264c02a801512fa1334009898b1192074405a89990c7204c449787370f7a2ab41d28d3c816b028c4b3899300aa00544be84cd0026262c464849503a218b444a88a102ae1442051c99300aa00544be84cd0026262c4648495025e043c2228da480ab00544be812500aa26640ef8f0312ce028c4cd84ef0c4e0cb443883531326264418384c109ea0d346f982770c55028e051812500aa266478189671192004c4c584eb1326076424a898f0fa61cdc3bd80b501d23744183892112e201641bc889504b6255205ac12500aa266478180c512cd028e02a8999024a00544be84cb09d6264a02ac12500aa371c4c940558026262c00a897d1192076437b805513361274283835313221304529828480ab1bdc46481d90026262c24d801512fa04bc41a84cb0fa620142588967069e01544b882f30242028c456828480ab232400a897d106a004c4c5849b0dee1f4c40284b112ce1ef469e837d0f9e1efc26581d9025e0b8443989750dba0d6402a8991065e16640b08985077e02d40be40558026262c464849b0dee00544be88350fa62014258896710e61b643de8e3908aa107a00ac055133635844c980150dee004c4c58639119212540ec83e3018e12fc27984db171204944c887d30f9e1ddc342815d06c21cdc3de88050f7e259c69e8dcb109625c4170897511b6091c0d9856506e1031e02a899b0026262c00a86391ac2264c464812f018e035c0828303124225c408f812503c2133c3e9892f0e6e1dec06d877c823f035c082830312e201544cd8d611326005437b80131316232424a81d910420d3c0b4820313221f4c2618414820b01544cd8d6113262324044896681af031c6b080e91325031e00a80c380be232202ac0151192017c00a88c91ac2264c0ec8013131601541bd83b7073a181202ac0c7132213c46b08993002a1bdc009898b0c72232424a81d90c6a34442d98819125e29f4084837d00aa131409283530186070c45286c30855031e6b08993002a1bdc009898b0c72232424a81d9025e1c042838139024a259c08782f91bc2183c2704015933204144cd801512ea0d2c4774015820a266c4cc8015023e259a00ac999018e)))) (q (q (ReplayFast.packedGroup 6 0x15343a88cfd19f208bc11e80db17fe1d7c1608ce7187229242378ca6808f002c0158b75008a31dc0118037004e167c3e6829d0ea2038c20c8c38808b0ac4062402b804e000c2aa8d8119fa1d442a681f7195a08840598c53008a32c2008c0270016000c2cf8011044208946298cad016632c40158b751b0233f43a880458f9a034a015c02b013e00be14080c480571a9c0694011804e002c001859f0aaa07dc1de88e50ea20f8c67e8d8104662dd403780110033097c009401185d2164c63b86ab1955002e001859f0aaa2f14017800b166a00446298297008a07ec3a88cfd0466001c2cd4011978a0044656800b166a0ee46544011800602cc65882a10fb21d5c3c7835f003231da005cbc5005e000c2aa800b06be31dc14d81fb0eae1e3c00880b31962006635383408023000c017855506be31dc14d81fb0ea233f46c08b7500660402005cbc5005e000c2cf855518a60a5c0fd87510eb233f43998d81046608bc6ba8b75000e01bc03c8c9b01ce002c0598cad0446006463b8a2f002205c4442873103ae04fc134401981ce2f1400c817102f6033404d4019978a00bc14b81fb0eae1e3c19f401198a62f1414b802f055a28bc61c817101da0442005c63500662f140178c53052e07ec3a8877319f232c4038820f194e30e408380250092011c5ff821701ca0b040d6800d057d000e186800b16ea00ac001801118a600640388ca70c1a025c11080bd842e2cd42be8bfe812f0b046588bc50fb21d5c3c18c530532025c0768300812f32c406f8c5280e332c45e280e90fb100660018cb10022314c14c802b061a167c2aa8a5f01f6006470d860d04fe0aac1b685f518ee0c4c3538097073e0b5c3a887551a7601c42da40978442085c1118b3517fe35e4656401980162dd401b801118a600641108217166a26fc5ff401985820062034c6a718a632c46548299087100660018cb10022314c14c839f0eaa34ec3ab87830056002c5ba859f00320aac63b8d6907c602f4655819d01ee2cd4654865b029a0c0200cc00319620044629829912210046015800b16ea004415380c480232f140018cb100560c340088ca7171e0c0c30640118fb21d5c3f6829f01a5000e015830d0aaa02cc46c8607195a2f14017800318a60aa42bf827d04f22ffc779801100320b040fb875119f21d7c0348b34800700ac18688d9178a00bc0598cad0aaa0a5c2d087590e66025c001817b195611ac65389e31951000e015830d11b22f140598cad0b421d64399829705ce03b40014097861a23645e280b3195a088c14b8c770b460ab411a810706ae329c0b88de2805730e41878c7700562f1404b80b3195a0d7c629822301da09ea04bcc3900562f140178555051a07ec3ab87ed00162dd41878c77062a0c342cf8a5f196217ec40a8cab034203fc17382bb012e0d5a015c00b16ea0c3c63b802b004e03860f68b3481bf196c654402b80162dd41878c770aaa0d7c629828303f61d5c3f6802b196217ec2b88ca8812f15540fd87510d3e0d4404f875d109201c642380de8057066c15b80e080170c342cf8071001632c40598cad01ea314c1118c590ea21d5c67e8783046208f401588d918720a0c04b409d81de184a04bc0970cba32a204bccad04460bf400e82c1058639fc5ff402b861a002c65880b3195a03d4629822318b21d64392809d178a0a5c038802b0d7604142cf875119fa08c411e8357055a30e407982c1058609ac5ff8e7f012e324a079cc3918a602cc6568223062203ca082c34f122102760058cb1016632b407a8c53044631643ab878f011e0c3463b830f0526027461c88d9178a08e423f86eb068a16c400940f5801632c4047830d06be31dc1878c39055223647698bc5002200640b2847e81e711ac653402b8056023c65582711a45036e65880b3004315e400e400b861a002c5e28021187203ec06d82a704fa14d429680d30c1e0cd414e86a712d60da405540db804230e40058bc500560c342cf855514be314c14c81fb1ace1d5c3aa87ed1a76204465580db18ee0c4c35385b50b8e0b8c06fc6530caa196413340db98a603ec155819f04fa17d441f80bf99520e8459a402180e200ac2cf8555051e12dc2fd81fb1ace31dc3a8875b047a1dcc1af8c5300420db4653874f06e60a1c07a855f007215ac5ff4021851e002c5e2802b0aaa07ec3aa8d3b102211b4655400b80e200ac186859f0aaa042415087d91ace1d443b980db18ee037c0b98175017e002c08580f31872341c01082f301ff0d7c62940f3971e0a94076c1491951002e2aa859f005601c41508d6701be05cc0ba80bf047a036c63b87d90eae1e0c186800b18722e3c1528c531952196c076400b8fb21d6c3ac875105420424307826300160acc424400b85421dcc0788d07058217ec005874f03ba00e42af821517fd03b61868c390c1a0a9416082ff18a502fe3ec87570fda1d443d8875b0eb20a8452f836d194e17e46b980f31a360f1c3a7800b1dc21a1437786370b9204ac05f81bc81d3045c65440df861a0a843ec80db18ee00ac3ac87330232329c06f8b8f10fe30e206fc109148a000c65480f102920a9461c40db8fb21d5c3c782a10d4e05dc1a240d780e2381450b40d386be31da067c8d9187103362068caa805b052c01640a78df6033200fc38d060e007c059854b060e0c2400f80b30aa6) (q (ReplayFast.packedGroup 6 0x9744a985ef01661c2c12f8087116e24ac0fe803b1ba600e44c18965022a36cc1df83ed157a104c4bd40459ac2008412f891f1126231c02c808716950086043857b04b10036000800b810e097400580470042146a005c045001a021c12e803f008e01242038cfb035e15e40054049879215e46034047810e00fc2198480808b02cc0438044801b021c0068043016601165a783af19a900360068043810e0962006c041010e00fc00684070901003646e860f07ba010c25a829d051e0114006848d17bd00361408087007e2a4c07d82d3001a0f6c2198c88808b0a04043889d01862c9c07d82d30019010e043825d0af21a62020c553000e01ea01bcdab006e1d5c29285be807f010403d8b8d007e2dd2020c041171900fe1d6803e80832dd40d883af159900fe2a98b90807b05a428f83d30382288a01cc2811402022c07c80fb03d100de353809e8067085c57a402d8af2093a015c3b30a5d009e4418040804b160c2c389228047016c06340158d520d6a008cb4d12de2c9a001c20b0166000a006c5ef0be20c7a005cadd04322e8a004c601189500164958c6880072d3c1108c6a8003000460b8003195a0044002822504463bcc59a8c530496013c72989c9060e0c0c1678401126900160068a3d000a000460b85db063630e401180fe800b32bc0068b7518b21d64392875119f200440098003070632b40008c1718ee00245e2823902c6326c25788410bb608f45ff830d19fe139c00285b107a90026657800d16ea00546298009001630e40118c9b00e60d92011ccaf001a2dd462c875119f2000c6568001182e12bc420823d17fe158c102400b80160abc4884009802a32bc0068b7518b21d5c3f680030fc2002200acc77001632bc0068b7518b21d5c3f68003195a005415382b5187232c435385fb065232a200ac911001732bc0068b7518b21d4467c8003195a000460b800b18ee0a4c14d829d0512314c5e28cb118722364192860719d23b7416082d117fe1d7c4848b3500720b246ca400b80162f1414b80fe80170d7c62982990506002c0678cb0801b000460b800d0502005463b806d18720a341418bc5008a314a00ac28105260a6c62980c517890036006800304b100360008c17010207ac0738033036a02b40218171178a003463b8015081e06440cc87651b1e009200accaf00060e0c0008c17081a176c655830d0d56139a006c001182e039c0218bc5036a05c4040803300060e0c0f5800d013a0092008c25d000632b400a8b35044a17840008c17095e1c2c008816d0be5005612e85e10006000460b84af0e1617cc0b685d31de600466578c9b0b3a2dd43d783ce8017000460b8293050631dc18d8c38800732bc0058c530002305c001802317fe085c0598cb10532004400a85f50bf617e461c8ca7020e0e7c3ab87ed0bb21a9c3528c7719560c6c03681a104fe02a403b4023809e007a00ac0b31962002c62982990006194400a875d05ae009c05e40158002305c040800b18a602cc65886a70d4a31dc65581a1145e02fa008c011002632bc0598cb10016314c14c80030ca22dd403f80150d4e1a8c3508c771cb202cc658800b18a60a646a587511a0215ec0008c1714be17ec2fb8c3904ce0c6c2e285db1d36326a00accaf016632c40058c5305322dd46a587570fda1764001401187ba002e001800786be007a001c553016632c42ab8b35004e001c299855f0ada15bc01f8bff0f22000c11e815e801332c46578c770d4e0a741714007800e17bc2f8800900f6097465780b31962000c1af852b18ee02ac353892480132cd40008c1704421e4404c8c52800f000460b85910a5612243c88b350002305c2c8852b09122ffc65780b31962000c11e8007007a009c2ab81f702be1d5c29187ed1026034a003c5910a56000c11e8b350002305c2448bff007a02cc6588c5303f232a43a88cf9040e148c1d040038002305c25787e914790006657859f0006002c0038b35001231dc00880e7002a314c1498023196202cc656822308c207cc3a88cfd046635d4000806f19361a6c65586ab04ae0d0c1f181711d99008e2cf85550d4e008c67e8233000201bc0fd87570eaa1e3c69d83431ad205c41f18dd880471a9c3c587e3068635a40b883e301ed00560038b350022039c0048c770016008c6d382a7056a30e41458cb08023002463b800b000615545ba807f1b0212dc67e8c390ea207dc6a58dab052632c462980b31dba3bca004c007166a002c001800916ea360467e87511a960a0400a400981c2001e00580030b3e155452f802700562dd40238c53044207dc3a8875919fa1c84119800500de01d403c800718ee066c1c5812501aa00b403040078006009c2aa804718a608840fb875119fa00442cf822f0b8e08cc03a806f001200143ab878f0ee633e4005802b16ea00dc52f8293086a001c61c80fb009201a4291820917fe0924029876b01d6324a034cc53004e155411081f70eae1fb43a88cf9006e149c0348cad0166204c6584069921215845ff8053192501261608ce70091001e149823300ea001c002822f0c4a09b413782c50bfa044c124404998a6009c2aa822103ee1d5c3f680691961011e0158b75004e002c2cf8555008a31dc0238281054e0ad40fd8c391962038c3a84047801600ac5ba804518ee009c001859f0aaa011c65880b3195a) (ReplayFast.packedGroup 6 0x4400e402980ba16aa012c6510049006e12881028023004c4ce89250282265a000cd610001000e6b587d10e7e076c01f810d0d5900060098965003622f402188bd12ca006c009803b1ad61f5439586f900060004092801100b203640bb8022802300ac4b58011006e00040928651117a259400d8013007635ac3e8873f0f9e1e140ed8849007a258c020895b143a1ab40788185005200fa020c4db117a006c009896513aa36fc2f6896112be0efc24a8050807b16c42d685af1ad61f443fd873f0f9e1efc3d486df0d8e1a146368dcb0052042c0488d7b078e17e43fc8d010f62149c3878e9f08b60e0447f402b800204944b2801b002600ec6b587d10e7e1f3c3df85e30c4e01844b18661066a1b7c363895b0212012c36584f108f1004600081250e0e22f44b2801b002600ec6b587d50fe21cac3e987bd0e6e076c42486f90006244402c85e90bce00ac0088df901b21b4c2e185c10af6160430781b9016e024c77f805b12c1000638388bd12ca006c009803b1ad61f543f8872b03b61be40018171008225ac488805901b200042f3802b0af6183c49e8eff151a14dc4b04001803622f4009800312ca00ec6b587d50e5637e405b896b0b5e16c41e18000807700ec0ef8171097e259400d81db0026000c45e8047008225ac41684cb02d2257401e8961092a04bc77d87d30faa1cdc395805901b205440478db4808f22f44b2801b0026010e4b48141122100ee4b28125107a1334262896312ba011c380803b12d21af4307801b00262594021865e808f1c0435e86310076018c023854280870e6c009404180c20d4c092401180ae004201dc62709c1000e6b08002800f001c00740338066245a012c0250025000e001805e8027000c009403780060f92019c0030091009e001803a801f000c2cb400d8006009a002c265000700e400280371aba003c12e800d00660c742278002800b0c0c002803586be00e2019cd5d00a6000a002c043008207c4005807b008215b401a8037000a36e420980fd0be217bc0198d5d06ce07242a380a08083002c34c40338006357401981971aba00dc25a830b016608dc0274037800601043818066806b000c6b08036802302e406e4005810e000c44f8043003e3c2412e807b009a17842f787e9000a29e401a8245002212044988069030e0192034c48100221a9c03483ab074e0dba034c255076a2cf2008c011076a0eac63c40679ac2347401940658b3e027a02dc49502a23b1423e403f899e35ac3e887fb0e7e1f3c3c287db08a61bcc1ac86b3143a056c0c286870f12024435885fb0252016c0be80b901ad00b6016803e80bf259402f801a80c3189c4fc8a6d000e22a202fc4530025016e1ae80bb02f100de01b805a801b0034032405b801a131a01ec63500790166006832080a700342c5404f801a028a01ac00d0069012e00680c08093003411d40478c6a019a022c00d094900ee00680b0807300341394037801a111a019c00d0b1d00c60068548805f18d4064402d801a02ba013c00d04c10086006887c803b003444c401b801a221200cc00d112d002600882250011005e48f80cb122d005657980b30fee00cc591400b801601aa008cc01164a2c9c59783f9087e2c3c0268b3100220054581828f11b900566008b25164e2cbc1fc843f161e01345988cfb06c62b242ac80150f2a1e743cb8cfd0e4e34ec0428af909ca03540a14015964a2cbc3a98ac8802330045928b27165e10fc587804d16620fe467d8363005e2372007c00f002202cc04a400f802202cc51986fd00221ad435d8635001d004600b80150c2d003e3d08504801b003c03d800b801e002c006857500362342006cd61001a10dc12d842500222f9c178800d086e096c212842f014900460068027110610dc12d84250036097c4e08508801b002c12d8019003600b449188b50ed9002e00d801c8013202c64340058006097c6b0858e8007097c01080b30076002c00a8037001a023c002800901f2000c44282bf033a0932004c03700220082002c00b097e00dc01881db0e121f5439586f3007613b406c80bb00b20b7a001c00900061a9c0024037802a008400584bf006e00c4006808f04be226412e801f12ae04742a0401586be0f72005c01500020084059825f00160114362889904ba079c0038038808b0d7c005c0210002002c00a80b304be09740f380450d8a007c44c803992ae265c46680391339011600a80210166097c0228a01008e02bc1a9883112d5011e01080b3000201145008806808b097c1c5808305d1005601080b3002a00ec04380b506be000c00286a50442319200ac015009500ee000825f10fa0974487803b1246011401c88b0808b00c41d4891e807302ec56087d50e5600e4397403b80820086010825f010e15245a540378dfa00c428680210c6a005c5198cd70be61a342e785310c2e00dc0b7803b00ed00e6047800a806300c401c8d61123e005c01dc087041500e637e835f006e013402f403786be005c30b40318062358448f403180720d7c02280b304be00c466f8c89010e0a746038b4d00fa0c82018c00106be02cc12f85e1010e004444c88cd00b22d3c593829d006200da008c08706be02cc12f8549002100e602280b31ac2265c000803918d231ac3538c4b18ca00c40058c6904be17843f28a3518bd00e66b0891f0002))) (q (ReplayFast.packedGroup 3 0x2c01c801700020d9c1b48003001200640078ce7140e094c10d400f80020a6c0c3801b001d006601c8307003100260058008801f002c00740178072004e1848018801f007411287aa8007358400b800b001e22c4009891f024a01dc010883b124a00c43d2805501121be40f78023011e04240858177158e000c6f840179ac2003c02a8f030031003e6848025002e00a41a98061001d00a6022802c804b13c4012800f9a12003a012c0610c4e0d7c053401d974a086457140199ac2003e013800b003200940078031169500663b7800d00260074491899500321be401488a306fa383c4c3401d932a076c00c4011919a) (q (ReplayFast.packedGroup 2 0x1ea006c00f0006006425a8f09002e0004059800d006a005400d80fb010a33a451c82d11d760344000801500360d9c0468661002200bc42640118002006c005847b024a0f8446280331ac21044008846d067a347c4418bf48037002c0c3836305420dd200ac00b07260a7400a4019806a007c007c00d006a) (ReplayFast.packedGroup 1 0xb00f6004c003800306be00246b0800105120014005802700622c22002c017001e002c00c800d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20108 : (runProg 6 (evenMask 217) (s20108,get4 s20108 0) p20108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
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
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h18 h22 h36 h76 h82 h84 h86 h88 h96 h98 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s20108 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z924,(R Z6132 u98 98),Z924,Z924⟩,⟨Z1940,(R Z7363 u104 104),Z1940,Z1940⟩,(R u113 Z2940 113)⟩,⟨⟨(R u65 Z226 65),(R Z4776 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1288,(R Z6576 u104 104),Z1288,Z1288⟩,⟨Z2229,(R Z7710 u118 118),Z2229,Z2229⟩,(R Z3123 u108 108)⟩,⟨⟨(R u65 Z447 65),(R (R Z5084 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1418,Z6806,Z1418,Z1418⟩,(R u63 (R u15 Z2420 15) 63),(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z693,(R (R Z5389 u22 22) u86 86),Z693,Z693⟩,⟨Z1785,(R Z7009 u104 104),Z1785,Z1785⟩,Z2660,Z3579⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3974 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u18 Z984 18),(R Z6288 u118 118),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2016,Z7567,Z2016,Z2016⟩,Z2995⟩,⟨⟨Z282,Z4872,Z282,Z282⟩,⟨(R u18 Z1308 18),(R (R Z6635 u104 104) u108 108),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2261,(R Z7745 u98 98),Z2261,Z2261⟩,Z3182⟩,⟨⟨(R u106 Z503 106),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1481,(R Z6827 u118 118),Z1481,Z1481⟩,(R u49 Z2511 49),Z3357⟩,⟨⟨Z717,Z5515,Z717,Z717⟩,⟨(R u36 Z1826 36),Z7057,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u49 Z2719 49),Z3656⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4230 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1145,Z6472,Z1145,Z1145⟩,⟨Z2040,(R (R Z7616 u104 104) u118 118),Z2040,Z2040⟩,(R u63 Z3037 63)⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4943 u22 22) u76 76) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,(R Z6688 u108 108),Z1341,Z1341⟩,⟨Z2350,(R (R Z7780 u104 104) u118 118),Z2350,Z2350⟩,Z3226⟩,⟨⟨Z569,(R Z5299 u84 84),Z569,Z569⟩,⟨(R (R Z1522 u22 22) u32 32),(R Z6851 u108 108),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,(R u113 Z2537 113),Z3454⟩,⟨⟨(R u79 Z743 79),Z5811,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1873,Z7125,Z1873,Z1873⟩,(R u63 Z2808 63),Z3735⟩⟩,⟨⟨⟨Z162,(R (R Z4306 u22 22) u86 86),Z162,Z162⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z6543 u98 98) u104 104),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2112 106),(R Z7662 u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3093⟩,⟨⟨(R u88 Z382 88),(R Z5043 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1390 u95 95),Z6744,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2382,(R (R Z7846 u108 108) u118 118),Z2382,Z2382⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z634 15),(R (R Z5334 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u96 Z1645 96),(R Z6964 u104 104),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u49 Z2597 49),Z3510⟩,⟨⟨(R u79 Z788 79),Z5960,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1923,(R Z7330 u118 118),Z1923,Z1923⟩,Z2859,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3863,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z941 u17 17),(R Z6144 u104 104),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1944,(R Z7389 u108 108),Z1944,Z1944⟩,(R u113 Z2953 113)⟩,⟨⟨(R u65 Z237 65),(R (R Z4787 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u18 Z1293 18),Z6591,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R Z2237 u108 108),(R (R Z7716 u104 104) u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3140 63)⟩,⟨⟨Z459,Z5161,Z459,Z459⟩,⟨(R u96 Z1433 96),(R Z6811 u104 104),(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u127 (R u79 Z2446 79) 127),(R u127 Z3298 127)⟩,⟨⟨Z697,(R (R Z5404 u22 22) u86 86),Z697,Z697⟩,⟨(R Z1812 u100 100),(R Z7014 u118 118),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u36 Z2667 36),Z3596⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4018,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z995 u24 24),Z6316,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2027 u104 104),Z7577,(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3004⟩,⟨⟨(R Z294 u86 86),Z4890,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1318,(R (R Z6647 u104 104) u118 118),Z1318,Z1318⟩,⟨Z2318,(R (R (R Z7749 u98 98) u104 104) u108 108),Z2318,Z2318⟩,Z3196⟩,⟨⟨(R u15 Z513 15),(R Z5221 u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1492,(R Z6834 u108 108),Z1492,Z1492⟩,(R u113 Z2525 113),Z3392⟩,⟨⟨Z721,Z5573,Z721,Z721⟩,⟨(R u36 Z1830 36),(R Z7100 u104 104),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u113 Z2744 113),Z3680⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4259 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1154 u24 24),(R Z6496 u98 98),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2044,Z7631,Z2044,Z2044⟩,(R u127 Z3051 127)⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1363,Z6720,Z1363,Z1363⟩,⟨Z2358,(R (R Z7801 u104 104) u118 118),Z2358,Z2358⟩,(R u63 Z3232 63)⟩,⟨⟨Z581,(R Z5308 u84 84),Z581,Z581⟩,⟨(R u96 Z1529 96),(R Z6865 u104 104),(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R u49 Z2542 49),Z3463⟩,⟨⟨(R u79 Z750 79),Z5826,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1896,(R Z7138 u104 104),Z1896,Z1896⟩,(R u63 Z2824 63),Z3747⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4634,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1242,(R (R Z6551 u98 98) u108 108),Z1242,Z1242⟩,⟨Z2135,(R (R Z7671 u104 104) u118 118),Z2135,Z2135⟩,Z3097⟩,⟨⟨(R u88 Z393 88),(R Z5052 u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1396,Z6766,Z1396,Z1396⟩,(R u106 Z2386 106),(R u127 Z3258 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z5338 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z6979,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,(R u113 Z2621 113),Z3524⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5992 u98 98),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1928,(R Z7338 u108 108),Z1928,Z1928⟩,(R Z2883 u24 24),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),Z6244,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1972 u98 98) u104 104),Z7431,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,Z2978⟩,⟨⟨Z249,(R (R Z4794 u22 22) u86 86),Z249,Z249⟩,⟨Z1298,(R Z6603 u104 104),Z1298,Z1298⟩,⟨(R u36 Z2247 36),Z7729,(R u36 Z2247 36),(R u36 Z2247 36)⟩,(R u127 Z3154 127)⟩,⟨⟨Z480,(R (R (R Z5194 u22 22) u84 84) u86 86),Z480,Z480⟩,⟨Z1455,(R Z6819 u98 98),Z1455,Z1455⟩,Z2476,Z3318⟩,⟨⟨Z706,(R (R Z5409 u22 22) u86 86),Z706,Z706⟩,⟨Z1817,(R Z7019 u104 104),Z1817,Z1817⟩,(R Z2695 u84 84),Z3613⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R (R Z4060 u22 22) u76 76) u86 86),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z6423 u104 104),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2032,Z7584,Z2032,Z2032⟩,(R u106 Z3008 106)⟩,⟨⟨(R Z298 u86 86),(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1326,(R Z6668 u118 118),Z1326,Z1326⟩,⟨Z2330,(R (R Z7753 u98 98) u104 104),Z2330,Z2330⟩,Z3200⟩,⟨⟨(R u15 Z531 15),(R Z5229 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1497 u95 95),Z6838,(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u113 Z2529 113),Z3417⟩,⟨⟨(R u15 Z727 15),Z5643,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1834 36),Z7107,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2767,Z3697⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4280 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1161 88),(R Z6508 u104 104),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u36 Z2049 36),(R Z7643 u98 98),(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3071⟩,⟨⟨(R u79 Z346 79),(R Z4973 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1370,Z6732,Z1370,Z1370⟩,⟨Z2368,(R (R Z7824 u104 104) u108 108),Z2368,Z2368⟩,(R u63 Z3238 63)⟩,⟨⟨Z587,(R (R Z5318 u22 22) u86 86),Z587,Z587⟩,⟨(R u96 Z1539 96),(R Z6875 u108 108),(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R u49 Z2546 49),Z3488⟩,⟨⟨(R u15 Z759 15),Z5853,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1905,(R Z7164 u108 108),Z1905,Z1905⟩,(R u127 Z2840 127),Z3759⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4696,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1259 u17 17),(R Z6559 u98 98),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u106 Z2181 106),(R (R Z7680 u108 108) u118 118),(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3108⟩,⟨⟨(R u1 Z414 1),(R (R Z5073 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1403,(R Z6774 u108 108),Z1403,Z1403⟩,(R u106 Z2391 106),(R u63 Z3266 63)⟩,⟨⟨Z671,(R (R Z5349 u22 22) u86 86),Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6990 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2632 113),Z3543⟩,⟨⟨(R u18 Z879 18),(R Z6011 u108 108),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨Z1932,Z7345,Z1932,Z1932⟩,(R u88 Z2903 88),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z973 18),(R Z6268 u104 104),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1978,(R (R Z7448 u98 98) u108 108),Z1978,Z1978⟩,(R Z2989 u42 42)⟩,⟨⟨Z269,(R (R Z4798 u22 22) u86 86),Z269,Z269⟩,⟨(R u18 Z1303 18),(R Z6623 u118 118),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u36 Z2251 36),(R Z7740 u98 98),(R u36 Z2251 36),(R u36 Z2251 36)⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z484 u42 42),(R (R (R Z5200 u22 22) u84 84) u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1471,Z6823,Z1471,Z1471⟩,(R (R Z2502 u104 104) u108 108),Z3324⟩,⟨⟨Z712,(R (R Z5415 u22 22) u86 86),Z712,Z712⟩,⟨(R u36 Z1822 36),(R (R Z7029 u108 108) u118 118),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R Z2699 u84 84) u100 100),Z3637⟩⟩,⟨⟨⟨Z88,(R (R (R Z4190 u22 22) u84 84) u86 86),Z88,Z88⟩,⟨(R Z1072 u86 86),(R Z6444 u118 118),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u36 Z2036 36),(R (R Z7590 u98 98) u104 104),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u63 Z3024 63)⟩,⟨⟨(R u15 Z305 15),(R (R Z4936 u76 76) u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1336 u82 82),(R Z6680 u108 108),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2344,(R (R Z7764 u98 98) u118 118),Z2344,Z2344⟩,Z3219⟩,⟨⟨(R u79 Z556 79),(R Z5280 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1507,(R Z6845 u98 98),Z1507,Z1507⟩,(R u113 Z2533 113),Z3436⟩,⟨⟨(R u15 Z735 15),Z5802,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1838 36),Z7117,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R Z2777 u22 22),Z3716⟩⟩,⟨⟨⟨Z158,(R (R Z4298 u22 22) u86 86),Z158,Z158⟩,⟨(R Z1181 u95 95),(R Z6536 u98 98),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2105 u42 42),(R (R Z7650 u98 98) u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3086⟩,⟨⟨(R Z376 u24 24),(R Z5024 u76 76),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1377,(R Z6738 u98 98),Z1377,Z1377⟩,⟨(R u106 Z2375 106),(R (R Z7828 u104 104) u118 118),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u127 Z3248 127)⟩,⟨⟨Z591,(R (R Z5327 u22 22) u86 86),Z591,Z591⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6891 u98 98),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u49 (R u18 Z2551 18) 49),Z3495⟩,⟨⟨(R u15 Z765 15),Z5859,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1918,(R Z7300 u104 104),Z1918,Z1918⟩,(R u127 Z2849 127),Z3763⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4737 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1283,(R Z6567 u98 98),Z1283,Z1283⟩,⟨(R u106 (R Z2187 u98 98) 106),(R (R Z7692 u98 98) u108 108),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,Z3119⟩,⟨⟨(R u65 Z437 65),(R (R Z5079 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1410,Z6782,Z1410,Z1410⟩,Z2398,(R u63 Z3272 63)⟩,⟨⟨Z689,(R (R Z5384 u22 22) u86 86),Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6997 u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2636 113),Z3572⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R Z6063 u98 98),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1936,Z7350,Z1936,Z1936⟩,(R u49 Z2920 49),Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z937,Z6136,Z937,Z937⟩,⟨Z1941,(R (R Z7378 u104 104) u108 108),Z1941,Z1941⟩,(R u113 Z2943 113)⟩,⟨⟨(R u65 Z227 65),(R Z4780 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u18 Z1290 18),Z6580,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2230,(R (R Z7713 u104 104) u108 108),Z2230,Z2230⟩,Z3124⟩,⟨⟨(R u65 Z449 65),(R (R Z5085 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1421 96),Z6807,(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R u63 (R u15 Z2421 15) 63),(R u127 Z3295 127)⟩,⟨⟨Z694,(R (R Z5393 u22 22) u86 86),Z694,Z694⟩,⟨Z1808,(R Z7011 u108 108),Z1808,Z1808⟩,(R u36 Z2664 36),Z3585⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3982 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z985 18),Z6292,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2019,(R Z7571 u104 104),Z2019,Z2019⟩,(R u106 Z2997 106)⟩,⟨⟨Z284,Z4873,Z284,Z284⟩,⟨Z1311,(R (R Z6636 u104 104) u108 108),Z1311,Z1311⟩,⟨(R u36 Z2262 36),(R (R Z7746 u98 98) u118 118),(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3188⟩,⟨⟨(R u106 Z504 106),(R (R (R Z5206 u22 22) u84 84) u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1482,Z6828,Z1482,Z1482⟩,(R u49 Z2515 49),Z3375⟩,⟨⟨Z718,Z5555,Z718,Z718⟩,⟨(R u36 Z1827 36),(R Z7061 u104 104),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u113 Z2738 113),Z3661⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4246 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1150 u24 24),(R Z6476 u108 108),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u36 Z2041 36),(R Z7617 u104 104),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u127 Z3045 127)⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1343,(R Z6695 u118 118),Z1343,Z1343⟩,⟨Z2351,(R Z7788 u108 108),Z2351,Z2351⟩,(R Z3227 u118 118)⟩,⟨⟨Z573,(R Z5303 u84 84),Z573,Z573⟩,⟨(R Z1525 u22 22),Z6855,(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R u113 Z2538 113),Z3455⟩,⟨⟨(R u79 Z744 79),Z5812,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1885,Z7127,Z1885,Z1885⟩,(R u63 Z2811 63),Z3738⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4310 u22 22) u86 86),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1235,(R (R Z6544 u98 98) u104 104),Z1235,Z1235⟩,⟨(R u106 Z2113 106),(R (R Z7668 u104 104) u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3094⟩,⟨⟨(R u88 Z385 88),(R Z5045 u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1392 u95 95),Z6745,(R Z1392 u95 95),(R Z1392 u95 95)⟩,Z2383,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z5335 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z6972 u98 98),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,(R u49 Z2598 49),Z3512⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5968,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1924,Z7332,Z1924,Z1924⟩,Z2860,Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3866,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z961,(R Z6151 u108 108),Z961,Z961⟩,⟨Z1948,Z7396,Z1948,Z1948⟩,(R u113 Z2956 113)⟩,⟨⟨(R u65 Z238 65),(R (R Z4790 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1295,Z6592,Z1295,Z1295⟩,⟨(R Z2238 u108 108),(R Z7717 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3151 127)⟩,⟨⟨Z460,Z5179,Z460,Z460⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z6813 u108 108),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,(R u127 (R u79 Z2447 79) 127),(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨Z702,(R (R Z5405 u22 22) u86 86),Z702,Z702⟩,⟨(R Z1813 u100 100),Z7015,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2678,Z3598⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4034,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1037,(R Z6323 u104 104),Z1037,Z1037⟩,⟨(R Z2028 u104 104),(R Z7578 u98 98),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u106 Z3005 106)⟩,⟨⟨Z295,Z4894,Z295,Z295⟩,⟨Z1320,(R Z6651 u104 104),Z1320,Z1320⟩,⟨Z2319,(R (R Z7750 u98 98) u104 104),Z2319,Z2319⟩,Z3197⟩,⟨⟨(R u15 Z517 15),(R Z5222 u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1494 u95 95),Z6835,(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u113 Z2526 113),Z3395⟩,⟨⟨Z722,Z5577,Z722,Z722⟩,⟨(R u36 Z1831 36),(R Z7102 u108 108),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u113 Z2745 113),Z3683⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4262 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1156 88),Z6500,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2045,(R Z7636 u104 104),Z2045,Z2045⟩,(R u127 Z3056 127)⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,(R Z6721 u98 98),Z1364,Z1364⟩,⟨Z2362,(R (R Z7810 u108 108) u118 118),Z2362,Z2362⟩,(R u63 Z3233 63)⟩,⟨⟨Z582,(R Z5309 u84 84),Z582,Z582⟩,⟨(R u96 Z1530 96),(R Z6866 u104 104),(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u49 Z2543 49),Z3464⟩,⟨⟨(R u79 Z751 79),Z5828,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1899,(R (R Z7153 u104 104) u108 108),Z1899,Z1899⟩,(R u63 Z2826 63),Z3749⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4678,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1248,(R (R Z6552 u98 98) u108 108),Z1248,Z1248⟩,⟨(R u106 Z2168 106),(R Z7672 u104 104),(R u106 Z2168 106),(R u106 Z2168 106)⟩,Z3099⟩,⟨⟨(R u88 Z396 88),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1397,Z6767,Z1397,Z1397⟩,(R u106 Z2387 106),(R u127 Z3260 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z5339 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z6980 u118 118),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,(R u113 Z2622 113),Z3536⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5996,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1929,Z7339,Z1929,Z1929⟩,(R Z2884 u24 24),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),Z6248,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),(R Z7439 u108 108),(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,(R Z2986 u42 42)⟩,⟨⟨Z258,(R (R Z4795 u22 22) u86 86),Z258,Z258⟩,⟨(R u18 Z1299 18),Z6608,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2248,(R (R Z7734 u98 98) u104 104),Z2248,Z2248⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z481 u42 42),(R (R (R Z5195 u22 22) u84 84) u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1456,Z6820,Z1456,Z1456⟩,Z2477,Z3319⟩,⟨⟨Z708,(R (R Z5412 u22 22) u86 86),Z708,Z708⟩,⟨(R u36 Z1819 36),(R (R Z7020 u104 104) u118 118),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R Z2696 u84 84) u100 100),Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4108 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z6424 u104 104),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2033,Z7585,Z2033,Z2033⟩,(R u106 Z3010 106)⟩,⟨⟨(R Z299 u86 86),(R (R Z4923 u76 76) u84 84),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1327,Z6672,Z1327,Z1327⟩,⟨Z2338,(R (R Z7760 u98 98) u108 108),Z2338,Z2338⟩,Z3201⟩,⟨⟨(R u79 Z550 79),(R Z5231 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1499 u95 95),(R Z6839 u98 98),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u113 Z2530 113),Z3418⟩,⟨⟨(R u15 Z728 15),Z5694,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1835 36),(R Z7108 u98 98),(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z2774,Z3703⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4290 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1162 88),Z6512,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2050,(R (R Z7645 u98 98) u104 104),Z2050,Z2050⟩,Z3075⟩,⟨⟨Z349,(R Z4975 u76 76),Z349,Z349⟩,⟨Z1371,Z6735,Z1371,Z1371⟩,⟨(R Z2369 u42 42),(R (R (R Z7825 u104 104) u108 108) u118 118),(R Z2369 u42 42),(R Z2369 u42 42)⟩,(R u63 Z3241 63)⟩,⟨⟨Z588,(R (R Z5323 u22 22) u86 86),Z588,Z588⟩,⟨(R u96 Z1542 96),(R (R Z6876 u108 108) u118 118),(R u96 Z1542 96),(R u96 Z1542 96)⟩,(R u49 Z2547 49),Z3489⟩,⟨⟨(R u15 Z760 15),Z5855,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1906,(R Z7166 u108 108),Z1906,Z1906⟩,(R u127 Z2841 127),Z3760⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4710,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1260 u17 17),(R Z6560 u98 98),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z7681 u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,Z3112⟩,⟨⟨(R u1 Z415 1),(R (R Z5074 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1404,Z6776,Z1404,Z1404⟩,(R u106 Z2392 106),(R u63 Z3267 63)⟩,⟨⟨Z676,(R (R Z5350 u22 22) u86 86),Z676,Z676⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6993 u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2633 113),Z3553⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R Z6012 u108 108),(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨Z1933,(R Z7346 u104 104),Z1933,Z1933⟩,(R (R Z2906 u104 104) u118 118),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 Z974 18),Z6272,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2001,(R (R Z7469 u104 104) u108 108),Z2001,Z2001⟩,(R Z2990 u42 42)⟩,⟨⟨(R Z270 u22 22),Z4818,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u18 Z1305 18),(R Z6624 u118 118),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2252,(R (R Z7741 u98 98) u104 104),Z2252,Z2252⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z485 u42 42),(R (R (R Z5202 u22 22) u84 84) u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1478,(R Z6824 u108 108),Z1478,Z1478⟩,(R Z2504 u104 104),Z3325⟩,⟨⟨Z714,(R (R Z5416 u22 22) u86 86),Z714,Z714⟩,⟨(R u36 Z1823 36),(R Z7032 u118 118),(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z2700,Z3639⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4191 u22 22) u84 84) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1074 u86 86),Z6460,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u36 Z2037 36),(R Z7596 u98 98),(R u36 Z2037 36),(R u36 Z2037 36)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1338 u82 82),(R (R Z6683 u108 108) u118 118),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2345,(R (R Z7768 u98 98) u118 118),Z2345,Z2345⟩,Z3222⟩,⟨⟨(R u79 Z557 79),(R Z5281 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1510,(R (R Z6846 u98 98) u118 118),Z1510,Z1510⟩,(R u113 Z2534 113),Z3437⟩,⟨⟨(R u15 Z737 15),Z5803,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1843 36),(R Z7118 u98 98),(R u36 Z1843 36),(R u36 Z1843 36)⟩,(R Z2778 u22 22),Z3718⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4300 u22 22) u86 86),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z6539 u98 98),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R Z2107 u42 42),(R Z7653 u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3087⟩,⟨⟨(R Z377 u24 24),(R Z5025 u76 76),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1382,Z6739,Z1382,Z1382⟩,⟨(R u106 Z2379 106),(R Z7829 u104 104),(R u106 Z2379 106),(R u106 Z2379 106)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z5328 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6919,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2569 113),Z3496⟩,⟨⟨(R u15 Z767 15),Z5863,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1919,Z7320,Z1919,Z1919⟩,(R u127 Z2850 127),Z3764⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4752 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1285,(R Z6568 u98 98),Z1285,Z1285⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z7694 u98 98),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u65 Z440 65),(R (R Z5080 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,(R Z6783 u98 98),Z1414,Z1414⟩,Z2401,(R u127 Z3291 127)⟩,⟨⟨Z690,(R (R Z5386 u22 22) u86 86),Z690,Z690⟩,⟨(R Z1737 u42 42),(R Z6998 u98 98),(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2647,Z3575⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z6068,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1937,(R Z7351 u118 118),Z1937,Z1937⟩,(R u49 Z2921 49),Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z939 u17 17),Z6140,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1942,(R Z7380 u104 104),Z1942,Z1942⟩,(R u113 Z2946 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4785 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1291,(R Z6583 u108 108),Z1291,Z1291⟩,⟨Z2235,(R Z7714 u104 104),Z2235,Z2235⟩,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z5086 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1424,(R Z6808 u98 98),Z1424,Z1424⟩,(R u127 (R u79 Z2437 79) 127),(R u127 Z3296 127)⟩,⟨⟨Z695,(R (R Z5394 u22 22) u86 86),Z695,Z695⟩,⟨Z1809,Z7012,Z1809,Z1809⟩,Z2665,Z3589⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3986 u22 22) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u18 Z986 18),(R Z6311 u98 98),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R Z2024 u104 104),(R Z7573 u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u106 Z3001 106)⟩,⟨⟨Z288,Z4879,Z288,Z288⟩,⟨Z1315,(R Z6639 u104 104),Z1315,Z1315⟩,⟨Z2300,(R Z7747 u98 98),Z2300,Z2300⟩,Z3194⟩,⟨⟨(R u106 Z505 106),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1490,(R Z6829 u98 98),Z1490,Z1490⟩,(R u49 Z2518 49),Z3378⟩,⟨⟨Z719,Z5556,Z719,Z719⟩,⟨(R u36 Z1828 36),Z7065,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u113 Z2739 113),Z3668⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4254 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1151 u24 24),Z6492,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u36 Z2042 36),(R Z7626 u108 108),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u127 Z3049 127)⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1345,(R Z6696 u118 118),Z1345,Z1345⟩,⟨Z2352,(R Z7790 u108 108),Z2352,Z2352⟩,(R Z3228 u118 118)⟩,⟨⟨Z579,(R Z5306 u84 84),Z579,Z579⟩,⟨(R (R Z1526 u22 22) u32 32),(R Z6858 u108 108),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,(R u113 Z2540 113),Z3458⟩,⟨⟨(R u79 Z747 79),Z5814,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1892,(R (R Z7130 u98 98) u104 104),Z1892,Z1892⟩,(R u63 Z2814 63),Z3741⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4606,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1236,(R Z6547 u98 98),Z1236,Z1236⟩,⟨(R u106 Z2115 106),(R Z7669 u104 104),(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3095⟩,⟨⟨Z390,(R Z5047 u76 76),Z390,Z390⟩,⟨(R Z1393 u95 95),Z6747,(R Z1393 u95 95),(R Z1393 u95 95)⟩,Z2384,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z5336 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z6975 u104 104),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,(R u49 Z2606 49),Z3517⟩,⟨⟨(R u79 Z793 79),Z5984,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1925,(R Z7333 u98 98),Z1925,Z1925⟩,Z2871,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),Z6156,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1959,Z7423,Z1959,Z1959⟩,(R u113 Z2958 113)⟩,⟨⟨(R u65 Z239 65),(R (R Z4791 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u18 Z1296 18),(R Z6596 u118 118),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R Z2240 u108 108),(R Z7724 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3152 127)⟩,⟨⟨Z470,Z5183,Z470,Z470⟩,⟨Z1447,Z6817,Z1447,Z1447⟩,Z2454,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨Z703,(R (R Z5406 u22 22) u86 86),Z703,Z703⟩,⟨(R Z1814 u100 100),(R (R Z7017 u104 104) u108 108),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2684,Z3601⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4054 u76 76) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1038,(R Z6411 u98 98),Z1038,Z1038⟩,⟨Z2029,(R Z7581 u104 104),Z2029,Z2029⟩,Z3006⟩,⟨⟨(R Z296 u86 86),Z4898,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1321,(R Z6652 u104 104),Z1321,Z1321⟩,⟨Z2326,(R (R Z7751 u98 98) u104 104),Z2326,Z2326⟩,Z3198⟩,⟨⟨(R u15 Z518 15),(R Z5226 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1495 u95 95),Z6836,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u113 Z2527 113),Z3397⟩,⟨⟨Z723,Z5581,Z723,Z723⟩,⟨(R u36 Z1832 36),Z7104,(R u36 Z1832 36),(R u36 Z1832 36)⟩,Z2755,Z3684⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4266 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1158 88),Z6504,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u36 Z2047 36),(R Z7638 u108 108),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1366,(R Z6724 u104 104),Z1366,Z1366⟩,⟨Z2363,(R Z7813 u118 118),Z2363,Z2363⟩,(R u63 Z3234 63)⟩,⟨⟨Z585,(R Z5311 u84 84),Z585,Z585⟩,⟨Z1536,(R (R Z6867 u104 104) u118 118),Z1536,Z1536⟩,(R u49 Z2544 49),Z3465⟩,⟨⟨(R u79 Z753 79),Z5832,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1900,(R Z7155 u104 104),Z1900,Z1900⟩,(R u127 Z2834 127),Z3756⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4680,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R Z1256 u17 17),(R Z6555 u98 98),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u106 Z2169 106),(R Z7678 u108 108),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3101⟩,⟨⟨(R Z401 u104 104),(R Z5069 u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1398,Z6768,Z1398,Z1398⟩,Z2389,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u79 Z660 79),(R (R Z5346 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6982 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2623 113),Z3540⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6003 u104 104),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1930,Z7340,Z1930,Z1930⟩,(R Z2885 u24 24),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R Z6256 u98 98),Z969,Z969⟩,⟨(R (R Z1975 u98 98) u118 118),Z7441,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,Z2987⟩,⟨⟨Z262,(R (R Z4796 u22 22) u86 86),Z262,Z262⟩,⟨Z1300,(R Z6611 u108 108),Z1300,Z1300⟩,⟨Z2249,(R (R Z7736 u98 98) u108 108),Z2249,Z2249⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z482 u42 42),(R (R (R Z5196 u22 22) u84 84) u86 86),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1465,Z6821,Z1465,Z1465⟩,Z2478,Z3322⟩,⟨⟨Z709,(R (R Z5413 u22 22) u86 86),Z709,Z709⟩,⟨(R u36 Z1820 36),(R Z7021 u104 104),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R (R Z2697 u84 84) u100 100),Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4116 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1070 u86 86),(R Z6432 u108 108),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2034,Z7587,Z2034,Z2034⟩,Z3013⟩,⟨⟨Z300,(R (R Z4933 u76 76) u84 84),Z300,Z300⟩,⟨Z1330,(R Z6676 u108 108),Z1330,Z1330⟩,⟨Z2342,(R (R (R Z7761 u98 98) u108 108) u118 118),Z2342,Z2342⟩,Z3210⟩,⟨⟨(R u79 Z551 79),(R Z5232 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1500,(R (R Z6841 u98 98) u104 104),Z1500,Z1500⟩,(R u113 Z2531 113),Z3432⟩,⟨⟨(R u15 Z731 15),Z5792,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1836 36),(R Z7111 u104 104),(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R Z2775 u22 22),Z3704⟩⟩,⟨⟨⟨Z141,(R (R Z4292 u22 22) u86 86),Z141,Z141⟩,⟨Z1168,Z6519,Z1168,Z1168⟩,⟨Z2083,(R (R Z7647 u98 98) u108 108),Z2083,Z2083⟩,Z3084⟩,⟨⟨Z353,(R Z4985 u76 76),Z353,Z353⟩,⟨Z1375,Z6736,Z1375,Z1375⟩,⟨(R Z2370 u42 42),(R (R Z7826 u104 104) u108 108),(R Z2370 u42 42),(R Z2370 u42 42)⟩,(R u63 Z3245 63)⟩,⟨⟨Z589,(R (R Z5324 u22 22) u86 86),Z589,Z589⟩,⟨Z1545,(R Z6877 u108 108),Z1545,Z1545⟩,(R u49 (R u18 Z2548 18) 49),Z3491⟩,⟨⟨(R u15 Z762 15),Z5857,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1911,Z7171,Z1911,Z1911⟩,(R u127 Z2846 127),Z3761⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4716,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1262,(R (R Z6563 u98 98) u118 118),Z1262,Z1262⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z7689 u98 98),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,Z3115⟩,⟨⟨(R u1 Z426 1),(R (R Z5075 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1408,Z6778,Z1408,Z1408⟩,(R u106 Z2393 106),(R u63 Z3269 63)⟩,⟨⟨Z682,(R (R Z5360 u22 22) u86 86),Z682,Z682⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6994 u98 98) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2634 113),Z3559⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u22 22),Z6020,(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨Z1934,(R Z7348 u108 108),Z1934,Z1934⟩,Z2912,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z978,(R Z6276 u108 108),Z978,Z978⟩,⟨Z2002,(R Z7471 u104 104),Z2002,Z2002⟩,(R Z2991 u42 42)⟩,⟨⟨(R Z272 u22 22),Z4822,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u18 Z1306 18),Z6628,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u36 Z2259 36),(R (R Z7743 u98 98) u108 108),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3175⟩,⟨⟨(R u106 Z492 106),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1479,Z6825,Z1479,Z1479⟩,(R (R Z2505 u104 104) u108 108),Z3326⟩,⟨⟨Z715,(R (R Z5417 u22 22) u86 86),Z715,Z715⟩,⟨(R u36 Z1824 36),(R Z7036 u118 118),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u49 Z2706 49),Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4202 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1129,Z6464,Z1129,Z1129⟩,⟨Z2038,(R (R Z7613 u104 104) u108 108),Z2038,Z2038⟩,(R u63 Z3031 63)⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4938 u22 22) u76 76) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1339 u82 82),(R (R Z6684 u108 108) u118 118),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2347,(R (R Z7777 u104 104) u108 108),Z2347,Z2347⟩,(R Z3224 u118 118)⟩,⟨⟨(R Z562 u76 76),(R Z5284 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1519,(R Z6847 u98 98),Z1519,Z1519⟩,(R u113 Z2535 113),Z3451⟩,⟨⟨(R u15 Z741 15),Z5807,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1844 36),(R Z7121 u104 104),(R u36 Z1844 36),(R u36 Z1844 36)⟩,(R Z2779 u22 22),Z3719⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4302 u22 22) u86 86),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z6540 u98 98),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R Z2108 u42 42),(R Z7655 u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3091⟩,⟨⟨(R Z378 u24 24),(R Z5032 u76 76),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1388 u95 95),(R Z6741 u104 104),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u106 Z2380 106),(R (R Z7830 u104 104) u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z622 15),(R (R Z5331 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6921,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R (R Z2593 u82 82) u98 98) u118 118),Z3498⟩,⟨⟨(R u79 Z786 79),Z5864,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1920,Z7321,Z1920,Z1920⟩,(R u127 Z2852 127),Z3765⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1286,Z6572,Z1286,Z1286⟩,⟨Z2212,(R (R Z7695 u98 98) u118 118),Z2212,Z2212⟩,(R Z3121 u108 108)⟩,⟨⟨(R u65 Z441 65),(R (R Z5082 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1416 u32 32),(R Z6786 u104 104),(R Z1416 u32 32),(R Z1416 u32 32)⟩,(R u63 (R u15 Z2411 15) 63),(R u127 Z3292 127)⟩,⟨⟨Z691,(R (R Z5387 u22 22) u86 86),Z691,Z691⟩,⟨Z1765,(R (R Z6999 u98 98) u118 118),Z1765,Z1765⟩,Z2654,Z3577⟩,⟨⟨Z917,(R Z6075 u104 104),Z917,Z917⟩,⟨Z1938,Z7352,Z1938,Z1938⟩,(R u49 Z2930 49),Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z940 u17 17),(R Z6143 u104 104),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1943,(R (R Z7381 u104 104) u118 118),Z1943,Z1943⟩,(R u113 Z2947 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4786 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1292,(R Z6584 u108 108),Z1292,Z1292⟩,⟨(R Z2236 u108 108),(R Z7715 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z452 65),(R (R Z5087 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1427 96),Z6809,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u127 (R u79 Z2443 79) 127),(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨Z696,(R (R Z5395 u22 22) u86 86),Z696,Z696⟩,⟨Z1810,Z7013,Z1810,Z1810⟩,(R u36 Z2666 36),Z3593⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4014,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z990,(R Z6312 u98 98),Z990,Z990⟩,⟨(R Z2025 u104 104),Z7575,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u106 Z3003 106)⟩,⟨⟨Z291,Z4880,Z291,Z291⟩,⟨Z1317,(R Z6640 u104 104),Z1317,Z1317⟩,⟨Z2317,(R (R Z7748 u98 98) u104 104),Z2317,Z2317⟩,Z3195⟩,⟨⟨(R Z506 u76 76),(R Z5208 u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1491,(R Z6832 u104 104),Z1491,Z1491⟩,(R u49 (R Z2524 u17 17) 49),Z3380⟩,⟨⟨Z720,Z5562,Z720,Z720⟩,⟨(R u36 Z1829 36),Z7096,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u113 Z2743 113),Z3672⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4258 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1153 u24 24),(R Z6495 u98 98),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u36 Z2043 36),Z7629,(R u36 Z2043 36),(R u36 Z2043 36)⟩,(R u127 Z3050 127)⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1362,Z6713,Z1362,Z1362⟩,⟨Z2356,(R Z7800 u104 104),Z2356,Z2356⟩,(R Z3229 u118 118)⟩,⟨⟨Z580,(R Z5307 u84 84),Z580,Z580⟩,⟨(R u96 Z1527 96),(R (R Z6864 u104 104) u108 108),(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2541,Z3460⟩,⟨⟨(R u79 Z748 79),Z5824,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1894,(R Z7136 u98 98),Z1894,Z1894⟩,(R u63 Z2815 63),Z3746⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4610,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1241,(R Z6548 u98 98),Z1241,Z1241⟩,⟨(R u106 Z2116 106),(R Z7670 u104 104),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3096⟩,⟨⟨(R u88 Z391 88),(R Z5049 u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1394,Z6764,Z1394,Z1394⟩,(R u106 Z2385 106),(R u127 Z3257 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z5337 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z6977 u108 108),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,(R u49 Z2610 49),Z3521⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5991 u98 98),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1927,(R Z7336 u104 104),Z1927,Z1927⟩,(R Z2882 u24 24),Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z965 u84 84),(R Z6164 u118 118),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R Z7429 u108 108),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,Z2965⟩,⟨⟨Z247,(R (R Z4793 u22 22) u86 86),Z247,Z247⟩,⟨(R u18 Z1297 18),Z6600,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2241,(R Z7726 u108 108),Z2241,Z2241⟩,(R u127 Z3153 127)⟩,⟨⟨Z471,(R (R (R Z5193 u22 22) u84 84) u86 86),Z471,Z471⟩,⟨Z1452,Z6818,Z1452,Z1452⟩,Z2475,Z3317⟩,⟨⟨Z705,(R (R Z5408 u22 22) u86 86),Z705,Z705⟩,⟨(R Z1815 u100 100),(R Z7018 u104 104),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z2694 u100 100),Z3602⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R Z1045 u17 17) u22 22),Z6416,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u36 Z2031 36),(R Z7583 u108 108),(R u36 Z2031 36),(R u36 Z2031 36)⟩,(R u106 Z3007 106)⟩,⟨⟨(R Z297 u86 86),(R (R (R Z4905 u22 22) u76 76) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1324,(R Z6655 u108 108),Z1324,Z1324⟩,⟨Z2329,(R (R (R Z7752 u98 98) u104 104) u118 118),Z2329,Z2329⟩,Z3199⟩,⟨⟨(R u15 Z519 15),(R Z5227 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1496 u95 95),(R Z6837 u118 118),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u113 Z2528 113),Z3399⟩,⟨⟨(R u15 Z726 15),Z5639,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1833 36),Z7106,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2764,Z3686⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4278 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1159 88),(R Z6507 u104 104),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u36 Z2048 36),Z7642,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u79 Z344 79),(R Z4970 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,Z6727,Z1369,Z1369⟩,⟨Z2364,(R Z7817 u118 118),Z2364,Z2364⟩,(R u63 Z3236 63)⟩,⟨⟨Z586,(R (R Z5313 u22 22) u86 86),Z586,Z586⟩,⟨(R u96 Z1538 96),(R Z6868 u104 104),(R u96 Z1538 96),(R u96 Z1538 96)⟩,(R u49 (R u18 Z2545 18) 49),Z3467⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5833,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1901,(R Z7157 u104 104),Z1901,Z1901⟩,(R u127 Z2837 127),Z3758⟩⟩,⟨⟨⟨Z194,Z4694,Z194,Z194⟩,⟨(R Z1257 u17 17),(R Z6556 u98 98),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u106 Z2172 106),(R Z7679 u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3106⟩,⟨⟨Z406,(R Z5072 u84 84),Z406,Z406⟩,⟨Z1402,(R Z6772 u104 104),Z1402,Z1402⟩,Z2390,(R u63 Z3265 63)⟩,⟨⟨Z669,(R (R Z5348 u22 22) u86 86),Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6984,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2624 113),Z3542⟩,⟨⟨(R u18 Z878 18),(R Z6004 u104 104),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨Z1931,Z7342,Z1931,Z1931⟩,(R u88 Z2892 88),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z972 18),Z6260,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R Z7446 u98 98) u104 104),(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,(R Z2988 u42 42)⟩,⟨⟨(R Z268 u22 22),(R (R Z4797 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u18 Z1302 18),(R Z6612 u108 108),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u36 Z2250 36),(R Z7738 u98 98),(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z483 u42 42),(R (R (R Z5199 u22 22) u84 84) u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1470,(R Z6822 u104 104),Z1470,Z1470⟩,Z2479,Z3323⟩,⟨⟨Z711,(R (R Z5414 u22 22) u86 86),Z711,Z711⟩,⟨(R u36 Z1821 36),(R Z7028 u108 108),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R (R Z2698 u84 84) u100 100),Z3635⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4126 u22 22) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1071 u86 86),Z6435,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u36 Z2035 36),(R Z7588 u98 98),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u63 Z3023 63)⟩,⟨⟨(R u15 Z302 15),(R (R Z4935 u76 76) u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1333,(R Z6679 u108 108),Z1333,Z1333⟩,⟨Z2343,(R (R Z7762 u98 98) u108 108),Z2343,Z2343⟩,Z3213⟩,⟨⟨(R u79 Z555 79),(R Z5243 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1506,(R (R Z6843 u98 98) u108 108),Z1506,Z1506⟩,(R u113 Z2532 113),Z3434⟩,⟨⟨(R u15 Z732 15),Z5793,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1837 36),(R Z7113 u108 108),(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R Z2776 u22 22),Z3706⟩⟩,⟨⟨⟨Z147,(R (R Z4294 u22 22) u86 86),Z147,Z147⟩,⟨Z1171,(R Z6535 u98 98),Z1171,Z1171⟩,⟨(R Z2104 u42 42),(R Z7649 u98 98),(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3085⟩,⟨⟨Z375,(R Z4987 u76 76),Z375,Z375⟩,⟨Z1376,Z6737,Z1376,Z1376⟩,⟨Z2372,(R Z7827 u104 104),Z2372,Z2372⟩,(R u63 Z3247 63)⟩,⟨⟨Z590,(R (R Z5326 u22 22) u86 86),Z590,Z590⟩,⟨(R Z1551 u86 86),Z6882,(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R u49 (R u18 Z2550 18) 49),Z3493⟩,⟨⟨(R u15 Z763 15),Z5858,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1912,Z7296,Z1912,Z1912⟩,(R u127 Z2847 127),Z3762⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1282,(R (R Z6564 u98 98) u118 118),Z1282,Z1282⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R Z7690 u98 98) u104 104),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,(R Z3118 u108 108)⟩,⟨⟨(R u65 Z434 65),(R (R Z5076 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,Z6781,Z1409,Z1409⟩,Z2394,(R u63 Z3270 63)⟩,⟨⟨Z688,(R (R Z5382 u22 22) u86 86),Z688,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6996 u98 98) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2635 113),Z3563⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z6040,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z1935,Z7349,Z1935,Z1935⟩,(R u49 Z2914 49),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3911 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,Z6283,Z980,Z980⟩,⟨Z2015,(R Z7480 u108 108),Z2015,Z2015⟩,(R u106 Z2994 106)⟩,⟨⟨Z275,Z4823,Z275,Z275⟩,⟨Z1307,(R Z6631 u104 104),Z1307,Z1307⟩,⟨(R u36 Z2260 36),(R Z7744 u98 98),(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3177⟩,⟨⟨(R u106 Z495 106),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1480,Z6826,Z1480,Z1480⟩,(R u49 Z2510 49),Z3352⟩,⟨⟨Z716,Z5512,Z716,Z716⟩,⟨(R u36 Z1825 36),Z7056,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u49 Z2707 49),Z3654⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4218 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1141,(R Z6468 u104 104),Z1141,Z1141⟩,⟨Z2039,(R Z7615 u104 104),Z2039,Z2039⟩,(R u63 Z3036 63)⟩,⟨⟨(R u15 Z317 15),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1340 u82 82),(R Z6687 u108 108),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2348,(R Z7779 u104 104),Z2348,Z2348⟩,(R Z3225 u118 118)⟩,⟨⟨Z568,(R Z5288 u84 84),Z568,Z568⟩,⟨(R (R Z1521 u22 22) u32 32),(R Z6849 u104 104),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,(R u113 Z2536 113),Z3452⟩,⟨⟨(R u79 Z742 79),Z5809,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,(R Z7123 u108 108),Z1871,Z1871⟩,Z2806,Z3733⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4303 u22 22) u86 86),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R Z6541 u98 98) u104 104),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u106 Z2110 106),(R Z7660 u104 104),(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3092⟩,⟨⟨(R Z379 u24 24),(R Z5034 u76 76),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1389 u95 95),(R Z6743 u108 108),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u106 Z2381 106),(R (R Z7832 u104 104) u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z630 15),(R (R Z5332 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z6939 u104 104),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,Z2594,Z3500⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z5865,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1922,(R Z7325 u104 104),Z1922,Z1922⟩,Z2855,Z3773⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4770 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1287,(R Z6575 u104 104),Z1287,Z1287⟩,⟨Z2214,(R Z7696 u98 98),Z2214,Z2214⟩,(R Z3122 u108 108)⟩,⟨⟨(R u65 Z446 65),(R (R Z5083 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1417 u32 32),(R Z6788 u108 108),(R Z1417 u32 32),(R Z1417 u32 32)⟩,(R u63 (R u15 Z2417 15) 63),(R u127 Z3293 127)⟩,⟨⟨Z692,(R (R Z5388 u22 22) u86 86),Z692,Z692⟩,⟨(R u36 Z1770 36),(R Z7000 u98 98),(R u36 Z1770 36),(R u36 Z1770 36)⟩,Z2656,Z3578⟩,⟨⟨Z922,(R Z6131 u98 98),Z922,Z922⟩,⟨Z1939,(R (R Z7355 u98 98) u104 104),Z1939,Z1939⟩,(R u49 Z2932 49),Z3849⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20108 ok20108)
