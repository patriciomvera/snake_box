import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s32668 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359103) (lf 891806191687614506) (lf 90117)) (node (lf 1876137) (lf 131955757334552) (lf 1876137) (lf 1876137)) (node (lf 15772278987) (lf 105015708942344) (lf 15772278987) (lf 15772278987)) (node (lf 1135043461982863572) (lf 747674506507681800) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 15944059559941) (lf 927848737836482614) (lf 7231970454783723536440) (lf 15944059559941)) (node (lf 35737416622097) (lf 1134992876326617116) (lf 35737416622097) (lf 35737416622097)) (node (lf 8043744303020015894674) (lf 860278798225293332) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980599029) (lf 846777889042399240) (lf 16980599029) (lf 16980599029))) (node (node (lf 12013707411) (lf 7084252365015470014480) (lf 118760410021956) (lf 12013707411)) (node (lf 8120639529) (lf 864786792409727022) (lf 8120639529) (lf 8120639529)) (node (lf 14698586269) (lf 114362027737136) (lf 14698586269) (lf 14698586269)) (node (lf 3326229) (lf 76972793659404) (lf 3326229) (lf 3326229))) (node (node (lf 18143888187405) (lf 837755296490422296) (lf 18143888187405) (lf 18143888187405)) (node (lf 70922862567473) (lf 9150539929242110165056) (lf 70922862567473) (lf 70922862567473)) (node (lf 7315742795) (lf 909835989198389318) (lf 7315742795) (lf 7315742795)) (node (lf 3424585) (lf 7305793440084505690132) (lf 3424585) (lf 3424585)))) (node (node (node (lf 873778601320824964) (lf 131954482741264) (lf 882808885621522480) (lf 873778601320824964)) (node (lf 819750800968704134) (lf 756690505747988508) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 44535523139655) (lf 115455096930312) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880247) (lf 891794094777597960) (lf 16577880247) (lf 16577880247))) (node (node (lf 1155205) (lf 954868679756505152) (lf 891813888269008952) (lf 1155205)) (node (lf 1089973376620322962) (lf 819747497601056808) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16443416787) (lf 122605479460884) (lf 16443416787) (lf 16443416787)) (node (lf 2105591) (lf 103361072824328) (lf 2105591) (lf 2105591))) (node (node (lf 83418980732527781374738436) (lf 9150341744470226436112) (lf 118761215295568) (lf 83418980732527781374738436)) (node (lf 32439015923739) (lf 981880382721572910) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585337444088922192) (lf 936846585403932722) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3440927) (lf 7748515293456293724172) (lf 3440927) (lf 3440927))) (node (node (lf 10537312397) (lf 92365419511832) (lf 10537312397) (lf 10537312397)) (node (lf 581699) (lf 1080980472626577486) (lf 581699) (lf 581699)) (node (lf 16175194343) (lf 1004417079669555274) (lf 16175194343) (lf 16175194343)) (node (lf 3391829) (lf 118757188763668) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4764803079) (lf 16107724824) (lf 108858631045168) (lf 4764803079)) (node (lf 10920940896786378440712) (lf 819740900531290140) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8781650092016033906830) (lf 1004384090159480844) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303956283577) (lf 118758396182536) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13892706439) (lf 131955623100451) (lf 882808888305942588) (lf 13892706439)) (node (lf 31339772796967) (lf 927833888658145320) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 105014501408806) (lf 1761367) (lf 1761367)) (node (lf 8658067553) (lf 1098987168514752520) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282159251) (lf 7084387473004291375120) (lf 12282159251) (lf 12282159251)) (node (lf 4362575931) (lf 954863183003811894) (lf 4362575931) (lf 4362575931)) (node (lf 1990891) (lf 1004410481660166204) (lf 1990891) (lf 1990891)) (node (lf 3506479) (lf 747678908983590932) (lf 3506479) (lf 3506479))) (node (node (lf 1319055) (lf 100062001020952) (lf 1319055) (lf 1319055)) (node (lf 47834057990151) (lf 1135023662652194900) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852679251) (lf 114362027933776) (lf 7852679251) (lf 7852679251)) (node (lf 3490145) (lf 7231952430489609371686) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79790579942186610048679940) (lf 1135014318951071772) (lf 7231970451485188653106) (lf 79790579942186610048679940)) (node (lf 1548429) (lf 9298023790048298139676) (lf 1548429) (lf 1548429)) (node (lf 50033618214931) (lf 909804096918732812) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980599003) (lf 111055640854536) (lf 16980599003) (lf 16980599003))) (node (node (lf 114908697059469) (lf 756683904919994384) (lf 7674737355146901635140) (lf 114908697059469)) (node (lf 9076653868811560468630) (lf 9298275998224501112872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043093) (lf 118760074985514) (lf 136903762043093) (lf 136903762043093)) (node (lf 3285391) (lf 666609713886167052) (lf 3285391) (lf 3285391))) (node (node (lf 3959660571) (lf 9298086833846011674640) (lf 3959660571) (lf 3959660571)) (node (lf 12953559197) (lf 927843784262795322) (lf 12953559197) (lf 12953559197)) (node (lf 7047274567) (lf 1004413780731969604) (lf 7047274567) (lf 7047274567)) (node (lf 3391803) (lf 6936777493816350752788) (lf 3391803) (lf 3391803))) (node (node (lf 4362346525) (lf 105559559241752) (lf 4362346525) (lf 4362346525)) (node (lf 7047094341) (lf 105015709261880) (lf 7047094341) (lf 7047094341)) (node (lf 68727597867093) (lf 14967046248) (lf 68727597867093) (lf 68727597867093)) (node (lf 3178869) (lf 882798990016774186) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 155659) (lf 3506559) (lf 118758665158698) (lf 155659)) (node (lf 30239724216359) (lf 136347495694360) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027415749) (lf 107764957872136) (lf 14027415749) (lf 14027415749)) (node (lf 2023543) (lf 882782497342062600) (lf 2023543) (lf 2023543))) (node (node (lf 1206980094371930122) (lf 1116999922186387510) (lf 846777891995222072) (lf 1206980094371930122)) (node (lf 1369121227842846736) (lf 6715398561528040243240) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1744981) (lf 860290892853379092) (lf 1744981) (lf 1744981)) (node (lf 16980549821) (lf 936849882931986440) (lf 16980549821) (lf 16980549821))) (node (node (lf 14161436819) (lf 1080949682139791376) (lf 1098986069003436100) (lf 14161436819)) (node (lf 66524816023577) (lf 7822347324439237607470) (lf 66524816023577) (lf 66524816023577)) (node (lf 1745053) (lf 14497079344) (lf 1745053) (lf 1745053)) (node (lf 3473689) (lf 7231952416195958210572) (lf 3473689) (lf 3473689))) (node (node (lf 10478020867438799962132) (lf 963856087935844376) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 96718788228421268288241696) (lf 9150548936441364922432) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943819) (lf 1004417079401119814) (lf 16040943819) (lf 16040943819)) (node (lf 3260747) (lf 882786897804951572) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630585349) (lf 107213658325016) (lf 118759872757808) (lf 4630585349)) (node (lf 1035927981531652230) (lf 7084333436405832597532) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100949364644900102929432590) (lf 14967046152) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150697582724241866934) (lf 81370839941128) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3154255887) (lf 107215269396544) (lf 936849884542795832) (lf 3154255887)) (node (lf 4094058517) (lf 7084387486198430908456) (lf 4094058517) (lf 4094058517)) (node (lf 134704470319253) (lf 860280998456541222) (lf 134704470319253) (lf 134704470319253)) (node (lf 2056439) (lf 909834881834975240) (lf 2056439) (lf 2056439))) (node (node (lf 954848892909928580) (lf 7084333429808762830864) (lf 1098997070428012626) (lf 954848892909928580)) (node (lf 94905178124558541550600218) (lf 1135002771931267118) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450596896) (lf 122607492726834) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3211559) (lf 9002893890470824935436) (lf 3211559) (lf 3211559))) (node (node (lf 270363) (lf 819750793317302296) (lf 270363) (lf 270363)) (node (lf 1630403) (lf 131955220545614) (lf 1630403) (lf 1630403)) (node (lf 16040943791) (lf 118760812568650) (lf 16040943791) (lf 16040943791)) (node (lf 3473751) (lf 1098959680724336660) (lf 3473751) (lf 3473751)))) (node (node (node (lf 11208417415) (lf 138551552344088) (lf 114356189265968) (lf 11208417415)) (node (lf 10994736874783047434250) (lf 7084387479601361141788) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750412305) (lf 1004396184787566604) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153058410315284664) (lf 93461709930504) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 9346855575561) (lf 131955757334563) (lf 972888582803505212) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 954855486422417448) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104422856248573974) (lf 1004400584847409194) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8657838145) (lf 118761215098888) (lf 8657838145) (lf 8657838145))) (node (node (lf 14429905047) (lf 9297996761853464100880) (lf 14429905047) (lf 14429905047)) (node (lf 8389107771) (lf 981884780768084022) (lf 8389107771) (lf 8389107771)) (node (lf 1876069) (lf 118760075132988) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 765693307493105684) (lf 3309873) (lf 3309873))) (node (node (lf 1269903) (lf 864793387331960856) (lf 1269903) (lf 1269903)) (node (lf 127008023044231) (lf 131955757416534) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846332147) (lf 114356457824336) (lf 16846332147) (lf 16846332147)) (node (lf 3309923) (lf 7305793449980110340134) (lf 3309923) (lf 3309923)))) (node (node (node (lf 5033271307) (lf 1116985074618007587) (lf 7305793456577180106802) (lf 5033271307)) (node (lf 91277957943850287122169870) (lf 9150512887853136592924) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102158438002440724053245970) (lf 1004418175020449804) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846250203) (lf 6979715080) (lf 16846250203) (lf 16846250203))) (node (node (lf 114358941237388) (lf 864770297587499024) (lf 9002902928456405270596) (lf 114358941237388)) (node (lf 3825655833) (lf 1080963977804431406) (lf 3825655833) (lf 3825655833)) (node (lf 16644776150) (lf 122606955855914) (lf 16644776150) (lf 16644776150)) (node (lf 3350935) (lf 972858892767887372) (lf 3350935) (lf 3350935))) (node (node (lf 10537361555) (lf 9298122862643030704144) (lf 10537361555) (lf 10537361555)) (node (lf 1135012671898730652) (lf 1116994970223116346) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911015) (lf 1004418178778546244) (lf 16040911015) (lf 16040911015)) (node (lf 3375425) (lf 801722104512135188) (lf 3375425) (lf 3375425))) (node (node (lf 6509830169) (lf 954876376337989656) (lf 6509830169) (lf 6509830169)) (node (lf 1477224662940811272) (lf 122604941836296) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 8121131093) (lf 134154915668084) (lf 8121131093) (lf 8121131093)) (node (lf 3375481) (lf 1098971775351783466) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204357) (lf 878287698908119056) (lf 945853783786012720) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 1135043453861691416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13624713357) (lf 108858027065352) (lf 13624713357) (lf 13624713357)) (node (lf 8121147447) (lf 1098955282677071880) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940491) (lf 954870335869190202) (lf 7453367412465659838520) (lf 9731940491)) (node (lf 102816619585683) (lf 783718700582027304) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 891794096455729172) (lf 64327135043605) (lf 64327135043605)) (node (lf 1056879) (lf 101162317971464) (lf 1056879) (lf 1056879))) (node (node (lf 1946329107) (lf 6715371526736136437776) (lf 936857581392625734) (lf 1946329107)) (node (lf 136901614297257) (lf 7896161322331974303790) (lf 136901614297257) (lf 136901614297257)) (node (lf 1826911) (lf 134155384815664) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 828739304498331660) (lf 3375389) (lf 3375389))) (node (node (lf 86322065875085) (lf 1134992876326060056) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197728441) (lf 9298140903429819285568) (lf 141300197728441) (lf 141300197728441)) (node (lf 1126030764498567338) (lf 108858631249990) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3408207) (lf 891794097059708948) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10000375941) (lf 105557411520536) (lf 909834881834975280) (lf 10000375941)) (node (lf 57727649128487) (lf 1080959578549895196) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405666967695) (lf 12818677768) (lf 131405666967695) (lf 131405666967695)) (node (lf 13872528070710259515448) (lf 91262686642184) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5301985295) (lf 954876383787122766) (lf 101162318364728) (lf 5301985295)) (node (lf 7852236857) (lf 9297996775047603634216) (lf 7852236857) (lf 7852236857)) (node (lf 134704738771141) (lf 882810541465698342) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023663) (lf 107759119400968) (lf 2023663) (lf 2023663))) (node (node (lf 116558702747780) (lf 1080959577744588816) (lf 134154915053676) (lf 116558702747780)) (node (lf 102816351084699) (lf 7822284278442500816950) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 1004410481391730744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424553) (lf 972891878117212172) (lf 3424553) (lf 3424553))) (node (node (lf 221207) (lf 954858784151683096) (lf 221207) (lf 221207)) (node (lf 6778691653) (lf 1135039061318139982) (lf 6778691653) (lf 6778691653)) (node (lf 8855513644349823500462) (lf 122609103339594) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3391835) (lf 828753594659766310) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13745036271623) (lf 878307490923020316) (lf 14496399408) (lf 13745036271623)) (node (lf 15772016811) (lf 9297996768450533867548) (lf 15772016811) (lf 15772016811)) (node (lf 132505178595473) (lf 846753702135431180) (lf 132505178595473) (lf 132505178595473)) (node (lf 1153058410180837560) (lf 909820588183601160) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 44531361882121) (lf 1135026961187029027) (lf 945859282820808764) (lf 44531361882121)) (node (lf 135802102669491) (lf 9298122875837170237480) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415303) (lf 1004410480452206634) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249018097) (lf 115455700910088) (lf 17249018097) (lf 17249018097))) (node (node (lf 84626873552489231146975240) (lf 8043645186436697161744) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311901) (lf 1117024661198012470) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 122608163815484) (lf 7852630117) (lf 7852630117)) (node (lf 3424565) (lf 909808493555744788) (lf 3424565) (lf 3424565))) (node (node (lf 1564823) (lf 102261024309272) (lf 1564823) (lf 1564823)) (node (lf 1035945575395639430) (lf 131956025851994) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577880243) (lf 115455701016658) (lf 16577880243) (lf 16577880243)) (node (lf 3228009) (lf 882796793678037030) (lf 3228009) (lf 3228009)))) (node (node (node (lf 11476770955) (lf 878307492130979886) (lf 882803390747803698) (lf 11476770955)) (node (lf 131403384971407) (lf 9298113862040845713436) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605092925651) (lf 105012756545548) (lf 133605092925651) (lf 133605092925651)) (node (lf 2072701) (lf 846774590507466760) (lf 2072701) (lf 2072701))) (node (node (lf 1204243) (lf 79171279847440) (lf 972891881875308612) (lf 1204243)) (node (lf 66524816023607) (lf 7822257252446690033710) (lf 66524816023607) (lf 66524816023607)) (node (lf 50033349713947) (lf 122607492284464) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 6789149493632830849036) (lf 3244301) (lf 3244301))) (node (node (lf 12550627475) (lf 1116971880478933008) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 9298276008120105762874) (lf 516143) (lf 516143)) (node (lf 1108016365720617126) (lf 107759119622212) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522881) (lf 972878684514353172) (lf 3522881) (lf 3522881))) (node (node (lf 10805813393) (lf 1117005965339246616) (lf 10805813393) (lf 10805813393)) (node (lf 58829979639883) (lf 105014500835336) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905641320661) (lf 7248609375) (lf 136905641320661) (lf 136905641320661)) (node (lf 3539321) (lf 846770195413827626) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1597575) (lf 927848735286345744) (lf 936849882931986480) (lf 1597575)) (node (lf 100616656707719) (lf 7084306414808068325404) (lf 100616656707719) (lf 100616656707719)) (node (lf 1712269) (lf 122609103093768) (lf 1712269) (lf 1712269)) (node (lf 16712130791) (lf 801722100888010760) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940485) (lf 1116999922454822970) (lf 882806689014251576) (lf 9731940485)) (node (lf 102266796662930) (lf 6863008542915004121128) (lf 102266796662930) (lf 102266796662930)) (node (lf 119311307530437) (lf 118760074805268) (lf 119311307530437) (lf 119311307530437)) (node (lf 974959) (lf 909830483788398600) (lf 974959) (lf 974959))) (node (node (lf 5704458261) (lf 7822176171160722800656) (lf 118760812642378) (lf 5704458261)) (node (lf 136351858475176) (lf 9298113871936450363438) (lf 136351858475176) (lf 136351858475176)) (node (lf 778319) (lf 882810542271004722) (lf 778319) (lf 778319)) (node (lf 3490077) (lf 846753702739410956) (lf 3490077) (lf 3490077))) (node (node (lf 88521223348365) (lf 864783491727163416) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620231151776) (lf 1117024661869101120) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 200119438647396) (lf 122608834936902) (lf 200119438647396) (lf 200119438647396)) (node (lf 3539279) (lf 936830093333495828) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13221666949) (lf 116561319460888) (lf 107759119401008) (lf 13221666949)) (node (lf 31339370061833) (lf 7084369465202851627036) (lf 31339370061833) (lf 31339370061833)) (node (lf 8781650092566125297862) (lf 134148203995144) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905775554777) (lf 891803990382395400) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13892722831) (lf 131955221356622) (lf 7674728343549600366652) (lf 13892722831)) (node (lf 1387172460931514418) (lf 864783493874843688) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 14295802005) (lf 1004413778718703654) (lf 14295802005) (lf 14295802005)) (node (lf 1958079) (lf 936857579513495560) (lf 1958079) (lf 1958079))) (node (node (lf 3691192343) (lf 819734303461523472) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 1080969475899523126) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 122607895380024) (lf 1876163) (lf 1876163)) (node (lf 3309867) (lf 1098955282677825548) (lf 3309867) (lf 3309867))) (node (node (lf 778263) (lf 1135002771930857496) (lf 778263) (lf 778263)) (node (lf 1630279) (lf 981901273442500692) (lf 1630279) (lf 1630279)) (node (lf 140753663541456) (lf 945870277333106768) (lf 140753663541456) (lf 140753663541456)) (node (lf 3375457) (lf 118758396264486) (lf 3375457) (lf 3375457)))) (node (node (node (lf 22541666230281) (lf 85768349966364) (lf 6936804531906789441586) (lf 22541666230281)) (node (lf 1053944579064422538) (lf 8043645193033766928412) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 50033618231379) (lf 1004410478438940684) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255332443) (lf 101158828245000) (lf 8255332443) (lf 8255332443))) (node (node (lf 82209907429028706310520840) (lf 136355549569144) (lf 1098997068951617596) (lf 82209907429028706310520840)) (node (lf 135801968418983) (lf 1116985074618466344) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191327264458147414166) (lf 1004413778987139114) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162371) (lf 134154915053576) (lf 3162371) (lf 3162371))) (node (node (lf 10330428900450345598984) (lf 9298023783451228373008) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 139101174472891) (lf 864793389479493690) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443547845) (lf 891820484734795844) (lf 16443547845) (lf 16443547845)) (node (lf 3424567) (lf 81370840170516) (lf 3424567) (lf 3424567))) (node (node (lf 8191210140627507527822) (lf 927847081589604376) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 4765294601) (lf 138554572243040) (lf 4765294601) (lf 4765294601)) (node (lf 9224480056519836713138) (lf 1098993765584724050) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3309933) (lf 118758396756006) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13624500363) (lf 1116999921649516590) (lf 9002947954557074407474) (lf 13624500363)) (node (lf 1071961176664260750) (lf 9150566931048665137180) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410953375891) (lf 76973062479884) (lf 120410953375891) (lf 120410953375891)) (node (lf 114852675792889672658419772) (lf 118759201587208) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5570207763) (lf 6198808649475800924176) (lf 972892981386952772) (lf 5570207763)) (node (lf 4362543145) (lf 9297996778346138517550) (lf 4362543145) (lf 4362543145)) (node (lf 14698569931) (lf 108864469516336) (lf 14698569931) (lf 14698569931)) (node (lf 3408145) (lf 828739301008605196) (lf 3408145) (lf 3408145))) (node (node (lf 14698373275) (lf 9298275985030361579536) (lf 14698373275) (lf 14698373275)) (node (lf 1564847) (lf 9150512907644345892928) (lf 1564847) (lf 1564847)) (node (lf 8121032745) (lf 122608700719172) (lf 8121032745) (lf 8121032745)) (node (lf 3227973) (lf 7674692292762348781588) (lf 3227973) (lf 3227973))) (node (node (lf 319523) (lf 131955623100440) (lf 319523) (lf 319523)) (node (lf 12175328513094792527882) (lf 122606955347976) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136905641205973) (lf 134155384815720) (lf 136905641205973) (lf 136905641205973)) (node (lf 3391869) (lf 972885283060613162) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 7674755355251759988778) (lf 286725)) (node (lf 1876101) (lf 119853210615832) (lf 1876101) (lf 1876101)) (node (lf 13893197963) (lf 122607894986760) (lf 13893197963) (lf 13893197963)) (node (lf 1117027414004498644) (lf 76969035268104) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 9887580933094851559428) (lf 963877534855512118) (lf 7453331383668640809016) (lf 9887580933094851559428)) (node (lf 35737416572945) (lf 1117024659453181980) (lf 35737416572945) (lf 35737416572945)) (node (lf 8929188018558074372242) (lf 860280997248581652) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980598973) (lf 882806686598234120) (lf 16980598973) (lf 16980598973))) (node (node (lf 14161191059) (lf 7600761199080276983824) (lf 1098997069488488516) (lf 14161191059)) (node (lf 8120639513) (lf 1080969475362652206) (lf 8120639513) (lf 8120639513)) (node (lf 2072795) (lf 114355585286192) (lf 2072795) (lf 2072795)) (node (lf 3375385) (lf 7231925394598193938444) (lf 3375385) (lf 3375385))) (node (node (lf 33537050976269) (lf 864776894657298456) (lf 33537050976269) (lf 33537050976269)) (node (lf 35737953509409) (lf 9298113881832055013440) (lf 35737953509409) (lf 35737953509409)) (node (lf 7315742763) (lf 909835982755938374) (lf 7315742763) (lf 7315742763)) (node (lf 3457353) (lf 7453367392674450538516) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1089541) (lf 1116999919636250640) (lf 891816085010481200) (lf 1089541)) (node (lf 1035927981531660455) (lf 1080956280014962716) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 61028197556295) (lf 122609640030216) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577781975) (lf 936830091722391560) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286285) (lf 954870336271843392) (lf 972888582535069752) (lf 1286285)) (node (lf 4094107699) (lf 1080963977401778216) (lf 4094107699) (lf 4094107699)) (node (lf 14295916693) (lf 81371108990996) (lf 14295916693) (lf 14295916693)) (node (lf 2105583) (lf 103361341259784) (lf 2105583) (lf 2105583))) (node (node (lf 117108525670547) (lf 9297915697060171284496) (lf 1098997070293794896) (lf 117108525670547)) (node (lf 94902964506261946789871642) (lf 1080983769014026286) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1585320401457250336) (lf 118759201955890) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490079) (lf 972885281047347212) (lf 3490079) (lf 3490079))) (node (node (lf 12684861589) (lf 131952669949976) (lf 12684861589) (lf 12684861589)) (node (lf 614467) (lf 963883576398102606) (lf 614467) (lf 614467)) (node (lf 16175194319) (lf 945866978798223434) (lf 16175194319) (lf 16175194319)) (node (lf 3424597) (lf 118757188796436) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4765048839) (lf 136352529055768) (lf 118760812396592) (lf 4765048839)) (node (lf 12416524455) (lf 1080963976596471836) (lf 12416524455) (lf 12416524455)) (node (lf 1712209) (lf 860278797688422412) (lf 1712209) (lf 1712209)) (node (lf 136905641107641) (lf 91266444738568) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 13892968591) (lf 131955624009812) (lf 9002893916859104002108) (lf 13892968591)) (node (lf 65424767508519) (lf 1080977171541508136) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426781003847) (lf 1098983323579875366) (lf 65426781003847) (lf 65426781003847)) (node (lf 8658067521) (lf 118760812396552) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429642899) (lf 837748701971038224) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026781) (lf 1080980471015964726) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 1004413780195098684) (lf 1925315) (lf 1925315)) (node (lf 3178801) (lf 765693303735009300) (lf 3178801) (lf 3178801))) (node (node (lf 1564833) (lf 131953609588760) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 1117024663211278420) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852679219) (lf 114356189388880) (lf 7852679219) (lf 7852679219)) (node (lf 3514795) (lf 828753597881057318) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138699) (lf 878301994170105896) (lf 972880885550907442) (lf 1138699)) (node (lf 12617859212) (lf 7896134290838605381660) (lf 12617859212) (lf 12617859212)) (node (lf 63228026183699) (lf 1004413776973873164) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980598971) (lf 114354578391048) (lf 16980598971) (lf 16980598971))) (node (node (lf 114909770817677) (lf 783705503086870544) (lf 972886384317087812) (lf 114909770817677)) (node (lf 1515577) (lf 7084369475098456277038) (lf 1515577) (lf 1515577)) (node (lf 136354006221012) (lf 118758665084970) (lf 136354006221012) (lf 136354006221012)) (node (lf 3293443) (lf 7231790286609372577804) (lf 3293443) (lf 3293443))) (node (node (lf 6107144219) (lf 1080980468465827856) (lf 6107144219) (lf 6107144219)) (node (lf 16980123837) (lf 1080980471284400186) (lf 16980123837) (lf 16980123837)) (node (lf 7047274535) (lf 936856481008582724) (lf 7047274535) (lf 7047274535)) (node (lf 3440955) (lf 7231925398996240449556) (lf 3440955) (lf 3440955))) (node (node (lf 6509830173) (lf 131954280759320) (lf 6509830173) (lf 6509830173)) (node (lf 5436383241) (lf 14966128703) (lf 5436383241) (lf 5436383241)) (node (lf 8389599349) (lf 14497079404) (lf 8389599349) (lf 8389599349)) (node (lf 3277173) (lf 909820588183650346) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 118758665191466) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553314) (lf 138546787385368) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1712331) (lf 107758515421192) (lf 1712331) (lf 1712331)) (node (lf 8121147507) (lf 891789696731021320) (lf 8121147507) (lf 8121147507))) (node (node (lf 1206980094170578948) (lf 1135014320695902262) (lf 846777892263657528) (lf 1206980094170578948)) (node (lf 1369129474381381648) (lf 6862972514117985091624) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 64327135158341) (lf 1004406080929234964) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153060609606975676) (lf 945857082320945160) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 7748434236364146507923) (lf 9150287701274697891856) (lf 909835983359918150) (lf 7748434236364146507923)) (node (lf 66524279021593) (lf 927837187193028654) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980287645) (lf 12818645040) (lf 16980287645) (lf 16980287645)) (node (lf 3490073) (lf 7674674273965792755724) (lf 3490073) (lf 3490073))) (node (node (lf 10478020867438799962124) (lf 85768349646872) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 96718788228421268288176160) (lf 9298122889031309770816) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040943787) (lf 118760544133190) (lf 16040943787) (lf 16040943787)) (node (lf 3293515) (lf 882786898073387028) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409392645) (lf 107214061027352) (lf 103361072824368) (lf 1409392645)) (node (lf 1384489) (lf 7600842270470639566876) (lf 1384489) (lf 1384489)) (node (lf 114912858300615) (lf 12818645000) (lf 114912858300615) (lf 114912858300615)) (node (lf 2039929) (lf 81371108376584) (lf 2039929) (lf 2039929))) (node (node (lf 5301739535) (lf 131954483134528) (lf 9002956965054864048184) (lf 5301739535)) (node (lf 7852236851) (lf 837761896110571560) (lf 7852236851) (lf 7852236851)) (node (lf 14564368581) (lf 105014500917286) (lf 14564368581) (lf 14564368581)) (node (lf 2056431) (lf 936856480001851400) (lf 2056431) (lf 2056431))) (node (node (lf 116558702747794) (lf 7822203192758487072784) (lf 1098993765584797778) (lf 116558702747794)) (node (lf 94905178124557991190806554) (lf 1117024660661141550) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 876645) (lf 122607492759602) (lf 876645) (lf 876645)) (node (lf 3227943) (lf 891789699013197836) (lf 3227943) (lf 3227943))) (node (node (lf 270359) (lf 837765192095219736) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 1117005965339394126) (lf 1663171) (lf 1663171)) (node (lf 16040911055) (lf 122610043666506) (lf 16040911055) (lf 16040911055)) (node (lf 3490135) (lf 1098959680724369428) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13355901063) (lf 878294296783290396) (lf 115455700910128) (lf 13355901063)) (node (lf 10994736881380117200906) (lf 837755299040804892) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6510223377) (lf 122604942131212) (lf 6510223377) (lf 6510223377)) (node (lf 9445854497302812229816) (lf 828755793682972680) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 26939175854093) (lf 131955758227542) (lf 909830485801779260) (lf 26939175854093)) (node (lf 93696104730989123407757334) (lf 1080980470076440616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 1004403883382341674) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249050873) (lf 114356189265928) (lf 17249050873) (lf 17249050873))) (node (node (lf 963870385950048390) (lf 7600923328666862616592) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570860061) (lf 131953609932854) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315726437) (lf 118759873044540) (lf 7315726437) (lf 7315726437)) (node (lf 3326257) (lf 801722100888240148) (lf 3326257) (lf 3326257))) (node (node (lf 1564827) (lf 927843783054671896) (lf 1564827) (lf 1564827)) (node (lf 1035945575865442498) (lf 1117010363385905238) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443662547) (lf 1098992666073096272) (lf 16443662547) (lf 16443662547)) (node (lf 3342691) (lf 7674728331454972461094) (lf 3342691) (lf 3342691)))) (node (node (node (lf 5033287691) (lf 1116985074618228776) (lf 7674728338052042227762) (lf 5033287691)) (node (lf 91277957943849737030778894) (lf 9298086840443081441308) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102158438020455122562727954) (lf 118760074739724) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846250171) (lf 7248150536) (lf 16846250171) (lf 16846250171))) (node (node (lf 936836693155233932) (lf 927820693310210064) (lf 909834883848290372) (lf 936836693155233932)) (node (lf 8120639543) (lf 9150404811357684154414) (lf 8120639543) (lf 8120639543)) (node (lf 16644776148) (lf 93465736896554) (lf 16644776148) (lf 16644776148)) (node (lf 3211529) (lf 666609717644263436) (lf 3211529) (lf 3211529))) (node (node (lf 10537361547) (lf 981863890047156240) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 1135009369001033786) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 118760409915460) (lf 16577781959) (lf 16577781959)) (node (lf 3408193) (lf 6936804515414115024916) (lf 3408193) (lf 3408193))) (node (node (lf 4362346513) (lf 981897974504865816) (lf 4362346513) (lf 4362346513)) (node (lf 1477237857751449608) (lf 105013292728328) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 8389566549) (lf 134154915053663) (lf 8389566549) (lf 8389566549)) (node (lf 3424633) (lf 7231952432688632627242) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597573) (lf 878297594512916496) (lf 97863514603568) (lf 1597573)) (node (lf 100617059377319) (lf 6420223628153316507676) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663117) (lf 122608834625544) (lf 1663117) (lf 1663117)) (node (lf 7986798679) (lf 747678904554258440) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537246859) (lf 981891933633462330) (lf 7674728341350577111096) (lf 10537246859)) (node (lf 133603213631667) (lf 1080959579355201576) (lf 133603213631667) (lf 133603213631667)) (node (lf 1531287650685304852) (lf 909808494965243924) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1056863) (lf 1098979471933243400) (lf 1056863) (lf 1056863))) (node (node (lf 1946361877) (lf 6862945479326081286160) (lf 118760544206918) (lf 1946361877)) (node (lf 136902151184553) (lf 954858784957300782) (lf 136902151184553) (lf 136902151184553)) (node (lf 794719) (lf 860288695843356722) (lf 794719) (lf 794719)) (node (lf 3391773) (lf 7231970430594467725324) (lf 3391773) (lf 3391773))) (node (node (lf 103914386186389) (lf 783718697226534936) (lf 103914386186389) (lf 103914386186389)) (node (lf 869299194305118368) (lf 131954281021504) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 200118431989860) (lf 122608834904134) (lf 200118431989860) (lf 200118431989860)) (node (lf 3440975) (lf 972888580119150612) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1155205) (lf 105557613084696) (lf 936856480001851440) (lf 1155205)) (node (lf 31338833174537) (lf 9150368772665060474908) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532717255) (lf 7248535560) (lf 131405532717255) (lf 131405532717255)) (node (lf 13872496543863466164280) (lf 828753594659684360) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9731956875) (lf 963883583041880142) (lf 1098979471933636664) (lf 9731956875)) (node (lf 7852204053) (lf 7600923341861002149928) (lf 7852204053) (lf 7852204053)) (node (lf 119311307415701) (lf 1004410480183771174) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023647) (lf 107759387836424) (lf 2023647) (lf 2023647))) (node (node (lf 1237015) (lf 9150368766067990708240) (lf 134148204101736) (lf 1237015)) (node (lf 138001260109995) (lf 7896071254737473241142) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 891813887665029176) (lf 1892581) (lf 1892581)) (node (lf 3162411) (lf 9002956940865608237068) (lf 3162411) (lf 3162411))) (node (node (lf 221199) (lf 95663954444312) (lf 221199) (lf 221199)) (node (lf 11953940565910645915652) (lf 9298276019115222040654) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140753663541456) (lf 111057922941002) (lf 140753663541456) (lf 140753663541456)) (node (lf 3440987) (lf 846767993437683750) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1140924423) (lf 927848736091652124) (lf 134154915053616) (lf 1140924423)) (node (lf 12550758539) (lf 7600923335263932383260) (lf 12550758539) (lf 12550758539)) (node (lf 16174948497) (lf 1004406080392364044) (lf 16174948497) (lf 16174948497)) (node (lf 8389615731) (lf 118758664650760) (lf 8389615731) (lf 8389615731))) (node (node (lf 44533509398541) (lf 16107724896) (lf 9002956967253887303740) (lf 44533509398541)) (node (lf 101717107859607) (lf 981877084186689576) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 891817740988891178) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249018049) (lf 1098993765584617480) (lf 17249018049) (lf 17249018049))) (node (node (lf 10330320810210796666888) (lf 864770299735310352) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8389107741) (lf 1135039059707527222) (lf 8389107741) (lf 8389107741)) (node (lf 7315693637) (lf 122608163848252) (lf 7315693637) (lf 7315693637)) (node (lf 3506485) (lf 936830091722620948) (lf 3506485) (lf 3506485))) (node (node (lf 1826967) (lf 131953878056984) (lf 1826967) (lf 1826967)) (node (lf 8486466157489704943750) (lf 1117012562409160794) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846315731) (lf 122609640210514) (lf 16846315731) (lf 16846315731)) (node (lf 3178861) (lf 891803992664358950) (lf 3178861) (lf 3178861)))) (node (node (node (lf 11476787339) (lf 95663954616366) (lf 9002893911361545863218) (lf 11476787339)) (node (lf 131403384938639) (lf 963856088607408156) (lf 131403384938639) (lf 131403384938639)) (node (lf 118211795902611) (lf 76972794044428) (lf 118211795902611) (lf 118211795902611)) (node (lf 70926889558125) (lf 882803388063301640) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1543675923) (lf 131951059206160) (lf 936856481612562500) (lf 1543675923)) (node (lf 31339772715033) (lf 837765194645454894) (lf 31339772715033) (lf 31339772715033)) (node (lf 12765696389844703002698) (lf 122608163455024) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293453) (lf 972868788372684812) (lf 3293453) (lf 3293453))) (node (node (lf 14698111123) (lf 1134986279256850448) (lf 14698111123) (lf 14698111123)) (node (lf 1581247) (lf 7822347334334842257472) (lf 1581247) (lf 1581247)) (node (lf 8121032807) (lf 122608700686404) (lf 8121032807) (lf 8121032807)) (node (lf 3547567) (lf 828743702276407316) (lf 3547567) (lf 3547567))) (node (node (lf 12953329821) (lf 1135020364117164056) (lf 12953329821) (lf 12953329821)) (node (lf 50033081278475) (lf 91265840758792) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104664576213) (lf 14966161512) (lf 139104664576213) (lf 139104664576213)) (node (lf 3187075) (lf 7305793452179133595690) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204363) (lf 954870333050617872) (lf 118759604289584) (lf 1204363)) (node (lf 127005875314855) (lf 7600815248872875294748) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613965) (lf 114362027737096) (lf 1613965) (lf 1613965)) (node (lf 16712130775) (lf 828743699054886920) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537279629) (lf 1135014320964337722) (lf 882806689282687032) (lf 10537279629)) (node (lf 133053390700723) (lf 7084369471799921393704) (lf 133053390700723) (lf 133053390700723)) (node (lf 134704738771155) (lf 118757188689940) (lf 134704738771155) (lf 134704738771155)) (node (lf 974943) (lf 936852081955274760) (lf 974943) (lf 974943))) (node (node (lf 1946329093) (lf 7895963147455695224848) (lf 1098997069891141706) (lf 1946329093)) (node (lf 136352328261800) (lf 963865984212058158) (lf 136352328261800) (lf 136352328261800)) (node (lf 1827035) (lf 1004410480989077554) (lf 1827035) (lf 1827035)) (node (lf 3522845) (lf 9002857861673805905932) (lf 3522845) (lf 3522845))) (node (node (lf 103914654638229) (lf 927833887449874456) (lf 103914654638229) (lf 103914654638229)) (node (lf 1153027620231119008) (lf 1135039060378615872) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1957999) (lf 1099000917913403462) (lf 1957999) (lf 1957999)) (node (lf 3162451) (lf 9002947938064399990804) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1613957) (lf 117660831105048) (lf 107759387836464) (lf 1613957)) (node (lf 57728186064937) (lf 7600878299267658596380) (lf 57728186064937) (lf 57728186064937)) (node (lf 8191291231262545068174) (lf 134155384815624) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905775554745) (lf 909818389160312840) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11745222795) (lf 1135020368882270286) (lf 7748515319844572790844) (lf 11745222795)) (node (lf 11363716799950966112276) (lf 1080969474959999016) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 16443416725) (lf 122610043371558) (lf 16443416725) (lf 16443416725)) (node (lf 9445859000902036996286) (lf 118760543928328) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838675991) (lf 1080963975791165456) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150619963546) (lf 9150449851752004452406) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 122607895412792) (lf 1925351) (lf 1925351)) (node (lf 3326251) (lf 747678905225494548) (lf 3326251) (lf 3326251))) (node (node (lf 86441664369572614215221262) (lf 837769590141796376) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5839118407) (lf 1080983771564163156) (lf 5839118407) (lf 5839118407)) (node (lf 140753663541456) (lf 1004418179583852624) (lf 140753663541456) (lf 140753663541456)) (node (lf 3408225) (lf 91266444820518) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1677860873) (lf 107212853477404) (lf 7231952437086679138354) (lf 1677860873)) (node (lf 1548459) (lf 864776896805077020) (lf 1548459) (lf 1548459)) (node (lf 63228026200147) (lf 891817738975625228) (lf 63228026200147) (lf 63228026200147)) (node (lf 8255135803) (lf 103358119936008) (lf 8255135803) (lf 8255135803))) (node (node (lf 82209907429036952849072140) (lf 138554572824700) (lf 103361341620284) (lf 82209907429036952849072140)) (node (lf 9076653869361651925158) (lf 1134999473396383784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 936853737262678058) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195139) (lf 7248609288) (lf 3195139) (lf 3195139))) (node (node (lf 10330428900450345582600) (lf 927820694518611984) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12685107357) (lf 1080969476167958586) (lf 12685107357) (lf 12685107357)) (node (lf 2007269) (lf 1004411581708681284) (lf 2007269) (lf 2007269)) (node (lf 3506487) (lf 81371108605972) (lf 3506487) (lf 3506487))) (node (node (lf 1318945) (lf 954868679756480536) (lf 1318945) (lf 1318945)) (node (lf 7047094343) (lf 1135043453861691488) (lf 7047094343) (lf 7047094343)) (node (lf 2007157) (lf 1099000918718709842) (lf 2007157) (lf 2007157)) (node (lf 3342701) (lf 91266713714726) (lf 3342701) (lf 3342701)))) (node (node (node (lf 7453250302387237781643) (lf 1135014320159031342) (lf 118759202029618) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 9298140883638609985564) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605092909203) (lf 122604942622732) (lf 133605092909203) (lf 133605092909203)) (node (lf 14020102025499227619388) (lf 97863514603528) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 5570453523) (lf 6420169578360718196752) (lf 945863680867319876) (lf 5570453523)) (node (lf 4362543129) (lf 7600923345159537033262) (lf 4362543129) (lf 4362543129)) (node (lf 16846119123) (lf 122608834625584) (lf 16846119123) (lf 16846119123)) (node (lf 3440913) (lf 846753699786522636) (lf 3440913) (lf 3440913))) (node (node (lf 8043618171440365453450) (lf 756690501989793816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 9298086860234290741312) (lf 1581121) (lf 1581121)) (node (lf 13282196222757368004648) (lf 1098986074036666436) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260741) (lf 972880883537641492) (lf 3260741) (lf 3260741))) (node (node (lf 352291) (lf 1117009263874179096) (lf 352291) (lf 352291)) (node (lf 12175328519691862294538) (lf 12818186248) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104664461525) (lf 134148204101727) (lf 139104664461525) (lf 139104664461525)) (node (lf 3416479) (lf 882798992432857130) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548869) (lf 3408255) (lf 972888581595545642) (lf 548869)) (node (lf 15302197380) (lf 1135026961187029016) (lf 15302197380) (lf 15302197380)) (node (lf 129207314800843) (lf 105015977410568) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135041812513980628) (lf 828739301008310280) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9887580933094851559428) (lf 107214598307894) (lf 7674692312553558081592) (lf 9887580933094851559428)) (node (lf 11215908654132681310224) (lf 1135039057962696732) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8929206032956583854226) (lf 105013292957716) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 17249050869) (lf 891813885987192840) (lf 17249050869) (lf 17249050869))) (node (node (lf 12013723795) (lf 7822122127965194256400) (lf 107759388131396) (lf 12013723795)) (node (lf 35737953443865) (lf 9150449847353957941294) (lf 35737953443865) (lf 35737953443865)) (node (lf 1794205) (lf 122609505796144) (lf 1794205) (lf 1794205)) (node (lf 3408153) (lf 801717706465624076) (lf 3408153) (lf 3408153))) (node (node (lf 85835946946058649289785356) (lf 927827290380009496) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 70922862534705) (lf 963875879816708160) (lf 70922862534705) (lf 70922862534705)) (node (lf 8255266891) (lf 1004413780866187334) (lf 8255266891) (lf 8255266891)) (node (lf 3162443) (lf 7674728321559367811092) (lf 3162443) (lf 3162443)))) (node (node (node (lf 872488965) (lf 1135014318145765392) (lf 936852081955274800) (lf 872488965)) (node (lf 1035923583082487942) (lf 9150341751067296202780) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 43435743043599) (lf 14497079304) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577781943) (lf 945837291111350280) (lf 16577781943) (lf 16577781943))) (node (node (lf 1171471) (lf 963877535526600768) (lf 909828286778523704) (lf 1171471)) (node (lf 3825623061) (lf 9150404808059149271080) (lf 3825623061) (lf 3825623061)) (node (lf 134704470319301) (lf 122605479493652) (lf 134704470319301) (lf 134704470319301)) (node (lf 2105567) (lf 1098981670956531720) (lf 2105567) (lf 2105567))) (node (node (lf 117108525670533) (lf 6715398548333900709904) (lf 1098992666073170000) (lf 117108525670533)) (node (lf 94905178124558541550665770) (lf 131953073061934) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1585337444088922144) (lf 105015306682418) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3522847) (lf 882782499758440460) (lf 3522847) (lf 3522847))) (node (node (lf 12684861581) (lf 1116985074618007576) (lf 12684861581) (lf 12684861581)) (node (lf 680003) (lf 9298122896727891165262) (lf 680003) (lf 680003)) (node (lf 16175194287) (lf 1004418179181199434) (lf 16175194287) (lf 16175194287)) (node (lf 3359063) (lf 1098997066267262996) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208351879) (lf 138546786885656) (lf 111057654333488) (lf 11208351879)) (node (lf 12349415590) (lf 9150404801462079504412) (lf 12349415590) (lf 12349415590)) (node (lf 6510223439) (lf 1004393985764278284) (lf 6510223439) (lf 6510223439)) (node (lf 141303956054201) (lf 91266713174024) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7600842263877932630150) (lf 1135023662652096547) (lf 972886383780216892) (lf 7600842263877932630150)) (node (lf 93694038668630720082395158) (lf 9150512894450206359592) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 47834326425623) (lf 1099000915765919782) (lf 47834326425623) (lf 47834326425623)) (node (lf 8658034785) (lf 111057654333448) (lf 8658034785) (lf 8658034785))) (node (node (lf 12282159239) (lf 1080966174814453776) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311931) (lf 9150539923744552026166) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 936852082962071612) (lf 1990851) (lf 1990851)) (node (lf 3211569) (lf 7231889370199221420052) (lf 3211569) (lf 3211569))) (node (node (lf 1826977) (lf 1116992771199516696) (lf 1826977) (lf 1826977)) (node (lf 118211393151111) (lf 1135039061720793172) (lf 118211393151111) (lf 118211393151111)) (node (lf 7718199347) (lf 122609505992784) (lf 7718199347) (lf 7718199347)) (node (lf 3539297) (lf 7231970444888118886438) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1006739467) (lf 878307491728326696) (lf 846774593460338738) (lf 1006739467)) (node (lf 1433647) (lf 927827291588378652) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222141603906) (lf 936825694683004940) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315739) (lf 115454224236552) (lf 16846315739) (lf 16846315739))) (node (node (lf 87970662170764) (lf 819734300642705424) (lf 891820485338775620) (lf 87970662170764)) (node (lf 4362543159) (lf 7822239238048180518958) (lf 4362543159) (lf 4362543159)) (node (lf 14564376788) (lf 122610043404330) (lf 14564376788) (lf 14564376788)) (node (lf 3318163) (lf 7674512144379207122956) (lf 3318163) (lf 3318163))) (node (node (lf 6107389979) (lf 963849491537641488) (lf 6107389979) (lf 6107389979)) (node (lf 139101174472861) (lf 963872581281824826) (lf 139101174472861) (lf 139101174472861)) (node (lf 6912794663) (lf 1004417079266902084) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 7674647256766074994708) (lf 3506491) (lf 3506491))) (node (node (lf 2214797329) (lf 1116998268757737496) (lf 2214797329) (lf 2214797329)) (node (lf 7046995977) (lf 105012755791880) (lf 7046995977) (lf 7046995977)) (node (lf 66528306045013) (lf 14496399455) (lf 66528306045013) (lf 66528306045013)) (node (lf 3309941) (lf 945849385739485226) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1106053) (lf 107215269134371) (lf 1098971775352242218) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 136355548954648) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027415693) (lf 122608700391432) (lf 14027415693) (lf 14027415693)) (node (lf 8121147495) (lf 118756651139080) (lf 8121147495) (lf 8121147495))) (node (node (lf 1206980094371930116) (lf 878307492936286266) (lf 9002857885863061717048) (lf 1206980094371930116)) (node (lf 1466419) (lf 7084333443002902364200) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 882810540257738772) (lf 46734814781461) (lf 46734814781461)) (node (lf 1056891) (lf 118759604289544) (lf 1056891) (lf 1056891))) (node (node (lf 1220629) (lf 9297861653864642740240) (lf 972891882009526342) (lf 1220629)) (node (lf 106115288719529) (lf 1080977171944161326) (lf 106115288719529) (lf 106115288719529)) (node (lf 2072733) (lf 6980100144) (lf 2072733) (lf 2072733)) (node (lf 3522841) (lf 972878683977482252) (lf 3522841) (lf 3522841))) (node (node (lf 10478020865789331144716) (lf 131951864545304) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 96718788228421268019740704) (lf 981890278326222912) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846250155) (lf 122610043633734) (lf 16846250155) (lf 16846250155)) (node (lf 3342667) (lf 9002893894868871446548) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 107214597963800) (lf 1098981670956531760) (lf 4630618117)) (node (lf 31339370061863) (lf 7822203199355556839452) (lf 31339370061863) (lf 31339370061863)) (node (lf 131405666967751) (lf 6980100104) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528306077753) (lf 1098959680723648520) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301723147) (lf 1116999922857476160) (lf 118759604682808) (lf 5301723147)) (node (lf 7852154901) (lf 1080966176425066536) (lf 7852154901) (lf 7852154901)) (node (lf 16443449557) (lf 860285396503117862) (lf 16443449557) (lf 16443449557)) (node (lf 2056415) (lf 945863679390810120) (lf 2056415) (lf 2056415))) (node (node (lf 116558232961156) (lf 7895990169053459496976) (lf 14496399464) (lf 116558232961156)) (node (lf 103916399648923) (lf 1135039059170656302) (lf 103916399648923) (lf 103916399648923)) (node (lf 876647) (lf 1099000916571226162) (lf 876647) (lf 876647)) (node (lf 3309863) (lf 891789699281633292) (lf 3309863) (lf 3309863))) (node (node (lf 270351) (lf 864786790262095896) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 1135020364117311566) (lf 1728707) (lf 1728707)) (node (lf 16040911023) (lf 111063493050442) (lf 16040911023) (lf 16040911023)) (node (lf 3539287) (lf 765703203097755686) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13356032135) (lf 878297595318222876) (lf 1098993765584617520) (lf 13356032135)) (node (lf 12550791339) (lf 1080966175619760156) (lf 12550791339) (lf 12550791339)) (node (lf 16174948559) (lf 1004400582834143244) (lf 16174948559) (lf 16174948559)) (node (lf 1121531563521802424) (lf 882798990016725000) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 26939175854089) (lf 1135024762163740707) (lf 972891881338437692) (lf 26939175854089)) (node (lf 101717107957927) (lf 9150539916047970631720) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415315) (lf 1004406082405629994) (lf 135804250415315) (lf 135804250415315)) (node (lf 17249050865) (lf 114356457701384) (lf 17249050865) (lf 17249050865))) (node (node (lf 31337759301653) (lf 7822284257551779889168) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575901) (lf 1116992771199860790) (lf 4362575901) (lf 4362575901)) (node (lf 7852597349) (lf 122610043551804) (lf 7852597349) (lf 7852597349)) (node (lf 3375413) (lf 846758097833033748) (lf 3375413) (lf 3375413))) (node (node (lf 1826971) (lf 954865381221548056) (lf 1826971) (lf 1826971)) (node (lf 963883583311200390) (lf 1135024762163822678) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443662515) (lf 118761349439570) (lf 16443662515) (lf 16443662515)) (node (lf 3424613) (lf 972885282792177702) (lf 3424613) (lf 3424613)))) (node (node (node (lf 5033385995) (lf 878301994572759086) (lf 972885283597484082) (lf 5033385995)) (node (lf 96218744414351) (lf 954848889352650780) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020456222074355730) (lf 118756651819020) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846119099) (lf 134148203610120) (lf 16846119099) (lf 16846119099))) (node (node (lf 114359947894926) (lf 954842291477086224) (lf 909834884116725828) (lf 114359947894926)) (node (lf 35737953558569) (lf 9297978763947629002798) (lf 35737953558569) (lf 35737953558569)) (node (lf 1794139) (lf 1099000916034355242) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 9002677717688710758412) (lf 3178765) (lf 3178765))) (node (node (lf 12550643867) (lf 1080983767000760336) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 1117024661466447930) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 122610043617348) (lf 16577781927) (lf 16577781927)) (node (lf 3440961) (lf 7231952420594004721684) (lf 3440961) (lf 3440961))) (node (node (lf 6509830161) (lf 113256140750872) (lf 6509830161) (lf 6509830161)) (node (lf 1477237857751433224) (lf 81370235961352) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 112434676557187077582389332) (lf 134155385634932) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3449251) (lf 828755796904312874) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138823) (lf 878301992559493136) (lf 846777889042399280) (lf 1138823)) (node (lf 96218610196615) (lf 6715371533333206204444) (lf 96218610196615) (lf 96218610196615)) (node (lf 1712325) (lf 111063492804616) (lf 1712325) (lf 1712325)) (node (lf 7986667575) (lf 765693303332175880) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155211) (lf 107214866743354) (lf 7748515317645549535288) (lf 1155211)) (node (lf 133602945163411) (lf 9150368779262130241576) (lf 133602945163411) (lf 133602945163411)) (node (lf 1531287650685190164) (lf 936830092729516052) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1007735) (lf 882808885621522440) (lf 1007735) (lf 1007735))) (node (node (lf 46731190542357) (lf 7084306408210998558736) (lf 108858899759174) (lf 46731190542357)) (node (lf 105565532897448) (lf 1080980470479093806) (lf 105565532897448) (lf 105565532897448)) (node (lf 778331) (lf 1004403883919212594) (lf 778331) (lf 778331)) (node (lf 3440925) (lf 7674692288364302270476) (lf 3440925) (lf 3440925))) (node (node (lf 10537361557) (lf 819747494782369816) (lf 10537361557) (lf 10537361557)) (node (lf 1153027620231151800) (lf 1116998268757999680) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 200119438647402) (lf 108864469827654) (lf 200119438647402) (lf 200119438647402)) (node (lf 3457359) (lf 9002920916466635718676) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221601413) (lf 107215269134360) (lf 945863679390810160) (lf 13221601413)) (node (lf 57728185999399) (lf 9297942725255005323292) (lf 57728185999399) (lf 57728185999399)) (node (lf 113813078204559) (lf 14966161416) (lf 113813078204559) (lf 113813078204559)) (node (lf 13872528070710259417144) (lf 846767993437601800) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9731956871) (lf 981897981551394894) (lf 7305793462074738245692) (lf 9731956871)) (node (lf 7852236821) (lf 7822284270745919422504) (lf 7852236821) (lf 7852236821)) (node (lf 134704738771093) (lf 1004411579695415334) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023615) (lf 1098986069003108360) (lf 2023615) (lf 2023615))) (node (node (lf 1677910035) (lf 9297942718657935556624) (lf 1677910035) (lf 1677910035)) (node (lf 7010609527555859234970) (lf 8043645207327418089526) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 1004418177973239864) (lf 1925349) (lf 1925349)) (node (lf 3195179) (lf 118756651892748) (lf 3195179) (lf 3195179))) (node (node (lf 778267) (lf 131953072652312) (lf 778267) (lf 778267)) (node (lf 15369674949) (lf 963886874932985940) (lf 15369674949) (lf 15369674949)) (node (lf 17181843694) (lf 1098989367538212938) (lf 17181843694) (lf 17181843694)) (node (lf 3539291) (lf 882796790993518630) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1677795333) (lf 963877533110681628) (lf 7248609328) (lf 1677795333)) (node (lf 15772115115) (lf 7822284264148849655836) (lf 15772115115) (lf 15772115115)) (node (lf 131955422773392) (lf 882810539720867852) (lf 131955422773392) (lf 131955422773392)) (node (lf 8389615707) (lf 93465468026888) (lf 8389615707) (lf 8389615707))) (node (node (lf 44533509398537) (lf 136352529055840) (lf 118759873118268) (lf 44533509398537)) (node (lf 135802102669479) (lf 1080983768611373096) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 909832139498405930) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248952513) (lf 14496366600) (lf 17248952513) (lf 17248952513))) (node (node (lf 10330428900450345598996) (lf 1080969473349386256) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953559227) (lf 9298276005921082507318) (lf 12953559227) (lf 12953559227)) (node (lf 7852564549) (lf 1099000917242314812) (lf 7852564549) (lf 7852564549)) (node (lf 3359031) (lf 945837291111579668) (lf 3359031) (lf 3359031))) (node (node (lf 1564815) (lf 1116994970222805016) (lf 1564815) (lf 1564815)) (node (lf 5436399685) (lf 1135026961187078234) (lf 5436399685) (lf 5436399685)) (node (lf 16846315699) (lf 115455969452114) (lf 16846315699) (lf 16846315699)) (node (lf 3195245) (lf 945847188192903206) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11476885643) (lf 107214061436974) (lf 891810589734125618) (lf 11476885643)) (node (lf 855780147877691534) (lf 1080981568782778396) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133604958691475) (lf 122604942589964) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727329366077) (lf 891810587452260360) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1812111379) (lf 1116971880478343184) (lf 936856481880997956) (lf 1812111379)) (node (lf 66524279136297) (lf 1080966176827719726) (lf 66524279136297) (lf 66524279136297)) (node (lf 12765696389844703002650) (lf 107764957872176) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326221) (lf 747674510937079820) (lf 3326221) (lf 3326221))) (node (node (lf 12550627467) (lf 1117024658647875600) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 927847082797678656) (lf 1564859) (lf 1564859)) (node (lf 8121032805) (lf 107764958199876) (lf 8121032805) (lf 8121032805)) (node (lf 3178821) (lf 9002839851673342902292) (lf 3178821) (lf 3178821))) (node (node (lf 12953329809) (lf 981901273039798296) (lf 12953329809) (lf 12953329809)) (node (lf 12175328519692063694914) (lf 122606686879752) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 139104933028069) (lf 134153237332072) (lf 139104933028069) (lf 139104933028069)) (node (lf 3219847) (lf 7453367404769078444074) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597579) (lf 963877532305375248) (lf 101162049536048) (lf 1597579)) (node (lf 100617059360903) (lf 7822176177757792567324) (lf 100617059360903) (lf 100617059360903)) (node (lf 114362766885004) (lf 114355585286152) (lf 114362766885004) (lf 114362766885004)) (node (lf 16712130743) (lf 846758097832804360) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537279629) (lf 927848738507571264) (lf 9002893914660080746552) (lf 10537279629)) (node (lf 133053122240658) (lf 7822239234749645635624) (lf 133053122240658) (lf 133053122240658)) (node (lf 119311307530389) (lf 105013293416468) (lf 119311307530389) (lf 119311307530389)) (node (lf 115457138689183988937637950) (lf 945859281344233480) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 46731190509573) (lf 756683908678221840) (lf 111057923014730) (lf 46731190509573)) (node (lf 1531963) (lf 1080981569990737966) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 1004413779524010034) (lf 1827031) (lf 1827031)) (node (lf 3359007) (lf 7305793435686459179020) (lf 3359007) (lf 3359007))) (node (node (lf 10805813397) (lf 954855485616750616) (lf 10805813397) (lf 10805813397)) (node (lf 1597507) (lf 9298276011418640646208) (lf 1597507) (lf 1597507)) (node (lf 7449731119) (lf 936859785985917002) (lf 7449731119) (lf 7449731119)) (node (lf 3227987) (lf 972892978165727252) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1105927) (lf 119859854393368) (lf 1098986069003108400) (lf 1105927)) (node (lf 57727649128457) (lf 7822239228152575868956) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092566125297806) (lf 860268902083624972) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905775325369) (lf 936839987327189000) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13892706443) (lf 116554675683363) (lf 972885284268572732) (lf 13892706443)) (node (lf 1387172460931514388) (lf 9150449844055423057960) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 134704470204565) (lf 105014501376038) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105473) (lf 108858631045128) (lf 2105473) (lf 2105473))) (node (node (lf 3691175955) (lf 9150404794865009737744) (lf 3691175955) (lf 3691175955)) (node (lf 9224227823600260169882) (lf 9298023804341949300790) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 1099000916973879352) (lf 1990887) (lf 1990887)) (node (lf 3359023) (lf 7231871355800711905300) (lf 3359023) (lf 3359023))) (node (node (lf 1319067) (lf 864791188308672536) (lf 1319067) (lf 1319067)) (node (lf 6912860231) (lf 131955623198804) (lf 6912860231) (lf 6912860231)) (node (lf 17181843664) (lf 118761215221840) (lf 17181843664) (lf 17181843664)) (node (lf 3440993) (lf 1098969576328527910) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2751602697) (lf 131954482839580) (lf 972878686527619122) (lf 2751602697)) (node (lf 1400973) (lf 1080969474154692636) (lf 1400973) (lf 1400973)) (node (lf 50033483997203) (lf 1004411577950584844) (lf 50033483997203) (lf 50033483997203)) (node (lf 16980599027) (lf 107756703318024) (lf 16980599027) (lf 16980599027))) (node (node (lf 82209907429036952849072136) (lf 1135043458626453624) (lf 1098981670956892220) (lf 82209907429036952849072136)) (node (lf 9076653869361651925142) (lf 1117024660258488360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 936842187357421610) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3219847) (lf 134148204068872) (lf 3219847) (lf 3219847))) (node (node (lf 1946378259) (lf 1080977169930895376) (lf 1946378259) (lf 1946378259)) (node (lf 16980091067) (lf 9150449853951027707962) (lf 16980091067) (lf 16980091067)) (node (lf 1876165) (lf 909834889686761540) (lf 1876165) (lf 1876165)) (node (lf 3522871) (lf 1098959680723877908) (lf 3522871) (lf 3522871))) (node (node (lf 2214830105) (lf 963875879145439256) (lf 2214830105) (lf 2214830105)) (node (lf 5436399625) (lf 1135043461646352504) (lf 5436399625) (lf 5436399625)) (node (lf 8121131123) (lf 14497079400) (lf 8121131123) (lf 8121131123)) (node (lf 3285391) (lf 1098969576328986662) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1155085) (lf 878304194132918326) (lf 1098997068280528946) (lf 1155085)) (node (lf 35737416622121) (lf 131951865102364) (lf 35737416622121) (lf 35737416622121)) (node (lf 133605361344659) (lf 1098955282677751820) (lf 133605361344659) (lf 133605361344659)) (node (lf 14020102025499227553852) (lf 97863783038984) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10134659219) (lf 6715317483540607893520) (lf 945863681135755332) (lf 10134659219)) (node (lf 8120705081) (lf 7822284274044454305838) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956382669815962) (lf 111063492804656) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3457297) (lf 882782497342357516) (lf 3457297) (lf 3457297))) (node (node (lf 1286173) (lf 783712100156669976) (lf 1286173) (lf 1286173)) (node (lf 35738222010417) (lf 954868680561950784) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925227) (lf 1098986069003329604) (lf 1925227) (lf 1925227)) (node (lf 3293509) (lf 846758100785922068) (lf 3293509) (lf 3293509))) (node (node (lf 417827) (lf 1135023662652096536) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 105015306240008) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9298276040563618513108) (lf 134155384815724) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3506557) (lf 882798992701292586) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 90119) (lf 3441023) (lf 909820590197129258) (lf 90119)) (node (lf 1368103) (lf 16106913816) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 122608163454984) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135043461982748884) (lf 846753699786227720) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1206973497100812292) (lf 131954483052598) (lf 972880885953560632) (lf 1206973497100812292)) (node (lf 1369129474381430824) (lf 9298275991627431346204) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8929206034056095482002) (lf 1004400583371014164) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249050813) (lf 909828284765110280) (lf 17249050813) (lf 17249050813))) (node (node (lf 12013756563) (lf 702640713149677584) (lf 1098986069003403332) (lf 12013756563)) (node (lf 66524816023593) (lf 9298023799943902789678) (lf 66524816023593) (lf 66524816023593)) (node (lf 2072789) (lf 122609640030256) (lf 2072789) (lf 2072789)) (node (lf 3424537) (lf 6936804511016068513804) (lf 3424537) (lf 3424537))) (node (node (lf 10477894764999764770828) (lf 954848888546885656) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 96716463925156082222497824) (lf 1080981571198697536) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7181262891) (lf 936857586962661446) (lf 7181262891) (lf 7181262891)) (node (lf 3244363) (lf 972885281584218132) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 107212852920344) (lf 945859281344233520) (lf 1409359877)) (node (lf 1035927981128999046) (lf 9297915703657241051164) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 100949364644900102929465358) (lf 14496292872) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577650871) (lf 118757188075528) (lf 16577650871) (lf 16577650871))) (node (node (lf 1140973579) (lf 981891934036115520) (lf 972891881070002232) (lf 1140973579)) (node (lf 7852204083) (lf 9297978760649094119464) (lf 7852204083) (lf 7852204083)) (node (lf 117112149942421) (lf 1099000914557960212) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105535) (lf 891820483057057800) (lf 2105535) (lf 2105535))) (node (node (lf 85771907383428) (lf 6862972500923845558288) (lf 118761349546066) (lf 85771907383428)) (node (lf 94905178124558541550665754) (lf 1116988373153349678) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450596896) (lf 97863514972210) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3162407) (lf 882782500026875916) (lf 3162407) (lf 3162407))) (node (node (lf 6936696433977169445004) (lf 1134999473395925016) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1614019) (lf 981897974907617358) (lf 1614019) (lf 1614019)) (node (lf 16040943823) (lf 118760813355082) (lf 16040943823) (lf 16040943823)) (node (lf 3424599) (lf 81371109064724) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355835527) (lf 138546787147800) (lf 118761215098928) (lf 13355835527)) (node (lf 1400875) (lf 9297978754052024352796) (lf 1400875) (lf 1400875)) (node (lf 5436465169) (lf 860280996711710732) (lf 5436465169) (lf 5436465169)) (node (lf 1153058410315284696) (lf 1098969576328445960) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1187857) (lf 117660831187030) (lf 891816087292264508) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 9298086847040151207976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12617996332616565440534) (lf 105014769352746) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8658034753) (lf 1098989367538040840) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429642887) (lf 9150422809263519252496) (lf 14429642887) (lf 14429642887)) (node (lf 4094124061) (lf 963870382258569270) (lf 4094124061) (lf 4094124061)) (node (lf 1089999768121016514) (lf 1004418178241675324) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3244337) (lf 972870987932844052) (lf 3244337) (lf 3244337))) (node (node (lf 1269911) (lf 1135007169977434136) (lf 1269911) (lf 1269911)) (node (lf 127007486173319) (lf 981902372954128470) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577896691) (lf 114362027966544) (lf 16577896691) (lf 16577896691)) (node (lf 3162467) (lf 846767996390572070) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2885787659) (lf 131954482937896) (lf 9002857882564526833714) (lf 2885787659)) (node (lf 26941189349415) (lf 1080977170736201756) (lf 26941189349415) (lf 26941189349415)) (node (lf 102157552558725185994768402) (lf 945832893937762316) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315707) (lf 14495907848) (lf 16846315707) (lf 16846315707))) (node (node (lf 936836693155233932) (lf 837748699420622864) (lf 891820485607211076) (lf 936836693155233932)) (node (lf 3825655849) (lf 819750796135940142) (lf 3825655849) (lf 3825655849)) (node (lf 136354006221012) (lf 105014769811498) (lf 136354006221012) (lf 136354006221012)) (node (lf 3326211) (lf 7748299120674179547148) (lf 3326211) (lf 3326211))) (node (node (lf 85232590957988797898440714) (lf 1080981567977472016) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16980091037) (lf 131953878368314) (lf 16980091037) (lf 16980091037)) (node (lf 16040911047) (lf 945863686705791044) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 972875385979420692) (lf 3350935) (lf 3350935))) (node (node (lf 4362346521) (lf 1135012667535654936) (lf 4362346521) (lf 4362346521)) (node (lf 7047094281) (lf 76972189384712) (lf 7047094281) (lf 7047094281)) (node (lf 8121131109) (lf 14967046252) (lf 8121131109) (lf 8121131109)) (node (lf 3252619) (lf 93465468076074) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 107212047581200) (lf 882803388063301680) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 138554572242968) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663173) (lf 108864469516296) (lf 1663173) (lf 1663173)) (node (lf 8121147479) (lf 76972793364488) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321394720907) (lf 927848738104918074) (lf 7305793459875714990136) (lf 86321394720907)) (node (lf 3959873587) (lf 7822203205952626606120) (lf 3959873587) (lf 3959873587)) (node (lf 64327135158293) (lf 1004410478975811604) (lf 64327135158293) (lf 64327135158293)) (node (lf 1056887) (lf 101162049536008) (lf 1056887) (lf 1056887))) (node (node (lf 1677893651) (lf 6420223621556246741008) (lf 936857581124190278) (lf 1677893651)) (node (lf 136902151184567) (lf 9150512897748741242926) (lf 136902151184567) (lf 136902151184567)) (node (lf 138553096568988) (lf 12818677808) (lf 138553096568988) (lf 138553096568988)) (node (lf 3244315) (lf 828739304229896204) (lf 3244315) (lf 3244315))) (node (node (lf 10478020867438799912972) (lf 1116978477548142616) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 106115557171361) (lf 1080983770221985856) (lf 106115557171361) (lf 106115557171361)) (node (lf 15772246187) (lf 108864469794886) (lf 15772246187) (lf 15772246187)) (node (lf 3359055) (lf 972886381095862292) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630683653) (lf 107214866432024) (lf 891820483057057840) (lf 4630683653)) (node (lf 26940786663433) (lf 783712103512260636) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912858267791) (lf 14966128648) (lf 114912858267791) (lf 114912858267791)) (node (lf 13872528070710259515496) (lf 765703198936973320) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5301723143) (lf 1135014321366990912) (lf 118759604715576) (lf 5301723143)) (node (lf 4094107669) (lf 9150422822457658785832) (lf 4094107669) (lf 4094107669)) (node (lf 14564368533) (lf 860290894061338662) (lf 14564368533) (lf 14564368533)) (node (lf 2056383) (lf 118760409694216) (lf 2056383) (lf 2056383))) (node (node (lf 954848892909928580) (lf 783705506442493968) (lf 134154915053672) (lf 954848892909928580)) (node (lf 138001394393267) (lf 9298276001523035996206) (lf 138001394393267) (lf 138001394393267)) (node (lf 942187) (lf 1004406083345154104) (lf 942187) (lf 942187)) (node (lf 3326247) (lf 909804097522712588) (lf 3326247) (lf 3326247))) (node (node (lf 778273) (lf 927837185984806936) (lf 778273) (lf 778273)) (node (lf 1613893) (lf 1117024662808625230) (lf 1613893) (lf 1613893)) (node (lf 16040714415) (lf 111057654505546) (lf 16040714415) (lf 16040714415)) (node (lf 3359067) (lf 801731996492890150) (lf 3359067) (lf 3359067)))) (node (node (node (lf 891803995751956615) (lf 878301993364799516) (lf 14496366640) (lf 891803995751956615)) (node (lf 11745452171) (lf 9150422815860589019164) (lf 11745452171) (lf 11745452171)) (node (lf 14027448465) (lf 1004403881369075724) (lf 14027448465) (lf 14027448465)) (node (lf 1153058410315055288) (lf 891806189405683720) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 26939175837705) (lf 1117012567442522202) (lf 936852083566051388) (lf 26939175837705)) (node (lf 101717107957911) (lf 963862685677174824) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 882810541734133802) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249050817) (lf 1098992666072973320) (lf 17249050817) (lf 17249050817))) (node (node (lf 31337759285257) (lf 7896071233846752313360) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389140541) (lf 1135007169977778230) (lf 8389140541) (lf 8389140541)) (node (lf 7047258181) (lf 105015977771068) (lf 7047258181) (lf 7047258181)) (node (lf 3391797) (lf 882786895388868628) (lf 3391797) (lf 3391797))) (node (node (lf 1237135) (lf 981886979388424216) (lf 1237135) (lf 1237135)) (node (lf 1035941177349128326) (lf 9298276023513268551766) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577880275) (lf 122610043732050) (lf 16577880275) (lf 16577880275)) (node (lf 3211625) (lf 882796793409601574) (lf 3211625) (lf 3211625)))) (node (node (node (lf 5033517067) (lf 864786790262095907) (lf 882803390479368242) (lf 5033517067)) (node (lf 131403384971431) (lf 1080980469271134236) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410953392339) (lf 122610043158540) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298289549712696230074) (lf 828760191729549320) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 114359947894924) (lf 981863889643962384) (lf 9002920942854914785348) (lf 114359947894924)) (node (lf 35737953558553) (lf 7084387489496965791790) (lf 35737953558553) (lf 35737953558553)) (node (lf 67626072694859) (lf 105015306240048) (lf 67626072694859) (lf 67626072694859)) (node (lf 3195149) (lf 747674507178983436) (lf 3195149) (lf 3195149))) (node (node (lf 14698127515) (lf 131951059795984) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 1135039059975962682) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 107764958167108) (lf 15503777959) (lf 15503777959)) (node (lf 3506497) (lf 7748461254658811691028) (lf 3506497) (lf 3506497))) (node (node (lf 6510092321) (lf 131955220398104) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 122605478772744) (lf 1663051) (lf 1663051)) (node (lf 139104933028083) (lf 12818677864) (lf 139104933028083) (lf 139104933028083)) (node (lf 3506553) (lf 7231970447087142141994) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204359) (lf 878307490117713936) (lf 882806686598234160) (lf 1204359)) (node (lf 127005338443943) (lf 6862945485923151052828) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027366541) (lf 111057050353672) (lf 14027366541) (lf 14027366541)) (node (lf 16712130803) (lf 81367081844744) (lf 16712130803) (lf 16712130803))) (node (node (lf 86321394720901) (lf 131954483085370) (lf 972885284000137272) (lf 86321394720901)) (node (lf 133603213598867) (lf 9297942731852075089960) (lf 133603213598867) (lf 133603213598867)) (node (lf 14564368595) (lf 1004417076045676564) (lf 14564368595) (lf 14564368595)) (node (lf 1007711) (lf 891816085010481160) (lf 1007711) (lf 1007711))) (node (node (lf 1677893637) (lf 7600815242275805528080) (lf 1098987168515031110) (lf 1677893637)) (node (lf 136352328261814) (lf 9150539919346505515054) (lf 136352328261814) (lf 136352328261814)) (node (lf 778327) (lf 1004406082942500914) (lf 778327) (lf 778327)) (node (lf 3473693) (lf 972880883000770572) (lf 3473693) (lf 3473693))) (node (node (lf 12684861595) (lf 837761893560287256) (lf 12684861595) (lf 12684861595)) (node (lf 9445602264933595545760) (lf 1135012667535917120) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1639378441399517284) (lf 108858899685446) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3490127) (lf 972891878654083092) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1220741) (lf 113262784528408) (lf 118760409694256) (lf 1220741)) (node (lf 57727112241161) (lf 6863008536317934354460) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532684431) (lf 134153237331976) (lf 131405532684431) (lf 131405532684431)) (node (lf 13872528070710125199416) (lf 882796790993436680) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 11745239183) (lf 113262784675918) (lf 7453367414664683094076) (lf 11745239183)) (node (lf 1387141674337452052) (lf 7896071247040891846696) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 16443416773) (lf 909832139229970470) (lf 16443416773) (lf 16443416773)) (node (lf 1958111) (lf 909835981346619400) (lf 1958111) (lf 1958111))) (node (node (lf 1677910023) (lf 7084369458605781860368) (lf 1677910023) (lf 1677910023)) (node (lf 9224227824150620029098) (lf 864791190456238134) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 101162049855544) (lf 1990885) (lf 1990885)) (node (lf 3244331) (lf 76973062553612) (lf 3244331) (lf 3244331))) (node (node (lf 188431) (lf 1116988373152940056) (lf 188431) (lf 188431)) (node (lf 1026937276495052932) (lf 1080981572540874836) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175186128) (lf 1099000918181838922) (lf 16175186128) (lf 16175186128)) (node (lf 3318163) (lf 945847186716229670) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2751537157) (lf 85768349704220) (lf 134148204068912) (lf 2751537157)) (node (lf 102816082649227) (lf 7896071240443822080028) (lf 102816082649227) (lf 102816082649227)) (node (lf 1728595) (lf 882782499154460684) (lf 1728595) (lf 1728595)) (node (lf 8389615675) (lf 97859890708488) (lf 8389615675) (lf 8389615675))) (node (node (lf 82209907356971112272592904) (lf 138551552344160) (lf 118759873151036) (lf 82209907356971112272592904)) (node (lf 100617327796375) (lf 131952670408744) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 909820589593149482) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1157563659344281792) (lf 14496399368) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 10330428896601853558792) (lf 9150449830861283524624) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115557187741) (lf 7896071256936496496698) (lf 106115557187741) (lf 106115557187741)) (node (lf 13134604257418583777348) (lf 891820491177246788) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3408183) (lf 118757188304916) (lf 3408183) (lf 3408183))) (node (node (lf 1826959) (lf 1135009369000722456) (lf 1826959) (lf 1826959)) (node (lf 7047012421) (lf 136355548954720) (lf 7047012421) (lf 7047012421)) (node (lf 16309182643) (lf 122609640243282) (lf 16309182643) (lf 16309182643)) (node (lf 3244397) (lf 118758396723238) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13624369291) (lf 131954482987054) (lf 936846586007912498) (lf 13624369291)) (node (lf 1071961176664260774) (lf 9150548916650155622428) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605361377491) (lf 105012756578316) (lf 133605361377491) (lf 133605361377491)) (node (lf 14020102025499227619436) (lf 936846584397053960) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3422724115) (lf 1134986279256260624) (lf 9002947964452679057476) (lf 3422724115)) (node (lf 66524279136281) (lf 9150422825756193669166) (lf 66524279136281) (lf 66524279136281)) (node (lf 12765696389844702937114) (lf 122608700391472) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3375377) (lf 972870987395973132) (lf 3375377) (lf 3375377))) (node (node (lf 14698111115) (lf 1135039057157390352) (lf 14698111115) (lf 14698111115)) (node (lf 1564855) (lf 1080977173152120896) (lf 1564855) (lf 1564855)) (node (lf 7047258153) (lf 107759388057668) (lf 7047258153) (lf 7047258153)) (node (lf 3195205) (lf 7231970434992514236436) (lf 3195205) (lf 3195205))) (node (node (lf 105563922071696) (lf 116554675683352) (lf 105563922071696) (lf 105563922071696)) (node (lf 12175256455500754599946) (lf 105014769303560) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104933028053) (lf 134148204068959) (lf 139104933028053) (lf 139104933028053)) (node (lf 3375485) (lf 7674728333653995716650) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1597587) (lf 107212048171024) (lf 101162317971504) (lf 1597587)) (node (lf 127005875364007) (lf 7895963154052764991516) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 122609505796104) (lf 1695823) (lf 1695823)) (node (lf 16577880279) (lf 882786895388639240) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187981) (lf 954868679756480547) (lf 7674737348549831868472) (lf 1187981)) (node (lf 133053390676114) (lf 7896026211044618059816) (lf 133053390676114) (lf 133053390676114)) (node (lf 14295916741) (lf 81370840555540) (lf 14295916741) (lf 14295916741)) (node (lf 2105595) (lf 118759872757768) (lf 2105595) (lf 2105595))) (node (node (lf 5704491029) (lf 1080956279209656336) (lf 1098989367538286666) (lf 5704491029)) (node (lf 33539064487979) (lf 9298122879135705120814) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 936853737799548978) (lf 1827023) (lf 1827023)) (node (lf 3408159) (lf 7674728317161321299980) (lf 3408159) (lf 3408159))) (node (node (lf 12684894365) (lf 963862685005709336) (lf 12684894365) (lf 12684894365)) (node (lf 565315) (lf 954876377143345230) (lf 565315) (lf 565315)) (node (lf 16175194347) (lf 936859779543466058) (lf 16175194347) (lf 16175194347)) (node (lf 3277139) (lf 945837292588253204) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2617319431) (lf 13087014936) (lf 118760543928368) (lf 2617319431)) (node (lf 57728185999369) (lf 7896026204447548293148) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125265038) (lf 666609717040283660) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303956283609) (lf 945847186716147720) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 11745222791) (lf 116561319559252) (lf 882808888037507132) (lf 11745222791)) (node (lf 1499191) (lf 9298023796645367906344) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 122606687420454) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8658067577) (lf 108858899480584) (lf 8658067577) (lf 8658067577))) (node (node (lf 5838921751) (lf 9297978747454954586128) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 927841585239539766) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 882810542942093372) (lf 1892547) (lf 1892547)) (node (lf 3408175) (lf 972868788909555732) (lf 3408175) (lf 3408175))) (node (node (lf 1319063) (lf 954863182198259736) (lf 1319063) (lf 1319063)) (node (lf 5302181895) (lf 1117009263874277460) (lf 5302181895) (lf 5302181895)) (node (lf 1990771) (lf 122610043715664) (lf 1990771) (lf 1990771)) (node (lf 3473761) (lf 801732000116785190) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2751668233) (lf 1116999920441557020) (lf 9002839868166017318962) (lf 2751668233)) (node (lf 12684976269) (lf 9150449837458353291292) (lf 12684976269) (lf 12684976269)) (node (lf 63228026216531) (lf 909832137485139980) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980599019) (lf 108856349163528) (lf 16980599019) (lf 16980599019))) (node (node (lf 82209907429036952849055752) (lf 702640708586242064) (lf 7453376426261984362564) (lf 82209907429036952849055752)) (node (lf 9076653869361651826838) (lf 1135039058768003112) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 1004418177033715754) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227907) (lf 134148204101640) (lf 3227907) (lf 3227907))) (node (node (lf 1946378251) (lf 9150512881256066826256) (lf 1946378251) (lf 1946378251)) (node (lf 139100906021021) (lf 9298023806540972556346) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 909834883244310596) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 6789203541226405904404) (lf 3359035) (lf 3359035))) (node (node (lf 2214830097) (lf 981890277923356696) (lf 2214830097) (lf 2214830097)) (node (lf 7047012361) (lf 122604942254092) (lf 7047012361) (lf 7047012361)) (node (lf 8389566579) (lf 14496366687) (lf 8389566579) (lf 8389566579)) (node (lf 3482023) (lf 828755793683021866) (lf 3482023) (lf 3482023)))) (node (node (node (lf 15944059559947) (lf 878307492667850806) (lf 1098976173398753330) (lf 15944059559947)) (node (lf 26941189333009) (lf 1116978477548699676) (lf 26941189333009) (lf 26941189333009)) (node (lf 8929206034056162730178) (lf 1099000914021089292) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 14020102025498824900668) (lf 1098976173398310920) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 10403094675) (lf 6862891436130552741904) (lf 118760409989188) (lf 10403094675)) (node (lf 3825541145) (lf 7896071250339426730030) (lf 3825541145) (lf 3825541145)) (node (lf 1794261) (lf 122609103093808) (lf 1794261) (lf 1794261)) (node (lf 3490065) (lf 118756651433996) (lf 3490065) (lf 3490065))) (node (node (lf 33537051025421) (lf 819740897712504856) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221944865) (lf 1080980471687053376) (lf 35738221944865) (lf 35738221944865)) (node (lf 7449976939) (lf 1099000917779185732) (lf 7449976939) (lf 7449976939)) (node (lf 3342661) (lf 9002857866071852417044) (lf 3342661) (lf 3342661))) (node (node (lf 1384581) (lf 117654187327512) (lf 1384581) (lf 1384581)) (node (lf 14698537163) (lf 122607492284424) (lf 14698537163) (lf 14698537163)) (node (lf 1135043461982863588) (lf 666609712007053320) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3539325) (lf 7453376411968333201450) (lf 3539325) (lf 3539325)))))))
set_option maxRecDepth 524288 in
private def p32668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a293c1e30a26149c3dd87fb0e2605840c487f90cae19ec3dc88030ebe0ab4193432b86da0caa191c36d06450c9e1b6832686530db419444f58a2a13d2263c517098d132628b84c88853146421443f787460fda1fdc3a307f50fd61d183f488d70e9423552558a261492290c5130a41148e2898522a27f07bc89f522d86ea48b2905c3732415483e1ba920ea4330eb490c51e58b0e47928e1c5d7238546061cf9180a3430db48d0413186f204c213bc37904ed110628f8440880f0eac203443b8a3e10ea21cc51f087110fe28f843e85b70ddc16d42df86ee0b7a170c37705c111fe1d6847e867b0dd419e433786ea0cda19ac3750669121e1d6848689030eb424043d187520f4226fc51d09bd137628e84dc89b7147426d42dd86ee0b728a6c37522990f4e1d483d2879f0ea41e743cb87520f2a1e6c3a9079912161d6848489af147426b44d98a3a13621cac37307290e5e1b9839687270dcc1c944fd8a3613f291dc3a9247548561d69214a4a7156c8e3436583e60d928bfc51d22fd46161bb9184a4a30554927c7bd0e0f1fb4383524d820604ba38fc71f0375492e29e85fe8e631fb439852498eb61eae3e187aa8eb31fb43ac52478b4a16d2922c16d034d490e11082232483003429982048fcb1df43f2523f83e60e6291ec56d0c9109ce35d827303b148ee026856f07a548e605f80bb004144fe28986c90a4943e60ba913e9f3b3e74247848b1f0d3e767ce849121f1120e1d68482a46f05840c450fb8922123c87d52358d8a489c919c1e324631f140c4871b8ee61c6a917c1650cb6116427a522d8cc60cda294c5130a5148ae2d0859f0a8d48a63de87eb8fda1faa913c51303c61492912d225244e26641788994a44f0c2417b8a9aa44b0c2c17a83071379486e90d8b7ea4473a8470781831c51486e5c38459171d120e2eb848285e70bcc90d522182d6024c0d3521f8d9a1a2a653cca71bb612346bf50d39efe434c24690c2a09b40f47ae848d2099120e084848286730dd419c521d8b06019c29882490f961cee3b3873a85e70bcc18282ef15490bce55e82f31675486e4e289a505da279290cc1030909485e28e84e6a42b146c28e847ea42715b42b486baa423093419b520f8cc60ce2906c58303f646328cfc6cd233d482e3678396a4130eb4241433b86ea0cea903c3750cc60cea902c6bf0bc619ea13dc37904f5480e1b981f3072547de8fb91fca40309dc8ffc5ad0b52151a8fec1fb00ce092a8fdd1fb21fe0f7c87151fb87ca0f6488951f984860b7411451f78f9e1bb28fad1f51cb2034477c51f581a6035470251f3806e049a8f8c6a90d3e193a8f7c23d045e3bd28f6ce451cd608c476d51eb9f6a08dc81c51618746161c8b091e4a3d300b48f151e786ea17242e68336a3cb07ec037824aa3c7154c1d947338aa6160c1cf81fb00ce00b4125873307651df63db877ca3c3157401d8204a3bf156c2ff51dd8d12476e2568600a3b31dfc380c7670e01475e29d853d0cdd475629a85370cdd453e2b7914ea3a7047c0c4436586ca47463678398a39f1b0c1c451cd83ea0e623cfc5510f3d472e8db86cb0d7547261d4851f0a3a0f4a077c06f049103a607781c101d1471e01b8204a38b02e407351c38212121a164c36f0591470601480251e3d46fe1d4804701860f4a14ac02122a60a5416e473d90061cf28dec5130a4e061c8ddc7bb23731fec38951b78cbe19742a351b583ea02dc07651b38b1216c21cdc3730da60c3c1cd51b186e60e6a8d7c1f501dd46b60b184f6887b147c061843ca35702dc07451a38a2607bc8d1852723531dbc3e0c7c30f81469e369865d0bde46961b1868aa34707bc1c651a18cb60594193519f8b3e1aea8cec51b06ea19b435d519b8bae042414e5199816e465e0fa80e4a31b14c48c685968dd71fd437551958b4a16e2328c6630d75193632886a10c99464e3d288030e0546461f29096a31f14c48c6c7d30fe61f1a8c5c5810b2546262c18592a30f19d429551838ef21f5e3f387d68e67460c39951858c4e052416e47858f0a460e3f98774a30315540178491076545fe313814909b545f60f181bb0a4a1c7440187b8a2f71e143f986eca2f304ec307917782b218d48bac70b0f861fba8b9c4b5025545c6226916f8b4616e28b6c1c1037e09ec35882de8263169413d412b82620044095459985a6165602482268a57166429585948b7b45a409345b78b6e1a8c2de516b8b02165a8b4c0ff01fa076221ec5af087909e61bc8278a2cf147c2d784408e5f147c21e46e98dd21cba3c5c78b0e6545963f987848f9f1fcc399479f8cea165a370c6e10f3d1b7636e87cea2c71e1c3f3879ca2c30fe48afc6e50e7145762cb915b8f0a1e2e3f987d28e531fd4394427586f209d2372c6e50f15456625983b68e4f1fcc39343b7874e0eda39bc7e70e6d455e3df86fd8fbe1bf28aac143028e00828a9c145028200821ccc37307314546054828101b9453e0268226a29b0d5c0f9839887170dac1c5460782020a72300c6070a6e18028a5d14b229a0c0c17589bca29b452c59d82e913c9452e17e82e505f627128a4c101228f173414e5145803214fc114514387ae0f9475d51418a7a0a4c114513f8d4e1a7c129833aa27b1a9c34f816d067144ee45588770502208289cc2fb05fa210a89bc0450092076289ac1ef0711) (ReplayFast.packedGroup 6 0x4d72165c2f70272184416553638292137a9b0c1e902b14d7e3078630a6bb04e49adc6c5250b07a4942535983ce0d3c36182fb07114d5e0b6833aa6ab1b548b852cd80b64b329a9c95708922de29a8c97908922eca5d7c445175d4d3e5eb897508922eba9a6c5af018610fa3f2c7e50bd9499605e9264a62704fc989534b833645a29a4c7610ed50e2e0f7838aa68f112c222895ea68b05b490753438b9a180a9a0c16323a54cfe09f861503761d6c16452c9817e087413d528183da4a0406e471583be044c02d92c902b5033623784da819705841b681df019a061406580cf0e1e1c1c0a840cd8e2a1c4438386e7019a054299ec03f041d4c5e2d79316a677016c0ac533983124cde0d88150a66b044c0ee8188a6671c2c3ad47ff8ffe063a998d30703114cbe213932d8f2a1efa995c0a3034d4ca614791a0a64f0a3c193532583d24c7a34ec13f0d394c8e0808298a643052426e473f8f9a1cfa98fd255263b484433d469d8a2e0db430a828f05921d7434e531b815602a458746998f1e1e9434c8428a63348e413d5317818609ea98ac159036e0372989c61505914ba609c844b25d14c4600b8126a61f4a2c3c947998e1a1e62986c2950a8d4c2e12d92248e2f037438b8188a5ef0c348d886a10d464bda984c71b03154c1e38c87648df71bec06b53058e0e1c3a981c75105794c0601f8563239d4bfe1278278a5fb0db43af86e7064e04cc97dc28d05b94bd6109827704ea1ac497a46e58852109c2b086e507f54be620584fca5ef084c13d92f5839e0b7a979c56f009a0f4296bc35525ad4bc6126922581864892977c08725db1bd43bf52eb8dc61ce293ac11124e94ba61749286a5cf081c12252b986ea4ae2972d0d91ef6124485e52c5888616da913c1e3022a4b1491352e3897a0eda92ec1ef24b94b86080812ca5bf14d42a0860282d7094c0b552dd822a061a3d8c7b10f754b6e38c876e81b702ac06d52d98d9a46523eec5a30fb94b5e94c824d073206f40e09292a5ab1aac93352d383820e62968c7a5259f1ee4294416b852200820b4c16902d60082966c13902b14b2e0fa91d08d331a6426452c98df60372963c529258b493c0ad52c38b2e4b0637a87daa57f1b342da52bd8c3e1aea95dc59d084d4ae63338339256f174435d52b58d9a491a959c6d507314ac62ce82688dcb1b9438e52af805a022a956c58d04b14aae335833aa553171c30152a7849a499c0e49206a54b02a414080daa547466c27e52a18b5e499a94fc6fd0f7e148a94ec6c10a514a6e36a9246a533093434f86a30676072493352978832098a94ac7070f7a148a949d2670d560cea948c559076d4a3e3e6876a8f071e0c3df528da51a1a84923528d84260b7c0e78130a5171e9c264528980b60372943c1ed00b64a16294924f02b14a0e36e87d48df71c1c37d5281a2ae14a293fc38924b2056293ed15305bd49ee3e08528a4f302c421452778cda13f293ac15d031149ce22985b6a4e302640488020a4df0eec936c615027e1322935c66702e20a5c19e5269816e499e12682788fff1c5438381548e3f46e438f471b8e361ffa932c40300f5498e04f80eaa4c302dc13c438b8d920e2a92fc7c10e814976364838b24b746a429452598e161dba92bc3bb07d548be2d28278a44b16bc13c47178dfa1c5a90ec6e10ef548463e687ba8e771cec3905201895e04aa8fcc6e70f71478e0f991b0a39f1b8c38e51bd83761f1a8d6c5a3087d468e32a87c2a33f02ac06e517d8d8249528b6c48b1e9d45862d28276a2a304242eb829ea26b39ac2a98e5c9017003400b812e901301f4074467d8cf6154433e427386f209ca403c1fb243920168fc8224852b0ddc14a48038a2645f2400c37924011fee0f191bc8ff33e7488145258d8a14921b5c36b23451fd628a922e8fe7197c8cf47ed80de45823f3c37924210bce91282f28fc70dac8e747df873e478a077c58701dd1f7636a85b88f8714548d647b7838645b21c6c36b071909a61b88268849707ec125424983f609221fec3a307f91e5e0f5915085970dbc165420f83f2083a105c1f9041508360fc820c842307e410843f987460fe2163c36f058d0b161b782c4864b0db4192426b86e209aa3b9c36b22690e261b58388870f0dac1c343b3873e0eca234c3a508d111961d2846488db0e942364467874a119a27bc51509ed109e28c842689e7145427947138ee61c4a3b8c7730ee11d763b9875c8e1b1dcc38641bb8f8606ea38cc7c30e311d9e3e187968dff1f0c37f470b8f861c2a005c76700151d2e3b3874a8deb1d9c37a46e38f6e1b8a379c7b70de51e563ef87948f071f7c3c145578fda155a3d1c7ed0f451d463f687508f4f1fb43d347818fda1e023e6c7fb0ff11ec63fd87b08f431fec3d047618ff61d823a7c7fb0e9d1c8e40187228dcf200c37347af90061eba3d2c8030f491e3e401878e8ebf200c3af475590061d523e5c7dd0fc5059e3f381668f0f1f9c3c347478fce1d1a378c7e70de11d163fa87448a631fcc29846d98fe61b623cdc7f30f351a76405869c8f93201434e47c790121a72392c8070d391c8e400869c8aaf1f342ab45318f8e14c2390c7cb0a611c763e4853083771c8c0dd47138e4a06ea387c72103751b9e38e81ba82cf1c3c0b3400b8dce002a371c6e300151b7e36f800a8db71b6c00546d98db2)) (q (ReplayFast.packedGroup 6 0x1df48c04c0f86ea0ddc65b4c01851a4eba3f6c37506ee4c8a3e8c267050d0d9e24683b2807700ec3f6836718e20094615436780761fb41b38cc10fa2009462d47d186ce00ec3f68cd30aba2f940158beb271a330460783af18ee008c35c81d50d4e070c07285b517f64f6c60087d10fae4b8c2c08d8119851fb601d836719821fb401493b88fdb1fb40ea81c31ade105c0768c471a151fb663b836719821ae40ea86a70386306c6ab8c0f082e16cc3f680ed19f2317c6774c1b86ce33049e583df07b6105c60d47ed83aa070c0768d0118be1fb412e8cda98ef00ec6638c7699a7334c014802518a9334e604802d17c931de63b80251861331e1b38cc1198e105c6e38def07b63652663ccc7005230c2663ccfd06cd00ee1b393d9198600ec6638d0f19a633f69e68d6e99a70d9c35c81d50d4e070c20b85b31b8e03b461880d51a25331e1b38cc1198e4eac6854cc78076330c9ec8367198207540e18c5f01da105c9e58d6e98bf1ae435385b506ce311c62f8d130b0616049e884170822367406a8c14988f35bc62384111b59317e019836704861ae435385b5045633042a58d130b261f5436e93cd0aba105c6008d8701aa303a623c6b906ce33040ea83ef08821a9c2da8d6f1b1e30ac20b8dc1084203544ae403b99864f641b386b903aa1a9c0e180e50b6a00ec6158d0b18e2033c689403b8d721a9c2da81d503860394669803b0b0616046238d81198e4ea467e4c47988e4ea462f4d8186ce344c06780d31812306c2048c149a27090c1bb837312aa24ec9da93cf05ca344a669c367198236541ef8c30807700ec9714c018a96360201dc367048608ac66087d90faa1bcc36e93cd0076157462d8c012756152c6698d818ac215ec9df83b699a70d9c6608c0f19a6033c9d4808700d236029dfc3df277e12c46124c018faa1b743ec86f30fa61f3c1b38cc100ce09240438c01275733e41ef8bfa9803152c121822b06ee0dcc14080cf16724eac60082eb0af5347e68f87d8a7bb4b048b54c5b97ca0f7c62d4d1f8de64eb2677c0d527b9330e1b3837906ee490a3f6c3671986330435c86a7013e09842da8cef181e30245fe8c05082e104418f8c1b182a10843f64cefa7be3464677841727ba035468f53df86ea106c67a8d3f047a0c7c55653dd847a247a9ecc36719824f649dc53db86ee0de41159242a7b30d9c66083e507b2363a9ebc4b502594f5625684eaa7a7019c03493d1999e4ea46ae473b8b0e1cec8f253cf86ea0ddc4a2828f12754f3666093cb9aae0f7c60453c98eb21c3a9e3c1a302514f1636e857aa78704ec9af93c1a2ea05529dfcc370c5a30029dec5410bfd4eee06786d90dda020a9dccc2b07ae303a9dbc00d002e04b2661c37506ee0de41108223002e330a9dac37506ee0de49d9c29b053214f49d8c01704514ebe1ba83771af632dc68c53ad80ce021a9d5ccc10ac2303a9d4c37506f24e9e2c7807904b14e962c18530a747161c1fc538d8486471a93dd27b0eb5330e29e82a099830ddc1bc8cbd8ade01341144caf80de161c1fd4cad80d2022a655c4cb09c932a620d81a6990300ec621c55d076d2fc601d83b686cf0d9c6408c43004a2fc2640c36700020dd41bb825d04c233046548caf0b06330c6409323195a0c7c12587cf197a12f63e992e286cf12f46408367198632ba1b3c4bd271a09841b38c431956320435c81d50d4e070c5f880e50b6a033c484811311e54e36660837506e60da40be825b04c232a4621858319621bd43ed8cbd25c7152c2c94cc386ea0ddc15a82a9198632b465bc5cd053512f666084bd19860ddc1ba9323195a32dc25e8cc30aa24e341bb8375264632b41b983690ce24b8c1308ca91956310c2c180670b2e1f643798087019e2fc29c6c37706ea4c8c65684bd03464e329cfd2c101154e3665b8cc2a5c7330c12d8cb7855632ba25ec37506f24b8c25e812b02fa4e34654825d1886022c0318069196d4e360be8cb10146310a658c067011512f666092e3091212f465885530fbe1dd43bc87cf0fae4e7c130825b188632a4033858327194b8e66092e30dda1f3c9cfd39f188612ec9d0c1a102554e7e657837706ea4c8c656939b195212ec095850d006e156c1ba83790c0a150412c939d803604b29cdc31f23fb160c8fe52e3806e156c12d8ca91982160c37a87db0b26154c9718cb0996f32dc2c78258a71f00e49c7539986ee0dcc9cbc643062d4e562e280fb08d14e4e2549391820604b29c7c55925c54e361ba83730b2e022c9c5c67102fa0da29c4c039076d48662e59218a70f156c102538586ea0ddc14d82990a6e46b6008820488a311448d65383869e1f8a9c0c36d0cae1c8a995c1c103924caa9bfc345027e185414782e505921f8c32dc7550ed111ee29e83cf08f6137a195c65b02ca0caa9bec6d10b694ade2ea92b6a5ff008491c92fea65f09e413d8251042e151a95dc0b125751ea635086b10b691e9632a86c103c64a741a9931c8f2b07b4055932f0a511a4605587a90f4a1e543dc84290d224db298fc6c1263d4dee0f4805b08964b1a9bcc0b3016a00829bbc1610cae0c9a9bac35d240d4dce31282e0a6e31b249b6536f86c20e6206dc1ed0892036a9b6c1ed089614a29b5c1f526d30c4c9b352118eb21d8a820d04107b240e233fd2110cfd4d9e36991b0a6cb1114533535d85ee) (ReplayFast.packedGroup 6 0x30bc2408c5b1856369445e83a50b82354420a8d6109160ecc46087750ef214c43eb85830a56336433a825b1a85354667f807d03ae14740e2851b1b4203ac069896c985701ac2a5848119d230ac694c039188530ae2c080690746176c35b86a50b6a01ac2a5851d185635a43e185c10b261f4c8b2853107f6230422c88c899d31604034851b0efe1de437a8ce898b730bc2578c5b0b0236aa62dcc2f09721224035854b090234a46d28d61074a316c8f44d29985e12bc25c848922ba35b238bc1df0e2d33a63eb808b0b2e32e60be8ca18ce2143a64bc563007e08dc106496d92c625b422c89668303068c28d84bb03011206251848098571a9428e86b3185613943234c2b8766122490b8c2a871b07bc364838d235244fa615cd6d1bda30ac6e744638db2118c2984c2f80d62fbc61783e5191d30be20a8c2e98eb323c1f28bee985f325c1f38bee97c712cc9f348bd8a3a147c2b18561197248ec6c243c188c20f0436c47e5889202ac94047c38a3a147c2b185610f6b32cc91d8d5a8ce7147428f8cbb24763632309c51d09d111ae2c092e282cb1734064c101053d01ae9e787e500d502be65892ed0fbd02b62a9859680d701ac6b98de127ce12ac6f040858dbe1e1c1fc406b9bf201ac24487b480d701ac0148c2e80d737e42aa80af07661dec3e5846b1a52170465080f91ba617b41598113056a01ac3398df280d7354432a8671015e0ecc3ba879b08d204ec3bf86f5073e2f8c288851b0a3e059428780c9238606946d88c7500d601a45cf88bd010a0fc405686d90a62079438783c10c264a2a0b2cd510caa1bd41cf85090192470c6d893ed015e04ec37a8be30a22147c035806910ae299436c83c10f86364a064c4f102ca36c42c7841319d237cc3998c7480d707a492a87bd0f721c1c3d786e702b213dc03580c9010947669148634a387163c2098ce9196231d2650cca11ba718ac28e93da9b8b14240964ca1994237e469485c10aaa0ecc3bd87cb0bda37cc33a8d51034648046f0446b88d634a66e98df91a52125c6f04d298a3a146c1d691c31a5212048ec446b9bf215541d9877b0f961dd43cd85c108ca11ac07c8ca127d637142f6862b27954fae35286b305c619249e5cde1237b12bc90b4dc5994237e405786a50d66146c6e28bb9095e178c3238bd29b8b04ec0f486c11a73494492a4a018f0a1f7a3e1c51d0a3e48ec1e68cbf007a07e400547b58922122c9e58ca08f67004429b83b68b1f146c28f84c580f2163c20341818d12143a08dc5cd053d02be50080af0ce237849e78489095e12ac24b84ad023632846b98dd31bf203e42e091810eea1e6c235865505660ab469c84c51b621f0c20987b30f6a1ebc6f98c750eb21dc43dc867303024c4c9c192551382278418793de898b37849e7811b092e374c2568df90b8212bc65080f9091212ac6b991810eea1e6c2358163015e19548b2802f073e28045f1851d0a22147c9f58dc5083231d46f9818100d219cc1fc84c31b2648ec65f83cd03f200f436c44c3898a130c212842323794fae6f093cf095602bc08d83531aa2110c9f593ed84c231d29f5c3ef00fa10729f3c51d09c94f2e2408dd2a3b30ab4650411b891212bc2558497095a32846b98dd31bf200bc8c080f923b102be35b86a50a3e4f9c650811b015e14349e584430b6627e49f4811f13094fa62228a06a797046c9f38ca11be637142058419082a36c463a8d730056154c9e583b30ef21f5c8b540af82364f9c65089fd015e4f2c6e284151ae5046e08d87e5895a3782057c6b70d4a110c2d98a0e815b02b405786d88237141c50585091322078c28d8a0509124f9c6508df314021a943598df90aa24fa431586470956125c6b98dd302361f7c22f87e4a7d3282c5008a110c1e1b1492a87bd05661fac31a53e7a7ce12bc6f053e79402146c2408dd327ce281422c89fca7cf143409553e58a3a146c9d453e38a3a146c28f83cb079a14ec00a8406a7c30b8418b53df9416178c50453db89d237829ecd1b122954f4632484e8a56302c495853cf8a3a13946f051d9a3b204829e6c0f90b82473a9e5c491091a37e490a8dd2a77f1f7c9768d80a7731bc436f53b5835614a2500c51d0d6e1a942da8a00a75f378461483e707ca36fc20a8d6c890f147428d85bf0b8231a408184868903147428d8480a75704048f952158b964852240c10309014ea61d691c2a6470f945f451dd8cda05e419d515d8b02317e2a98c5e9b8f48a492a4dc18da2193a328c6cd0ca136763e48d958ec20c9a6c7c53d044d361e20f83f89b0301a40434d5789d6344c36886ba82df05bc27e4d1389d6186c27243f980d216041fc4d0f859a089a680c6630d1533f62b1933c8db71ca436d4cf9859a0a72677c581239d336e3139362998f01a42c0915d07f1330e12981750669330610682890e8f1d1c3954cb7987a18c2644c64323b932162c185969907190c3014c3d8ee21fc261bd18f0b25306e60d87d90b2d30066078c3d180230dc1f28df4987b0dd41bb8299053615041bc801b04b2330460787ed00761abc35c86a7196e30f464182610d16322464285b50cea099c5964cb7996e315413082b51a7d32de65b8261056a301660283e51a9d33066ba8c3107ca37ba65bcbe507ca31c263bc77b2301317e1d98c5ba306164a623c5bf053530ae24583b29837))) (q (q (ReplayFast.packedGroup 6 0x485e2f182fd2119485613785b0a41b06f40e480e4a3d307c40d351c98b5e35428e1c42d1aa146f6016915ca2d7160485b510f83e20392243c2cd090e343a767d0f707ca3b3a39dc3a30e75438e8ff932e9fa7145c99f4f3183d24b1a14ac54505290d9e01783668d23111c348479588921e52765c6c126493af60f292cc9d73112c94345278692149a328c3750ca137e601683b29be7154c8b54ded83d64a92292c5130a49379e36a91b099cb05146724c5d8c4e31726f0c23719f9374e1a593769b9f078c94e4dbf873e47a2077c1fb01dd1dce3648772800704340014cbf89524862228c0b908a123164628cbe9b77019c6dbc583049136c601b93c69b5745a40974da18c4e4c826ccc1f326dd364e30882c89b1b09348ee4d898a524cb42144d858d621aac2ec922a9ae7012c1e64d5b9ab60f8c1ee90e29ab73aec1ea8eae88f7005c0a1847a9753356c6b98447175135ce6ad896e8b1316242034d5b889611144ae4d518ace0f3a694c6b90d6214740a384dd19d3011c0ec4ce584320b7a66fc44716e932ee65d8cd999b2034406a8efe99b338340698e669977411c652cec9019e3cc2641c1f1016a076263dccbb18f632941ef8c8298f732ec63d8eab07b63ac265dccd9194a32ec6414cd998f63a9a65dcca507ce4382641cc8321e532961f18ca4996b158c1064ca587ca0f648874c8387ce0f748724c7b98f63b2c1eb8eb898f70f841ea8ebc98eb0f941ec8fd298df4adc14f4c698a3e02e40ec4c63875215bc8db4c5da6c6052424d84dc907720ec2a34c5b83c207ac0f388de989f144c28b8bca9893312408f811313b531264c1811914a9311614782ba98870d8c9654c418b4e151a61bc6ab0e5d0dae364836a985f1b2c3234c2b889e02e40fa926297eb07cc1cb4be382c62d123fac7f50f62148a5efc1e303112d160f1818a92db1b149af47e19b6e163c676477b88b225b43f0877b0d6e1a9428f84b7081e10546d585b31b7e10845d04b238b9a17fa4b6c96d0fc31f8422c83df181925b625893e691a3156c1218204919b2e845de844912c5231622c88c5197612ac9f38cba918b0f5c65948c1849a4dd23f0c3d708b11f0e29b82048f6b156c641477b88b212241ef93e7185119ce2448c8088b31ed422c84ab0ce5116622c83e50ef51ed628e84e50ce5184e32186128ef7147428f87b48bdb0f3400683b68abf2b5c2228ac2890f005c14e44818ac6158424084870f86157c1c08cb50987090c8f044878ac2158c1f28458890325b4352851d0d664f4428e84ad09c9116628e851f182648ec5fa43818a3a147c1e542c1859a0a6a0c0cc2f0007000c0d0812b095e4eba001c00300d631045f1818100d617b462e856118f6152c160837f834604aa160cc7b18fe2d14243848118d20e9435686a50a3a146c345920d1892163c6318581231a23444668459118906062f68c5d058212046348bdf0d6e075c352851d038a144428d851f0ab612ec0c0938d18a60e6462585b504f60394131921b1182163c1bf83810502318c5868b1d164613c427784c28bdb31ec2408c6900d61adc0eb86a50a3a071428d851f24762f8c2f68c7f03020e6462585b504f6039490d88c105022c7458a8459164517b628f851d247631145f1854b090231a41d28037090e30dc3bd87e1168a17b431591bd18dd2d1628d86710cea143c0d18c528ef7158c0fc854b16890b0603581d30d4a1acc627877b05be3114615864918fe18b45f182c0968b14c43e585811892163c63142c1985631fc2408c69006e30dc5a282c1189a040409781a30562314a61bc48b18863162615c1812292314c1518c4c97c712e49918c588ef7147c28e923b18ba1dec03547cb83f6152c9d2477b87be2fa22c9c15524b20e221e0cb9b165a0a044bb4003800601ac1e0840f18e911862509214878301ac1e08003119212043bd859308c2373a2c9c58f0b82164c2308dec8ef712042a5858f0ef633443e18d6903f6160c1d28c368ef7163c3e58ce50ef612bc31592168f970e7c240854b0b1e07ec2c184611b9e164c6f6848b23d21dd44b685308b2701f42c9477b8a9601f467284af0ef6164c676477b8902337c1cf851b091647a43bd87cb0bda19c433a850f034633324b6c5630ac219ca464c4b91a5122f62f48bc48b270604131445f84ce33021e0c06b0782000a22dc01b025d0f0665293e31b320f5c6f38be31af100160808126800730bc1e0806b0d6e1a942da8025005a008c24088bd184623242a5802d000a0004001851d1ac21f0c2c085930fa6459429883fb0b82117c22d8d7f09762eda464c4b90046310a460c51d0a3625b245ecd790972310a1e0cc2f0782379c230c4af27cd11761d992ed01150f06617806b0d6e1a942da88bd0782122425c84bb1b6e45746bf43c1890230ac1e085810a96147c68385930fb21bcc6c080c701a611546dd43c18b0201a42a586a50a3a071428d83c11a2206041cc8cf32436164c3ec86f3069a022a1e0c58100d20e8c2a5851d0a36164c67487d30fb21f5c8b286f307f20fec6c0808b01a6033c0be850f0ce211741d988c1176e117c23083c1231a1b7c2af87c3007a472420a8d8888bb152c28e845908ba116c46486df231a00f42af85612392304a615c48100fa075c28e81c50a36369467f80e51832033c4b648bd8d6e1a942da806b0a96) (ReplayFast.packedGroup 6 0xe22a71c1ed089214a2a70c44326dd510617e9440a9bf058c3734c458272311414782c50e99537629e85410b6150be089834d03ba50bc1c454db84860b823f1c11503ce0d443f1942f8eda1dbc3838719285d53660c4871b8e364812a6bcd5109bd535609c86112781534e0df84daa9a30b7416d81450449533e36094cd822652c2a65c1cf01d952e635586b1052652e417054a1a942137265bc30926b2178c65b54c98bc625b2a63c6c5298153161a380ca85971b14165447188e2136aa61c1bd07315306089937aa97f04ac2758f70a97b1afc0f194aea977150c2d851d382c20d1c8e94d3983d2046469c524fa49e4952a5cc1c7067903ae0f880b9013a113c07554b782260a3ca5ac1552666364aa59c031024d52be1a994aea963077492a87bd0f761c1c8dc942fa85e0552a57c5e32933526492a54ad83d2044c0c481b124a14cc66e9834b02c24cc2a55cd5119b5450e2759142988316ac620519383ca464a967c13b01560eec348842909921e3c34792cea9530bec2c9c1e70b25529e08c85e9278149ee172927aa7a304e40f482e927a1529610983112871164e089834d0b25528e26d84d7028e0f3a97bc3ad0752135a973c3ad0bae151a3dbc30d25ee084c3db42cba5ce0b2aa32c1e928e651943de54a188e213aaa4fc4470156185231bd15509b918ce31b868f0c65526e2f186c5293552762f5811f0925526e29094998f7a1eec3f587cd0c62525e34a9204a46311140f19230a8ab1374a2a84d6a92b448487883d72219524e54393ff148d524627e81c709bd287608c8a1c95db2ca459793ff15d9523e0f4813924a152360588615827e1852a45c67b0e3606229f1c30927c54c3e1f784fc8cf3178c33c46158776185498754898eb20b22a3dc4e928f613aaa43c34f267d521622b8cdaa90731d47e7548182724a163609284a8ff42a484f83d7212551f624c84de87db15e41f6547b88de336aa3cc55d0ab64422a3bc6c526f5464e02d9192a7834f0431854758cae4bf2472c2e3061a18c430888e4a857044ca1554738d8a14a2162c755058951c6a108da0a46348c429142c58ebe0b141338324a4a34944291546f83ca0c0c36287fb019e489a3fdc11306061b143fd93cea8db0524170546b888a1b14798546982260d4c6e787bd0f761c1c8dc815303622f7aa15c353285519fe36285e31b9e0d4c33f546782260464537546582721c1c3f58159047a0222a31c1e90a521eec8dc8113279e3cc40d880cf030948ce9198528953f04e409d8a9ea8c30c3c324545f83d2079448e46798cf21a54318545d8d461ac41898648a61f4c3c214545b83e231a2a2cc28d241d464e09d944f23260562a2bc351267d51560a18484a89f04eca2747fb83621feaa29c1391b25514636282caa89f0eeca26c60f09910b2e0f482caa4f70d349b751fb836e10a2165d27b0595059e8fd8166a89711149b75449a2d2052aa23c6b90d6e1ac4170833103b1511630882f70c694c169828154a8871b249425175a2ea0562a20c34d267d50fe0bc8171090950f6362943b82b245d4318543982920b7aa1bc70702ad50d61b28600a86712bc1bf511588661072796c3d91e59444676d910507b24452766cecd21ea0f64888543183da14a48ab80d6835307841a887e2831b044c0a8415b831a06a40c7415782b606ac0ab5235823e48d299cc1df1b9e50ac3de87bb019e1c1c8dc9338a85f06c40c4542d85c64dea990d3211f4d50ae6e791bb031d50a63608526a84f48ec8df8274a84b0f3c05f8274a393504c02691c8a84713f4287542189d613a424b84dea4ff1b1c93f541fa83e0c0c17588e4a83f24f417488f4a83b0c0c56e541b9c0a3c3c1f28f08a833506418182eb138550665a882e91419505e18589e29f873f0c74782311c653f0e11e822f1f854c8e99190b0850b0a1465a527f83ce49faa0ac1790679504e0268224a8232ddc2228b928cb71b1c0f3865aa81f2ddc2248b92a81b0e2461e8634a8172dfc9b78bbca8132dfc99f8bbca80f4cfc50351438bd204647d24ec19db244bc1f29102917b178c45e41679daa450c75740f59d823b741eb8eb480a3178c35f80ab0a32079431887ef0fd21c2c3b381bb27021c8c0aa8159084e03d403686550226045c02881670dbd501602584d307a1500e0f485230f7a1c1c0aa811315064ffc521540192764ffe0f4861102721b1429487bd27fb1c1c3ac87eb27f91a7632b869ca7fb364c0aa82ad0c614fee08c894ca7f3115463d53f78d7e178c31853f5851a0ae29f9c1e7088a4cba9f8c6c527df07a429453ed8ece1fba3a3d1830fbd0a163a38284a7d7099c40353e7885a01341e7465b8596196c1c447838f0614a29f1c1e7265d4f6e8978fa1055a41ea9e8c113279f494429453cb877613229e3c11902a94efe294811924a13c161ac829e9dd73ce477582ad1e094e960aa9377836206129b7c1ef265d4d8e0e780e4a1cf0f7c1f290e6a67f44fc8d48772a65f1b2492d8772a64b07d48d85323a1360f947484f119d22033c78847ff83ba1ffa990ce2b07ca3e2a8f6c23d23d947668ec8528a59b190c9ea408d8c8613aa044c6110c690006046800101114b1e01693bea54b0f8c8675229a45214a2945c1f1013a03927eecfdd045e3b72943c41901c9498e05b8274a433486417e82fb141948665cc830313c5)) (q (ReplayFast.packedGroup 6 0x4e92ac0c6c500b6112c75c81b7286155fe4b988f11272540c483557d8d561a8c8d24c458bc6311258ec1130b2606c4a954967963a259aab9d57312dd2c7658e8281170d55ee4f09579850226caabbcb2705022e52abac9e5050226daab9cb9305022c92ab8c97517320a04595556b92aa5394484555b93c623cc14089b4a31b16048c6555399be254aa5cd4b905025492a5cc34d120d511e22588f29def3bcc0678e5304ce3902779cef304ce3bda9f3c5070c05127e274849f0b46553caa685b699b3098c355912119b254ba88ac3170d6244848a982932a6d3b267649553214d336614b8020994b3364652449fa7ce55ac2748d290d561ac475d91150752159c1e892f30796003400b82450b4e08041db8547096e127c28385d9288e096ca5c830d06aa0a62a5cc36929720c5aa23c4e9222a3aec2b383d1001a08041db83a904c6162c2748ebb0ace0f4497983cb086e012c2a382452ab652ec1719447061a552c66c805b1d9144560b38567222a0f2aaadd3a722420054039955aa7cf106c130956b09d234a435193e7073206f435581672aaa42f42b383d1002e47cc12e833b2ae224241a38944aae3112c02d8a7d0226389aaa5d56d12e94f9e27486ab0d461ac40b390bd0ace0f44979804b27ce552c34585072adf08049a1544783ee511c18b556d921225dca81893aaad713a46948455085a5532ab4c5cb23bd559e2748166a9df0c0c17d8b79172a2c145c494ef1739524635586b1292155961479330aa1b29045a7950d1691558e35f8b96aac30eac1d38453083933060218cc0988b044c32b8c44aabf29f45ec9503169554360ee950caabb094c03d5437a4aa044ca1b87bc8c5f402c4f395490bc618bc34a931e8f071e0c1f5543d83d250f2aadc3d1087555663638388aaaf296c5ac834b172d55161719544a7cf548c9f354eb817210eaa56d52716b60d1c52e54a18d8a1b1c5c9540d8d8e5032a4ac0b5009d097e355825f06724482889c47309b5443618194bc9d77443488983e707b63aea889ced507ba444a694cd2925b5402e0f781e303d2260a7eccfd904ce402a694c415013e34a29f3cb9b23670d4c52e50bda1aa42f41f28e9ea243162c12c4d29a366059c9b1920d088644848d992730d721adc2cd83b90ace10b41e793e7079616c4a6e8c83048a34a42c591df05c6076c0fa8263067e3b04a5693df17ae2e4c363942f29d54486a5092da9ab7356ca4a510d9d9244841ef910caaab3b2487883e52241554e0a78f96a943113ca50555184b2006c14f554f8ace0f2a9b1c1bf26c5528620a94a0aa5b14cca9654a1a4e646cca6e94a11aa2059aa50cc432942553620a8166aa230054006821922a6013aa50c017002a003435586a30d62159ca88804b0796162c26d94a106ba477434584a10909552e9f08244a11b04545bf505f8552417a82ccb9b14ba0d2c5ad4f6ba11a3dac1569058aa93260c1a989e6a367027c8d955478d8e50baa5dc6ab0d4617cc34554a18d6235440268017048a0a7ca9b51b389d249cc0ff8201294252ecaa380e5251607d48d95547816a02cc6a89546a94303a435880b9085a03940df84df29420eb462051b3a4e607fc35894bb2366551c05980e5037e5082aa3c4e90d624554a1051b3a4e603a4221920d09d613a4355859b0772159c6a8804d23f6132c2d891b3048a039427e858b0a0e0b8c0ed8263067e52b45eb954714fa1b1ca178a06aa8f2e5c52d89e12a1a2e32a56d36f2a2e148c3dc87bb0f1e46e4a569534a18b435486283df1d3d0a566728294aa8b452caa1930d99ca4c3231bd2f70c6d54461d483cb22aa5442aa1d139115a0c0c41a5541915a178c457553f86820d341a78a50a99706fca65553d8d62137ca5083ad245553ae5408a65145e4e0ca759278aa77044c9985517aa2e2792a9cc9e103ba296aa9bd4db062d54463588d510796013426d82450402544418b5535945249e4529553389d21ac4a98d4a1040248aa96dc09f01d1063e1a694e525b6063aa97c26306720962a94c1012a5154b629a85b0aa5354a49bc5217869e485aa95c1e1069a539496d8184aa53151414e5527869a0d0452654bb8a7e52ea30acb8916f2185459d5525869a0d3c51a5523869a0d3c542551b8d721aac35b86a32a35548619e8368a76b183c9da53cb8b9a477a9dac3bb08521e4c3c787a70f724ed49e5551f923a111448b432d820e0cb414c51fb808e0f3a264c60f077647ec264551d851e4c4aa8dd21304515466222889caa2f279ca5e8982aa2b047c4c5551394d22a1c5228a7f027211149425511a5ce0b82706c3e51c19543e529844514b5543608994d8aa170454a84c6c12961541e426922aaa0b512c51547e386121f8aa6fd4df0e05540e08981dd0d7e178ca6a55018772137aa6cc65502c653628a1d143168153fe3a682b8a933178c36294989007058c40154fd827218440f485e327fe0354a1e54fb8f7606c48dc8186a9f304ec3078303294d28f60898119147953de28484eaa9eb0d9441354a1a942137aa79c5cb0be613aca5154f18d561a8c34553fd827218449fe54ef83d21b0499654ed869a4d02263c44703ca016c2634d398d8234e2a75c7670edd131e1dd813b24f21e4c38387810f4e054c1f4848d098d53a62b393e6a65b11141dd8529265a49e2a73c0b1088a1852a72c1e1069a) (q (ReplayFast.packedGroup 6 0xe548d8833f06aa0d8c0ed81bf05ba0a343928757141a281c3628b4501a626344e98527141d1d5e3ff8a83150a29343ab8a7c8fff1ffc089947516ce4cc45ec47ff82262db49988bdc8e4b1c9450688e711ee281c3abc5e30cae4c7a392c7570e1e25dc392896e8eaf242c4868907060652623a7c9490e4a250a387c9472a7625e237dc6fb1a52556c387957114ba044c181957329424dea387cd292ab655c437d8281146255cc1a686c70606518c0698b1c8df734a44848d292ae22554a209572836b566c480834b128105fe694859b02fe0cfc37d835506c61c3c3ff81b513860dbc30882eb131a274c507828f0cae1afc3a741b5836a290c5a98b4b0e4b0c0ca6741b58b360dbc17b861111ca2a1452686bf051e195ca2987570eb21d8439281b5064d239617b869716de53f45b34697822604e417b828f02c25314a2986971b2a1d5a3ffca0d16a207945418b6d2aca2f72387c70f11e51d3e6e987630ec21d643e481b91b251c3e49d870f283e24244988945188a25da387ca0d127a242c4a395b312f11bee0bf833f1a5255c4aad93770e9e1c3c1ae81e502720bdc37d8a5d02260554381875528a60a3c5ad470f9a52556cab8937702fe0cfc38786fb17351d3e694955b26ee55c40bf833f0e9e0d74ada813905ee1bec48094b712811d3e9bb958712ee184417b8cb72a062402387c6bf0c220bdc65b950314b91bee17b865b040e570a0bfc6a302fe0b8c1ca914a82ff1bec4728d29280255cc5038a7d164a2d2c1b880a90c2204e408986a3073206f40f2955f0ffe0554abe87050e0e176c3a793c1057a1a4c0bf870ea8031bec4728d292802112caad81ed2b09500647286fb0b2651bc06980d5286e141c09594671bfd1bee4728d290d4655c45068bd7072a0b8c37d80d317ae2d4409c940291cb34a4351941f2b4a2394ab98a07120e0e640ee81bd2b992396ad28d2911ca511c351941f2ad60e640ed86c52a9624ec28386110272529c4b148e59a52507cad2956b2802237c351839903b60e5469488e4aad71b14aad900b26ee4ff43b6956aa86f0354a1b8a8529fa290aae6c9390272241c089957f02aa1c0c3aa9453051a0a3c9078942a6ef4ddc49d55cbaac62e5c9c0834929fd3cfe79f82671e8d57261a3834914c1571e1a6834111fd57164dc828113cd55e61a7834916b9525e4f0957911e12c6e1408b29292e2c6a40fc81f10ea0a0445455c3862e0912ab1c6c72ac5570605580a9161556fe59b828115cd56f6abb89708b2756a42c955b186a62daa0c7c113031d566e1a2835111fd525e2f186bf03d60bf49c18c3d26bd5166a4b93f68b27028c2c9807d1a521a8c5eb959b2b620d8c1ca839905c60c3450381db037a25bc3ffca7d1696044c09c87ff02aa1a4c38194c50eaa2d9ca2c94528fff04e408994d502aa1c0c3aa945305561ffaaddc05b02ad2c7618186c7163956deadb8b7eab6b079c0ee8900ab37164c50395b12b6a164c5eb830303ca29f45ec811306a6540ca6c8b4b17a20c3427f959aab732e6c1408b2cab6f0a0458a55b59a52164c4b755b383ba55960899564ab6334a42c99572ab5f0c0c4f3532f85fa07b41409525265d56b60f68281265e4e0c1a08af8ab4707bc294525b83de496c0f795a28b2756a42c955a3a65e4e0c1a08948ab3b05b41ad8338aadb1aac35182610d15164e35185932ada5672a3ac3030d8a53329adc6c50a2651cc798935b0f72044c0db81b111fe51d4486556daada112c2c9956d05c60c34ad695a30d4607b46cc95858d8a14a43de87eb131a270ca578611141e561431855ad83da1a8c6cc95a30d8a51bc06a94371486184409c94fd294e2a142838a6ea86f07b43629436a8df07b436293ff148651bca578b430a0e2d4aab6c5932b4634a4ab694470b2634a4ad1956d0d46366446f81e305c6239636294af0a5223dc3de87eb11ca56162ed957caadb0c3417186a31b321b140f4956d121224ec1b194f10226176ca6a4593ab4634a4aad859301465612ac5c34916b5561618181e90d8a01f458e8a5d2b0a562a2c9c0a31a52556c0f495a30d8a01f4acb85928cef1f3433b55858ff60354913850716fd1fee0f487fa963b0a0458e8a30a6ef561459c459392aa55ac484876f0226164c1a6871926ed562e3628a5d295e2e6a57bc28126de0d0457b4823ab16208aad1d5a32b522832ad1c0a32b4556ae08c85eb0925568ead495ab2b4601f435186fb05c6567237dc6a32b5a0d8c1ca830d03d2112c02d8b2b0df62d42ad6cbdd15061b04a6054fb83d2148ca7d9250ab5734a4ab895a9883216daad3ca5f050228caad1c0a303d201f469486a31216568cad295a7072a0d8c2db8979088650aaad3c5a305c60c3449e81391216044c0f4934724a156966948974ab4734a4ab8959712ae168c1a693f312bd568659782811739567e5ce9481167556761308394968b26344e98a0f02c2195c38d8b44ab3704aca3388bd0c023dd2accc10909094ed64ab89291296254c4a780b1088a1b149da5597ab2e255c18188e8ab2f0bec17e88f4ab2b0c0cac05593a3f6137a37dcebd01521bea8ecc1ed0d8a112c8ec5591850255dc9a38a3324f62baaac7c34f069a2432ac6c28103d655644be83511371562e456828110f1562641a82811055561e3638954ab0b0a045745583878a013a9d2c1dd0226) (ReplayFast.packedGroup 6 0x179e08986a30d620b8c17483952362179c5a642b78d460d4c08981e50d620adc18683952362179e1aa81bf16d20b741469330856f168c5d5851902261aac3518b4d027253145b48355073206f40df8339051a466c2f3874d056d179e2cd86b10eaa1e3c98984292a022f2a2eec5a317b62a045d683030a321774089830303ca1aac3518b4f027253145b58355073206f419c828d296917765d6851915021a8c08986b1061a33941ca91b106aa06fc5b582dd298a454409d94ab17991616293818f1a5225c44b989070d7e0c0c08985e303ba4f0c4b2957f03ba0d4c08986a3061a0e548c28355051a4cc43a74527831e05fc32986e90b0a177422586c10d46168c29389850bc6538c2f387bb05c61f341ca833f06aa260432b867a8bcf1a8c2f180ab0d82166ca7187bd0f721fac3c7896d27ee10a44c48611077225fc1868cdb072a1cec8c245278d821a8c355859b0d62373c3de87b90ea21e3c2f183530a4e1e942f380ab084e0fbca5e82e305d60e548d88355037a06fc4e789bb05ba454427e45e78d561a8c4e589eb06aa05e41ca833905c64fd22eec6c103da1a8c0bf85a30b3e164c694859b10864c6c9a3898f13e2149c4ea8d8906aa0ee41ca83990486098c0de81bf0382094c0ff82012456013c66c45858dd21a8c0bf85a30d56166c3588991142226e44f9844b0d8a0dc405494e30f2a16143dc83ef05c60bac3af8395236217744e345858d8a211442386a30d56166c35894e30f2a1ee41f7875f0b0a271c18683952362177619f8355037a06fc4eb82dd051a45448d084fd1409161636294e30f721e3c21487bd0fd61e54289861101121c8c31885610b0a17742f3871d077e0f7ca18808100fe1b8c372813d10051ba60bf85a31a52237c47188f511ee23ac2f186c50162111435186ab0b36373c29387a50f72239c477878f06aa05e4213839506720fbc18692a28ca7063c32986e90fc6112c36281e90d4605fc2d194730f7a1d443f5910d060653f449e80ab128e0c344b48394928f166c0f494730f721e3c21483b90d8a1ef43f583030bc64d7c51f894712d30cfca4c49478d561a8c3588399037a06fc26f919b067228dc1a49498927b178c9af86a31476298c1869185072a0a3419f82b891cb04cca9847e38dd21b1432981e90d46063c0bf85a30d56166c358844b28e61f8c3dc8a6b0ebe1e5418183ef29260c341ca91b1067e0d540de81bf14a20b741469151234213f453d47e38dd21b1432983030f33044c79880cf2b011cee1aa91508dd3194c0f486a3031e05fc2d18d290d56166c35886e90d824d1c3878a3314d214a43ca873b0f720fbc17182e90ebe0e548d88a45067e0d540de81bf149e0b741469151234213f453c473b8b461c3c53486c103d2166c29487b90f1e49e41dc885f0b4629a40f4859b00b63ae499695130266316c53b470f83d224f2374c5a30d4634a435893510dd20b8c174839523622d541aa81bf19ca0b748a885a3176607a42cd8d5119b64b3c5e746e9950e044c0f4805b252a055a329c18f02fe168c69486530dd2443447d89030162178c22286a3060607a42cd86b128e64ffc3de87b911fa1fac3c7830d0c6610a41ca83df067e0d549ad46e98b4624d44868961022602c422286a306061b140f4859b0d6251cc9ff93cf0f7224fc099813b0f1e0c3416e896908520e541dc83550cff454466d465383d21a8c0c78d290d62242c4bc835302265424171941f072a46c41aa81bf25f61c3a0c7c17f0b4634a4472818f2af634a40bf85a311ca063c3ff95772ac6194c66f8d2902fe168c472818f2aee558c3ff86530bc607941818a5b02264f0c5c28b751602207ca8195bf0606166c5a2805b0772055c3cc92788ca70c0c0f295c1050252e458d9359145e2c2c3b6876f0fc6044c383876716265364590846f0c5e034c06a93372a5518be2cd8429084e0ee41f79490831f34a40bf85a311ca08ac2cd900b031e1b144a395c5163a27644c189ad106620c4aa480ab0892178c33f85271b9e36243de87b90f761fac39e878f0f9a109c33d86532a2e0bac31785810ac2152c390873b0dd209ac021820e963b0bf4140958d12fa26bc3b784490f82373a4a3c59b1a5205fc2d188e5031e1b144a38b1d16a221445148a5301521124a7183030bc653f43de87b914721fac3c7935f0852295c1dc8b4498b754cc6d04b5182fe168c69488e5031e0c0c5a84c45a296550c2d1859b168a53ba5a8cd2902fe168c472818f2016251c58e86c5295d2d166d081492a652c7636295af298229824a3c44b265d063e80595752b4e56840c79353127b50ac0679468831f1b041a9811305f6063c069933891cb565c472895312e223c44b9890718b6563caac85e302264c0c3b648e5ab2e402c47288e911be23d447b86c9295d2396472890112b252f44ab48e5ab1e1b241c4876f0f82239496293e291cb242c4bc93471b9d1ffe5cb86fb85022ca20bfc17f0a1a1bea392c13b22ea4d7a37dcd290d4605fc6cc955b0e4a0794ab895732b72486437d94990eaf0d3cac546fb9a521a8c0bf8d992ab61c94ab995712b724864a7e937706b61bea392c17f0a1a34a4351817f1b32565cab986a31b3225dca4389548df744ec355816d06720a4c14893570b16094c0ff82010042151c2b395111b8a4caa0bfcd290d461ac40bf86fb061a))))) (q (q (q (ReplayFast.packedGroup 6 0x34a440f86ab02da0d6c19c858504022c8c749410f8596112c0c782b7059607940bf86a300a236640be85a30456166ca3987bd0f721c1c3f5873d0f1e0c0c9ff832927ee183424f80ab08521b143ca83a301560c0caca95bb077e01a408b810f01161bb439386d9041e07ec135886e893f0c0cadd81190a122dca194c1e528e61ee43c786c50b46166c3588b7b115e02ac21491931d720ee44728b8a856f063c16581e502fe01443518d990b460c2414086c7056e57043ff887316164e0c2f1834f00b6111c3b6876f0ed21dac93f8cb7093e1fac37f875f0f9a06c434a860b0c1a2bcc31980d70cf20ca42a58806856f0b2c225818f0596127c2f3418f859607940bf80510d4636642d18d290b36208cade9347031e0adc98d86c10a521ee43e2878f0ee210a49ac83b9160a3114996805b1d722e24acf813318b50b2e0bf80510d4636642d18d292b2e0b2c47b88e911e223ac1a7944a859734a435180511b32565c0bf85a30b361854165895912a624a44a586bf03d202c422293b527fe24dc6c4814907720804a9e42cb9a5205fc2d186a300a23664acb86150b36079c36382cb12e6207c497895b26b202c43b6876f196e4ff43b3860f127225940a485b7088610a41dc8c5a859705fc96281e71a521a8c0288d992b2e1aaca3985dd27c61ef40b6835b06721d64146945305951856ade818f056e255c1a793f28bcf0794a3987c50ee20c24ad645dd8d8e496a24fc30300a20d6c100816d0d560ce459186a31b3234a4140849f242e0d3c2c293e3103d127e028835b0d463664576887b0bb90b2e1a788250bba24fa028c17f0b4616843588051059655f410085b70a0e1054275860329e6553c0b342cb8dd201440bf85a3059655d43178653093e179c0b083470c2a0bf42c9461593c248d428389da8b270a04a2589b2893f1ba4165958900a205fc2d185a10b3e1aac358835d0b0a1774100921f2296151ca7985cd09d2417439d82a9210d0b2e30a8303059605fc100849f067e185437481e50b46166c3a7875b2a1e296c52994730d8a464c3dc8eb914ae1e3c09985932a691d6e1409505145d1d3e0bf86e90c2a0b2c100849f067e168c2cd81132a8e531c5ac95c116ea337c28c91932b76032c5c2870302661e3c2148593877254f224fc59302fe01442d185a10b3e1aac358921f04c6448400e854729e6127a165c59300a205fc2d0859f0d620d74100826303fe094caa2861502fe01441ae86e90b461d3c16582812a1e296c42893ff0bba28e2165c74f00a21ba430a817f06ba08042d18a2f109a28aca8385850bba1cec22494bb059628f23a7c6e90c2a05fc2d181132a8e1cec45495190d8a1e6239dc17f00a20d7410085a10b3e16142a394bb297d1856374817f0b4634a435888232b7a569c9a3931b0c2a1cec171914b19ca35445a2849e8e77044c28981e515ee2d7402d937b068e032c0b081570d1a04cc09c870316761d7c97e8327051a54da30ac6e902fe168c98d8d292b7a4d1c41180510b42167c355859b0d620d742ee8201243e564439d86148dd334a40bf95970b461ba447888df11d623a41a6944a8dd31d6c694817f2b2e168c37489071202240cae393f28dd334a40bf85a300a2565c37481130e9e0cfcaa389530d8a52c23a7cd2902fe565c2d185a10b3e1aac100921f2a8e1d3a3adcd290eb623c446f88f5288223a23adc17f00a21aac1ae921f040234a4acb85a30b42167c374874f0d8e50bc4838811120616142ee8445059623f23a7c59b0d624ed440b873ba9e6151a374d5bd12160adc4ab834d27e51b9661e86328d3b30f49fb465393060a044be462f935e0a044ec45e793920a044d545dd82fe16842cf85930d62098c2c281ff0402094c986458582fe16842cf859304c607fc1008253222a151a293cf0b019e3a2215dc35312b10ade4af8b0f05022de20c7d5a112f101460bf85a31a521a8c0c7852700a22824478898b13da282c9ef89b32b82077c28c837105760d541ca92c505c60ada15dca0b13160d4c2cd86b113a2058432b82bb13820c3497e87f724090aee32b86bf0c220a3c3e487611ba50ade1b8851906a61afc35586a30b360e541cc830d037a06fc4e08611056e27fc15d919b067227440b08657051e367215dc59b0d62137c1dc863127da49e215bc9c10d56166c15b83390d3a274215bc9c10d56166c146919b26263f4c3ad81630ece280c987842680a3149c0c7817f0b461614ae085dd056e014418182bb088e299215dc17f00a216140c785270bba168cae082b7088e179a028c17f031e149c2c285a32b82177415b86a30b361ac415d8a65145e216442b83710c5e29041868ce5072a46c41aa81bf05ba454402894d714e50146181860f02760142317c3030b46299442b88590b36184409c8050857705fc0c785270b0a168cae085dd056e0c0c0bf818f0a4e16142ee85a32b820adc35f81e50d46166c35885e70226178c1a993c30c5e0c341ca91b106aa06fc16e828d22a20aec3a9874d0ece1d7c2148dd30772336c5b2462f82fe063c29385850bba168cae082b70d7e07942f381130bc64f0c1a995032a1a2d1c329862f0f261e4438391b9274a033c0ab465388de04ac30091428bcf1afc0f286a30226178c9e18ba32a062cfc1868395230a0d54146933116c10ade0f285a314fe2eac2f38447056d) (ReplayFast.packedGroup 6 0x132c7124f319a1a2eb46058c4f08863d5479583a91e622eb42d18d0d0a26140c5ec4f558a2e144c712c5031799343656985eb1b292eb628c85131b2a2b4c2818bac98ef05e493b4ad38a2e144c5da8ad31eaa144c68684e118ed34362818bc098ef2b4c27f84ea95a7302c5f885190a2a145c2898443178e2e9c5dc843d09c2280c5e98e2518ee2b4c39780511a193d566ca85150a263d547b78bb909c2178c5e94c778a26145428c8ba7038202e44b5805b17a231dc17183091bce2e327b7cf551b2a14642898f6f173e13842f18baa9edf110c6278c0b1eaa3dbc21c83a91e613dbe27f85a30a262ef223bc47718813d5628b8513176b2ed428b85130a2a13fc5e34f3188721cbc26583c303923c2c27e4f2ba92210e2785c6650cd2151a6c8cd9107aa35c2712c05f1c493b4e6b89389193d302e28a85170a26302c5e385190a2e144c1ff8ba29c4b0c2c63b4c0b9816103c7124c778d3606bc0dc869322ed302e60584cb07aa0f8c6084c0b98ee302c5f88d951da6122c6e84ed3895e14542898bb89d5b146428a8513174d31de5f88d951ba2327c24584650dc231da605cd950a32144c28183ff09fe2e7c5d6c5eb1759116e007845a8b731b342dc4bf197e20f846054bf19d5a313c2558bf09d5b0f9c6134e6387b635626c1c035076d161e2658d8287fb146428a806f0b0e0ff272fc2651979313e2ae8e4c8b77146428b85131746313c2d185ba9b3b146428a8d9c88cb145428b85c108c9393671283e307c230b2712cd7118170f9c6054e0b8a2a145c24585c10fbe487423243f58a3214542c083f49b3b01a41fb4d959b2a30e2233d1630a2a145c07c84669b2b0f9c6fb4d938d9e0e52694c58107f5337e2f785f5188133661bb861d0d7530f60268c3c9983186c3244c5ba26e08a2622cff31ff60f7c7264c3d8ade0f3a5e7c62309b92f2e95b829a9767174c2e786ba975f17242e386ba9713156c3024b798246049491c4325a6920c920d5c7650f821d8c3ac85230a4206ac34782c896d31b042f58657263a14825b2c6190c2e151a5b0c5a526f92d7630d84e10c8d2d566c0917b07f12d4609d944c969b1b4c9924b4783ca4cea5a2c6ab0d9e16d259dc5ef185d2c8630d84dc88fb11f427e4b1d9cce413c1f2903696372a4c48f828115752c3eadb896296170f2caa78af78ad61aea579d2f304f616bcaa74aeda17643441f28e9c94ff14f430148e791ce441a477c8ef206d29ee29e91fa94f3412c81c848d1eb129de1b091cc94d71aac34f85b494c7090c18d420984123eca528c77b00d516ee36885ba93ff0ea44ff4345868a2a12329c6532aad29163608b9a8fc751fc3f1909907aa42824e3c58b138d23ae0d088ea94830794ada44718c3e11c251fc61d294928f617b94529477167493c447b8c3e11ea515c627287128462b7941286bf0d7c9a24463874a118a504c02f22b915a62b491c8940b137c27449ff8ace151a4f9c15913e349641c349eb891e3c82473d12b091a3ea23b0c8e70ec241324eac27d162927463ed852a939f02dc07249cb8ad2088a4e3c569242926ee72c901d046e3ec24d7ce55046a38ba4d5ce0f046a38024c7c98f1db608d4722498f847e08cc7ed498983c6045492845b18ace10b42d8498583d249424bfd01d202e0f9472c496d9c160f5c707496987ca0f6488b496580de4e8a4afc043239d256e014915c928f3db47ba848b1edd24fe2b48224927b24f4248848d215524f684e848f212924e649c8e1f1c4a122c7164939927212442468ed292733ad42478eac91df414c2488f5691d700c4251924c91cf413424784912069239681f8e6707be413a43dce67209e08dc7dc486790ce22ac13e887690e7336c274485990b221be731904907ca40ca42cc85907c20f9c72e48599cd20f8c81c485790ae39a472f83d71cb9215e82083df07ca40ba423d0931d120f9485448459f120f8c7144825904a3a8474a83e11d35209641283e707ca42e2412d2a5217d208e2a5855321fd204688091310916449a242d4dd1aa21e6400b84848fff175cacc47c98b06019c96180868cf319e43e447f789d651f427447e3a8fe0f841ed908e8f93402ca9c47998d62159ca51954e8f231e444f1908d14b91e560b18bde8f2329745bb8b8f1726058c9184761a2da3d523adc3d91e551d3e0ee92dc871746a41c5473b87fe10ea374c1bf039e039a33cd00b03ce07844c546538ca60d141a88a4a8ca72dac1a18a808c5f027c20e461589d611cc274460d821212fa305c24d02da0d6c19d45e78caa058c27a45dd86822dc22c9cbaf17ad16162b28cc0893f0d1c8d0930726810ca62f186c5245225b2165c1b512b10ade00b817a831f56e4a9191b282ff364c0d88326821f178498f405180a2143402886a31b3205fc2d1859b0596043cae295750c5e562435f85e3031e26b44f081ed08924db499687bd0f7227743f5878f24f20ee415b8b4522950ade3188611168a26f20c7c2fd069e164a087c2cb02fe01443518d990b46166c0c782b7021e57043ff956316ea337c2f1832916b20d2432b849f077210a43c887cd0cf5127e15b86a300a23664087832916b2063c165830302fe168c5ba9193170a34a440f8b4502fe168c35180511b322dd428c87ff0bc6166cadf8611051e572a194c2cb0d4601446cc810f00b6063c3ff85e30606)) (q (ReplayFast.packedGroup 6 0x309c18689bf03560cfc1b1835513fa05fc4e641ab8c562f4c4c381ab139a27d41a989fd0d9e198c1cc81bd241e55bc34549f593f206ac4e692d70c561b54275902900a216d20d5cc27061a26fc1718c0911da2f4c4c38347181627f414789f70a0627d422581ab2651309e60789fd181627341aa83950daa27e2607c3631b25302e5e98987068e27dc2f1865707f918ce2bc8632981349cc4fc4bf59cda415c1f2903c97e31b4c6cc4be18a6614f43024bd383e60d8495989f8979f0d240bf45bb8da616ea4a3c30f0c3a193a27dc4fb08fd24f649e8946976b1ffc66d4bada89207625d5d2f709b60764081937896934bb40004b3f8aa6153c2aa913295a70c1ca0b496ba2fe453a3f8c61d05b91b6e91585b4841b1b6c10647ed92d6300468c8cf50fda1fc41ba86b90d4e0ddc1bc85b515ea0a3c5744a65819e021a4b5c7ed199e35d467a87f11b761f3c3e9858312d51fb612e8c5519ea1fb40678c0893db00ac0c1808a92d74b8c6b747ed86f20dd49d38d5d1aea097462a858104b634fc3f68d1919a625ac6c08d7b0dea1f6c3cf47ed981e1fb46bd82b5191925ae1bc8375274e35746ba825d18aa4f4c1d1803b03f23024669803f1b021bb48b286d91a5203ec07b84ed1ace32fc646495f8036003c09347f18076099c66741eb83ce07ac47847e38b3a52323c3d2c119611cee0fd80670db11a6e17493768d2707e44af46699346044c511417f85d60a3c32b85e302fe53fa23bc6d50b6905fe3aa875f02fd100650880c318790ff60f1931e87ef537c0aa41b98bf217c42a341af86f216b435d417782ee362a050ce4d189e110c0dc83b7006a03a405081af189e06e41db800d079e14f46a8847708860ff45d441b9896e11da0d7cc370a26028428c8517174611dc2ed869b035e06e434989ed0cd22eac27584b118ba0fdc2008b3e8cd3144c05085190cd229946278517174613845cf8b49022a0edc01c8c9107ba2fb2374c361256519a605084358a3214542898505174d0ff633485b2878b4c2433d40a187fa3b4c0508435078a11dc34284ff0c0919a636886cd0bf9144634291da886b144c28a84350a220c0c501463183ea0e4a288c4350c62028428a81af0a262f4436686d517aa14445c6463188ee176c34d86930c6114463f88771270510d605085150a262f4c3688bd0880b19ec9479558878b0f1423b85cb01421a8c35085150a2e144c2218bc707fa136c0e78a030e5e309c28a85130886016c605896b08221ba21fec0a108ee18fc72684b109d50f1623b85cb01421a8c34f844307fe10e421a872e814311dc289844301420ff41e285c90b96171c2028bad0e762fc421a84db0e5e12b42d18bbc880b11dc1e285cb07fa028434d85150a221a4c289844307fe2ee4256866908662b4a1e2c513014211dc1e284ad088645bc5de43c59da6110c1fe8787080a14441e24405875a0eac1d48f2a878b31046ca8bcf1e16151c202872f03aa0f1435d478781421cee23b85150a262ee425b84ad181519a62f985f1175e2f545e98a0306e632dc5c645bb861e2fd21fec5170a262ed4050c3fd0c56122423b86010a2a144c28b80a10a062f1a21bc1790cda0ce21fec0a10a2e144c22185bb1791028605085150a2645c45e843f787c60f746ac43c58d52135421a41d18fa64622050c1d10142140c0ea851108ee2ebc24483c50bfa13ac71243c583a2110c1ff84390142140c0ea851108ee2ebc0e781c10a26186c8ce86bb0cd20f1427d84da878b0f0c1d487870c8614141e2882523620da21e2c33f072e194a0e8c0a1039e11dc35885ab0b4e10dc26f83ad0b961e1c5a440a187fa110c5e683fd0d560744244873b099610cc27e817302ee110c0b785a30b4e0f141d48be108ee144c01080a10f0e00e41fb83e7140e519c5f640a18752008422180a08e77110c39d440185ee50ea1fec44308020ff23c3c5590a8d10063c3844317c2074423b84010fc6132c5a44be18b560f0c21f4b499b220f8473147e3891207443c384eb08ee145428984430c86280c3f185b317a11f8e2d584330802336c3f182e916911e1e0e884770a2a144428985cd0f0e1e74321918514062d241748be11a6e2ebc1ed84331a651e7624484ea8f0f110c1fec72f0b4614542898bd087ef11dc2e585cd0b7e145428b8daf1a4e374407d846d0f3a1e1c1fa8df083a311dc28c85150a2e110c6ef81d10d6216bc79885bf0b9a172c56984db0866071c6d48dcd1a4603ec236879d0f0e0ff41fb8d9d19c6018c12f8c6c9e631ac42d3848908ee5154605855913fd074623b851108861cbc21f81d10786302c200c3ab0ab210026efc4431bbe2f320e8cbaf0b96171c0e884da9bbf3b4c23b84431bbe172c35892f718813b4e23b8e258ab2302a6efc6b115a6136c2198bf09b2b14f41e18bce9b1705cc0104c379b160f746134bcf988210e421f8405039e2f3c2a34c0b9ad60f8c6134bf1838e073c61b84fc979b0ffc3974435839210d427e4ad389b2135c0e786b1087d0286050841c88ef11dc5f88dde880310042a344778a32145428b85130886302c23b8bc7174e2b4c26584390b462f42569cad317e2313c5e68d949a1b1b448b84bcd89123744245848f1da52eb621c843b0d62073c26f4477975a302c62785170a26343479883ad1c4a140c23b8bcc9c4b145c28984430872) (ReplayFast.packedGroup 6 0x44c1b681610cae062438887190dce1ff4099813b240a220c444861b09bd0fb629c801310c2222a150c17f25ae2f8c7dc801f0a8a0afc150817d0e3e22ec1f6889a8e3f077c459888f0a3202ac1a982e90e3e058c44984ff112a542c448471f82720dbc38f93349167077cab2417f97c63ee40bf80ab106d05fe5f1817f105a22c63db846282ff3ee445892d702fe058441748b18a3220da0bfd2d706de077c424882f069605fc0dd8765051e374a0bfc5450a72150c29f83a9075a04cc09f883b09be186c0bf88428feb20f463b882e8253036c367924701b6303c17192d717c63ee4094807d0a0e1fd43be884111860454a7d47f583be22dc44a883f117e1464055836d02c222c438f92dc8253036c60782e325ae2f8c0ef8fb9074e0eac2818507083a110c3fa8519015604a444a883f117e0db40b08115260a22c61d483ad027204ec4428cdb118d04a6461801f02fa004c094884105c6077c2a283a7075a045429194fb0f7a1c1c0ab80cf0ec21ed47ab47f587520eb444788b7116a20dc45887f5022a22cca478cdb11012f8e94d882090cb07a4a4c48618f6e08120c5c4e1031520460f993668f3b13ac0b3477d889222e23a4c2f727fd17f64278cdb10a915ce1d383a910ad118e29c801304090fb628c828f10c2007c0098849024e04e408982e9298a3d2a143c6cf06b2530c90740db81b61694455418b8c364bda0aec3a9075a1844307887f19b62292087ccd90c3621fc452813f23f2148a06dc0db11564df428688af1152205c0f68505114e195428488a3115a043c19f8ff30832098c12683491119036e7dc889d102e22ac454844903da214406d919525b21af44578be30a51036e40b83a70752106406d815d019e215a0aec8ab1152205c0f68fb9113a112442885230f7e1bf43de87810832036c040807f0156099406e818b04564df414387430e921df49239165115a22a442885230f721ebc3de87810f8a151429c83a707560eb436688af02ba15cc2ba83ed1146143c2fe84eb0bc213b44088d2922350fb6406848909fe0ecc45383e902c619548d183f109ea0efc231415d8a3220341ce83a9075a0fac92b83bf114a1b6466d815d10fe1c4c41a418b915222ac7dc889d102e11241d383a9075621945b088ad0af20fb40b38ec51db61e748ae40db90a23ee444e8817115622a422481ed0156036c432805d253e035a06dcfb9113a11240f680ab04ca0eac1d6822b26fa22b436294310a521eec3df91b90dfa036c143874b0fb63cb429586710316223463b88a72a821e92796c3a707523cb4793500b823e17aca454be38f7646e41d383ab075a107403e818b111a31dc453835317c53fce05183a7075610727dcc5af1f713f4e446865518ee229a348c3bb0d2249ba7dcc3a90756030c2204fb18b4610e27cbc44d08713dbe06191669eab44f491f4f31861e0e521cdc30f0c3a0b740df839a9e5714cc29e86da9da71784a6a4e63a29e4c5a726c6d10daa0c6a712c40104f137a62268c3c9bc714241b443258cae0c926efc2fd26dd37761ad92449ba305d4aae4da7a1e2448c2488f969b2b078c9194d918af21e0a6c5c2fb05d22a6a6bdc13905ee4d826bac5cb0c0935be4bb82831735359e1418b929abb519c08f898c9a6734cc4d14d5994de2dfc5de945717892dbe365864e868b41641a28a4d06a22dba1a2c3430689352629a93bc95872b0c2248ad69a7f24241408a309a6f309c084917e99eb070435182788f1746243c580ee996b32d41748cf49a6723cc14189e29a4f186c8894d238d621a8c3274d198bde17d42a34d0986c2480a4a3c6d3128d34064f38349139133d617289e299c72f3c5b34aeb85d22baa670cadd12ea0a0c5cc4cd392c62b2c1418b7e999f0d4c5af4cbf8d9e340265ac9c305f62ce2124c2670b0632d40038248993336fc01692ee8d371a6caad4c9781a6060c0004c918c36136a4eac9d516fd2536648827f04fa2532648cafd050624aa39ac5410e693236646827f04fa2552646c93105062c0a636c6a129a5116e049845a98d7169402849db8356276a62ec44913dd31568a89184989f02dc13d4c3783722d72613c62728d913e627c87fe92d70954335833c8e6b0944400472992d648ea178c7350e8a0a22105c2310ac6152c5e982670e6a1ca436e8745041615ec17887d0984b10ac61e4c0b82724f2451e4c098b2e1e2c8f2418b82c20d2c0c5467f8cfe46124fec5350a8218124e6c9cd1a9209846358de304b6338401d8d0904ce36ec3e787d313fa4b8c6ee4bd384ce36ea4fec37506f2160c2c08ce1274e369a4e6c9cd0fda27f45a2c4b719012926a9f95c9149127f66f489fd056a32624fec9cd11921fb24f4c267192d273661283e51bb9261e1b1839890734b4493747b18a3a4af2191c16106451ba60f986e8835b45a409640df86be0ce4333860481b303640d680de8e270dbc09c87128f431e843dd44f78a521ec427b4209861e490a0d5c1ab13f627e44fb8c0911da1b4c8b889e9089227344fa830f137e302c4ce8bd3130e20e45a292470b6a27f44d889cb06a609fc1044b458da62d148d3921f0bea1b6a605c9f713f206ac4fd86d306260e5496289cc864f1a5419349cd97a6261c1b1835513fa50a44e64635846608dc31a41ab835626743158c0911da13ac02e85791da927d636a83948357))) (q (q (ReplayFast.packedGroup 6 0x14fc14f83d50c3a0bec06d80d726d653421eac01302fe1c7c9b583d48e3f0bfc1748862803b05fc2a2801f053e0e6a009c4630d2a0b8c00980db05de05fc38f817f0a8a007c109801c8bff45944b240138bfe004a1c5c38b26e11be61f290008bff1a540bf8545003e0a7c1cd83d585f6035a00ec29f05b5004e34a82e30e46035c17480190a7e08a400e854304b221f42ff881510da0f5400986f92372213c3b1c161068e4cd21eac81102fd004e05481e5003e0e9c00983a9109e049c0898e151c26387c710826707aa0372391c3a707520bbc2ff881510da1c8c3cb844318f51c8e37e87bf26e2221238fcb61110d1a5617d82e302fe035c369869507291c4e30e82de8d2b0d5406b43f78a2a04541fb43b18cc60d7490f417f876213ac0bf465982261e522ffc05b10290bd62bc82f523b117f60f493ce8a030f6487544f1888a22e21d8c507076223740bf884909d20c0c1d483ad19b6222c46b93ff0e26236a202c34f05fa1dca1d8c69507621014421883f0e3e4fdc3f787c10fd21afc1b883a90756144ca5e88270a0220f432a87230a42166c2ce844309e110161d885ff0cb210140f485090d7e17f46e393f6880b17fc42d840501ae07cc1b092b311a51966284885e880b0ec41a784050ef917fe1d885ff01ae1b0ca1745ff8a8a14e42ff8013003e05f409383b108c60d4ca6781130cb20c3446a9503110919667ba85e311a90ec61d583ad05c6550c32c88431a12235442f86c103d20d4c08992550f7646e43ca862f0761196617185e3060620fc684882706a60ff432b86550cb11a5634a913901b620ac18188788d2b1a5442188790ec6036a3bed33f11a91a563be8405290e20fa202c34f0bc61afc65b81e70d2a10123bec0db10ea036c41580d7221a21340f98361256621da3b1d3590ede1f0489f88d48e3f151429c85430a7e0ea41d6860f0c2220ec66d882c8e27110c222871f11751b9e2ce932c8cf70ea47dc845110cd19de18394568cb30eac1d687f48c5f0d2c91b45fd87520eb430786110bf9182633b87ba8bcb3c149054575a9121d8a2abc6cf130d13c621c883689df0eec51d43b1913231dc467439d8caa1b0c33d42db8c3a0b6a150c54f0f15061e36991cc82ff0e9c1d4816682bb1b4c1ca413d8aa6462a099c29f049a4bd208ecfa5091a44a2087c64901e71aa434540d781ae03cc22988aa81e722a41d480d7075653ac44e844501b621c4058859d0a2605744578371075a03cc286885103c6148c3dc878f0dce10a41dd862f114903ce0ae88af0a06229c0b1850d10a1035e45580db10e2205c054815d115e0dc4406839d074e0ea41d583ad0d9a0a8427888a30a1a140c42888a71152077c0b1851502fe03cc20e844d113a148c3de87b90f7e1f043c786e70dfa10a42138133077a0efc1dd83f307e2229428e8cdb09be21fc30486a90d62043c09e88ad0d8a1f1c32c84ef01ae020400587db0e4214ac2ba85e50762155a06bc3a7075a035c1ec8f2081e7205c27888a300fa106438f889d02ba22bc454817f0a06229c28a850d10a2058c0ef82a101b621c40548371101a0e741d383a90a461ee43dd878f0dce46e42148427030e0efc1f980f3023a002c4e88ecc89e3057428388ae82bb057445483a70756110c0bf88170efa10720bfc443089222ac38f889c82bb057442880a311521b043db881703da14a43de87070f8a1ee40bf88aa85870964131417f8f1e22a440b81ed01b621c405486c10a260574428817f06e200641d3853f07520eac1d682a10a0a107439188a7089a2274213932d114a336c114887f106a3af4389805b058613c471f47b7915655843bec15d013a214238fc3a907563ec20aec15d115118be66d887f027220d20bfc3ab075a195c7e9415d854205fc45686bf02ba036c438837107560eb428981e324aa1ee43e087c727023f4a150c0db10e20ea41d5859b0b3a22ac7cb889c82ff18bc45486c102fe0a84453818b114a036c4388371100604ec41a462f81b621c41d483ab015202c440b889d089e53aa150c4ff02ff22a40f186c107560eb44518cb918ee22340b0834b0cae402a06dc0db0e223ee444e88a9088a036c0bf82a10e2221441d683ab0c5e31dc4538163115e22a4360835303c648cc08988348c5f036c0bf82a10e2222344578851074e0eac4549429088618ba388c09f23310a8606d8c4305410ca62728d1309bd0a860bf88511152078c06d83a707560a84446862f0886148c28387bb114646e48e942a1816e151400f8539002609341ae8275245a0814109829c82ff036c094c0b72515036e06d812902fe0a8419492d706ca366436988db11b22f3c44b452586ae3d52194c85d05432f8c7dc85a50dd2214c42d8449104e1d249be885e82ff04a406d8be302fe0a844138d0906c20ca21f6c2d5044d0ca60f98fb907321b4c374883f03da1df444382e30a8a14e42a1853f07520eb466d883b10920ca442142a1a9ea05fe0bf82a108c505fe0bf8be303ca0ea41d683ed19b61edc1b2885510960c0c09d805902b21c1c3de852510b50fb61b2884e85431edc4278889031307cc9b4417f8a724b5c7dc8be302fe004c430417f909e222c43e81f31b320d84374834907262214369877d05c6526c444412981b62f8c7dc83a9075a077c09492d702fe0a841f688b1110221f428c80ab0692) (ReplayFast.packedGroup 6 0x163c6a1806906ce350426188c51aa6301c0fc803f19dd0d9e28d851d000612f49d48181056a163c6a18d4700d615341b387790fae462c6a944bd8c26345c15a8c8683a7082c0e98d3d097a34bc15a81808ef7019c0fd803f116d12f6105806b04b6332c69d820b03a634f4240851b0a3a184c68a93a91a6a17041d287cb0b0612f20e9c20b0c2634542e686b303a6294410382df053a00442ad88b28c27184c15481808c27082c0c082ad0ef634bc6aa86131a991dee0c088870ef601aa446c00d04091dee10582ad1a7a1dec103820b18060f94698824523c1221e0c08887191201ac5a2888c9177556c08c8b0e910f0ab41468c3b117608ac1218cc51a22098463f80cf04b633b444388bf84ce0bc245dc06b055a22e68f0889a916f4bac5e948b5801a4c42458c03709764b82105c06b03020acc1058a5108b222b61ef8c3a8417082c35982e30d4a19240e9820705be22c2105c181054a0abc035820705c622d468b88ad04b63324678820b1a5522d62ad86b303a60b7c2e6829d002222ce1228204916307149ec48af879a304a456cd1704c23132455c059000122a6454802f00522fba454cc8f004e3032449c51f08aa224a453c2e9166d229616683189147147428d8d1d2752369244ec51d0a3634ac9d48dd69133226461a489b87ca35fa44cc3e51af103b60eb81c50a3e03b45d48c1e912f0f341af48958a9e00bc1d9489397523412448cba91aca0f9460f488f813e465a446cd6d11170f94614469d83de183c34e4889a49254722fec13b0bf9221e69582ad1bf9221601f804108b1220e56d85e315b122066b493e51a3521fe358937c90fb1b0475c487985020a0c548487781f21234234461f8c3e050c26c4875a33631da438c3f922b6462a436c163266913be3b7876709dd012e0258ce890cf03040104097812e47a2431c6890b9650fc907461f89ae368430f829c85e30bc46dd48618cc21a2a42fca291472294c3f18a5690bb19fc61e8a2a90b71ac43518648894f00e408184a7025921562e6855b02360a6c00882130409214e2b38af68d3b0bf434e93828027004c68c485180263caa427c01326311cd60098734909b004c61b41b9802606e2425c0131e151b6e00986da82ef004c0bb484980262de20b4c01302d1210e0098b649083004c93e483f8026337a0b5c01302d520f600995109077004c62048398026361241bc01325fd20d60099378905f004c871482d802647fa415c01324e120a6009922a9003004c40048278026472a410c013236d207e00991528ed3004c8aa4021802600822a3c0130a8d0c9e3b687690eb21d7c19341e783ce27ca2a2c54508391dce362877285eb184417a425f86ba4a9a038c07104bd20762708d2690371b24ad144fb8da63cc223ec5d309f507ae0f781ea82e705cc23e48198c2e2cea40bc6c9148902860508c94902b028468148138142358a407c0a1183920360508dc29007028469047fd814233723fcc0a118c91fd60508dc88fd302846cf47b7814236e23cbc0a11b951e2e0508dbc8f07004c91c4697868e1a5a3bec1e328d11dce17b9464850b08c414242958c420a52391c2fb285d1a661a994ce8d2b0d04ae4469385ee3af232dc1e129d90bbe177865a8acb4894a1345458a0a101a2a1c0b90e5d14fe0508d4489e30c4c0ae44638d464b4a229c11300b2055a228d1b90ed60e1a193c32705910eee30e8314875b0eec34c40898d8a02221d5c4cb25e50ea62708b20874f18e431f86ba870b1ac4351864686bf18642b8411d9f3a04743fc42ed8aca1a4a0c5c1e303c2077c4a9417f991a2c6a06dc34f069a29c206bc1490c4e51c200fc01f1d2a0f7c85f401f87b20f5c750401980be38a2009c01908c6150c009817f01b6221c09c801f1042016c75e87230e0e110c3de88d326e24a1406b88db02670c4c607401f81b60ea41d5801f29d60064231817f26d6035c0f38543075a234c36484f10d2a186ca6584de803f118c0bf936b01ae150c4438545003e0a74009844311a64dbc93d834f0682217446d835f112d036e231817f070a0c4c1d383a918f6215c22182ed01b6168c229801901ae079c2a1801302fe114440a8819102604e43f1881d031604cc40f445181ae00642a180130502016c43681392886207a06dd37d02fd0066231854302fe006429f845101b6035c11483130489114641f83a90ee6210422888370a8620b42a2801f053a004c222944b24f60d3c1a0882710920d7c417477386f60e9c1d4884110ae203c17695888e470e9c1d48c7a8e3f1674a73467ba4be148a2b9d48318ea0f7c7e4454382fe0e141888462870b0ea400983a7070a14e6847909907be3a0a1c2c3a900260e141eace8507ae3a3a1c2c01307520e0e1ec83e5214104ce40d86c9277d007620c81a6802715cc00982e302fe04cc06d80d70da64c941ca880f105609fc4148355048a00748a241338026210409982ed96c205fa099c013105604cc0098281101d04ce1bd81330cf60e141c180130a8a14e42a1853f07520eb44148837107e08ec11c82ed088a1e0c41683bb07a91a5645c888711a620e44654133870a0e0c00985450a72150c29f83a9075a04cc172882b105a336c420883b08a220dc373883e87ab336c41d413380260b8c0bf8545003e0b94416821302660b6a009c0130d2a0b8c0bf8545003e)) (q (ReplayFast.packedGroup 6 0x2ffe365851a97f300e48ac4bef8996553a5f4c37f044d2f8e78e8f2507be382230fd19b0c3d2f2e0858020914f229c4f047b18f62188c2a34bb389d633042724baf80b627825d6c1e911d12eae009885a96f319ac2a34b6586f219448df4b3b89361ed258dc50309892c2e27286cb19812bfe24684911e652bde7718eed09163b9a538c6870419299632883ce94a329447c48e2907b23e42528ca5107ca0f5c7104a519c3e0f7c7c04a459d1242a41ef909e8c4b18943108546941316b42d481b90709281631d8641041910464bc89710d32242a0a5c4110336064c0a549f38c7a191410649d18d4e1ae42da4987980a1fb24a7c3e51ca5241688890e71d660f5c75f46f9988a241437c8e4e920b0f5c1ec8e5491bb185450248c5a1123a041f39084803f007c46290b491b73cd47068f2291af235c78a48d990b64df246bc0d3019e3a6a1f6c56d07d922be4578f1891ab1b2c34548d3903e0762467c4e125e5232eaa984451295231e354869f0c91052e0a581d8918b431c1f28e96852f0a5c2a348c38aae151a45cc011112122de25a860091673c4c70383e51e3122be3168f1a915b040401044a58ab212946ba48a99152046408f88de915323b40898904914747dc9d6489d8ed2137a03bc07703b1226e12a8590910307e44404899925e09f44a94893a75a1cec376488b91162ec2448c4510539222e2228bd8910f160c604488584fe0a0c57f48818b020e8c2a885c1231e462a43bc17502e20082429d51f088e112c5604827804a29923f9c44b06d5039e41a80e68fc30c4497a477b817a02cc22a474d9af60f7ca2247218d8a07b402e8d908e3b046417d86c9069a52c212bc25702ea4a4a371c049008a076235dc5c110ed1ade2588c808ad315a47128a108d6706440ec46ad89b6050c09646a5942232f418891848cb701d40ec43fd8c3a51821abc65706960ff20c6c1e105f60632025c1f302da0d5c0d340038006012a328c00310a50e9e00183a68c27000c5e545ed80062eb20d6c003035916f60018baa835f000c0d745b3800631ba2c7c0031765155e0018bae8a3f000c585451d8006316a28dc00319b112f60018daa8903000c64144618006194222cc0031aad114600192b68823000c9a543c580064ae2139c00304e50e0600187f286ff000c90943678006209a176c0030b79083600186ba83b3000c0ec420b82c2195c1e241d783c20d34228865a83a709f413f894e838b000c0c885bc834b000c02583ce83030d449b740ed8b821f2a035c3610635000e00193ae8017033c22f40038086002c00181a50d6e1a942da8367038a075c072806b0a3e2242021c4ab1901000e0e9800b0302184c35b86ad0d66146c07684890a1e19c4001820b081e1574261857100d6096c46284810b2207e42a385bf0086123c2a6889d11460e8c8c6404380d6010c61d83df1b35000e00180430c26147428d820d1a5a4ea4653420d8302184c2478491110103b635b81d70016096c13c826101da1a940e2851b01ca16d410684ab0416143c67d8557161d083603586a50d6e16d444c800311521164005825b04c20604309820d181a33dc4408c5919a20e9407c877a841b11640e281d7001609840728893073e152c240800b04b60984021861307ca30ec1768be917f217049f540ed80d6083435b86a50b660f7c076420d86fe1534106437f808622b2106c20d0c2622740c084150816220450488a286cf075c0e2851f250e1152176c51d0a362ffc9d48c22841b0f5c2e0818101f212041d081d30016060430984150832102c68d8c591af2358401580690b020bb46598243059a490c132880704b63342105c51d0a3e0e0425585330bd9073625c837e80872d1400581d3191235b4445806a8017184c005804308c24f9469640438006184c35686a5038a07340218d1706722ffc03583e51a3632a420a85b7073252b2021c6ad039a010c19d820b0016083420d8262841b01ac106889b187508360e986b70d4a17342ad811b05360044102830d06224d0c8ef850b0b6a52b2021c20b0016000c0eb86a5038a073412e81a700d60604106839901ca010c6258be906ce0f9462c436794a2081c0eb86b704f6060425b84150821010e52881d7038a097407281f90302163c28e851f00560d9c6118c19074a03e403489ed0dda1b6401e8043115d10462db88ba86cf294403581810b1e2214208836719fd10460c081830d6e1a9406785b512110d9e03483a3005607e468380f90db21bb44f6420d84ba091c3f08c7f1876060c01580691bb603e41d281d3110a22e41218cc51a2207e49dd420b8006351c64583a501f20d9c12e8c530b1e350c03480031916002c6aa8c07004e184c10582b90e9a1d5435b81d70d4a14740e2806b14a21204442823703f2083437182650e5a4cf498985b519e60e64072896686cf002c6aa855b0b9a074c35681cd0676046c14d8011040a0c449a184ad1a99002e0c082b506ce314c12e8ccd03f6146c28e8003097a4ea40c082b506ce314c6a380f90b820e94035854d0902221c3908c07004e22141f2800b1a8201bc2088d4286cf146c28e8003097a4ea40c082b51a8e03e42e083a500d61534240802b06ce33340fd8067110e1c743718885180d221e2c18d5286cf146c28e81d3000612f49d4818100560ad46a380f90b820e94035854d0902) (q (ReplayFast.packedGroup 6 0x3ec612a85469f3b3e7411682391c6d3e7672e82331f693e5e4cc828113252a5655e8281152926f64de8d428b1b16343374f9186fe341a795cc3d1e55149e8fa852720313cae51583cb1ae615ac16f4f0f9e563c3c7204f818c360f427b2d5551eca3b541f08eae9ecb0f9c1f190fe9e5708d41198ed49e1f08fc1198fd69deb3a348c890ac9de323844908309122937469558546935737444d5823f04663bd26e8cf0f1c0a08dc7784aa58bbe14c2175caa5134a0bac4ca4aa586062a926a1c35f1e5515b697984d7a2fe453c26b84d90ada16525b8cd35053d0b9e17f830105cd280e1a3835316e1036e06d8d4283af075c5014bc1869e2f02688cb5906922e5a677ccef06d12c6e6e88020838f2c6c20e419f838e34420cbc19f032e076262ecc5d11e531663588c589eab14cc9254f3390821a841ca45b3853e53742d94f3192ee2f642248bb09e5b268c4da827d13c534d60828d349e473c8c4d04f2b932a0b944cc4f239b1625ea790ce0d0371376e6ed8aba9e3b01a49778df89b17265ca1489a686bf0bfc6c5421f843e0d7a671d1470b9a2716083810519c60a6a173c2e713892a9617f82e915493c6e0578fde937b0bfc17c82e713793c561a68a6e9e171b2c3244f058b9a1812773c1b90026143a771c6051da753742ab4ecda7d227ba75fc11302ad36166c2802f005a3b8275ccefd20763f8474bc5831145398e32191da9c9f044c7274e5383e23772727c15703d2493a712d1e1083933a60d7859904e533266748cc905f60c0c55e4e21ab662aaa1b3c5f506cd1836080860c9c1b16342c58a049bfb0be417f89da9bb715e45cc4c0986ee30226ebce632699374e82b8f59055a404a6b6c2511ad927564ea8aca80eb05b403a4dcb8d521a7c3234d7b9af629726e4c611027250f26e3d02d1e9a12448104dc3a6ca29f26decdbd046a29e26decf3b1f6a12347db4db98386069a6d5ca830af2288a6d2cd9b15b9367e4bb827f1659299e5338909089229f26cdcb2b04fe25d2561cac3123d3646416827a9b0b3bf40158f4e9aff4b2441b4d7b944609f45184d79a3ae0dfa6bacc2709cd35b610f85469ad318944204d65860e4d3a2b2ca110ade15926b1d02920a60ad47ab4caf81de457c6574d619962022c6aec0691fc534460df81a6898f16742634c0b83d24f1a431c6bf18151c862258720903b128443147358a6a1cd2057c02d015d1f0e01b87c28bab1754688425783c645f205dc0bb04ad19960a1881c82e719940b9437f840e0dfa1fbc1dd07ed302e17b8ed286df0dbc60540df82da037a6abc2ff283935562448d5c96d30d245b44d5385060daa6a3c30b12ad0a5e0b88296929b253455a891905022a3a203c41d09fe101a68ac5cd1a2935166a2834f1a8d353640f82dc98a7314c1b447c38f8603226a3c35314b53516540834d172d350e5c1835314a931166228b968c2b13a430a8cda9a830c0c5c04d3d85fa0bec4fd4d3b84b654824e0c2530679229e45382fb05ca270214bc297067534d608381d89a633604960918a9a5f05c460648b991720812696d089202a08f47404d2b807e349e2b1845e93773f0c4dd4d219a420d341a38b589a43296c1a08a4a9a3f2a8456d8ad9179e2aaa68ec31306d115ce2b98e369a370a6423d829a999f2b6c1a98a208bf717ec4144a69946628ec534429784aa0a5c19c46958d2a333a3b4c76909b5274612e91e71711214636688510b6a167c009838480eb01d412c46098d82182429443818d9a27443d4885111b20e04009458584ce161268cc5cd29a11ec63d8820c9a2f1b4442846e58bc61b942024d158b96042a688c32f0535341e37182249a0b198c90f4159827605641d687029a073a7c86a83e7219933fe68f9188891f124424790ba99f7081c111837f80760dfa679cd7319e533de6138a1119b533ce5089373079533c67f083e51c9101ee0e3807b103d33be629850e91230cec0b88891066d33b609c8d388e3f2dec59e8b8b0e3e2c1a632cc6513c133a617f82f906022792311c6230ae1338e1ba81d899bf004c3454cdd806212f2423c84719b333641f383e32131336674183e11d1d334606b84e8876f12ac1db4ccd807212e41db4ccba1823a8c1f290da9993266417e89a4998b269c1818ae099830f947354cb9a056396c1f29020996f40ac72d82371f6532ce2a7854b207532a641a910e994f07944834c95992a0a9c1598f64992b3e6c1529078991f0c2c17b891095d7189416e4499893232024d4c9a906062baa4d4c9a9136d322e555865715b5322608c811f12f9270e4e18a0f141a2f3c4e94b79867a199c5bc4c87a376056a641c667067931663548c5898ff40344b2911e98eb210c3234c6fa43a1aea632c9bd13ba26b438f89d898b748f4324861d045126a617589a898b316443124c55940e044c53e4c538cda5052626c91105d22382625d18525e5100e201872e988b178c5ca4c23984622420eac1c303aa0392620d4671aba27e261dcc5522fd30de2ab91de87fb1b4c1fe4c3597ae338c5a54c298dc60882611c2d905a2091260fc6a9065e0b8260ed19b21f9306601b952898274ec414e4a718d0629c2606c0e301c20762604c62504192fa61bc827704f201145f44be3808a089a4b6d317079d1d6e5f1896d07ca1d6a603c0030799301602d891e98073b5c88083e52259) (ReplayFast.packedGroup 6 0x34aa0e2c1cb038916b61818864849308c4124421f8b5a087a311c5ab0c4532fe04d8e5286b30d6465f4c238d42308a45cd3851171274613089d08e9b1b143a641c5837a0712372c2fd0dc92cce3658cde8f07523c599436f872a33d41c9416382c60dba2ebc1090bae1e0a457c8af1e0d434609281230041433607e84de80f701ec16e42eb83d20baa083c29d0536041c90347838f0620b413c50bb97ae0dac5cc47b18d421ec2855c127003635327b5ce931d06122c74545398a723daa25ec037097942a6ab883032ab50b2e69a8298836b0b2c0da89490686243279dc2371e7540268a78f6f2011030621e8a11018135be87c80209a1f35bc56f4a4f842a293a67cc215106d08a641b822895ff004467c853d1a1d21ce24e8872865f0b44197820c82ef05dc57f509f849e2a1a201c021017a100a7ccc5090009301e6348c069ea73d4c77e4d2f86ea34ba77ad05d0d2928de1c886d6932328e49368a56930326441a489810e9228da75bc9ab197939d61eb8e749d533adc76283d71d513b3e6cf8ade99e7309c6794d019222244c5e7892295e73b3c68083e107c63b724d5d225135502fe57980bf01860f32400c80124d62a1a53dcf851f320f9471148ff86920d4c84788fe935729ec61e8533284906660cc8ef488c709d4231827691af235c4d5487590ea0a6a84ac835163541f61498cc2932326443a48a46a0c7385c0698dfe9f93033c7744fa59f9223827b3cf6721b23e94154907c88eb200423a8a878f0609d2527c26f106d104620888f49407280c5438349149d292e52583472b612da6489891912462da448e4e47846208f47234f7b94f628427b3cf67056a0ab48314f679ece0aac7bd508f946209fc511508d84fe2c92843c10323e5063e0c782ba9953483465491e8a10b3db4405505d806252cc00280ff0669416e979917f1979285e1a08a16927f3ddc21dcf7d07ca3872060c43b0872030449f5059936601645484a7ba44a30f44008a7b04e9414e01b92e0a09b0ffc8eb4cc3998635e2312c62520934eac8f980fd05c141061148311044940fe75290dd07ca430a816c5d30d2940960e481c1034d282650482769953048c0928ca8a0332824806c78304f1402e77d812d103e04041704f9f86a63e7a680ceb507ce441a524cd0106820d3c4eb4695949254fc34a5009942208844e5804508813e7e1a48a169f3b112c48f4867931a28f452140bd817a219a767cecf2249188e1e186229eff1ec426d4f7382e60a627b6c19d032a07627b0c30f09d53bee007939c9673278ca478b389af3207c1704d119af20892218c2990c260a6c69a843129b92dae688834f06822daa5e0cbc116f9174e8ee87ff066e0cd42e9943e9de3198c3094a81853653743094a4b95020d2452547b18d521ac435a87b0938b271414e4dbd960a0c0c4d64969856603d2473c8e721f63e7c2458f8881eb03d44b490e907be441a57fc84b09f92bde74c83e5219527ae57b8aff13d63ca2446c55b111935ce0678b548a7314e415982a71ec114e67bf82a520cd0f161e28fb10a71351e01780291c392a66410868a93f7000c0ec81a5017a008246bc8d701a6035470349ab9df640940688e5a8e8f004414f465b8e8e14aa039c0730cb514e61e28dd087ab27ec17e89da82f711ec0d283cf002a05ea1c1c53907060f524c7cd471de10b7e4d5824505be1b4468b87a90b6a35cc324859f0372263c6de89bc931f263c12282df0da2491c93989ab1a2e1ea432485b50b3e06e44a689bb1f66046454c4dbd9456139254cc24524a626be70d8f6d07ca3dca4d5c2df1a2e1b443d486490b6a167c0dc85a3048a35cc53591b1037e27d41b183730ab608145c4800d0b96139453284de931f0b7c4c782db14561b4430e86490b9a193c36d85f909c9263e122900b05be345c36887a90c9216d42cf81b9175616dc221824513ea0d546cc812b12fe2a647ce898f04b609845c489af1356172c2c18dbd1fd92a66791900905d22a7454c8b69154d402e4de897ea0132a8417489a09f0318647c05001a1023fe674083e521112eae2cf85a117553fae55f836b15b51636199858c9f93248c48e869911f13f060a390009333016c4cc44c58de6000216fc4c5048a3f046f381bf05ce1ea416f4fc185e628ac2748d729ea73c041f28e02815b02b43ef4ee19dc203447a944c58b6e110c1228d7313763f0493984eb091225fcad484c5067e4c8ca0d8f11019e3a0c12d8fc89e2324549b7891c898b56a412285b7137635cc2748a2b24e6110c4bf84eb091211341318feb28363c4427f84c49fd724844708ff912393c4678880cf1fd5400606095828577563c15d89009fd73a0c70291bd1d0d3f064fa8245137635cc27584892b5225fc991941b04b63f2484c8e831f823fac0678d2a9ff31d2448848818ac622027f9c2ad20b53f267ef8fc89fdb00b462f4fdf805a3f4e2c18c5e9f933fb41f28e4a80f7073c03d4fc389163a724d7c9af047e08cc7d64f5f85560ad47af4f0f8d5215c277ac1230322000c010438d956a0e345644dc183be23c2175c1ed03c6237a173c2e705d502b68c180ac9ae716dc6b98de902cd35ce3d48dc10b6e3bd478782eb14560b7c0b3844d1ae5253e804894f1ff13ee616d89bc9f673e5c470447f8b1e11fa6a3cfb3060a351a7d9c8e9060e23d26bfc5a51afd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29f2306d2730f7a1ee43ac878f10ce29a20b1c60d06a6282c5a78bd517b607740b1460d83c6148c1a987b90f1e49cc5968a3b176115f615084ff010e141c2be84bf19524d8c9068243040207fc13190bd0d2a094c12a865f0c1a4ea497380210792187a32fc3390d52372c9f0457d8542125c074840b010e32a433c844f0a0e12242219363241a090c1719273040207fc13184fd1a8a1a54291825304aa09343de87a70afa0ccc32f85b10d7703d415a8a508cbf49cc4f983170dae30222bec69502160ce401086a90d3e1aaca4a82e1078a0ee41e492732a4655244c886990e3d13f606388b319962bb489c84fd218642fc7e28881216d13f66a38f1d15ed11e60c18f26810f0a842848087065f105407440878542021c1c8832f03ea039405a920d26c631a428384ff02ce29941e7835523ad0cbe0438391061a0a840fa80e5241a4d8c8cc8497065d11d672e83df205d0cbe0fa8c6924e607fc1aa88351502042a043c2a1010e12fc906832f0622372c8cd84378a0e34ea197c2a1010e12fc9b1920d048649cc18b91630a0e0da410081ff04b6307c23a832f067910c62658856810f090c21b825b24c60da418e82a1091203a411582e3018e13f427083110c8a10c46c2840b1ea63ae459f83b30efe1bd404393ad1ab910c61b4831d067e110c93980c708f2113c28f83cd0baa00f432f857d264210c46938eeb0e663d22218c4311c3d15f6089857c8cbf29f49b7885e8afb49cc632933f18a911e618e847889fb0a8424b8243086e096c9318369063a0804244936324e6031c18b8a3709d2307c66884c109a2309c328820d0526151c028857d1b0a13f487f8b3f07663d4c3ba88a30f363d0c35d8fe489fb3f844518efc88f3031c88d44378a0e0a82218cf3d1e890a86906843123d20d84906843123d207c44e7910f1902090c65f81ff04b620d421b831108f203c4074840b163a031c46d894f1d5e00b41cf82a111260f9401f8fd688f348348f4833f26c607c463482e324e61914540810b09ca132c9399409018e409c2f580f4886f32049b18243062e13ac69b912102cd10c6218893f26c6483421b81f525960e640728c69016a1a7c0748c81241a07fc41a850f081613f423c8485879a059a21bc431127e12141888c811b962354074920d0a1e102c27e919b086e197634a90bc890b10c449f824319020c5c100848524e61b5c18b8c810a1e42f434a8b1d21f23634028448584c64d8ca788c4f090a1a849b182e10a061ffc08e8f15217912163458a990cbe1974331955126e510c649f843106224dac100825b1b9603a4906848506d234ec8cd915e890b0e146e586cb226e31d2218c93f01d232049b1920d048649cc0ff825b24c612140fa8c43061a465c1c8835518d210c405a883502ce29941e7810b224211e48eb4485862e03a46408243127e096c931820126c649cc8b1844f08163164170848506d20cbe197805116391216939850314e2121488b462989aa15ac2e78628927f13ac322863d0622090c1718cef01d213949b58c81088648341008f0f09963d64287866d0d2a24fa7acc0e9088649cc46a8663295a24fe7ac893e9e1f4d8c93984df23363c3c287843722853c3ea788f0e99df13ac31e831105c64dac640825b01d213949068cef099644a48af8368a25303a419f84430ce2459c0748443018e27ac49c88e7004a0f948948f5926421f247a24f59a4e63d62677d36309be466c8b4867119dd45a60639026a2cf49cca054f5998924cfc7ac4b6f8c9a2dbc3024f7f8a763dfa1e9cc2726e60f4a8b1c687146d42ee473823d12713d6653e811f28153cee7ac8f3b1c2d38e61e692410795376e6ed90bb1c71457e336850ea2b319d48aac5831835454e29d952ea28b1a5400f5143a95a007a88bc50f0ce2031c12d90269e2b49cc78a8b7ea04f29443ad802b222d3d367a69027091a408289fcf411faa12347e74bb5976a461289dc04d004144e659f854b0aa2441a89bc40b0b2129fe2998a7ea2632944157801e8cdb19b497c4e459db608c4722512b967e44a62a691070aa244122a6c54b0a9a44227c4c2ab1cf53cf679e88651f113f367e68f8aa24f415476d822f1fb5349e1f28e151a4e384a892cf5907ca385a87fce6d07ca415a7e6c2b52211306e2a88c1a9d87470c42b43e387c639ec1f08e7287c70f9c1f1906e8543253c7618e411daa3b5c13382a09d5f43fc4a78eaf10ca3f32890c1d5241a301a88dc75b14a200ac88d5117920a03d42a89116a2371be43ad8e971209445e482875b0f921be288ac675120930a61b9920d233230a2560ca91159e2a843f18ac0a17715e485d511390564d8a71cc36b15ad2eb62b08e3883d707ac5d650e383d6438c0f28952a22340f4155900ea1fb073c08580bc9f5f3ebc1558fbc9b8307746e050fb85a2118287cd19d05a210da878d0c320c20ab47bb50e980660812873c23720ad438e0f58bad13c13c3e3458f0f1531436672d8e6d0556395a86ac01b08e61da230fcda10c3d4336a078954975b07b45d64fb78326049a5b2cb6504f53bbe11b8fb69dcb380c11b8eee919b0e7c1d090de8bc33cc42f088cc9747144c28b851917452c1613f8b049ca7006c14b8258979705a45e54d6f9d4208bc7e341d383a624b2544c281151134ae0678ee499eb04b49c890cc99bf0a446b74865845e) (ReplayFast.packedGroup 6 0x8ac4498a111356097407a8893187a107c5798c25112e44cc76e911f1e72017402b8b54912f08f42bb8edf1d8e21c470848939c8e3f72440d15119b6346a43ec02f005a3bb2439c20d074e4aa2433c037011d217e01b9390903701a46f992c1255d1f1e7af905f1ee91eae5158a110cfd1e6e77d922085fb36f417e82fb136d0f561ea8d3d1a811e66a7892be81e71a840794767839636e23a6c52b1eb51bde53f855b11851b8e9fd88e88d672e0408c89e48b3b1674a4f4693a03e3be478d9016893b0f7c86f44879e56336a234c6432685100673e8e710cea39fa1dac5370a66121a076c3a501d90d9e103803b06cd06de360887d036e4a020c8c6c103d214a40c887bc875b0c146a941c582720ba4605419986260e020c8c70702762d1a073c0ab233e0eb437b40e182563d5a04ec5cb0f31023e24e9390800b0dcc073809d011e001418786d301ce110c0fa82e32332465c05c839901c2138437140e183ea1b4c1cc810d1582310c5f883551e462a7c4c2400581ce023c01b837309d213ac18c8873029203848cc8a11184e0ed400240e181c2071460640e7811e46d40c884e909d612cc63d8469142200dc0fa83730632309c0808005106a1acc0734191811e00dc0fa83730da60c3c321840109662d7463d8191002e22d40738015033106460fa8373079a02e48e282ed032217b2200c6d314ee04aa1dac03703ea0dcc0918835013a0392047c693006e07d41b983b50e9a061c1cc86a102ce0c64047895f05da001440f840105c11d361da803706c20dcc0fa82ed017222d410285330e3f0f3c0b343b58d2600dc1da82048d2700dc3718c810d251b8e1b0812a8d2707d41b983990d42059c7b2869326c648342de91208d2707d41b980e101363372092c49d0255023e091812503ea0dcc41a80e5038a023c469465fa2e612d4a1a44c989464e42125c583049507be7dc8cc883cf0bec0f340b18c362272044d273123a16dc04489210da207bc48d8d170b6a167c426844d122e491c48780b10b36110c53588e128be197c34989230d8236241dc88e128be2474491929d0f7a1e8c48c84c9189a5214ad5469386c62cca32fd2730b6e022449086d11a2e16d42cf844314d6245434989230cbe2eaa349d273123a19762db8443103613be3e2877126b102262db844324e618ac04485b508ee1b344c78923122a0d3c7884089a4e624742db844311c24fc43dc878f0f7a1fac383862b03de168c2d28917121e28ec1dc80890e9a334448840898772246c6d086c50a421ef43f58911191e4d741ef80888993248c48e8b69290e24548a68fa483df49cc2778921123a1b1426489230d9a1a4c2da9247122a168c48781ef0dce245a264d273123a13bc33884c908ee245434e892089df49cc37186d10b6a168c48b9247121e16dc22184ef0cb91b8e36885b50b3e345c2db844314d649cc5d586930cbf2ccc171833f1e211976939892324e61b442da85a3122e491c48785b7088619743f189108cbb49cc32e891526b2238232ec30f0cbd132693985a5121e0dc4351859b124616dc490860f09921fbc37188f90cba197c17193f6899349cc49085a3122e166c26446e39242183c35f85170f8e195c489914d122a1a7448e465da4e6248448a85a5121e168c48b82fd0cb9132622187ab0ece1322349d27311c20d942db84770cbe0b8c09d927311f2110c48e89890a0e246232fd27311c2517c6079273123a169448785a3122e248c36086e68cbb16dc22184ef0351189610682d10c25177e98b84548b2f1a4c9998a3c87db1b8c1f6446989a613a221bd1ed224d0cbe6b7823d046238d2071ca1119e5021e04f80e901c610dc2868087065e0c44221936b021a0b8c234927316a62f64a478a0e88d349cc1a78b391725038e0718415217a021c21b80e3013e14346548415065e00dc887883501e2102c9c88311183205f427284c124e6031c66588b315da44e400086ed0dea1e6c3ed8469207e17ac245916b0b2d11a65e28469272a177c8334437813e03a419780870256038c283809f26d6090c9d5920d26c6480420a865f0cb9038e04381a3010e04ac283832f26d6021c09592db089e027c90688b506d2090c10091f32756096c69d866516f21aac44b409d80620274071432f810e027c21b832f025613ac0fa9363241a366401b8c810d424e443568c0702cd0cbe04f843701d207d407280b9016648348cc830d010e306419791cd0d3e54bc257853b034a553230fccc120750cbe043809f086e07d490693630c3e08048f98391065e040c38f862502cd1c7e90080868c4b039405c936322423dfc8fd4437813e021c0749363089e090c01b8317086e13ac64093b725c20f4c0b34437810e0c5c121809f01d2113c9b1920d0c3e08049d588b52092189461383d312d613a421b85070d2a431221bc6a9086d038e07080e305d9187e240928b016643421f1c3e31cee41dc1f2906a8c1b1b2ca788ef111a9163675b88568afb0b344e244fd8c3630ba228c415097d021e04f832f010d0a86228858d0419058e8928f4e810f021c15082430afa07d49b4830d23320e6435e86a10d3e03a4227850709fe102c0b184bf2336483407280b32a5e14ec0d2816682c7039405980a519521224074844326c6483424b94211d5a0ee40d2853b02c60a34a97416389fa058c939860d0a42)) (q (ReplayFast.packedGroup 6 0x2f4c39c87cf0de61f4c658938b1909117e1308c70841f31ac23b41a18c0627fc50240838a12320201ec7b10ed1009e43b926b1ba1002e01e80831f16009c00590c105523f34838811ba70e004408d403da202002c0418f8b21820ad401e800b2212479c25687b481df43a413140838ad200f400581a104c501e6018809b275500f6013800b2182441412e8f27010643b403c8eb301de00dc8e3853728f240ec11e80cf055641c41da8607115a3f4415f803d0ac6083c39693ab02fa1312077d1011f16002c86082b505523f34a3c80f720e1020e880825d1e4e01a4013825d0016430488280ef1f16471ca3c808302fa4802041ceb31e4e40ec067823d0a6e009404186ed0e4e0aac83883b50c0e3f4415f8cfc81df3acc12e8f272076033c793800b2182060c0868eb3004e441411e8089056a0aa47e6947920e2190c2348b230a1636aa013c45f1ffa03bc2b282431fa208ac005825d004d03de2568468804f043486084791e4e3acc01391050ac600fc0fc83e721ea00043768727267a0afc20590ed074601a436c80f701f23074838445f81de3acc88282431fa2158c01f903b0456117a077d10504863f44759903b019e035479390f504ba3ff413389e90e561cdc07745659f1608042b287ed2202197e01b8643096a197c4758a0a8acb3e2c2b28569a40244022b2cf8b001644248608565055641c22b2c0370202371211bc4af20a5002e12d8eb300163f4412185691209002e1308f272076441411b8563007e002c7fe40ef81de103487644d789ae15925b4d27313452d3e044891e968f1604034879f258227b259cc0cf1a6129ee0158a7a96373a7c76c86751dad29ee013802f1c11123e24790d28ee7440433a91028c6b18d449d877312dd18d6846827f0c6921165838abf04fe25621e1ca7b108a29ec1f383c2910f0c7c443474f83621eec8dc874e8c6b2a4c57493f10f7a1fac36294510c2218d49ae46bb8d76007a196c49b09d504169398299065a2a040828c688d6b47cc9d580fd0fe10fb635a83ec9383004486a454d8a9e15320bac17513812bde0f590e295db078c6e048cd874623320bdc53d02f5225e7cc92e091231ac4611483d86ea22423d6c22b211d114e17f845289e7195427943dd83fe09540b582930402151c1e3883c83d307a48be43db87b642841ee8e8e87b70f6c1f38e848ebb271c122472f810e0c52386cddb2039194e26880be8ad7225c55f834d144d150e8a0854704360a7226dc0b71b21136605b882e887b136c26c856b079d0f0e71483e11c3d06d61f38e6682ab06d42258652827f2bb42db85ab0872150c09f856f15ed04fe2d58439078613a42d5872f038210e41e1856f0772150c21e936912ce09140e093692ae60724171864306224ddcaad81eb027e49b43d6875d0e1a4c4c0aa81ff051a043415690fd09322bca57bc2451eca3204171841b0a1232942838977121225bc34c88f295db14cc8748e24824347c46918590801300ac4f681830012048247fc8ff1f1a38b41f28fa891ff38b47ae8fa911fe3bb41f384171f3523fe7d48fab0a96033c0128d311f2a102447f4a9f8aa633fa54cc26520b517fe20f85fe91ff0f9c7cd4875a33621d463b8f72914b168c22c481f93720a0447b4599896a02322a4c39318da0e5222dc41b274212bc20c8f64880341b483d83e51cf1024e2a988868063068487485370062181c29991e124a656a412e826120ba04ac45a82270a0e024c65c832f08b62ab4551828f080241941f2906088b73b3c2318d43062a2a7a049c12b0a0e417477a846308b63b3c049445b91fe024e86c911107ca29fa018d0e90a92478492995a904ba098415f845b09f616642318031275604ac82e84890a0e024c40f8da51d9e3e7c2f18892903f43648888faf00520ecc3ba87271bc229fa049c26108b61664018812b23c212bc85e403184ba09840188093247e207c350869f05c24d5c3e14599814609740e5826108b613ec87485331532229416a8599116a2014912812b23e6040c8f084af08321ca46ad4a999a120e541b793ab0d42534222dd1e124a6097413080311532116c6648aed01464eac8554aed81e6028c54fcef52001116e54c92530c9a1874257803125c2116c6a64a9986364e8454f850715312a7e18d861d0146412254cd1e104ba098405191f31dea19942b2801e94ff404c155905694ef11342db4a6991ba059a505c3170636090c80548eb8d421aa43588872839709840e584af1399072e47581a114161abc35381cb08261a2ca1144b38966320250ecdf50cea37ba505d2530076081c1229399139912f61ba837915e902666bc82e101324d8a0b6c375037a07240b684bc88bb00b422e49f3a01e3d3c156903c939f028c2a24991a31601a49cf498f81fe3eda4b5c087063511e623c8f8a92bf12b430240779a6a01dc58d8b7080ef34d416b80770041253e0898a1c8fcf4b543f3493f9a5a08ec11c8ea08ab315642588d82922f245c728491b813e098a48bd007122e478449f4917923633541228917010d24fe1f28ff49237246c7ff83df200d246e2b7804d200e0f3c22783e72005245e80383e51fea4014258808c922346141e848d38c3a3c2a461d07f1cfe0f941f39073082a41e244ec52d2789022e03387370de21f5c8fe808b0696321244bc353069e286202bcbf501ea) (ReplayFast.packedGroup 6 0x31ea118ccf9109d0336270861b019908be68b85b514d6167c599422d82260d4c387825701a6321a108c30d181d05c6089834d29524dbc0d88443101254aa047c0110522353203cc03b1dc501961bf8244806309143218372804705c434a4009857e466a003cbcf150500060048079004600b40188065000208c400384371fa6096c717400780120004118807900ca00c4011802d04560cbc21b8dbf22ba1dfc3bc8e3b0dea1f5c8c3889324a6384c64b840b1c7900060328031004601e4004808f1c8a0cbc721807d045636fc3ba877f0e4e1bd4116889324a64e1c7149223002227b4000800704fe3fb4154852d1cf6084415f9146845b36fc3bc87d7230d023e00480651c8600c40118079086e36fc3ba87cf17a6096c72a4065806201e4011802d001208f4067822f011e08f411780cf00ca3d0419781831fb62d246df408f9fb636fc3bf86f5275a096c7d64065805a08ac9298fdb112636fc3bf87790dea1f5c9d68fad04b6461c197403180f200241158031047208f411789bb00ca3d0401b92531126122c7eb808f1fa901961d7810d092244fc449808b1fad00c603c80090062390c11689bb00ca38a4248848d11263b540458ed080cb08ac01b92531126122c76a808f1da100c603c8009045608ec11889bb0062384c01b92531126122c720808f1c7d00c6248848d112639040458e3e804701e4004822b00ca008c1198231006238042488033270e224a119c02300f20194004822b1c1e00cc9c3889308b612447144023804601e6004822b00f208f411791e11f9d01e6004822b00f208c48f08e3680f308ac8f08eb080cb0024115802304660cbc03280311c1e38a4929889300f23e22018c00904660cbc115823b046226ec7008e13006201e412e92730122026c1ba905d295908ce004823304620984700423384c2383a032c023001208ac0328e0f006610dc9c3889304ba19d48aa8e5480cb008c004854f0462225470087790fae097421b91891c5d008e004822b23de08f4117803304c23f1c7ed938704ba224c7d686750556160c7df807918363d02004c22b004647848f5823300123c04130825d0066415465b8fe7270e160c2858a7f0cea01e460d8f3a801308cc82a8235196e008c11591e123d601946df877f0ef21c0437a87d700123cec92991870a1500260048183115508d61198023045647848f5806520aa00a412d8fd31fcd08ce011822b23c20f948f5408b8b962cea032c489004608cc4dd82351e761244246850b10f601940454235804608ac01b92530a16122c43d808f011508ce11f82331f75022e777904a804708ac7188e69046a26ec8f08e5d0a5e39b49298f3b004612242468e671cca01962e587b4804739ac734822b1c6214bc736938700663b9401192531e76478472e8065196e096c7e98e4880cb08ac8f08e5d1b7e1dfc37a87010eea1c9c3bc9387004600442a785630306022c00489ed0002079400380650552395c8a382bf04223fb42bf82690e821bfc1f080dc8a5f176c2b28f3b0456478472e8e6b0a5e380c12e82611c92456465b452f845638c47348e6b23c23974248839f0ac636fc3ba852f0f96392412d82b5196d14be1158e6b23c239746df87750ef21f5c3458e650a5e170c3cf8e57196e454412d831d0e6639222b2c22b1cd2478472e850b006e159473585691dca36fc3ba87790fae1a2c732808f0cbd1a2e7348e310ac603b4724825b230e32da32fc22b0c0f478458e456984c201e486c45659cba122c733808f1cc9142e73690e71f791316129802085e3090c1da8204819340cc28580c904b6131485c40c9a4a608ac7fb84c52172098478f90f51d56470406788bf05e23f2c13290f307be4384026856f197a24442e680c9063a3a5a262c50b1162131219ac16b04320cd2285c03b0ab6197c7b244c5a0d60a8c84944bda5e6199489d443b9efa12f47bc843b082a3dda25ec3e71c3909263e78727049111e62a382590cce394a234c2df02fd02ee12682790d5602ea22fc45f06a60d3459e445f94720d3c5234379849a200219ac25504a635a20b8c24d066a07243f340bb849a02ec19d817103fe00841bbc215150d0dd60c391cd06321a8404c43738076021c12241d583e60c520d5c1ab023e25ea0e5c0690b024c02042c3a300d202120e1c409088100ee0e1803b095627320e1cc810077070c01d87ed07ca2fea01dc1c30fda00ec03e81cb180209841f2898717fa0aa45f5403b83aa0ddc1b9831706f20dd422f93a7038600ec11885630fda153c31583e51862305409e92830af5075601d820706f20dcc12282df03aa05fa22fc1c30fda117c1f28bf688bf1ae435381c30b6a00ec13385630fda153c1cf837506ee0de41b981d5097a4ddc147845f17ca30c45fe8c47100d117e0e183e50fd9070e23c87ed08be11a4673825d18e20de41ba93a71b5a1abc3538def038619c4345881b097605f409541c388be0dd46a783730d2a1fb422f846919ce37bc2a9837906ea4e9c6d6825d18e201a46a781c302fa206c22e8a1d091227f43cd825888f3117c234837906ea339c9d38dad04ba31c46a787ed06e611e464e81831bde206c338869488f3028c3b34469848e117c23481cb04c511a6123845f1a9e3274234807d18020aa4692446984c6117e3f6845f005a342c01d837506e6096c6f78ce70aa6))) (q (q (ReplayFast.packedGroup 6 0x40c6d8879f18a1028609287f90142106c40940a1824a1fe41b287f5085602848c0877522ca0fd420987e88857049422d87f8824b04941b287f508561edc3c5849708de133c6408812899f10ac3db878b092e01f41d7870909f20ab4401446f824a0d943fa842b0f6e1e2c24b85510a32028421a853f0cea331c3f484f90556200a21ac1031b6110ae2158813086a103c3f444358856204c28c83f90f121b843398464885700b4705412586ca10ac2a88125086a00b4705870308de102c6d1446f86ca10ac09284350aa21c0c205846f0a2a144c5dc84971b5111be28984ff099e11ba21ac415086911be28c8513174611bc5cf44358aaa0d9421a842a8e4311345e84711973e133e2268bbc886b154428c8870824b04942158365099e10d22aac40b1abd133e26784151ad5133e24485510a32124464d8103081636a466386751b62352a21ac4151ad600b47058dcc824b0d9421585510ce6155409285190816331c6af41258aaa0d9421585510a3200b47058491086a102c0928cc7192510d628c840b198e368a092c48909ca133c09281030e8210d401b80bc8aab17ac1b2442b885610546bb442b9bca0d942aa87111b2e1c846ea84cb085636cc381848909c910ae265842b17451c861b2855509161c0c2058db28e230f5c6f847098ff21fa4409855509221c0e6ce87851bf1119e43c8ab904fe2c021b2cdfb0f2e119c20b8d7d06ca197623083f488cf37dc3cb851918fa30e41f28deb1afa102424c8c811b6a376424484af07f2119c47f45b987f211868ad813c86cb10346da42f580ce01a448b42e78a1214145da84e485932d341734215a486466418a400380060f32104c9d519a6099410a41ed925607b44d882c905ea2a3c4a6805900021b4c6cc8a2d0256044c6fe82091c350bd616481ed046a0bd457e8b0f06ca0e041888b130a1a16dc5728a2d088649ea1b2cb1316320b2411a82f5161e2bf432e89b085eb0b2411a892b136207b43698d99062628b46078b13045a2c62164c9b105920bd417d8afc85eb0bd416489b103da0bfc0998a8e85eb07b436982c905c6478c17a83651bfa2a3a1b2ca2d16322c4c4d881ed1b9e1eec27891b906aa1d8c57842f5846a24ac2258b12859308d44958b13089608d449589b100b6399c11a81ed162624ac4d8805b036e2c6417a8afd060a2c549f7868f03ca344c1b28ae502723af438187090eaa1bf4164919f1612168c230828f15e10d961878e58860b016c0f287bd0f7e1c1c37e931485eb08d449587f316250bbe2f1811311fd07b658b89b1046a24ac02d81e505de2c242238b13162a13ac0f686c50a521f949ae8a8f0f7a1f146358ae50f4e1dc4a278b111b423cac95f830d1632101457e42ef962a113417741ed962e2c4c11a892b0e420ee417a8ae50af201740f686c5136213ac18591791b422c42177cb130fba08d44958b1708962bf46ef8afd0b4616e44394235a4e6085458a4143828620aa10ac235016e4a2c10a871124e6027c8d5920d089e230417c89f9177a2e84a9393f284eb27dc0898a6c846b02dc94582150e2249cc1bd89f9060a356210ac21524e62b2a114c2fb05ca26fa10ac81b0e220dec10a8129067e02ec93994ac842b206c094812b103609d410a8213042e08d405b871106f608040ff8243105e08a411c809f016e080441785cd0b9207fc9b1920d1a2a34ec52782628453193442d84e524c208a412e836508f509d611a881b016e09d412d8031190242f211ac71106f60f5440d8235040e084c18b8c8105de33649b742ef85de27da11ac71110361d2c62786b1046a0dec43d83168e97206c05b82750e220dec1ea822b018e320412d825d202a422c8408f071b7e1dfc3a5828890f708040ff8087268635e2177cb4105de2efa439c34f16311c46388881ba4e62c52388c7111035213e45e8bc2903749cc5bf472f80be0bfc75f4365889e46aa117c9a106ca28846078363045e044c3978aab068e10ec404c507025508be3678c0f06c608bc18c4807822610ea397c2871a0a0a4c168855b1052118201dc03b0e5d068601d81a0820b00ec0824805807623aa400c03b28b51fb601d88a480ef00ec03b47e7807625aa039c03b00e51bde01d86f68f9700ec43940878076021a306c03b0c19189601d8624854300ec15047b580763c82165c03b05951ec601d8d068f3700ec5404767807642123a0c03b1ed911fe01d847e82f700ec0bd4739807627ea39bc03b1f21065e01d81968e6700ec70645b3807616ca396c03b1da51cae01d8a708e0300ec61b46ff807622420a5c03b02951b6601d8c0c8d7300ec53246af807628120d2c03b0349000e01d80028ca300ec32843a780760e9a309c03b0c2517b601d85ec8b7b00ec2de45578076155a28fc03b0a3d147601d851c8d4f00ec63444818076120222cc03b08b11a2e01d880485db00ec176420d807608320ecc03b03b10f6e1ed8a448cbf232c22595528b1f00eca6e858e8b87047c2f488fe8aff12c49484569868e10ea2b2c1cf2b2514be01d807304b114b60f292888a173e7456b4107820e48b221bc3ff1edd0dd607a9115003d06b64169260818b00ec9db80c503590cbe15f88c3056a3d8c70c83e51ed10afe15482ab11fd08d6007823484d3090c10081ff06f108e62fa85ef09b102ee05b80ba846b006c84f4233987a) (ReplayFast.packedGroup 6 0x14cc29e861916dd070e0e18454844b13a428c42159fe642720ddc3a30395061e0028b4c81c7112c182936c819b1ccc0094099800a18c200eca03149626043fd834706a6275a002c1f5013e30ac8cb920d233202d4059836d019a0e640c3869f063200140008225059a454a002c09f185648348cc919701660db40668187063207d41cc869f23c24d8c0718339059a027c8cb8c2b235e48348cc80b306da07d406683990d42061c18c809918864784002801d279649cc334843b264223fc33a8ade820b389c7c383e51f41038e131852f0a76069438640cda41a46648cb80b306da478405a936303ea49cc1aa839106c2038c066810505a216cc1878011040a14cc0d28a6881c7478429d8535044a06948e380010cd22942066c36107220d548f09197016a46649b191af0886310c93982e301c60c3c10a80cd0c8600040028f23037619a422188ff14a20f34270948f0b1d06ee1aa8c4306c23c8c19f81ba8b1f2a9c2f58a9c819b0e441aa8c4324e61c6c30d8b2119220f3c35c858f0c8e2f84066866e8e37478471c816681c7478418c80e30e363444a3d81668e37309cab3436d988649cc1898087279635248ef85c90e5a0e44a9741bb988628845558c8b154207741b681610ff204e44478765014a06ea082c105016e0b2a317c6570e3618ba3fcc161264d10fe50889cb087d01ee62c807a838702f40e147f58b9a1a2430241cb804a152c0e544ab8956411a097c1030b9604ba3f9c55b21d112ae43784ab0fe60ebc43747f3990240ca3f4c4c125e51f760958c490e2506c63a48b52829b06c40a68bde8f6f18042d5479785620abc47f45199d1a42b43cb90af0a96406c1f28519212e428c20b874b1e1914661f285188f2f0f9c853443798ba281a0cdc43708a9064e0c9819b03b114b6a33812b087510be8ab852c87eb10bc1fa40198af200623c5c4cf00011e1e66488d313791e1600b920882830504889475d9336264c4cf87e313291d563c391888e271c4c4d7474b804a2ce2389cc8109563dc22d5c5eb11fd0dfe87d8286823708ac1bf83fd073613ec1aa811a86ff1c4c115800120121d2c2d583630da60dfc1aa904c8b571c4c000822b229e1d2c2d586d30732070421f840b20111d2e11580010e264024111840b1bad1c8611180008e271b4c11587131a2e00042da92470446167c1fe839b0ab6004c0dc8f048e2708ac3898001042a30f48f093f8842b0c3c0c3826104291c4e11586d30e26478411980008e274c9422a4711a9a206e432e470d99a2059a384c7131379111e340851681cf04ec0f2805b088e039a381c46711322472097c0371712143409746d98b5e1d744d541478d124a5a0a1d363028e050a339c5cb171119762e68b888b0f090c508457d9aa216d22b2c7351ad115663448b228aab3b8406a8d2a8a7f137c21785648a33102484b4515972a0a044b844db8ffe2072167ca9505062c12160c2c114320d1c55442c1869a285a0d0c55b0d12173416781bd037e0684331829f0582006c26d92ad25b61b6413141a1a5b617349f3851501ee17342fb8733190206840b345178d0a083228ac2cf037a06fc36c868904c50b3e28a8ce3059e076404f920c8a2b027c05a8b450b9a1a2496582630a2a198c12a85470a2e1b2c321865102cd145e18b831b03fe05aa28ac68904c6073c2e685150a5e1ccc9f3451589b602dc2be45138d12246a27cc01b05220962267c37f044912de21683ca819733243864035806a032a0ddc035037511be41f86ae88cb1a04357443d915a3532215d23b16c909ce1f28e5682db166425a855b100a04ac275850d0c7e257c2e4812b0a1a27f477d816d039e494c0e081c92a5e09cc12243f5887a0f32092c22305bd02861668cfa806b00d423280a1085500d601a83e502490f5e122836598963ada092c365024900d6092803506cb10644064035824a00d43c5840d1b5219746f24035806a11bc608880f17e60eac1eb8c21184a0fd45f6848d182e0d94619446f824a12dc12e846e896f049420c881488df049423787fd19d6103432e8cd688df049428a826708de1fd42068caf1b6511be2a7824903a10286050855902491196092878b082e35aa1ebc45b024900d609283d7006a105c3c54035824a0f5c01a857f01410f5e1eb842b9026106409243d787b20f5c61641258a2a144c26784b70a32144c27f8711096e102c27c81250856324c6518d9d0b0245943e992e3193d10ae08f851709fe12dc205846f024a1194016851314da14fc215848d1b45145e05085cb0a0613fc5c480a088df12dc0be84650a2a145c289840b0a0a14245e38bb90a7e12342aa812508ca00b42158daf1b4611bc2c34555824a1194016842b1b5114fe27c812508ca00b42158c9289f313e429f8505025514fe25d80a089f3145428984cf8a322e9c39084b682db05942e691490ab6494c01b8b8902da4d0c188833526e912de232880d07ca203a237c3d708cb119464084b7014111966bb81250a3211bc6af83f90b0245943e9846488df102c4094465a5c635c2215cd9d22f632b2092c7f9024a105462b412598e60f945f340a18142105409243f5805200bc5f6436594020fd2092c0a1024a0d9420c840b18f2315c630858107ea1e248b286e10eea1f4c8c08c3f08de119463384a3085511be0928c7906ca12242458c670857)) (q (ReplayFast.packedGroup 6 0x2d0a0d4c3270ce206a2193c18d16fe16ec2f98a6f026613c45e28bbd06aa50a45b1418d871206320d4c5f3109e18040958c4111fd06360c68bc30cb21db438389f901d6258c2f98c412b7506362f9818d178a05c44fc85f314de0c440958c4116860d34193843b06ba2d8a0c6c5f314de06a43b6870713f203ac4b1805b0cf60c445a18139031919ee2f981708cb31b1c2f994e514dd17ce2f989f88c63139428c45f381d617cc5bf89630a1a2f1436193590ede1f049b68bbc8be72ef40f9850d178a16ec07589630d820d846848bf113f213ac1718bc300b60644ac0937b29022edc03e810d168645fc6ee860122a23d9a2ddcbbd01d6112c4b145758cf64ac20b8c12b18821c4a075c0eb13f2310c04c8bc506c229bc0c38bbd221a2f0a075c9f916fe03ac5e28bbd0d9214343918a6e81d715d40b88bbb16fe27e41a793590ede1c6426d8a6f01d62e849f98bbc8aeb2dfc1c4c2fb13f105c62828a6f16fe27e417d8bbd0d9205c2193c16105f607841a68139051e0c9c1c4868d0d1e15d42f9458f82360822296c9ab18f50f3626583cc8a174504641446f8ce21eda230c353100d0bae57682eb194d043e365810e887f04ac454871287ef0fdc02f805d11d90fde48c805b133908861108045087d0f66369874c86730ce41ec83e520e90dc693185de820b04141ac81aa820b04541ac810506e216dc20c84150a1e102c2768f471dd23e8c7c98f8700ce1184694437186b204542db84e5061e190c47f858f05c6110c20a850f081629442658c771e46523c5108e2115b504161b886d11a2e16d42db83850f6a06ac095841502090dc63218371072f0d8c3cc437185c60dc4270830f24e62d842db8443089a1d74073859d0d322a5c5538ad10fc62b1a1b8c643061e0b8c0d5812b11fe163c1b88adb0bd62b221b8c12b0da216dc2da8443089a1054a47850f081629447918bef18ed0d66374811483d300342974115822a268c2858acb03d22a8c09c82e91a722b5a0f4c1150a162b2c4d181190c62247c56b81e90d821f143b8935915760d64556835506e20d4c51185bb1aae4dea1b8c9a3022a142c56581e90f8a1dc49ac8abb06b22ab41aa85ad0a5a16ec03f43598bd6195c1a48eca822b2b7c285850d13462b2c511811515761c7456b411595be0d8c1ac81bd0a1a288c2858acb134618c448f852d068e2ab44608a9306e202a408a84fb154604e417483f70a062b5208ac50b15be143409589a31596288c08a807f1aae1964389435995be1434511850b15962b5c36789a3022a18c41cb82e30cb201fc187852d15460d1ca478aad1586198c23783588cb30b8c56f850d1446142c5658ad7134618c43628765244d095e12b87a12939142e406850715be2b5c2858dcf0f7646e440989a30cb213fc56a48138a0e0d4c56f450b8c62142a407c34d1bbd18c64078abb15ae18c4511881315be2da439686d3221a01fa318c80f15760d844078abb0c62203c0028aba9027203c6218aba901f204c4078aca90272b5c5b482fb16d21c74a438a230a1a2b7a407cb6915ae1b2417d8171101b142451145d98c2e176210ec00d002a087442048059a7e2972401c5cd12bd1ff657a82811289150641086cf23490a4e2a0829304b11fee479844b140d159697a824f0ac91fe69398f2d022635ea3e3c9bd0a311e1693989e3022629720c9c19311690f361e583cd0a7a1e123b1d27324311d3e0218f3485e30bc40068afe8a7346ec3b14435886a14e23a6c8430c9d06ae4a781aa8b3b23e45098a1f142a167450d4709991207b2336cc6b257d19ae340850e8c43160c97182490fa517ee3848cc88bbb0e3c17643edaaf217745ce434b87da0d2a2f9c3470ff10bde17b8dc88acf19ac44d44db86a621b2250c4a109b512de0128d7286ef00341bb44a3805a2a7a21ac7970f8d0ffe2b384b686ff128c21a408f8036023a097c4a9025d07b611a81ec80ef01dc4e241b7889606da0bcc1790cd90d460fa8c28869733a439b41ef85c607ba0e9c88503a5078e2218d02826f188483e40c187fe0302073c853158102064d38923158e039c568407f95b22b740f18803144a04dc557807f15c21b54040942883c701fc5708137155e200c512834b157a203456e4137900601fc5708a2503c604dc55e8add24e624841678804826f0d54401807f0132248456e89f505c6269457086c1026d078e03f8ae11006289496b824d157a2b741a8927312424894562844924ba1ff44d2407f95ba01fc55e86c9134a49cc4908803199204de3fd937a80ff1b34040880306c627d41718671144a078c291807f0f7646e409a89a506321d8c1bf8aae826b53c42f985fa810349cc4908443089245bc562407f934a200c5128acd022a49cc49081e310d621a429189850e9e1ef409a813700fe020438386df02ae1f5c09580cf0e99200e4018adc8e9f26243a78522901b2b641bd92731242112c664936e900b49cc49083510715200e56c927312421ba455e850d15c21b0c9b687c50ee24d644d247fd818e33842d2825f15ba49cc4908ae1144a08b456c47fb934a044c5124765980a268a396c00526491c6e7ec90508cd30d9c785461988962e4a2d9c455175212aa16dcc4b05b514be761885883b30b4c13681d887474bcc0b34399997a059a1b6c13900690ce673a8e7a860b04ac28689fc85a3) (q (ReplayFast.packedGroup 6 0x113c17a82dd04ea30f43b242dd813e024400284ad26c6105404382dd2842216c934836922890bd60028489089e12b411c808d03ea1fe413a82dd987a0dca13ac415018e03d448282b51932007c12d82f4847307d4227867b095a001413a87f9013e105411c837284eb027c0488005082a08e4931825b049a1a544594239987a1d6a046d273188202340fa809f000a10542568f2904720acc15682b51e123c0c789803b059a096c9314239882a3ca400287f9010e0acc784408d813e105453d8091000a031c04690ed047243bc15a90b706d20c7474b825b1fe908e693984ad188102360028415047209d488493d5095a0234227890521363cac61e8031137909d611c841500160acc84d423980d2027c20a8a7b0122031c2c08d810dda45941fd84ed0a1e12b42c0841514f6031c6c086f50fb64b8c883841514f6031c2c08091000a2d1c11c825b217d08e61318369063a228c7fd41f5835a027c0488005082a031c6c2827505ba07d48188efd207601a42c08d810dda45941fd84ed0a1e12b481e82b520420da412d831d11463f820fac09f035a09d416e8415018e08e40fa8489091a13942188e648473027c0d684151b0a031c1f290451ea608e482a42dd882a058a13ac1ad082a027c6c280c720863bfc82890370473154c69841f59c0639ac9638e60835b04ac01b81272402270445a8415089e12120d0c0050fce089421e914a830f02445c480051b96231c272803b010e33da0b8cd2d0229051e34a9000828b452c1c141418d1e278204cc0e506d63122048c091028a026432184150282059c93981470b621ccc28941478122051423280988283051404c85ef0bea02440028239035a20b4234831481330014048831b062e05140d081710282536a048c50d0122001404c8cc903e9026604880050a1a051422185f50bee17bc09581470d6220b40c387130ff202620c3c1450bea051c048800524e626f4344883f028203bc4e385fa813302641b58186828f05140488005028e187431c87c6828f14340a285f70d960b741064091828a02442fb85f50d9609d428692730c9e0914227832d138e051a196c7cb05bb1984335414382861372048c275028a1054122855b03fe0b240488c3d085a318c28b40918286024419684de812313740488636859313a41d142758d42051420a844f02e218e430d874282e305142e3855b27cd0516283814505c6001413a8171021e452a0b8c27501e6051417181710d9617cc32587a109c905c613a80f3028a143409582e3000a105466483d502820b74164915109061ffc0b88860859313ac08e4275828a00143b1814505c6216c3958d130c990516227814482e333948c281ff19bd05162838005028a14340b8833f0a065384939879082e31434939850702e2141c2868145000a110c93987e70be609d4a56936e84eb0014095927318921a320fad2730a0e05c20a2c50d028a141c0c34145a4e6281c002850d0fce17cc69080870a0e0394095843b24e6045447f809f0ce21054063805f1bfe38ac70f802d0aa21f2412d8e14828305140a0418782561c4c072c43704e9026678585f70a1a1f72048c09126c5001604c809f000a0d541a893250d4207d40729363030e10541c1816709d2237433f883503fe0b221a8c1f526c64834353835124e61dba396cf2b19790d46000822b03ea001404c872d0d4209849b1920d23320d4416e87b10a6614f41aa874704091ed661e83828f43113c42e4181a4e62634507818113c51e6e26984e48edf30f43a5c24502291d0e0b391f10a3d11a66b68c4e850b12bc27542499192032211bc2931f620a7a0e3c037115903de5088468819316dc1248f1f019209948798c7b25b612ac07b89ab04a2093c11b825b048642e47558fcb262e033c01f81c7139e563c1424237819231ec4d5825b046e424a124c25d18f626ac06440f78956045411e8eaa819312ac87a876f045643cc96d80c906f603dc1218313061a3aac7e582491fee097478f80cf11e625d449d874912dd09263e882490e8503de255909301ee3aac0678f1f04c208de3cd90b881ef3424607909325b625dc484896f0f3650a485c8355128903263b784ab21e64b6c06490b904c2096c78f8ff701ee424c75580cf12aa0becaad40f784863aac3a58fca81931dbc100879b212603247c282b5055243dc83580f71ec9032606490f705563d9411b906a8f370ac415790f701923e123b7cc7b14221d9600081148e9b266448a474b819e219238ed0cd1aca2b0a1bcc69506f2063a352c54b0e951a3e0898a5a8d1b52b421d467ba4e63102339d273140d02c62448037025604b4970850d01fa0f0433980b112ce04ec33d8d392ae519ee17187f10d3502c63398489025614341e0803710be3bec97080b10d4a55cc61393770d3633b2339caf7091204ac28683c12ae21afc01b92e10232218ca7c937712ce46145318c268cb317ac33988fe8be7198c1ae88d48b571ff45ad42cb823216aa05cc79b01720b2a2ddd0f1057e230c15a8f628b1f12ac764955a886f0464a8a4389883212aa176c03705d90c9e5338f3108c210da0c6ca1904fe2402075ccc9044900660c6811501d62f0c2f989f9188204ac00c40eb8be6063408a80eb12c6163c4fc8c41025606a602c8e16831b06345bf85bb064e2f0c0d48bc5181e2ef418689f90e92) (ReplayFast.packedGroup 6 0x21e0ff82010426159203cc4e30a3100c60188b88806b044c1a3803480db1d2406a82f680cb123c21d40558e56065c287403b813e001407440318b960ca2002c0310d621aa4048800500ca0154046806d007601e4043926902ea00dc09391c701fe03f469785351a7654ba01dc06d00aa019401886b10d521a8404880050c3a00ec4de8097000233ec93483690d2a34b204bc06524e60452036c06500621ac435486a1012200142e3870100da18741d387c6811b019401886b10d42024404687010ab6187445c408d80aa4eac03280310d621a840028415010e187401d89bd0c261c4c93487f912fd021e02a806500621ac4002844324e60c6c66480790e2649a43fc80ca80ab019401886b10d521a84002927303e24a2c09480b3016a021c02a81c7197e023405c405580ca00c4002805507761f9a043c0310122171c2848b8880ab07c4032812900621a84354809b241a1cdc00281ef24e64a2c05a80b326c605f402a8415010e00dc04b893d04b61a4c2848208810f08145e58535034654ba032c0310d521a8420a80bb010e0dcc03280c703e2026c9458129241a02d428e8c5b016d031e0a280310176021c1b98415018e036c0a08713028608520a2c0310d521a8405d808700ca0dcc10085d105b21bfc26c93b0828700c435486a10176021c03282010d6202440028143067e1a541e2833704ba48320a1c03101760dcc04380c701b6050c1308ff8828700c43548091000a483469d8ff8828300c40ff820101760dcc35486a1010e019406380db0122001420a93ab024e03fc69d8297028d036e0028415016e452a063c005006249cc30e8cb50062187405d83730402185c26c8087197a10541c140bb840200c435886a90d42024420a85c70e0201b426c861d074e0e64122408d8c4a187431380ea80f30014048869506d249cc3f38cc902e10156018841500aa1354266816680ab01e4046800500aa1f9c075408d80aa001403c87e700621054122808d016f189c164408d800a1054314814480f3015400280310c3a00ec326861b092e1392036c63b23bd015604880310b9e2e2424d86a90d4210540b3844f09aa147a018c09f241a4d8c02a8481100204a40f88091000a105493985090a0a00c435186ab29ba54b46a8860500da021c1a5803b0fce0b8432387ff065101b65d9816680630154282850901220014939803100da1b5c03c87ff00aa027c0f88509241a4d8c240880101220014aa68c3d034a0f4c5f0803b05a101e602a809f241a4d8c240928b082a0fd40b3406d8062027c02a81f10a124a2c059920d26c612040948091041a01b465f8667006e22b442f8b890b7a061c0d0406d80aa027c282920d26c612044008091082a475c38f403180aa027c2828509241a4d8c240880102520244002927309d61394018820d00da32fc8ea91d700f20f3c324803b11024104170406d80aa027c284928b016648349b18481100204a401b88ad10be04b423d81868063015404f850909ca4a2c059920d26c61204094869f006200dc45681a310be54bc29d853e8063015404f850909ca48349b1880109d6191465f885d24e601b461e800100620452036c415000a49cc65a838280ab102c02a809124e601b45ec86c314fa1c8c339406d80aa02440d6808d24e601b4a91825b087501b60d6808d000a024412b844303ea01540369273013e098c19f936f05f60504796406d882a057a02ac0050cf2110c048927301b6205c29487bb23721ee43c787bd0e0e06b404f808d00aa13fc05b8257089e4d8c0368b9114c22dec3ca93d10e5e0cfc22f8abf01762c1c3738a3b17160ee41d480d680db06b40468415013e036c002809100aa13fc33c844324e6205c29487b90f5e1224063814302b6296422b84970caa13d42798ee91f463e1c0368c9882b7001433c8443012249cc06d88170a521ee43c781ad011a095c20a809f089e4d8c0a18a5302b628a40afc24d135629420adc6e71476540452b4143835a023420a80b701b6001433c8443012249cc40b85290f7646e402a84ff089e4f4426d8699166a0b8c0a140db800a49cc5c94055835a0234002809104ae143c0bc805516fa19645cb4055800a19e4221809124e6205c29487bb23721ee43c781f5011a02dc2278181046a036c52a8b731142227c5c18a3b1b2a056c93a877d077e057c02a93b9104d06060d6808d016e0014048850f04ae05e422b844f000a19e4221809124e6205c29487bd0f461c1c0e295ab14c21cbc0c0425786d21a5421d41818122001420a825709262afc59e85db010e050e7958a50816f001493989e2811b0234002844324e6315408a8785016e0be49b740b7812249cca91408d800a19e4048844324e602dc0468c55102e14a43e287710282044c9ac8a848283027c9b18091000a110c9398181131a283c1718cb5243250a43f88ce513a60a440ff9094811b001433d809f082a29ec33c8091088649cc0a088170a521ee43dd878f0f5e1f3411c808d2a92260c00288330122279c4189273102e110c22784ff13b2277c95d8a3b0caa179c3d283f307e20efc1de867d279902360028141011a113c08980050cf2110c0489273102e14a43dc878f14a61b9c51d8a570772050a11cc9ad022628a205bc67b011a027c9b180b7040220bc23880bf2a9902369398c41047202349398489095a))))) (q (q (q (ReplayFast.packedGroup 6 0x119a024c7a90da2004c32485b50b4629ac5b080490da216d400984af0709012601b812b20a604b405993b701fa075426782e08027494c36885b50b3e345c0dc804900ea4a445b086d10b6a167c68b81b9002619740228d170a220e6c0bc812480eb012468b86d10b6a167c00981b914d62d84022800d099e478416f81050a2101265b086d10b6a167c68b81b9002619743d4804929a2088c64082de8093345c36885b50b3e004c0dc804501122d842db8419020a190c26f81191f92389a022c6d116c205d400693870b6e10645b08a6b0da205d42da859f000201240228635014201d450891e10c9501d600b8015001a064c093826300ea54ba325c0f50c8b057c1568a508c6f084c13f89ac8c6b1b442da859f1a2e2d8431687a911b22eac388462d9a2e2d8439042c186f60b041a7862c85830a0468b86d116c229ac2da85b70bc2144454b859f08860bec2868b3306ba0b049b7462d8c5a0bec5b085b729c21782316c6d1248e3e5a314c3e501a9186606a823d01a1185e30c832c887b00dc41b801b0879184e08f843a8a5b359c19c42ef88f616141e082ef08d1001e5218a85000e29320c0d225000a14b201dc03b030102d601d80b4816700ec059460580761d3207bc03b01ed02c601d80b0831b00ec0c645ab807616aa1bcc03b06f1163e01d858e864f00ec19345fb80761c72175c03b05d510fe01d843e8bcf00ec3fd40e78076039a2cec03b0b3916ce01d85b2813f00ec04f4081807602020e1c03b0385066e01d819a8bc300ec3814515807614521fbc03b07ed177e01d85de8ba300ec32f45cf807621122e3c03b169d16f601d86348b6300eca4b4585807620122b4c03b1a1d055601d81548acb00ec40f454f80761b8a29dc03b0d3514d601d85e08a5f00ec57b41eb807607aa0e9c03b03a5104601d84108a3b00ec6804517807642a21e0c03b0781144e01d8ece831f00ec0c7451180763eca279c03b10a50aee01d82ba89c700ec6cf44df8076253226ec03b1b35136601d8da489ab00ec45444cd807622ea0c5c03b0315132601d8ce0895b00ec646449b807634ca0bfc03b02fd123e01d9376890b00ec520448380762c3a240c03b12cd11ee01d955a88e300ecab94469807655c2232c03b175107de01d81f688bf00ec47944558076249a227c03b121d10de01d88f8886300ec48a43fb807625121f9c03b12850fc601d894087ab00ec4a443bf8076244a1dec03b11f50eee01d8924875300ec49a4399807624a21cbc03b125d0dce01d896086b300ec4ae43518076252a1a5c03b11ed0ce601d896e865b00ec4aa43258076238218ac03b12590be601d88e285ef00ec49942f5807623c2178c03b11e90b9601d892285bb00ec4bc42d9807624da168c03b12010b2601d8908852f00ec46f4275807623f212cc03b121508fe01d8906846b00ec4ba422f807624ea114c03b12ed085601d8930842700ec47441f58076254a0f8c03b12ad07be01d890283c700ec48641bb807625ca0d6c03b12b1068601d89508333034411f80d4830f1b4436d4181900a2c3c2d5811f0ad105b61c0866c81ab035474a8415030103560c3816d1d3e035421d859910ce3f0c75240d582da124406a8ea4830f061c7038ea31b7e1de43eb80d10302102c2358e9882db0344740816d0332068431684ad1d4906860b68489030e381c01680d10a9e396c49f8ea31b7e317c44e877682db05b40ccc3af217905b60c0816d033206840d64199875e48040cc843a834306842058e988343061c703806903423a8a0d6c0d10a9e061c6fc8e0682db06b421d90531ce205b401b850d1d0204b407e82a71d4a156c45b830515d620440a0416d835a10ec01b816d1d4a122c2648e9c82db06b421d8037030e04b407e816d0e81066624681991d3906b62868e81035a3a9432e82a51ce106b61598e80834316043ba877922ca1f5c1fd8df309da32820ccccab003d061e20c8180800b001422a41819d36078c021882482f303341ac812b0209051660780cd872e56a494d8363256606f495f85b704c6168409a855b082a03349a18145001e0054102820f0a5d05d6535878a82e349cc117870282bf0ce4837906907be39ca0adca5b16ea02ac38a4147a07619d481e40318da206649b48313037e16dc3d484771a2e216c327844d0b3e06e41228c3d0061051696f8601241e09620a1c40f1d0d050611489db05d22cc2094d3dd1b0103fe0fc81ba81ab123474e808b1d3d034686d812901fe42fc0688ea10816432c03481410dea0352094c1291e3105062a987db231504a620c80d081ff105406840d5904e40aa068c5b701a2437468186b7104903464128ea1219e035478c80d1004a436c07f814081ab00ec8678ea10252422422d843b029e40ac06a88f2825320940948f19219e00ec8f084c30b6e3a84115902b04ba3f1c06a8ff104ce161449889ab218d04a68678129104a15745fc81e2825320940948b4521b904a621d802b21b601f407f8129217e235c0a0cd31081e432a094c3af104903fe2a890da81d30ad485940db882a16da065cde90b6d031e3d4864e818b19d432d40bb895a144405cd2df0ded02de12182f0816b4c5c2d940b39df6031204fc93b08962d2a04dc0170cca0f4204bd1e105bd0246607836323a2098c0e0827900662344ab6408d851e0b941a083252705) (ReplayFast.packedGroup 6 0x11601a8023067e004c022828304fe015c0a2835d14520b3c57781610bc248d428381ec80af008c022827f067e004c02b8a35146625f42d68a2e80af008c022827f0026015c59789b7045a2c9a02bc04503be008c13f833f00ae0d5405989b915f2044c0b084530e0a1c1c8dc87bd030a034c9f88b288167008c2f18301297a02cc3f78632816709fc38584531365015e011804505060cfc00985cf0636030402b80b30fdd030613f828301822b8c2f18301230a02cc146875305710306180861101661fbc9fb40b38e1609fc14184531359015e0e986bf0bc60c049af40458026015c05982f7018201141d440c18046004c01a833f028a0d74060831b00260bdc180839903c21eac18a860f0af25032060c2f7060205141cc86c729ca1db43ac835d08aa0eec308828f058e081c00040b3806a008c13e80b30182084c0a2834a8183004c01a802304fa02cc060805705fe044c02f85791d1e0c6c066839122e20dcca3581ba818307c40a282dc8167008c00980b305e20bfc33884108167008c1808057016652f417a40b380ae443405983550bc102ce02b81dd0226443419f862f07e5015e01a8023067e004c1de825904fa06340a2829703c616b411f4035804605fc1b083630a2600d4164801309b2117c8868338808b0be48868396806b004c26c827f0f5a26d4886908c804704540118035009214341ad80448093284c50c8281086d0116009807f006a01d4664831b00ae2f3c11287ab15362a2428e403580460cfc0a286e912f62884009807f0b5a289a011c01300fe0cfc0118049016605141aa8045006a178c06086bf1342347c181811327861eac56740c1802601fc2f180450d8a443419289971b16034c1054035802601fc4d382e5198a2ac434b8035154e04ec3d58ad08167004c03f833f0bc21b142888cc9299901260098049063501d655f8a9705020b9202bcaa915160a041df40498026008c171807f019a01244d382e5022651dc56d404986aa004c03f8049132e44345554049802601fc35f85e3004601141aa80cd02fa0cfc0248113064a082c0698f228093004c03f8045067e18ba022c1dd03be0c92011c17f06c60d54289801300fe178c556835715ad004e0098023023605fa011c04904b6064c0098045004614342b4805723c20e1413b816709ae126c284820910be0b2a024c0130326008c286856900921d5c0824049808a008c02b8dcb0c1501160098193004614342b4805723c2156c0b380450eae041412d89aa808b09341ad80ee8047064c02b91e10092004c011804502ce01d44d540458c7620642fa882d088d008e02b80231b960e1405986cb17fe0112059c057070a372c011819300920da412d926704ee072405b8d3a8047008c131824d0026064c02b8dcb02b1008e0c98057009202cc19f87f304ba43a46e5838511aa09dc1da802281671fcc0c980130166015c8f0826125ca082425f825d00664064504922508e648ec0b840b3a10e494c02b91e102ce064c00983850166030439486cb00ea09da059c057070a372c8f081670326004c98b9225229e09345ff80b282e310646ad40c18c8e372c1c2861b0855015e009811b0092190c8f0801300ae13840c080bf049a096c08280f50d760aac3e1815e80af0124009864323c20824060850d0ad217ac02b80f51356093412d810506922ab2060c0130412012432191e10256045400090bb00ae02dc1d5864480eb0934059404980ea012406085f10bf220b41d3819b0da6251c0b8419b8026126c0cd8075009203042f885f9105a06ae1d385188183030402480130326126c104811903561c4c01b92e102564edc096850d01fa2f843f8914f12d906ae00981930936066e17f81148327004c08dc11b0229030603a8049018218e431f83a7035e16a40dc91e124a6064c684811b035629420c9c0750092030431c863f035e0e9c2d48013093606e4104811923c229420b8cd230c9e2fa41288842820310247b78004818347840b3407580261d948f880490026030403a84b1119e001463d407580ea05c402440c180ea01242e4922504a2093433780c1244a094412680490b9201d433791f1002604040b8c5c917110406467819a81670d141b4810480eb47c435586a90092004c2868c0f06ce17d42fb8c6322e6126c620821f06be1c4a024c0130eca004c024807511a615a442d861d043a10f432691e109360b2c10488cf0302096c35d40758092216c463914f00ea00dc05989bd02022fa413c86a1109233d4318410180ea193413691c70a66089c2ca84af0ecd02ce463885b00ea00dc05980490202004c12d815991aa1a54082c6190229040613c8be30a66471a059c60b049a22d4806887702020cf203ac85b118e01d4126926703922f8c19e85330a7a46b414e4075a29e004c03a843523c2096c63d9225000901d614c829b002e363a024c85b118e1b4c1ca83fd008b096c5f4401380921ea436880130c920b8c2da8385008a022416085a316c216dc22180750dd214345468f971566173c05481e505962ad4270860502b22ada03ac6d10b6a004c1c287a90c92168c022808916c216dc2218075019a05e41fe84e10eba2b042ce870f158e2b443488aa680eb004c022808905822d842db84431f2e19e450c8075157e05c41d88aa90a72148a03ac04516c202242db84430e1e)) (q (ReplayFast.packedGroup 6 0x17bc2fa818701561a240a085f70a1a04ac6aa843a815702ac28685f702560634083811f0bde17d44148133022a056c0a081190351056e0998012823f041c055850d05d6050408c85ef0bea0634414882d1076166c34485f70bb6047c1a6941102b6148c3de87070f4607142498b0308ae148c3dc878f025602a40c9803b091e2ddc21492bb07720fbc66d8c772435064e054842f0a45056e286818d0bea17bc41d882d105202ac083811f069a2c046908b750a0612840ad82e3114e064c2438b848327131c0a0415b905a20a4238883b2822056a08fcdc314fa16140c98a5c820f02ac2f785f5031a20a4416883b0a1a041c08f82d11b8608fc2c2819385f60daa08fc34d0659041e2f785f5031a20a441d8359015614340a085ef0bea0634414883b0d12041c1fd83470335041e055850d05d6050408c85f7025617bc2fa818d105220b441d8107032604cc08f855f04a6140c17f85890e26190c7c9419b85d6370c11f85230f7a1c1c0e284fb04e9064e2fa818d0bde162c4ff8829107602ac28682eb028204642fb812b105a04cc08f855f08420bfc7c786430e25047e1238013067215d410a41078d021a242f78107066e481c148830f037a1792055c5ef0bea0634414845f0bde17d40c688290a1a26342f785f5031a20a441d89ef03be0d1c0a0811f069a17bc2fa818d105220ec766850d0bee04ac416859b0bb619c405589e3136a281c29181330f7a1ee43df80130f461cf43c786fd092a4ac421380dd01260f947d3418d8d121a04357818d0d960e520c6c6810d961a240c685f50335063634086cb041a143443f94ac8283064c36581af0bee063428d8141032606bc35781aa835f17dc2f785f5105200620cdc51b041a20f412a8842832717dc5358018831b051400c41858886143436582c9088a45bc0f74181877202fc24785ab09022224936417f975e07d20bac03727ad05c6244846e808f073c0234017802e0dda0b0c01309910146028800e82b307e40e5401b803611e2023c04707e904d60e7853e8237016c0db40f795e60f0c15a882481df0d3c0dd40d383da28ec5b940cd865e16ec31480d081830c44043407180e229f2059c3c10bc611a2050cc410875022615983c280ff2c2c275407591ca1fdc42b407188960b2202bc4610b09013e2d7951a80932d7428f404589aa0394624870905024974157836a806b00d412e8115001e00d4126801300fe4a6c044856b06d24f2c18d88af019e035201ac00f002600d491791610382478405b8de7135633241c14035a3c2008e0c0800f8026008c022804914d616dc18c805708ee16842cf8075001e14dc94b84f9006a094c14f40358046011400980490632015c23b85a10b3e01d4535800f04060b3495981c1037e13e4010804f07720284038804900ae0514374802323c2004c01a8ccf110640fa01ac0710046015c0098049006a0224054807f08ee166c95981db26aa051437485b708861b146c4899b14361c3c563400f840a03bc729800f046d0286024805700ea051400993ca80eb0124022805700464acc0df86d50dd2004c18c87a914d647841708a11099e003445a93870d7501c60228013063247840008a110e19015e009831b008901260098035022a008c0bf827f0672186400084d9008a0b8c18c82cd00920b24a5e834709c60a1c1fd4049808a0454000801306320b340118619006a09fc0bf850d0a4a144c1a483fa808b00d4022827f022a01249218096809300d4022827f022a1ea4011801300ae4afc3cc85a1026a012202bc035008a09fc08a87a9004627d4009807523c2015c07b837480af3d549e594d08093156c68c8602808b008c0098045009201fc26e89f503e10126024804500ae02242188d0915ae10dc88689a280af0c040008a1123c20e0a024c0450046012402b84ad035a1b343cc888d02e9015e4fa8d9309c501261728c0f0861011601a837b04fa02240bf40358046004c01a804500920bdc02b89f507320c1c03883a90a1a4afc09a843e80e30d3c30c405780920e5c009804905ee011402b83a9028a14341cc94410779015e009804905ee00d42bc82e3008a52f437283bd0dd20e62024c035000228440228035004629ac2db80490daa4acc4fa847702ea06f4050859f0c32003400a952f00e24e1c20684c3225601740af86f906ea3aa44438904809301142db8207009200d41418013059e1b142268afb00ba15e4a7187bd0e620c041204049808a008c2f081450dd241645948a2f06a60352022c035008a42341cb40458026136401a8215136a01142de844308922c341108000808b085401a89b500b2004c26c830b0d8a0114271850d1c9e1eb2022c023042a00d44da805901aa004c26c817f221a0d243d68af51a12366489e82cd000100d6009807f152200d408a81450dd2264c54b910d142500d601a8075151a113c548801300fe4dc43e28771080900d65468a91089e004c03f850d0092112c40740238026008c01a80450dd214341ad805704fa09fc2e783f103e22f3c16c80b30046015c13e8035008a1ba4009827f03e20c0418d822480af01141ad850d006a1ba40118057006a0114374802306b61784286801307320ea422a82f70d3a2f3c0e983bb016701ac3d5405780260c6c17e8283059e173c57786370bc61afc5e7805903ca2b8c39287ab03a5) (ReplayFast.packedGroup 6 0x2d5c613915129ee45fa087c20103fe0cfc2da92bf0f5201042b38cc3026e337c9e585470ae20f24274877307ca2c6a078c20f0a5e16dc2218c6b0b6a1af429487c50ee2039404e82e326de4d641a0833f0f721e3c3de87a701ca0274107831718d616d495f87a914d616dc221824303fe0804078828105760b741ea959d0ace04dc66f85470ae20ee41e483c716a228ec5d240f1867e54945978af92b3a159c09b8cdf0a8e15c41dc83c916a22c7a072c09d05c631ac95f820f0b6e110c2d880e526de0d3c2b240e58a5e16dc22185b50d7a14a43de87eb062e0b8c95f87a914d627944f394c92932277419f95491492098c12182532b3a159c0ff8201052605ac2a383c90ae1038622687b4813b036c122809d019631ac05d838301ea0acc52882a703fe12bc970815e813b091406d80cb02cd01e62ad80788117096c629406786e64e0c1a840618a2a2c9a024ca6b0da20122020ca770b6e01040458245187a018420c875a80c3105c3a740418116091461e85b72a9a081c04e808b0816105442b80411d8a3ac40348553027a00b48ae89910fa612240be91651a5213b40b6850e8083022c1c1809d04560094067804100c201a425b8d811a621bb437786f50aa2154c8b287450fb64394694828b051214ac211842506fa0e7439f826a80c314048854041804a027411581fb00ce128c9d690e50dde1bd437883a100821bac3ed86df00c24624078814f225605d4528409d811616dc122844d187a1054482408b81b656a411581070116441479290eb00d2090c75890391f9e033c41388bf0dde1bd47fd87450fb6096c145852b069e0342045c107083a11345358201013a0384244808b01ca219c829883908b1039624488e7079a294424880f48117041c100809d01c21664731808b0c8619b453c40e181c23cdc797895b1c1d038601680e120aa447476d8069104e1bd43bf83b3259a2cfa070c02d22ba196c3ef8fd30ce21de48038e630fae096c88f918701a1027620e844d11b644b4016809d22ba446204ed12d0aa600b40b38b1d0912027476085eb1daa44640678128813b01e4336860080f34df404e8186805700ac7448079082a3a0a015c0791d06050c03c8e8308363814070871300563a44747854b0886149c69840e180f23a0c07081cd01a9038603c8e831d1e106c70280e11d2101e674880e508b601e2072c3af01ca049a03cc3af0276047403c810e82770ebc09d40798e263a0c2a98e0500f236fc0c1877f08ba396437a8069192e3a1c2058e8882773a3c741841907c23a22093c2df00021d2a03cce830912124424685191d263a2c03c8846823b3a0c0938e931d1e0f84744811d0282122424685191d1601e61c184cb00f211f41ff83a6823b3a0c7028e4b0aa604746dd87cf03a104767418e4b0aa607447028e4b1d06128c7258e0500ce1f3c1258713024e3a4c18e81651cde0c849cd91651d0600b474783e10aa602a43aa811d1c662f4c38b412782761c4c09381419c963a0c7ef8e048277381472585831d0612447f641278bb612247b5905306fe39bc15580d4823b0e0c4238c25187a361c74340e581ca3812087c25b01a9041e20585b681cb211c741840b1d0e16e420f87b481c315742078e8700d211ac3ec86f313da3334389407f81aa3c1c80a86a52106102446240458b4e1642001c50d0a0e04ac02280030a06038405586cb09fa0e1423f811d00fd03862838c8080ff21444fc40458006043c02282e301e60cfca0380450c7a0b8c00180f3067e041c087872b267e16942d885070a06075c4fb40458a0e0114055807e808b02ac3264003808a000c0a0850d0a0e039407040458006050402d850d090a03cc19f810702760bec4f88ebe8007004c001804510a1000e0a0847101e6053402d850d02a607dc23280050226388c09580370492049c4c783af0cca000c63d4153a61603ca0a6c1410a1a041c4288a7c828303cc19f844b02820bec9b741418a1a0504083885114b90506225805b0a1a12140898141252a3afa0a0c0f3067e148c3de87bb0e0e46e40a681528277043c365813b028214340fb81070226016c0ab82e30e2a02941768e1682af043c08381130a1a19e407980ab24021c4c47f82a70a06141c1ae8b8d16fa127c5ac4141820e044c079833f00260d745ac81410622055c0b6847082af004c51f850709c9050659b88a706d9043e08789e0827717448b88b92821f112c087850713b5043e083850d0cf202ac29187bb2372474c2f989c8820f14340878a5d0276041c286810f05a2112c33c8b61145202a40a08a1900ba4a7c06e4141820e143408782d1089605041c0413b820e143408782d10896004c09d816d0283141c1718311189228e4a4789828277143452e810f820e03cc19f813b07161434079833f021e004a09dc50d01e60cfc14b82fb030a4dba087c44b26de0b8c17d816d1319041e286867901e60cfc52d823f1316016c083828114fa2d84517410793160bec0f38387027629cc3b684e10e0e03940ab404581e60d74099850d257e2d842db85a32866141c221841503ee13940228503040220a40bd8a5081e7041c08780ab01e630bc28692010622183402180cc821f02ac0874107820e143405588d50cc6141c08fc013008632e4095811f07ee1d848a880cc823f39b415a8e16820f02ac6e588d48157))) (q (q (ReplayFast.packedGroup 6 0x116c0228081190213ac477409d8ba6106c3b04081808a0974130845b09e2106c6e3902d0ec10116006825d0066098422d80a3017a010404e804509e231040408257002e09a443b88c70675011602080450832116c275841b1b4d027622d826100820114079841b013902fe231824306dd02f6006801908b6004c8f08045013b10642758da6812f003408a4075801a161405f8482808b028c0068261012e01d4278825d08b60114028956d244a0c9a022c00d04c201d4100844304ba00cc22d809d064e143c2098bcd027e02f44258173008a151a04ec00d012e01d410084430a82104c09f8464812f0034020826108b6025c28680f3013a161405fc5c308d10276006825d244a119204bc0750082098422d80a30102024421d82570f2e09a43894091801a3102040c00d031e184c2c2407588b6098412e804100ea00340b0825d001e489400982610bf6157ca08852d0506028c16486770ad24cfca78825f06860fea03ac00d001e4894009846306de02442af888b0b2614d405b817111860aa430c4041801a0062016d1e70c05005682a861f00864142008c3e709550036040802d001a004418c400d810200b4006929b19920272006c02d23c200340078a1110ad0046016800d01020b4c16a831b26aa11dc94d8c3d00a201d2006c02d012e02040168319001a478412d91610b6e29ac007844d10ae2c7400886d50dd20e3c1aa8f610afa19440d284ff002a0ada008c31b145603aa006c02d23c200340089247001e215a008c02d23c200340b38011018a1b5442b8041001d004604094f6801b031c01b8011001a031405f85b7089a00b48f080811c7230f41e7814907a614f47aa829f01a6032c94c800e81a7031c00685b7089a15f2063c0bf0b6e113401680c701a6393479540d3805a02fc8f0808110ae059c00786151afd031e063802d248e003c9c391e1163a12bc065cbf519720ad40b140c7805a491c00791e1010213ac58e40c58f321b342db844d005a47840409387001a1a0435c85070f3902fe040802d063227d4179809d8b6e11348f087b505bd020604e929b0da245c405f830f05c6051401680130dd218b42da8d1702f213cc2cf884d0b3a1d740738699010102fe05f809d028a1b44016929b1bce27d42da8d17018e23640df83550b3e06e427283290f56129409240bf817e036c16f40bf8da245c461e409d8da216d42d2802d0026478404e855b10b602fc000858710ad02fe04e855b10b60b8c01691e10b6e110c2cf85a11a1a004c36885c700062fd442b8feb079617ac426838c813b00b48f0801303d2081204cc557017203cc5c440798862017c109406788263f8a030c9ab001d01262f482bf118500b6ad4802c80834a648a2402d805a01845b080490b6e09a43d482430262458494d81ff0b4a08c412d81c90382019c95a869501aa036c020840b1166332c1f286a5216d019e0d383170246402a030c02d25362d84946914b048a036c07085b6809316dc20585b701b6113442b8c3d048a00b495a8b61026247ec7aa8bf5017e130458e84cb0082187c7a9828502c636143b0806707ca1f7c6378e64806340c41f28e60805b036c2db840b005a2c74030802d0082187c7a980311cc62fd40248489092e12bc0b18d8500ce0f948ae8e6080cf397481a9031074a170407c815904863ed2024c5b7009200b401880611cc62fd41718a6b08861fb4275879b08b2345ca2e83cf23f64edc0b18099032e0ad465c4061805a16dc024803105c6110c2868145257e141c2d18d51101602640b14049805a215a018c2450b6e37a401685b7082a215a016c061006200b4083806111b208040c385bf02da345c9be859f037219742d18245187a036c02088cd120a1d6c0af854b009207f43528069231616043e987d90a62459437985611a523a9c27692af02fa3b9a016c0db0082018408380790c861534315822b005a24143ad824300921a948c587d50dba15ec2b18bac80933aa41f2849c805b018406d810700f2190c10081870a5e0c44171937d0b46345c53585b708860ee45f78049079617640ff92e110ea346c1d8850f02fa0d6c01688b313d62f040f685230f721efc3e2878f0dfa1dc40698a3b1bda019a016c041013a00b466582b5264100b601680c50d4a3e0c15a90b6818b387c15a80d4805b0f9401680d51272031204ec54d11fe29ec04e83e51d8e264476f409d80162644877407980c24df42d180db02ce01e41c24061820e02741718c6b257e083c29780f100c2032c06b95590eda1dac3f587cd28b21bec0dd40d7869e1bec07740cb841e03c403080e5013a0c5c29780db05c631ac2da86bd257e1ea42db8443188a2c045cb844d02fe2dd43928b850292035c1dc80cb14760b843c9828d0ea20ae40878b6a81e30394107852f013a0b8c63585b50d7a4afc078811d299a049ca4c81f114be50b428486b2824f0b8ca6681ad14c250b408c850917050476078820f0a5e16dc2218c6b0b6a1af429487b90ebe1ef43d380e5013a0c5c95f87a914d60cfc131824303fe0804123811d173a049c2b38cc3026e337c2a3857107720f245a88b8a824f0cfc1718695024e309c1708b8b033e04342fe412796be0a348a8816f06562e4208ec0f1013a090c107852f0b6e110c63585b50d7a14a43de87eb062e036c17192bf0692043c34a83ed2992) (ReplayFast.packedGroup 6 0x17402f811080df0b8c043405981d6038400180df012e01e4052816301d601bc52c8b9113be01643be406f80de037c09880a50cf2495407287bb2372136c04a40a580f2034c06f81eb01be04c40b185210f7e1bf40be80e10026025c05280eb00ba0362052c0df026214843df86fd0f721ebc3de878101c2004c04b80eb00de017432a919f01ba03c405281b30152029c27b84f501fa0fbc2d7844107720fac1f485770b721174245860880f301e406d850501c9036e075816300de062c070801301be04c429487bf0dfa037405480a50fca037ca1480f101fa4a8406d40e1812e03ac070813b00ba066a03cc09700ba01e20cdc31b005501fe068908b07ca4204005807e81eb0e0c07a82a702bd02260448af2831f063c1c14195802e31ea0c9ca5107060a940af418f92d229420c3c08f030d06360478ce5030f061c0c04189849a06020c3c1ff098906161b180f28303002c131417f8af2025a0bdc123010f021c8a5411f823e14620bcc35d06aa02ca07fce5d00323ed420580ff2061050e0a185790059006600c8858801b331c7c94007801a001a082c00d020902ce00680b282eb00340c04173801a0bba080c00d020102d600680b4816300340584171801a16aa0b7c00d06f105b6006858e82d700341b84165801a30d204fc00d013d058e006861682c300340e1415b801a270a0acc00d0db1055e00685de82ab00342c24153801a14ea0a6c00d0a2d052e00683c0828b003451b4143801a2b7a0a0c00d0ef504fe00684cc827b003465a413b801a2b4a09bc00d02c104c60068816825b00342474129801a120a093c00d08f50496006847082470034234411f801a506208ec00d08c9045600686d68223003422f410f801a0fea083c00d16d903f60068b0281f300344da40f1801a2dda077c00d141903b60068a7c81d7003419640e7801a0b22072c00d14b903860068b9881bf00345c940db801a2d6a06bc00d1319034e0068b8e8197003459540c9801a08d2063c00d045d031600682288187003410a40bf801a2bd205ec00d164902b60068a3081430034574409d801a2f5a04ac00d13c5024e0068a7480fb00345424071801a2a0a037c00d173500fe0068bd880670034596402d801a2f72013c4bb025612ec286860117e21434300863b0b32009c01b812f0d59009e929800d005a0c142868601276e3bec22d859905c60c440d1819d032a17b4013803308ca030c1614033834614340869029001a2dac524881706d617f43c1402d801a1434300863b276e16640868013006e062418893930d5a00b419f814b06b601040198465018602c423d4033801a14bc300801306220b8c019881726de2e1c2fe89e2806700345e48bd916ce2d2c9bf8b92805b00dc09680fd0a1a18040098641060a2f8422d820104c6006c04c82710e81009e286855b1e0a037a00ec415003312ac00c804303690066021904e802347840044005801a10b40024009801a00440b1885905660ad44bf8cb9002a44ac1308d851ea6006412d80b7003a39747f090391f6a00fc0fd80090dda16cc20f840b002a35840188111010900262b1872701da37840049034803b3d4c1cf91810eea1dfc37a801d1cd23eec7f3803f1962044439d401da3021dd41cf801507ca33c471881fb22aa160c2b18aa4803300440b182ad1ba609cc4f9401197ea415c73684150021002e00585070031005e0068004801709740198261005a019c04a80a300de002c0068201017e005c1bc86950042085c013400b801a01bc005807101460254033802d040209740198261031e13c4006818f072606f41ca869f0676014403e84130b22007414a8f330436151a037c00b00e2106c016825d04c2034412280d51996152c1f280c91fde10348c490b70fa601bc3e791651b6e25941ef8265083e1cb485a400b80ce106c016825d04c2090c04980d501a2002c1f28fef0c423f12049c00d08b60984019802d0402106c03380a300e2090c1bc84f1061a024c0068c55001a0aa40408353131a290c54185970591024e20c83c280e3028c20d845b001a110c03885e702260f0a005c3e5001502060068a0f03622f72017c00d005e0f02033c41b0832216202bc00d0bcd012600685b2808b0034507403b801a13c41e0805708f500be1a485aa805b4784016825d00470034011402da3c21fcc04080150032122412e845b005a23fc33a8f430b063d3c05680291c2d00b63f980150032122412e802d1fd240f40178fd2805b003412e8081002a19d40168fe10b061064209879f095640c43e985ff111500b600a80810cea097460d85830b02019a00cc0a3001a098422d80a1003200cc130802d270e18044e884f10d2900b600c8033270e0034130825d003200b4079804508b60124028803b0d9e02e2024c00d04c2006412e802d017e52b2022c26104ba006404e80f30ce2010400a855b08b6180c2e585cd0836012402284131e9a0c7c1548f4f01263d4204ec01904ba00cc1308081083212ac051850f23ba05549c384f10c01020620d8261204203441f08388808b01147f04049a01e40442468f4a808b3f942468f42805b03cc2ad802c8033028c0068019008a098422d808129e2106c6e388ef0ec2003407984190a06104c25587ff09ce132c21c80490b250206640845b008a23bc130808104ba027408f84ea8103)) (q (ReplayFast.packedGroup 6 0x844bf8383119e397c03880ca804300849b484f10382011412d81ff010e5174691857f00b90116100802109e2096c1aa803100e2397c063804500e60f640b38ebb08120482039c1ff26d206fc0de801f03261adc24c945d192a042c0b04071840206141cd83fd1006251a032c0c30302027404f80b5002e273c203812b0121008601080c1027900fe3cb8064804300fc64080810a1200840ff820101e60604018861d04321ad403881870d2a095c06a80d1029e0f7c058902280e34bcc16d88cf066a30ea01fc02103fe03cc01880730c3a086401f8071217a059c58e864f05b6337c017403f83ee00fa039c0e11cbe215a01fc1ff0402060407980310d6a00fc97982db02920cd4039869504ae12f40658cb88043096c01080d302790086010808300420d6c12d803100ee01c461d83a280e3143400f807109ca461432e80bd001101c601888cf05cd0086130825b006201c4640850706d20084040c0e1003900860ff82010c3a1ad410c808f10ee00849328017023a0edc087407183ee07fc100826104b600c403b807106d202ac469407781c21632038c61d011e086c10c802110ee2de407e82d700ee1ce40a08c7a802b32ec00a406d80e201b408340338f2e0662016c355014e001c0198014800f001c0168699010101f603e809301ce064407640a782b6044c00340a5802607fc100800b070a029412d80f3014e0242094c369009e03d2048c09102de10ea053d025014e02f605e80b10596036a088c16f0876235c088811301cd02961c280a501963cfa001c1890005017602e8002809f0994027407984ca01e2093c26502f101d61328074805f0994017403b84ca00ea007c265001d04961328c128167099405940c18182000a091c26502e504060808002816b02d4001411b84ca05c2087c26502d903fe0b5800281fb099428540fba5e2000a07cc159000503d6134800281e3055c001401b84ca006a077c65300050396132854281c709940aa40e184ca054a06fc5d7000503764d5800281b709940a540d99ada000a069c7e10005032e132813e8193215400140c784ca4eca061d317000502fe132812c80a3099402840bd84ca04a2058c265024d02b613281248153099409140a784f6000a052c2770005028e13291408143085c001409f84a2000a04ec24f000502561378002810f09e400140399df64edc9c48039094e3e04299876907a10216077811300e101be1a7834107a901b6a14809c80d7448c1f38ed880d3347428482990f660a6a033d0bd1d8219d4601406382fe04da02ed2251356065202cc001012d012e96b8002807f44c41c1403388861554831402d82ca00fa00ac0c9018e03145e7810e8007000c07e8033017a012c3388067005a005404b80590c3a0c440c64059817a012c0168015012e13c405e804b0d82000c1cc89ad25d22b8a025c0bd0006012c58380f300b1012e00a809709e2012c05e403386aa0172001c37b0186018c019800300c600cc02c80bc80c702f407c86c300c6030a033c03301860174098805d01fa03e4031c4ef26d9017607c806300ba2ca4031805d00ce02fc00a8097164e08441b18ae70a1a06041478a2f048e28f41a392110645019e00a809702662ca202ec0630096005404b81330065012e025805900b9018e05f8015012e030c05e802d06263424056844b285101760168b2e80b3005404b805905fa08444d4405980b2030c06586c5009626b4286823926f5016602c837b024626dc36480c305fa038a02cc50d00b20174407897c80bb1b249f883090f8a14343b894e50159016622580c2809700b401980f9002a025c286821113521b1406194c1015900b606180cb005a03e4181811a805b012c00a8097005a342407c830d0bc601b4050402d8ce203f4225802d1bbd012e056804b01950056115801500af017404b401580ae025c05e801506c60d8402c806305fe03e2031c057012e00ac1879243000101660658033015a012e88680f8802b012c00780d5015a005470b818300ce380a00ac00f002a399a025c0570302003c0be80a317e2478470191351cba012c22e848909d6399a025c0a31c06018c0348e61274e14240258525276e071a02bc0bd00b2025c061844b075a03e2029c519003e1c4a027c127029604940a9869902a9011602b82e9013d00b6019834f01f9007e257801e805300a41818045181e1e1c037814c805300b4607817b0f0d007e00f80290063000412280968053007c829845b002a04ac77d802909d60c4c03c8c8102ae4c5c39a85448053004c6ba8318803f005401b801f0256090c9db816900260c6c18c800f00d607cc0ec8180803f414c00f84b301ea0d9402692f30ade5014268868b04da1d04095401f8b32494c122801f096a13aa00fc4b3096a116c055863f1712155c00f8c7b083a10cc119401fa0a653a41c1815f054604ac0d1801e804b013c2ab4015803212bc829845b002a10547a988570092102c20f8087004a39a481c90132096411401481fd01f62d540298084804b1054024841f0816116c7a98015006216e40124087895e32aa012c049083e32cc257905308b600548188e5d1dfa403c23a83f9198e00943c687890ce21bd43708cad02fa143c2768087206a0dfc09781472041021e2e280fb01fe1fa42364079825202c4093405f9e7238441f28f2880bb) (q (ReplayFast.packedGroup 6 0x7c00280270c0209142548a99001b096c06e40078402000c00f8ccd1639000e0018b45000d002e54c92f3013a00f2003c013000600147b28167000e005c2838685085a02e2003c0150026000c0108f650886006485e8c030016236c12182e3030207fc10080050c023524ab4840b0a1205bc00b830d083e001c1a9818310460032003c005000e094c01e807d01ad008600c8013000600141228f6502ce4bcca7480210d0a141c05c4021800a55a438085490229006600980030402001412d8559002a059c06e805107ae1a240a28700802b2c74009c003000a4f52008c0190d6e215c0028049085a02ea001c00b000600440108c810a12141c0098d031976039c1a980c4802700840088c810a0e002c28480130486005400181ff04021024228802502de0c348cd8f66804b035402780d080430044001800b00ce03dc6018ec12256236c85e82b5002e102c20f800c802700540088181000610d40098c810042114428c87971a0500860ff820122a20cd48cd4013800a019c76090bd0052004a00ac0110006358a008c00300160014010802d00220d8c18683550029004612d8003002200b40128c810a0e3aec06e8005016601ac897402d8042090c171801104b6000c00580ff005a0c341aa8030805b110c12d833f05c602b49b78ef701d5009601082430022096c001800502ce3b0406e8127004a0d8c1868361014e3cfa012cec1000a02cc286850700e90086008825b000607fc0028021190209140128ebb009a4bcc61e8eb701ba189c4e08051080500960108c81048a000c008825b03fe0804005800508121144012807b023d00960ff8201000a466c06f915102120864028856701c9008600880030037096c002824502ce3b049798eb701ba049c61d4011803a0022001c01b0006010c07b40038006002c008830d06aa0d841b182e300590046001801b00320014008825b0006006c00c8043000a31ec1e18af301ba0ab402880b307c61a1c34186248037000c12182e303fe0804002844300420604012830d09d613a400b85070a12188c7e080c3000e095400d84c4800f001c0ad40258006090c0128005005e32042848507024603c2017c0030486008401281810402001406686bb0072045401780f506620ccc0288651078900e6002850d002e141c03a80c2805f0014078802f016640fa010c003000a009401083550023004407a402180060b8c0058021061a00c61b08363005b0014016815a8043010c012825b00060b8c02e80ad000a02a419f84432936008406d850d00e9009602180088043141c6f14013856a1c4a008c35d06b6048a001c043000602244234003848a07fc100800b0012063c0268c2525e630f41d5856f09a204d40bb8011030210d400983dd0006028c0924013801609142218009031e30941d58201009a07fc2b78177002253a497984d1086a00c40128d09187a107c01c802100261c4c15a90808073002c12284430012063c61283ab040201340ff856f02ee0044a7492f309a210d401880251a1200e4009871300560ad403f4039a07e1e5c01583e5216500960c08005004a141c0204031807e24f2012c115054100460c78c25000a30f420f92f309a60eac2b784d1026a53a4221825b0e56065c02a80dd0912048c1aa80110042004c01590992836424435293228043017c75a9109096e43ba008c4430022004c015941b07ca429425b90b08027001401485e300d90046895887d07661dd43bc91650fae31fc1f28ec723163b7a002c011000a004c8f08857163a00843218030802300140098011003e181a008c00500260042010c63f0156190c979804d187a233c32e8b89230a0092002c03b000a016c0b34005800a00ec01084b9007100860108005004e00dc01d831304022c749c6800b008a03cc03380db00c9011601d8021000a2c74189831104b6037403c850700e1001601d8005008a016e20a8eba808b00145a2803b000a32040108507048607fc100800b06260074022850902de044406a80d10812013e86b8f170d4a4322022c03b000a3204010831106260074283825b008a037406d80bf0162096c121800b05c614bc056813125d24f6c79f869902521c6c779854b022e0d6c3aa80eb011a046a022c02106260c44002801d04b60374640850700d20d6c02740058076059c01d802106260c4458e8f65040207fc12180450c8202ac02d90bd02de1424002809880b702ac2ed82e3067e096c06e80b1017e036c09c806f00b60d6c08d8657051e0b14a7f405b81b602c419f867901c6022c08982bd0ea61d4438c870b0eda136c0a8938300b60682038cb1d0a1204a2037c641228e1fd42ea86510135011658e80a5097e466c066825b01ba141c022403b8086008400f831106264e5c004800b048600ec52889050d761d6c12d86f900ba02c41338119022602bc2b9403b8042090c00f831106264e5c01d80f101ba096c07b403b803e00841888313272e002403780f3017a142401d406f803e00841888313272e002431e806f019602f41e180050e5501be189831105c613840ba850706b604a2022c509009d00860108045021a014a022c0210a3200843898031008a01bc64088cf02020f6a037c03101420084015800b12fe0e0ca0d8c3d01de233c06e80f9019e03ec12d866902ba01fc037854e808b008438980430062) (ReplayFast.packedGroup 4 0xb000600240078007012e015c000925323c238a4002804b019239ec15480d104b6008a002c0050006015c18d8cc90055002e004800302fe001400780630096041c04b8001047608f4003802b0632156c00581810c32025406c83490aae1a140a1400b80064784003855b0012025c11e823b0056009c002800102fe018c12d83611ef6021452840098006478400380111639001e0018009030247840038037003e059c58e800f013a002c000856d020644ea005c003012d001e001800723c2002406680b700b1002600191e104b6002400f816700c22c72004c25b000647840118008800f000c003810d003e004c00791e1002a00340b3400780064784004818f001e037412d80cd000e364c684803500ae00cc015400780064784004800f000a063c06e825b1992018c08280e90e25000e003850d1012000a003c00703020804001801f006e001400b938f004e04bc6a482450016059a00bc201000633340038003003e42f476082ab0802000c01b8896802b42f476082b100a5004e00e8b1c800f000c00f8007040233340b340078006007c0098007002a08049c6825b003603742538a98802b0014122825b01ba080400980070006007c01b81a306fe33347b28ec1008e177405940138006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32668 : (runProg 6 (evenMask 217) (s32668,get4 s32668 0) p32668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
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
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h44 h56 h68 h76 h82 h86 h88 h90 h100 h102 h110 h112 h116 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s32668 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,(R Z7458 u116 116),(R u1 Z4 1)⟩,⟨(R u86 (R u82 Z903 82) 86),(R (R Z5044 u56 56) u76 76),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u102 Z1900 102),(R Z5982 u68 68),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z3014 u90 90),(R Z6715 u68 68),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z258,Z4440,Z7633,Z258⟩,⟨Z1190,(R Z5189 u112 112),Z1190,Z1190⟩,⟨Z2131,Z6106,Z2131,Z2131⟩,⟨(R u110 Z3209 110),(R Z6818 u68 68),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u65 Z440 65),Z4757,(R (R Z7761 u44 44) u118 118),(R u65 Z440 65)⟩,⟨(R u26 Z1409 26),(R Z5460 u112 112),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u110 Z2381 110),(R Z6374 u88 88),(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3420,(R (R Z6956 u88 88) u116 116),Z3420,Z3420⟩⟩,⟨⟨Z682,(R Z4909 u76 76),Z682,Z682⟩,⟨Z1621,Z5736,Z1621,Z1621⟩,⟨(R u49 Z2706 49),Z6570,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3654,Z7128,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4040 u56 56),(R Z7512 u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z964 u81 81),(R Z5069 u112 112),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1978,(R Z6007 u68 68),Z1978,Z1978⟩,⟨(R u127 Z3057 127),(R Z6739 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4527,(R Z7657 u116 116),(R u102 (R u86 Z292 86) 102)⟩,⟨(R Z1287 u81 81),(R Z5243 u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u110 Z2168 110),(R Z6160 u116 116),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u127 Z3249 127),(R (R Z6836 u68 68) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z481,Z4782,(R (R Z7824 u44 44) u116 116),Z481⟩,⟨Z1464,(R Z5499 u112 112),Z1464,Z1464⟩,⟨(R (R Z2475 u44 44) u46 46),Z6423,(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨Z3463,Z6995,Z3463,Z3463⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z4933 u76 76) u112 112),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5820 u56 56),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2837 127),Z6604,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3708,(R (R Z7164 u44 44) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4112 u56 56) u76 76),(R (R Z7536 u88 88) u116 116),(R u1 Z92 1)⟩,⟨(R Z994 u18 18),(R Z5123 u112 112),(R Z994 u18 18),(R Z994 u18 18)⟩,⟨Z2029,Z6032,Z2029,Z2029⟩,⟨Z3110,(R (R Z6774 u44 44) u68 68),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z344 79),(R Z4661 u56 56),(R Z7695 u118 118),(R u79 Z344 79)⟩,⟨Z1343,(R Z5288 u112 112),Z1343,Z1343⟩,⟨Z2189,(R Z6286 u118 118),Z2189,Z2189⟩,⟨(R u63 Z3267 63),(R Z6855 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4838,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1501 26),(R Z5634 u112 112),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2534 113),Z6496,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3542,(R Z7065 u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4987 u76 76) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1783,(R Z5849 u112 112),Z1783,Z1783⟩,⟨(R u49 Z2920 49),(R Z6642 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3762,Z7333,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z162,Z4188,Z7578,Z162⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5147,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2096,Z6071,Z2096,Z2096⟩,⟨(R u127 Z3153 127),(R (R Z6798 u68 68) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z383,(R Z4734 u76 76),Z7734,Z383⟩,⟨Z1393,Z5312,Z1393,Z1393⟩,⟨Z2271,(R Z6330 u44 44),Z2271,Z2271⟩,⟨Z3324,(R Z6887 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z621 15),Z4882,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u86 Z1540 86),(R Z5683 u112 112),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2597 49),Z6540,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3591,Z7096,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5008 u76 76) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1830 36),Z5907,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2977,(R (R Z6680 u44 44) u116 116),Z2977,Z2977⟩,⟨Z3842,(R Z7401 u88 88),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R (R Z7480 u44 44) u116 116),(R u1 Z12 1)⟩,⟨Z922,(R (R Z5052 u76 76) u112 112),Z922,Z922⟩,⟨(R u102 Z1951 102),(R Z5990 u68 68),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z3018,(R Z6721 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4464,(R Z7640 u116 116),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1205 u22 22) u56 56),Z5209,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2136,Z6126,Z2136,Z2136⟩,⟨(R u110 Z3222 110),(R Z6822 u68 68),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4765 u56 56),(R Z7768 u118 118),(R u65 Z452 65)⟩,⟨Z1413,Z5481,Z1413,Z1413⟩,⟨(R u110 (R u102 Z2392 102) 110),(R (R Z6382 u44 44) u88 88),(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨Z3436,Z6972,Z3436,Z3436⟩⟩,⟨⟨(R Z694 u46 46),(R Z4915 u76 76),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1629,Z5741,Z1629,Z1629⟩,⟨(R u113 Z2738 113),Z6576,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3666,(R Z7134 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4056 u76 76),(R (R Z7517 u44 44) u88 88),(R u1 Z39 1)⟩,⟨(R Z969 u81 81),Z5091,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2002,(R (R Z6012 u44 44) u68 68),Z2002,Z2002⟩,⟨Z3068,(R (R Z6745 u68 68) u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z308 15),(R Z4540 u112 112),(R Z7670 u116 116),(R u15 Z308 15)⟩,⟨(R u26 Z1294 26),Z5247,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2172,Z6234,Z2172,Z2172⟩,⟨(R u127 Z3253 127),(R Z6840 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4802,(R Z7836 u44 44),(R Z507 u76 76)⟩,⟨Z1471,(R Z5505 u112 112),Z1471,Z1471⟩,⟨(R Z2479 u44 44),(R Z6440 u116 116),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3500,Z7000,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z726 15),(R Z4953 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5832 u56 56) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2847 127),(R Z6611 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3721,(R Z7171 u116 116),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4120 u76 76),(R (R Z7549 u88 88) u116 116),(R u65 Z128 65)⟩,⟨(R Z1046 u22 22),Z5127,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2039,Z6044,Z2039,Z2039⟩,⟨(R Z3119 u116 116),(R (R Z6779 u68 68) u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z354,(R Z4681 u56 56),(R Z7707 u44 44),Z354⟩,⟨Z1364,(R Z5294 u112 112),Z1364,Z1364⟩,⟨(R Z2214 u44 44),Z6300,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3274 63),(R (R Z6864 u44 44) u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4848,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1507 26),(R Z5643 u112 112),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2541,(R Z6514 u44 44),Z2541,Z2541⟩,⟨Z3550,(R Z7079 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u79 Z748 79),(R Z4991 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1811,(R (R Z5857 u56 56) u112 112),Z1811,Z1811⟩,⟨(R u113 Z2943 113),(R Z6647 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3773,Z7353,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4245,Z7588,(R u1 Z201 1)⟩,⟨Z1153,Z5170,Z1153,Z1153⟩,⟨Z2107,Z6080,Z2107,Z2107⟩,⟨(R u127 Z3164 127),(R (R (R Z6803 u68 68) u88 88) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4740 u76 76),Z7740,(R (R Z402 u68 68) u88 88)⟩,⟨(R u26 Z1397 26),(R Z5440 u56 56),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6340 u116 116),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3328,(R Z6896 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z645 79),Z4893,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1549 u90 90),(R Z5703 u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2633 113),Z6548,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3614,(R Z7104 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z765 15),(R Z5029 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u36 Z1840 36) u44 44),(R Z5956 u68 68),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u26 Z2981 26),(R Z6686 u44 44),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3858,(R Z7410 u88 88),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3980,(R Z7495 u88 88),(R u65 Z21 65)⟩,⟨Z943,(R Z5056 u76 76),Z943,Z943⟩,⟨(R u102 Z1957 102),(R Z5995 u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z3025 63),(R Z6730 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u86 Z276 86),Z4488,Z7644,(R u86 Z276 86)⟩,⟨Z1273,(R Z5218 u112 112),Z1273,Z1273⟩,⟨Z2156,Z6135,Z2156,Z2156⟩,⟨(R u63 Z3234 63),(R (R Z6827 u68 68) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u26 Z465 26),Z4771,(R Z7780 u118 118),(R u26 Z465 26)⟩,⟨Z1429,Z5488,Z1429,Z1429⟩,⟨Z2401,(R Z6400 u88 88),Z2401,Z2401⟩,⟨Z3451,(R Z6980 u118 118),Z3451,Z3451⟩⟩,⟨⟨Z702,(R Z4920 u76 76),Z702,Z702⟩,⟨Z1645,Z5746,Z1645,Z1645⟩,⟨(R Z2750 u118 118),(R Z6591 u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3682,(R Z7142 u116 116),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4077 u76 76),(R Z7523 u88 88),(R u65 Z66 65)⟩,⟨Z977,(R Z5099 u56 56),Z977,Z977⟩,⟨Z2013,(R (R Z6022 u68 68) u118 118),Z2013,Z2013⟩,⟨(R Z3094 u44 44),(R (R Z6765 u68 68) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z320 15),Z4624,(R (R Z7685 u116 116) u118 118),(R u15 Z320 15)⟩,⟨(R u26 Z1301 26),Z5257,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2176,Z6254,Z2176,Z2176⟩,⟨(R u127 Z3257 127),(R (R Z6845 u68 68) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4810 u56 56),(R (R Z7848 u44 44) u118 118),(R (R Z511 u76 76) u90 90)⟩,⟨Z1490,Z5601,Z1490,Z1490⟩,⟨(R u49 Z2524 49),Z6456,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3510,(R Z7017 u44 44),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z731 15),(R Z4959 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1726 36),(R Z5836 u56 56),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2855,(R Z6620 u116 116),Z2855,Z2855⟩,⟨Z3735,(R Z7308 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z146,Z4148,(R (R (R Z7559 u44 44) u88 88) u118 118),Z146⟩,⟨(R u86 Z1053 86),Z5137,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2066,Z6059,Z2066,Z2066⟩,⟨(R Z3123 u116 116),(R Z6785 u68 68),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z366,Z4705,(R Z7720 u116 116),Z366⟩,⟨Z1371,Z5302,Z1371,Z1371⟩,⟨Z2223,Z6312,Z2223,Z2223⟩,⟨(R u127 Z3295 127),(R (R Z6871 u68 68) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z586,Z4854,Z586,Z586⟩,⟨Z1516,(R Z5650 u56 56),Z1516,Z1516⟩,⟨(R u49 Z2546 49),(R Z6524 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3566,(R Z7087 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4998 u76 76) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1815 u100 100),(R (R Z5863 u56 56) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2953 113),(R Z6663 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3795,(R Z7360 u118 118),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4328,(R Z7595 u118 118),(R u65 Z226 65)⟩,⟨Z1171,Z5177,Z1171,Z1171⟩,⟨Z2112,(R Z6090 u116 116),Z2112,Z2112⟩,⟨Z3177,(R Z6807 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z406,(R (R Z4747 u76 76) u112 112),(R Z7749 u44 44),Z406⟩,⟨Z1401,Z5447,Z1401,Z1401⟩,⟨Z2313,(R Z6352 u88 88),Z2313,Z2313⟩,⟨Z3375,Z6920,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z656 79),(R Z4899 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5707,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2645 u116 116),(R Z6559 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3619,(R Z7113 u44 44),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z786 79),(R Z5034 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1885,(R Z5966 u68 68),Z1885,Z1885⟩,⟨Z2994,(R (R Z6703 u116 116) u118 118),Z2994,Z2994⟩,⟨Z3864,(R Z7441 u116 116),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4020,(R Z7505 u88 88),(R u65 Z27 65)⟩,⟨Z951,Z5062,Z951,Z951⟩,⟨(R u110 (R u102 Z1965 102) 110),(R Z6000 u68 68),(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R u127 Z3049 127),(R Z6735 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4508,(R Z7649 u116 116),(R u86 Z285 86)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5235,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2164,(R Z6150 u44 44),Z2164,Z2164⟩,⟨(R u63 Z3241 63),(R Z6831 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u26 Z475 26),Z4777,(R (R Z7809 u44 44) u116 116),(R u26 Z475 26)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5493,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6410,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3456,(R Z6989 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z708,(R Z4926 u76 76),Z708,Z708⟩,⟨(R Z1656 u88 88),(R Z5750 u56 56),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6596 u118 118),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3688,(R Z7155 u116 116),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4096 u76 76),(R (R Z7528 u88 88) u116 116),(R u65 Z70 65)⟩,⟨Z987,Z5116,Z987,Z987⟩,⟨Z2024,(R Z6027 u68 68),Z2024,Z2024⟩,⟨Z3100,(R Z6770 u68 68),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z335 79),(R Z4640 u56 56),Z7690,(R u79 Z335 79)⟩,⟨(R u26 (R Z1310 u18 18) 26),(R Z5264 u112 112),(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨(R u110 Z2180 110),Z6264,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u127 Z3261 127),(R Z6849 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4834 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1496,(R Z5605 u56 56),Z1496,Z1496⟩,⟨(R u113 Z2528 113),(R Z6484 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3524,(R Z7035 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z737 15),(R Z4965 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1765,(R Z5843 u112 112),Z1765,Z1765⟩,⟨(R (R Z2909 u88 88) u118 118),Z6631,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3758,(R (R Z7315 u44 44) u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z158,(R Z4175 u112 112),Z7567,Z158⟩,⟨(R Z1075 u81 81),Z5143,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2084,Z6064,Z2084,Z2084⟩,⟨(R u63 Z3136 63),(R (R Z6794 u68 68) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z376,(R Z4724 u56 56),(R Z7726 u44 44),Z376⟩,⟨Z1382,(R Z5308 u112 112),Z1382,Z1382⟩,⟨Z2237,Z6320,Z2237,Z2237⟩,⟨Z3317,(R (R Z6877 u44 44) u68 68),Z3317,Z3317⟩⟩,⟨⟨(R Z590 u44 44),Z4858,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1530,(R Z5659 u112 112),Z1530,Z1530⟩,⟨(R u113 Z2575 113),Z6535,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3575,(R (R Z7092 u88 88) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z757 79),(R Z5004 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1822 36),(R (R Z5870 u56 56) u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2961,Z6671,Z2961,Z2961⟩,⟨Z3816,(R (R Z7390 u44 44) u118 118),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4364,Z7617,(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),Z5185,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2122,(R Z6095 u118 118),Z2122,Z2122⟩,⟨Z3199,(R (R Z6813 u44 44) u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u1 Z415 1),Z4751,(R Z7754 u44 44),(R u1 Z415 1)⟩,⟨(R u26 Z1405 26),Z5453,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u110 Z2326 110),(R Z6366 u88 88),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3393,(R Z6947 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z660 79),Z4903,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5730,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u36 Z2667 36),(R Z6564 u118 118),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3635,Z7121,Z3635,Z3635⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5039 u56 56) u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1894 u38 38),(R Z5972 u68 68),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3005,(R Z6708 u116 116),Z3005,Z3005⟩,⟨Z3874,(R Z7448 u44 44),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,Z7461,(R u1 Z6 1)⟩,⟨(R u86 (R u82 Z909 82) 86),(R (R Z5047 u76 76) u112 112),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R u102 Z1901 102),(R Z5984 u68 68),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z3015 u90 90),(R (R Z6717 u68 68) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z268 u22 22),Z4448,Z7635,(R Z268 u22 22)⟩,⟨Z1199,(R Z5190 u56 56),Z1199,Z1199⟩,⟨Z2133,Z6110,Z2133,Z2133⟩,⟨(R u110 Z3213 110),(R Z6819 u68 68),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u65 Z441 65),Z4760,(R Z7762 u44 44),(R u65 Z441 65)⟩,⟨(R u26 Z1410 26),(R Z5461 u56 56),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u110 (R u102 Z2382 102) 110),(R Z6375 u88 88),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨Z3432,Z6961,Z3432,Z3432⟩⟩,⟨⟨Z688,(R Z4910 u76 76),Z688,Z688⟩,⟨Z1623,Z5737,Z1623,Z1623⟩,⟨(R u49 Z2707 49),Z6571,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3656,Z7129,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z35,Z4044,(R Z7513 u88 88),Z35⟩,⟨(R Z965 u81 81),(R Z5070 u56 56),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1989,(R Z6008 u68 68),Z1989,Z1989⟩,⟨(R u127 Z3061 127),(R Z6741 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4528,(R Z7662 u44 44),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u26 Z1289 26),(R Z5244 u56 56),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u110 Z2169 110),(R Z6163 u118 118),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u127 Z3250 127),(R (R Z6837 u68 68) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z492,Z4783,(R Z7826 u44 44),Z492⟩,⟨Z1468,(R Z5500 u56 56),Z1468,Z1468⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z6431 u44 44),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3465,(R Z6996 u44 44),Z3465,Z3465⟩⟩,⟨⟨(R u110 Z716 110),(R (R Z4934 u56 56) u76 76),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5824 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2840 127),Z6607,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3710,(R (R Z7165 u44 44) u118 118),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4116 u76 76),(R (R Z7541 u44 44) u88 88),(R u1 Z104 1)⟩,⟨(R u82 Z998 82),(R Z5124 u56 56),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2030,Z6038,Z2030,Z2030⟩,⟨Z3113,(R (R Z6776 u68 68) u116 116),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z346 79),(R Z4664 u56 56),Z7696,(R u79 Z346 79)⟩,⟨Z1350,(R Z5289 u56 56),Z1350,Z1350⟩,⟨Z2203,Z6290,Z2203,Z2203⟩,⟨(R u63 Z3268 63),(R (R Z6858 u44 44) u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4845 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1503,(R Z5635 u56 56),Z1503,Z1503⟩,⟨(R u113 Z2535 113),Z6504,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3545,(R Z7068 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4988 u56 56) u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,(R Z5850 u56 56),Z1808,Z1808⟩,⟨(R u49 Z2921 49),(R Z6643 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3763,(R Z7340 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z194,Z4204,(R Z7583 u44 44),Z194⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5166,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2102,Z6072,Z2102,Z2102⟩,⟨(R u127 Z3154 127),(R (R Z6799 u68 68) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z394,(R Z4736 u76 76),(R Z7736 u44 44),Z394⟩,⟨Z1394,Z5432,Z1394,Z1394⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z6331 u44 44),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3325,Z6891,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z622 15),(R Z4886 u56 56),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1541 86),(R Z5690 u56 56),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2598 49),Z6543,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3593,Z7097,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5009 u56 56) u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1831 36),(R Z5942 u116 116),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u26 Z2978 26),(R (R Z6682 u44 44) u118 118),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3847,(R Z7403 u88 88),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R (R Z7481 u44 44) u118 118),(R u1 Z18 1)⟩,⟨Z939,(R (R Z5053 u76 76) u112 112),Z939,Z939⟩,⟨(R u110 (R u102 Z1952 102) 110),(R Z5991 u68 68),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨(R u63 Z3019 63),(R Z6722 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4468,(R Z7641 u118 118),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1208 u22 22) u56 56),Z5210,(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨Z2144,Z6128,Z2144,Z2144⟩,⟨(R Z3225 u118 118),(R Z6823 u68 68),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z455,Z4766,(R Z7773 u116 116),Z455⟩,⟨Z1414,(R Z5484 u112 112),Z1414,Z1414⟩,⟨(R u110 Z2393 110),(R (R Z6390 u88 88) u116 116),(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨Z3437,Z6975,Z3437,Z3437⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z4917 u76 76) u112 112),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1630,Z5742,Z1630,Z1630⟩,⟨(R u113 Z2739 113),(R Z6583 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3668,(R Z7135 u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4064 u76 76),(R (R Z7519 u88 88) u116 116),(R u1 Z40 1)⟩,⟨Z970,Z5094,Z970,Z970⟩,⟨Z2004,(R (R Z6018 u68 68) u116 116),Z2004,Z2004⟩,⟨Z3071,(R (R Z6746 u68 68) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z309 15),(R Z4544 u56 56),Z7677,(R u15 Z309 15)⟩,⟨(R u26 Z1295 26),(R Z5254 u112 112),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u110 Z2173 110),(R Z6238 u88 88),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u127 Z3254 127),(R Z6841 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4806,(R Z7841 u116 116),(R (R Z508 u76 76) u90 90)⟩,⟨Z1473,(R Z5506 u56 56),Z1473,Z1473⟩,⟨(R u49 Z2510 49),(R Z6444 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3501,(R Z7006 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z727 15),(R Z4954 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5833 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2849 127),(R Z6612 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3722,(R Z7172 u118 118),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4124,(R (R Z7554 u88 88) u116 116),(R u65 Z129 65)⟩,⟨(R Z1048 u22 22),(R Z5134 u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u36 Z2048 36),(R Z6048 u88 88),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3120,(R Z6781 u68 68),Z3120,Z3120⟩⟩,⟨⟨Z356,(R Z4684 u56 56),(R Z7709 u116 116),Z356⟩,⟨Z1366,(R Z5295 u56 56),Z1366,Z1366⟩,⟨Z2217,Z6304,Z2217,Z2217⟩,⟨(R u127 Z3291 127),(R (R Z6866 u68 68) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4851,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1510,(R (R Z5647 u56 56) u112 112),Z1510,Z1510⟩,⟨(R u49 Z2542 49),(R Z6515 u44 44),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3551,(R Z7082 u88 88),Z3551,Z3551⟩⟩,⟨⟨(R u79 Z749 79),(R Z4994 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1812 u100 100),(R Z5858 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2946 113),Z6651,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3774,Z7355,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4247,Z7590,(R u1 Z207 1)⟩,⟨Z1155,Z5171,Z1155,Z1155⟩,⟨Z2108,(R Z6082 u44 44),Z2108,Z2108⟩,⟨(R u127 Z3165 127),(R (R (R Z6804 u68 68) u88 88) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4743 u76 76),(R Z7745 u116 116),(R Z403 u88 88)⟩,⟨(R u26 Z1398 26),Z5441,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6343 u118 118),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3352,(R Z6898 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z646 79),(R Z4894 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5704 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6551 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3615,Z7107,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z766 15),(R Z5031 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5958 u68 68),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u26 Z2984 26),(R Z6687 u44 44),(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z3860,Z7424,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3992,(R (R Z7498 u88 88) u116 116),(R u65 Z23 65)⟩,⟨Z948,Z5058,Z948,Z948⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z5996 u68 68),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u63 Z3035 63),(R Z6732 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u86 Z281 86),Z4496,Z7645,(R u86 Z281 86)⟩,⟨Z1274,(R Z5219 u56 56),Z1274,Z1274⟩,⟨(R (R Z2159 u44 44) u46 46),Z6139,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u63 Z3235 63),(R Z6828 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u26 Z471 26),Z4772,(R (R Z7788 u44 44) u116 116),(R u26 Z471 26)⟩,⟨Z1438,(R Z5490 u112 112),Z1438,Z1438⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6402,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3452,Z6982,Z3452,Z3452⟩⟩,⟨⟨Z703,(R Z4922 u76 76),Z703,Z703⟩,⟨(R Z1653 u88 88),(R (R Z5747 u56 56) u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z6592 u116 116),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3683,(R Z7147 u44 44),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4079 u76 76),(R Z7524 u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨Z978,Z5100,Z978,Z978⟩,⟨Z2015,(R (R Z6023 u68 68) u118 118),Z2015,Z2015⟩,⟨(R Z3095 u44 44),(R Z6767 u68 68),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z328 79),Z4628,(R Z7686 u116 116),(R u79 Z328 79)⟩,⟨(R u26 Z1304 26),Z5260,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2177,Z6256,Z2177,Z2177⟩,⟨(R u127 Z3258 127),(R (R Z6846 u68 68) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z512,Z4811,(R (R Z7852 u116 116) u118 118),Z512⟩,⟨Z1491,Z5602,Z1491,Z1491⟩,⟨(R u113 Z2525 113),Z6459,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3517,Z7026,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4962 u76 76) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1737 u38 38),Z5837,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z6623 u118 118),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,⟨Z3737,(R Z7309 u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4160,(R (R Z7560 u44 44) u88 88),(R u36 Z148 36)⟩,⟨(R u86 Z1057 86),Z5140,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u102 Z2072 102),Z6060,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u63 Z3125 63),(R (R Z6788 u44 44) u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z369,(R (R Z4712 u56 56) u112 112),Z7722,Z369⟩,⟨Z1375,(R Z5303 u112 112),Z1375,Z1375⟩,⟨Z2224,Z6314,Z2224,Z2224⟩,⟨(R u127 Z3297 127),(R Z6873 u68 68),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4855 u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u26 Z1519 26),(R Z5651 u56 56),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2547 49),(R Z6528 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3569,(R Z7088 u88 88),Z3569,Z3569⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4999 u56 56) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1817,(R Z5864 u112 112),Z1817,Z1817⟩,⟨(R u113 Z2955 113),(R Z6664 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3810,(R Z7367 u116 116),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4355 u112 112),Z7596,(R u65 Z232 65)⟩,⟨Z1174,(R Z5179 u112 112),Z1174,Z1174⟩,⟨Z2113,(R Z6091 u116 116),Z2113,Z2113⟩,⟨Z3188,(R Z6808 u68 68),Z3188,Z3188⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4748 u56 56) u76 76),(R Z7751 u116 116),(R u1 Z408 1)⟩,⟨Z1402,(R Z5450 u112 112),Z1402,Z1402⟩,⟨(R Z2316 u46 46),(R Z6360 u88 88),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3378,(R Z6927 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z657 79),(R Z4900 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5725,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u36 Z2655 36),(R Z6560 u116 116),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3620,(R Z7115 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z787 79),(R Z5035 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1886,(R Z5967 u68 68),Z1886,Z1886⟩,⟨Z2997,(R (R Z6704 u116 116) u118 118),Z2997,Z2997⟩,⟨Z3866,Z7444,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4024,(R (R Z7507 u44 44) u88 88),(R u65 Z28 65)⟩,⟨Z952,Z5065,Z952,Z952⟩,⟨(R u110 (R u102 Z1968 102) 110),(R Z6002 u68 68),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u127 Z3050 127),(R Z6736 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4512,(R Z7650 u118 118),(R u86 Z287 86)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5236,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2165,(R Z6151 u44 44),Z2165,Z2165⟩,⟨(R u63 Z3242 63),(R Z6832 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u26 Z476 26),Z4778,(R Z7811 u44 44),(R u26 Z476 26)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5495 u112 112),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6412,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3458,Z6991,Z3458,Z3458⟩⟩,⟨⟨Z709,(R Z4929 u76 76),Z709,Z709⟩,⟨(R Z1657 u88 88),(R Z5751 u56 56),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2806,Z6600,Z2806,Z2806⟩,⟨Z3697,Z7157,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4100 u76 76),(R (R Z7529 u88 88) u118 118),(R u82 (R u65 Z71 65) 82)⟩,⟨Z988,Z5119,Z988,Z988⟩,⟨Z2025,(R Z6028 u68 68),Z2025,Z2025⟩,⟨Z3101,(R Z6771 u68 68),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z340 79),Z4648,Z7691,(R u79 Z340 79)⟩,⟨(R u26 Z1311 26),(R Z5265 u56 56),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u110 Z2181 110),(R Z6276 u44 44),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u127 Z3263 127),(R (R Z6851 u44 44) u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4835 u56 56),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1497,Z5606,Z1497,Z1497⟩,⟨(R u113 Z2530 113),(R Z6488 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3525,(R Z7054 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z741 15),(R Z4979 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1770 36),(R Z5844 u56 56),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2910 u88 88) u116 116),Z6632,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3759,(R (R Z7317 u88 88) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4176 u112 112),Z7568,(R u36 Z159 36)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z5144 u112 112),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2089,Z6066,Z2089,Z2089⟩,⟨(R u63 Z3140 63),(R (R Z6795 u68 68) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z377,(R Z4728 u56 56),(R (R Z7730 u116 116) u118 118),Z377⟩,⟨Z1389,(R Z5309 u112 112),Z1389,Z1389⟩,⟨Z2238,Z6322,Z2238,Z2238⟩,⟨Z3319,(R (R (R Z6881 u68 68) u116 116) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R Z591 u44 44),(R Z4879 u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u86 Z1534 86),(R Z5660 u56 56),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6536,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3578,(R (R Z7093 u88 88) u118 118),Z3578,Z3578⟩⟩,⟨⟨Z758,(R Z5005 u76 76),Z758,Z758⟩,⟨(R u36 Z1824 36),(R Z5871 u112 112),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2965,Z6672,Z2965,Z2965⟩,⟨Z3817,(R (R Z7395 u116 116) u118 118),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z244,Z4368,(R (R Z7624 u44 44) u116 116),Z244⟩,⟨(R Z1180 u88 88),Z5186,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2125,(R Z6096 u118 118),Z2125,Z2125⟩,⟨(R Z3200 u46 46),(R (R Z6815 u68 68) u116 116),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u1 Z426 1),Z4753,(R Z7756 u116 116),(R u1 Z426 1)⟩,⟨(R u26 Z1406 26),Z5456,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u110 Z2327 110),(R Z6368 u88 88),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3394,(R Z6948 u88 88),Z3394,Z3394⟩⟩,⟨⟨Z669,(R Z4904 u76 76),Z669,Z669⟩,⟨Z1606,Z5731,Z1606,Z1606⟩,⟨(R Z2669 u56 56),Z6566,(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3637,(R Z7123 u44 44),Z3637,Z3637⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5040 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),(R (R Z5974 u68 68) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3008,(R Z6711 u118 118),Z3008,Z3008⟩,⟨Z3875,(R Z7450 u116 116),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R Z7463 u44 44),(R u1 Z7 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5050 u76 76),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z1911,(R Z5986 u68 68),Z1911,Z1911⟩,⟨(R Z3016 u90 90),(R Z6719 u68 68),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4456 u112 112),Z7636,(R Z269 u38 38)⟩,⟨(R Z1203 u22 22),(R Z5191 u56 56),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2134,(R Z6114 u88 88),Z2134,Z2134⟩,⟨(R u110 Z3215 110),(R Z6820 u68 68),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u65 Z446 65),Z4761,(R (R Z7766 u116 116) u118 118),(R u65 Z446 65)⟩,⟨Z1411,Z5462,Z1411,Z1411⟩,⟨(R u110 (R u102 Z2383 102) 110),(R Z6376 u88 88),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨Z3433,(R Z6968 u116 116),Z3433,Z3433⟩⟩,⟨⟨Z692,(R Z4913 u76 76),Z692,Z692⟩,⟨Z1624,(R Z5739 u112 112),Z1624,Z1624⟩,⟨(R u49 Z2717 49),Z6572,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3661,Z7130,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4048,(R Z7515 u88 88),(R u1 Z36 1)⟩,⟨(R Z966 u81 81),Z5071,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1990,(R (R Z6010 u44 44) u68 68),Z1990,Z1990⟩,⟨(R u127 Z3062 127),(R Z6742 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z300,Z4532,(R Z7664 u116 116),Z300⟩,⟨(R u26 Z1291 26),Z5245,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2170,(R Z6164 u118 118),Z2170,Z2170⟩,⟨(R u127 Z3251 127),(R Z6838 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z503,Z4800,(R Z7831 u116 116),Z503⟩,⟨Z1469,(R (R Z5503 u56 56) u112 112),Z1469,Z1469⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z6438 u116 116),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3467,(R Z6998 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u110 Z717 110),(R Z4935 u76 76),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5827,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2841 127),Z6608,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3716,(R Z7166 u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4117 u76 76),(R (R Z7543 u88 88) u116 116),(R u65 Z126 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z5125,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R u36 Z2035 36),Z6040,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3116,(R (R Z6777 u68 68) u118 118),Z3116,Z3116⟩⟩,⟨⟨Z349,Z4669,(R Z7700 u44 44),Z349⟩,⟨Z1362,Z5290,Z1362,Z1362⟩,⟨Z2204,Z6292,Z2204,Z2204⟩,⟨(R u63 Z3270 63),(R (R Z6860 u68 68) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4846 u56 56),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1504,Z5636,Z1504,Z1504⟩,⟨(R u113 Z2537 113),Z6507,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3546,Z7072,Z3546,Z3546⟩⟩,⟨⟨(R u79 Z746 79),(R Z4989 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1809,(R Z5851 u56 56),Z1809,Z1809⟩,⟨(R u49 Z2932 49),(R Z6644 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3764,Z7343,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4212,(R Z7585 u116 116),(R u1 Z195 1)⟩,⟨Z1129,(R Z5168 u112 112),Z1129,Z1129⟩,⟨Z2104,Z6075,Z2104,Z2104⟩,⟨(R u127 Z3162 127),(R (R Z6800 u68 68) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4738 u76 76),(R Z7738 u116 116),(R (R Z400 u68 68) u88 88)⟩,⟨(R u26 Z1395 26),Z5436,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6332 u44 44),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3326,Z6894,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z634 15),(R Z4890 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1542,(R Z5694 u112 112),Z1542,Z1542⟩,⟨(R u49 Z2610 49),Z6544,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3595,Z7100,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z763 15),(R Z5010 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1834 36),(R Z5954 u68 68),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2979,(R (R Z6683 u44 44) u118 118),Z2979,Z2979⟩,⟨Z3848,(R Z7405 u88 88),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3930,(R Z7487 u116 116),(R u65 Z19 65)⟩,⟨Z940,(R (R Z5054 u56 56) u76 76),Z940,Z940⟩,⟨(R u102 Z1954 102),(R Z5992 u68 68),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u63 Z3023 63),(R (R Z6726 u44 44) u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4472,Z7642,(R (R Z273 u22 22) u38 38)⟩,⟨Z1235,Z5211,Z1235,Z1235⟩,⟨Z2145,Z6130,Z2145,Z2145⟩,⟨(R u63 Z3232 63),(R (R Z6824 u44 44) u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z459,Z4767,(R Z7777 u44 44),Z459⟩,⟨Z1425,(R Z5485 u56 56),Z1425,Z1425⟩,⟨(R u110 (R u102 Z2394 102) 110),(R (R Z6391 u88 88) u116 116),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨Z3439,(R Z6977 u44 44),Z3439,Z3439⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z4918 u56 56) u76 76),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1631,(R Z5743 u112 112),Z1631,Z1631⟩,⟨(R u113 Z2744 113),(R Z6584 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3670,Z7136,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4072 u76 76),(R Z7521 u88 88),(R u1 Z42 1)⟩,⟨Z975,Z5095,Z975,Z975⟩,⟨Z2009,(R (R Z6019 u68 68) u116 116),Z2009,Z2009⟩,⟨Z3086,(R Z6747 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z315 15),Z4548,(R (R Z7679 u44 44) u116 116),(R u15 Z315 15)⟩,⟨(R u26 Z1298 26),(R Z5255 u56 56),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u110 Z2174 110),Z6242,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u127 Z3255 127),(R Z6842 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4807,(R (R (R Z7846 u44 44) u116 116) u118 118),(R (R Z509 u76 76) u90 90)⟩,⟨Z1479,(R Z5507 u56 56),Z1479,Z1479⟩,⟨(R u49 Z2514 49),Z6448,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3505,(R Z7007 u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z728 15),(R Z4955 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5834 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2850 127),(R Z6618 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3724,(R Z7304 u116 116),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4132,(R Z7556 u88 88),(R u65 Z130 65)⟩,⟨(R u86 Z1051 86),(R Z5135 u56 56),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u102 Z2059 102),Z6052,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z3121 u116 116),(R Z6783 u68 68),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z359,Z4689,(R Z7713 u44 44),Z359⟩,⟨Z1369,Z5296,Z1369,Z1369⟩,⟨Z2218,Z6308,Z2218,Z2218⟩,⟨(R u127 Z3292 127),(R (R Z6867 u68 68) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z568,Z4852,Z568,Z568⟩,⟨(R u26 Z1512 26),(R Z5648 u112 112),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2543 49),(R Z6516 u44 44),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3563,(R Z7084 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z750 79),(R Z4995 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1813 u100 100),(R Z5859 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2947 113),(R Z6655 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3778,(R Z7357 u44 44),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4320,(R Z7592 u44 44),(R u1 Z212 1)⟩,⟨Z1167,(R Z5174 u112 112),Z1167,Z1167⟩,⟨Z2109,(R Z6083 u44 44),Z2109,Z2109⟩,⟨(R u127 Z3166 127),(R (R Z6805 u68 68) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z4744 u76 76),(R Z7746 u118 118),(R (R Z404 u68 68) u88 88)⟩,⟨Z1399,Z5442,Z1399,Z1399⟩,⟨Z2295,Z6348,Z2295,Z2295⟩,⟨Z3372,Z6900,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z647 79),(R Z4895 u56 56),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5705 u56 56),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6552 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3616,Z7108,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5032 u76 76) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z5959 u68 68),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨Z2986,(R Z6688 u44 44),Z2986,Z2986⟩,⟨Z3861,(R Z7431 u116 116),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4000,(R Z7501 u88 88),(R u65 Z24 65)⟩,⟨Z949,Z5060,Z949,Z949⟩,⟨(R u110 (R u102 Z1961 102) 110),(R Z5998 u68 68),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R u63 Z3037 63),(R Z6733 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4500 u112 112),Z7646,(R u102 (R u86 Z283 86) 102)⟩,⟨Z1277,Z5220,Z1277,Z1277⟩,⟨(R (R Z2162 u44 44) u46 46),Z6143,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u63 Z3237 63),(R Z6829 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z472,Z4773,(R (R Z7794 u116 116) u118 118),Z472⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5491 u56 56),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6404,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3454,Z6985,Z3454,Z3454⟩⟩,⟨⟨(R u110 Z704 110),(R Z4924 u76 76),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1654 u88 88),(R Z5748 u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z6594 u118 118),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3684,Z7151,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4080 u76 76),(R Z7525 u88 88),(R u65 Z68 65)⟩,⟨Z979,Z5101,Z979,Z979⟩,⟨Z2016,(R (R Z6024 u68 68) u118 118),Z2016,Z2016⟩,⟨(R Z3096 u44 44),(R Z6768 u68 68),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z331 79),Z4632,Z7688,(R u79 Z331 79)⟩,⟨(R u26 Z1307 26),Z5261,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2178,Z6260,Z2178,Z2178⟩,⟨(R u127 Z3259 127),(R Z6847 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4812,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1494,Z5603,Z1494,Z1494⟩,⟨(R u113 Z2526 113),Z6472,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3519,(R (R Z7028 u44 44) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4963 u56 56) u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1755 102),(R Z5839 u112 112),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6627,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,⟨Z3741,(R Z7310 u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4168,(R (R (R Z7564 u88 88) u116 116) u118 118),(R u36 Z156 36)⟩,⟨(R u86 Z1058 86),Z5141,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6062,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u63 Z3127 63),(R (R Z6790 u68 68) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z372,(R Z4716 u112 112),(R (R Z7724 u44 44) u116 116),Z372⟩,⟨Z1376,(R Z5304 u56 56),Z1376,Z1376⟩,⟨Z2229,Z6318,Z2229,Z2229⟩,⟨(R u127 Z3299 127),(R (R (R Z6875 u44 44) u68 68) u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4856 u56 56),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u86 Z1528 86),Z5652,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2549 49),Z6532,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3572,(R Z7089 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z754 79),(R Z5000 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1819 36),(R Z5865 u112 112),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2956 113),(R Z6667 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3811,(R Z7385 u116 116),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4356 u112 112),(R Z7602 u116 116),(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),(R Z5180 u56 56),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2119,(R Z6092 u116 116),Z2119,Z2119⟩,⟨Z3195,(R Z6809 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z411 1),(R Z4749 u76 76),(R Z7752 u118 118),(R u1 Z411 1)⟩,⟨Z1403,(R Z5451 u56 56),Z1403,Z1403⟩,⟨(R Z2318 u46 46),(R Z6362 u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3380,(R Z6929 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z658 79),(R Z4901 u56 56),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5728 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2661 36),(R Z6562 u118 118),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3632,Z7117,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z792 79),(R Z5037 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1892 u38 38),(R Z5968 u68 68),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z3002,(R Z6706 u116 116),Z3002,Z3002⟩,⟨Z3868,Z7445,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4028,(R (R Z7509 u88 88) u116 116),(R u65 Z30 65)⟩,⟨Z960,Z5066,Z960,Z960⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z6003 u68 68),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u127 Z3051 127),(R Z6737 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4524,Z7651,(R u102 Z288 102)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5240,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2166,(R Z6158 u116 116),Z2166,Z2166⟩,⟨(R u63 Z3247 63),(R Z6833 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z477,(R Z4780 u112 112),(R (R Z7815 u116 116) u118 118),Z477⟩,⟨Z1447,(R Z5496 u56 56),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6420,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3460,Z6992,Z3460,Z3460⟩⟩,⟨⟨(R u110 Z710 110),(R Z4930 u76 76),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1659,Z5752,Z1659,Z1659⟩,⟨(R u63 Z2826 63),Z6602,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3701,(R Z7158 u44 44),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z88,(R Z4104 u76 76),(R Z7530 u88 88),Z88⟩,⟨Z989,Z5120,Z989,Z989⟩,⟨Z2027,Z6030,Z2027,Z2027⟩,⟨Z3107,(R Z6772 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z341 79),(R Z4657 u112 112),(R Z7692 u44 44),(R u79 Z341 79)⟩,⟨(R u26 (R Z1314 u18 18) 26),Z5266,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2182,(R Z6282 u116 116),Z2182,Z2182⟩,⟨Z3264,(R (R Z6853 u68 68) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z524 15),Z4836,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1499,Z5607,Z1499,Z1499⟩,⟨(R u113 Z2531 113),Z6492,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3536,Z7058,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z742 79),(R Z4980 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1771 36),(R (R Z5847 u56 56) u112 112),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z6635 u44 44),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,⟨Z3760,(R Z7319 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4180 u56 56),(R Z7573 u44 44),(R u36 Z160 36)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5145 u56 56),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2090,Z6068,Z2090,Z2090⟩,⟨(R u127 Z3151 127),(R (R Z6796 u68 68) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z378,Z4732,(R Z7731 u116 116),Z378⟩,⟨Z1390,(R Z5310 u56 56),Z1390,Z1390⟩,⟨Z2240,Z6323,Z2240,Z2240⟩,⟨Z3320,(R (R Z6882 u68 68) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z619 15),(R Z4880 u56 56),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u86 Z1535 86),Z5661,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6538,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3579,(R Z7094 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z759 15),(R Z5006 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1825 36),(R Z5872 u56 56),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u26 Z2969 26),(R (R Z6678 u44 44) u116 116),(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3823,(R Z7396 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z247,Z4424,(R Z7626 u44 44),Z247⟩,⟨Z1187,(R (R Z5187 u56 56) u112 112),Z1187,Z1187⟩,⟨Z2128,Z6099,Z2128,Z2128⟩,⟨(R Z3201 u46 46),(R (R Z6816 u68 68) u118 118),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u65 Z434 65),Z4755,(R Z7757 u118 118),(R u65 Z434 65)⟩,⟨(R u26 Z1407 26),Z5457,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2347,(R Z6370 u88 88),Z2347,Z2347⟩,⟨Z3395,(R Z6949 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z671,(R Z4906 u76 76),Z671,Z671⟩,⟨Z1617,(R Z5734 u112 112),Z1617,Z1617⟩,⟨Z2700,Z6567,Z2700,Z2700⟩,⟨Z3639,(R Z7125 u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5041 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,(R Z5978 u68 68),Z1897,Z1897⟩,⟨Z3012,(R Z6712 u118 118),Z3012,Z3012⟩,⟨Z3878,(R Z7451 u118 118),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3883,(R Z7465 u116 116),(R u1 Z8 1)⟩,⟨Z917,(R (R (R Z5051 u56 56) u76 76) u112 112),Z917,Z917⟩,⟨Z1923,(R Z5988 u68 68),Z1923,Z1923⟩,⟨(R Z3017 u90 90),(R Z6720 u68 68),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4460 u56 56),(R Z7638 u44 44),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1204 u22 22) u56 56),Z5192,(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨Z2135,Z6120,Z2135,Z2135⟩,⟨(R u110 Z3219 110),(R Z6821 u68 68),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4764 u112 112),(R Z7767 u116 116),(R u65 Z449 65)⟩,⟨Z1412,Z5463,Z1412,Z1412⟩,⟨(R u110 (R u102 Z2391 102) 110),(R Z6380 u88 88),(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨Z3434,Z6971,Z3434,Z3434⟩⟩,⟨⟨(R Z693 u46 46),(R Z4914 u76 76),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1627,(R Z5740 u56 56),Z1627,Z1627⟩,⟨(R u49 Z2719 49),Z6574,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3665,(R Z7132 u44 44),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4052 u76 76),(R Z7516 u88 88),(R u1 Z37 1)⟩,⟨(R Z967 u81 81),Z5072,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2001,(R (R Z6011 u44 44) u68 68),Z2001,Z2001⟩,⟨(R u127 Z3063 127),(R (R Z6743 u44 44) u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4536,(R Z7668 u44 44),(R u15 Z302 15)⟩,⟨(R u26 Z1292 26),Z5246,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2171,Z6168,Z2171,Z2171⟩,⟨(R u127 Z3252 127),(R Z6839 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4801,(R (R Z7835 u44 44) u118 118),(R (R Z506 u76 76) u90 90)⟩,⟨Z1470,(R Z5504 u112 112),Z1470,Z1470⟩,⟨(R Z2478 u46 46),(R Z6439 u116 116),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3498,(R Z6999 u118 118),Z3498,Z3498⟩⟩,⟨⟨Z718,(R Z4936 u76 76),Z718,Z718⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5828 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2846 127),(R Z6610 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3719,(R (R Z7170 u116 116) u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4119 u76 76),(R (R Z7547 u44 44) u88 88),(R u65 Z127 65)⟩,⟨Z1023,Z5126,Z1023,Z1023⟩,⟨(R u36 Z2037 36),Z6042,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z3118 u116 116),(R Z6778 u68 68),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z353,(R Z4680 u112 112),(R Z7702 u116 116),Z353⟩,⟨Z1363,Z5291,Z1363,Z1363⟩,⟨(R Z2211 u44 44),(R Z6294 u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3271 63),(R Z6862 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4847,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1506 26),(R Z5639 u112 112),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6512,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3547,(R Z7077 u44 44),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z747 79),(R Z4990 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1810,(R Z5853 u112 112),Z1810,Z1810⟩,⟨(R u113 Z2940 113),(R Z6646 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3765,(R Z7350 u116 116),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4244 u56 56),Z7587,(R u1 Z200 1)⟩,⟨Z1130,(R Z5169 u56 56),Z1130,Z1130⟩,⟨Z2105,Z6079,Z2105,Z2105⟩,⟨(R u127 Z3163 127),(R (R (R Z6801 u44 44) u68 68) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z401 u68 68),(R Z4739 u76 76),(R Z7739 u118 118),(R Z401 u68 68)⟩,⟨(R u26 Z1396 26),(R Z5439 u112 112),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6338 u116 116),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3327,Z6895,Z3327,Z3327⟩⟩,⟨⟨Z643,(R Z4891 u56 56),Z643,Z643⟩,⟨(R u86 Z1546 86),(R (R Z5702 u56 56) u112 112),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2632 113),Z6546,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3613,(R Z7102 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z764 15),(R Z5011 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1837 36),(R Z5955 u68 68),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u26 Z2980 26),(R (R Z6684 u44 44) u118 118),(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3854,(R (R Z7408 u88 88) u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3976 u76 76),(R Z7491 u88 88),(R u65 Z20 65)⟩,⟨Z941,(R (R Z5055 u56 56) u76 76),Z941,Z941⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z5994 u68 68),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u63 Z3024 63),(R (R Z6728 u68 68) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z275,Z4484,Z7643,Z275⟩,⟨(R u26 Z1236 26),Z5215,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2146,Z6132,Z2146,Z2146⟩,⟨(R u63 Z3233 63),(R (R Z6826 u68 68) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u26 Z462 26),Z4769,(R Z7779 u116 116),(R u26 Z462 26)⟩,⟨Z1427,Z5486,Z1427,Z1427⟩,⟨(R (R u110 Z2397 110) u112 112),(R (R Z6394 u88 88) u118 118),(R (R u110 Z2397 110) u112 112),(R (R u110 Z2397 110) u112 112)⟩,⟨Z3445,(R Z6979 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R Z697 u46 46),(R Z4919 u76 76),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1644,(R Z5744 u56 56),Z1644,Z1644⟩,⟨(R u113 Z2745 113),(R Z6590 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3680,(R Z7140 u44 44),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4076 u76 76),(R Z7522 u88 88),(R u1 Z44 1)⟩,⟨Z976,(R Z5098 u112 112),Z976,Z976⟩,⟨Z2010,(R (R Z6020 u68 68) u116 116),Z2010,Z2010⟩,⟨(R Z3092 u44 44),(R Z6764 u68 68),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z318 15),Z4552,(R (R Z7680 u44 44) u118 118),(R u15 Z318 15)⟩,⟨(R u26 Z1300 26),Z5256,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u110 Z2175 110),Z6250,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u127 Z3256 127),(R (R Z6843 u44 44) u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4809 u112 112),(R (R Z7847 u44 44) u116 116),(R Z510 u90 90)⟩,⟨Z1480,Z5508,Z1480,Z1480⟩,⟨(R u49 Z2518 49),Z6452,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3506,(R Z7013 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z730 15),(R Z4958 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1712,(R Z5835 u56 56),Z1712,Z1712⟩,⟨(R u127 Z2852 127),(R Z6619 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3733,(R Z7307 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4140,(R (R (R Z7558 u44 44) u88 88) u116 116),(R Z139 u68 68)⟩,⟨(R u86 Z1052 86),Z5136,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u102 Z2060 102),Z6056,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z3122 u116 116),(R Z6784 u68 68),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z365,Z4704,(R Z7715 u116 116),Z365⟩,⟨Z1370,(R Z5299 u112 112),Z1370,Z1370⟩,⟨Z2219,Z6310,Z2219,Z2219⟩,⟨(R u127 Z3294 127),(R Z6868 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z579,Z4853,Z579,Z579⟩,⟨(R u26 Z1513 26),(R Z5649 u112 112),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2544 49),(R Z6522 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3564,(R Z7085 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u79 Z751 79),(R Z4997 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1814 u100 100),Z5862,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2952 113),(R Z6656 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3794,(R Z7359 u116 116),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4325,(R Z7594 u116 116),(R u1 Z213 1)⟩,⟨Z1168,(R Z5175 u56 56),Z1168,Z1168⟩,⟨Z2110,(R Z6084 u44 44),Z2110,Z2110⟩,⟨Z3175,(R Z6806 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R Z4746 u76 76),Z7747,(R (R Z405 u68 68) u88 88)⟩,⟨Z1400,Z5443,Z1400,Z1400⟩,⟨Z2312,(R Z6350 u88 88),Z2312,Z2312⟩,⟨Z3373,(R Z6918 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4898 u56 56) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5706 u56 56),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6558 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3618,Z7112,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5033 u56 56) u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,(R Z5960 u68 68),Z1871,Z1871⟩,⟨Z2992,(R (R Z6702 u116 116) u118 118),Z2992,Z2992⟩,⟨Z3863,Z7434,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R Z7502 u88 88),(R u65 Z25 65)⟩,⟨Z950,Z5061,Z950,Z950⟩,⟨(R u102 Z1963 102),(R Z5999 u68 68),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u127 Z3045 127),(R (R Z6734 u68 68) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z284,(R Z4504 u56 56),(R Z7647 u44 44),Z284⟩,⟨Z1280,Z5221,Z1280,Z1280⟩,⟨(R u110 Z2163 110),Z6144,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u63 Z3239 63),(R Z6830 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u26 Z473 26),Z4776,(R Z7795 u116 116),(R u26 Z473 26)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5492,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6408,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3455,(R Z6987 u44 44),Z3455,Z3455⟩⟩,⟨⟨(R u110 Z707 110),(R Z4925 u76 76),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1655,(R Z5749 u112 112),Z1655,Z1655⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6595 u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3686,(R Z7153 u44 44),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4092 u76 76),(R (R Z7526 u44 44) u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨Z980,Z5115,Z980,Z980⟩,⟨Z2022,(R Z6026 u68 68),Z2022,Z2022⟩,⟨(R Z3097 u44 44),(R Z6769 u68 68),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4636 u112 112),Z7689,(R u79 Z334 79)⟩,⟨(R u26 (R Z1309 u18 18) 26),Z5262,(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨(R u110 Z2179 110),Z6262,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u127 Z3260 127),(R Z6848 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4827,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1495,(R Z5604 u112 112),Z1495,Z1495⟩,⟨(R u113 Z2527 113),(R Z6483 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3521,(R (R Z7034 u116 116) u118 118),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z735 15),(R Z4964 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1762 u100 100),(R Z5840 u56 56),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6628,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,⟨Z3756,(R Z7314 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4173 u112 112),(R (R Z7565 u88 88) u116 116),(R u36 Z157 36)⟩,⟨Z1063,Z5142,Z1063,Z1063⟩,⟨Z2083,Z6063,Z2083,Z2083⟩,⟨(R u63 Z3128 63),(R (R Z6793 u68 68) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z375,(R Z4720 u112 112),(R (R Z7725 u44 44) u118 118),Z375⟩,⟨Z1381,(R (R Z5307 u56 56) u112 112),Z1381,Z1381⟩,⟨Z2236,Z6319,Z2236,Z2236⟩,⟨(R Z3316 u112 112),(R (R (R Z6876 u44 44) u68 68) u118 118),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R Z589 u44 44),Z4857,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1529,Z5657,Z1529,Z1529⟩,⟨(R Z2567 u18 18),Z6534,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3574,(R (R Z7090 u44 44) u88 88),Z3574,Z3574⟩⟩,⟨⟨(R u79 Z755 79),(R Z5001 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1821 36),(R (R Z5869 u56 56) u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2958 113),(R Z6668 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3813,(R (R Z7389 u44 44) u116 116),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4360 u56 56),(R Z7615 u116 116),(R u65 Z238 65)⟩,⟨(R Z1177 u88 88),Z5181,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2121,(R Z6094 u118 118),Z2121,Z2121⟩,⟨(R Z3198 u46 46),(R Z6811 u68 68),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4750 u76 76),Z7753,(R u1 Z414 1)⟩,⟨Z1404,Z5452,Z1404,Z1404⟩,⟨(R Z2319 u46 46),(R Z6364 u88 88),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3392,(R Z6941 u44 44),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z659 79),(R Z4902 u56 56),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5729 u56 56),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2663 36),(R Z6563 u118 118),(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3633,Z7118,Z3633,Z3633⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5038 u76 76) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1893 u38 38),(R Z5970 u68 68),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3003,(R Z6707 u116 116),Z3003,Z3003⟩,⟨Z3873,Z7446,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4036 u112 112),(R (R Z7510 u88 88) u118 118),(R u65 Z32 65)⟩,⟨Z961,Z5067,Z961,Z961⟩,⟨Z1977,(R Z6004 u68 68),Z1977,Z1977⟩,⟨(R u127 Z3056 127),(R Z6738 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4525,Z7653,(R u102 (R u86 Z289 86) 102)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5241,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u110 Z2167 110),(R Z6159 u116 116),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u127 Z3248 127),(R (R Z6834 u44 44) u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4781 u56 56),(R Z7816 u116 116),(R u26 Z478 26)⟩,⟨Z1452,Z5498,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6422,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3462,Z6994,Z3462,Z3462⟩⟩,⟨⟨(R u110 Z713 110),(R Z4931 u76 76),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5819 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2834 127),Z6603,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3703,(R Z7160 u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4108 u76 76) u112 112),(R (R Z7534 u44 44) u88 88),(R u1 Z91 1)⟩,⟨Z990,Z5121,Z990,Z990⟩,⟨Z2028,Z6031,Z2028,Z2028⟩,⟨Z3109,(R Z6773 u68 68),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z343 79),(R Z4660 u112 112),(R Z7694 u116 116),(R u79 Z343 79)⟩,⟨Z1341,Z5267,Z1341,Z1341⟩,⟨Z2186,(R Z6284 u116 116),Z2186,Z2186⟩,⟨(R u63 Z3265 63),(R (R Z6854 u68 68) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4837,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1500,(R Z5628 u112 112),Z1500,Z1500⟩,⟨(R u113 Z2532 113),Z6494,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3538,(R Z7063 u44 44),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z743 79),(R Z4984 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1772 36),(R Z5848 u112 112),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2912,(R Z6636 u44 44),Z2912,Z2912⟩,⟨Z3761,(R Z7329 u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4184,Z7577,(R u36 Z161 36)⟩,⟨(R u86 Z1110 86),Z5146,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2095,Z6070,Z2095,Z2095⟩,⟨(R u127 Z3152 127),(R (R Z6797 u68 68) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z379,(R Z4733 u76 76),Z7733,Z379⟩,⟨Z1392,(R Z5311 u56 56),Z1392,Z1392⟩,⟨Z2241,Z6328,Z2241,Z2241⟩,⟨Z3321,(R (R Z6883 u68 68) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z620 15),Z4881,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1536,Z5662,Z1536,Z1536⟩,⟨Z2594,Z6539,Z2594,Z2594⟩,⟨Z3589,Z7095,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z760 15),(R Z5007 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1828 36),Z5878,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u26 Z2972 26),(R (R Z6679 u44 44) u116 116),(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3830,(R Z7399 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z249,Z4428,(R Z7631 u116 116),Z249⟩,⟨Z1188,(R Z5188 u112 112),Z1188,Z1188⟩,⟨Z2130,Z6100,Z2130,Z2130⟩,⟨(R Z3203 u46 46),(R Z6817 u68 68),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u65 Z437 65),Z4756,(R (R Z7760 u44 44) u116 116),(R u65 Z437 65)⟩,⟨(R u26 Z1408 26),Z5458,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u110 (R u102 Z2379 102) 110),(R Z6372 u88 88),(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨Z3397,(R (R Z6954 u44 44) u88 88),Z3397,Z3397⟩⟩,⟨⟨Z679,(R Z4908 u76 76),Z679,Z679⟩,⟨Z1620,(R Z5735 u56 56),Z1620,Z1620⟩,⟨(R u49 Z2701 49),Z6568,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3641,Z7127,Z3641,Z3641⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R (R Z5043 u76 76) u112 112),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u102 Z1899 102),(R Z5980 u68 68),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z3013 u90 90),(R Z6713 u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3879,Z7453,Z3879,Z3879⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32668 ok32668)
