import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s36033 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522833) (lf 936859778536783920) (lf 57349)) (node (lf 188431) (lf 1080958476085461027) (lf 188431) (lf 188431)) (node (lf 15503843527) (lf 9150539907251877609496) (lf 15503843527) (lf 15503843527)) (node (lf 7047274567) (lf 8855392031758801862734) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731907717) (lf 3293511) (lf 120960372670546) (lf 9731907717)) (node (lf 8486322024707362447522) (lf 1117005970372755534) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 62127843434513) (lf 1135030259721961500) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926084153393) (lf 1044946171204460618) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 44533509398537) (lf 3187075) (lf 44533509398537) (lf 44533509398537)) (node (lf 96218744414351) (lf 954855489643642896) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248573974) (lf 1117015864165466208) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986798647) (lf 801717703512834060) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 1080971123154092056) (lf 12282159251) (lf 12282159251)) (node (lf 1107986125593821334) (lf 9298239956233342550032) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139103053766869) (lf 8264961095818015064110) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719069) (lf 936838887815643172) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597579) (lf 3490079) (lf 115460666966066) (lf 1597579)) (node (lf 6509830173) (lf 1008913530592428078) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 116559507521564) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 9150666041026793046100) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476787339) (lf 3277139) (lf 11476787339) (lf 11476787339)) (node (lf 1044936279962468488) (lf 1008926174237950042) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1728595) (lf 837765199477293102) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 8117197971152999383048) (lf 7852679251) (lf 7852679251))) (node (node (lf 1543675923) (lf 13087703075) (lf 1543675923) (lf 1543675923)) (node (lf 11289920813158002606098) (lf 8855211853688846254096) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1761433) (lf 954862088592457772) (lf 1761433) (lf 1761433)) (node (lf 66528306077753) (lf 9003001976861882023948) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101715094462613) (lf 107214866432028) (lf 101715094462613) (lf 101715094462613)) (node (lf 136901614182553) (lf 837761899868667928) (lf 136901614182553) (lf 136901614182553)) (node (lf 1827023) (lf 9298239972726016966702) (lf 1827023) (lf 1827023)) (node (lf 974943) (lf 120957285662756) (lf 974943) (lf 974943)))) (node (node (node (lf 10000343173) (lf 3326251) (lf 13959299132) (lf 10000343173)) (node (lf 1466531) (lf 131953475846179) (lf 1466531) (lf 1466531)) (node (lf 663627) (lf 837765192095219740) (lf 663627) (lf 663627)) (node (lf 16712016041) (lf 891787499385962504) (lf 16712016041) (lf 16712016041))) (node (node (lf 774698310208405636) (lf 3473761) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129205167022219) (lf 684626310076760080) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410819158163) (lf 136351522816120) (lf 120410819158163) (lf 120410819158163)) (node (lf 2007157) (lf 8117369107938839773192) (lf 2007157) (lf 2007157))) (node (node (lf 14161436819) (lf 878301992559493136) (lf 14161436819) (lf 14161436819)) (node (lf 8929061901273685835922) (lf 981883684477681680) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439131) (lf 9150422824656682041388) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249018089) (lf 7748434233061047418900) (lf 17249018089) (lf 17249018089))) (node (node (lf 6107144219) (lf 95668787241006) (lf 6107144219) (lf 6107144219)) (node (lf 137451504222362) (lf 8043555118842196099096) (lf 137451504222362) (lf 137451504222362)) (node (lf 942183) (lf 1116994974249844794) (lf 942183) (lf 942183)) (node (lf 8658067553) (lf 111061815083046) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355786375) (lf 3522871) (lf 8560226109981379395658) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 1135014320695902262) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 131405666967755) (lf 1116994970222805020) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584210991) (lf 11006631972) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745239183) (lf 3457393) (lf 11745239183) (lf 11745239183)) (node (lf 33538124849165) (lf 774698303697944592) (lf 33538124849165) (lf 33538124849165)) (node (lf 12544308438262509879316) (lf 1135009371954053178) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136905641205941) (lf 81373255860236) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 810731505810817156) (lf 92369177567256) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1499191) (lf 7822347307946563190800) (lf 1499191) (lf 1499191)) (node (lf 51133398294557) (lf 8855446056262632734764) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599003) (lf 9002920916466635718676) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237020685) (lf 136350717468792) (lf 51129237020685) (lf 51129237020685)) (node (lf 17181376672) (lf 963869286505037848) (lf 17181376672) (lf 17181376672)) (node (lf 1990819) (lf 1135026964945403994) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 9003001993354556440618) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 9518673074317735018500) (lf 3326229) (lf 13959299120) (lf 9518673074317735018500)) (node (lf 1319067) (lf 1135014320024813612) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 8855401009271242670104) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 9298122896727891165262) (lf 6912794663) (lf 6912794663))) (node (node (lf 11342651529) (lf 3260747) (lf 127558113624156) (lf 11342651529)) (node (lf 101716168335525) (lf 981901280086278228) (lf 101716168335525) (lf 101716168335525)) (node (lf 62128917192721) (lf 819749701456150572) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577380161132323012656) (lf 13959299135) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 82209907429036952849072136) (lf 3416479) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 130853629149350) (lf 1080956279210246160) (lf 130853629149350) (lf 130853629149350)) (node (lf 14430134423) (lf 1135043456814514296) (lf 14430134423) (lf 14430134423)) (node (lf 16712130775) (lf 909804095509331980) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 11275624476) (lf 14429905047) (lf 14429905047)) (node (lf 101717107974313) (lf 98966247276568) (lf 101717107974313) (lf 101717107974313)) (node (lf 1135030266232520916) (lf 8855274920576303972398) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 140754468946140) (lf 828752495416639524) (lf 140754468946140) (lf 140754468946140)))) (node (node (node (lf 1089541) (lf 3227941) (lf 127555295051826) (lf 1089541)) (node (lf 10805780625) (lf 1135002774548742190) (lf 10805780625) (lf 10805780625)) (node (lf 7181393995) (lf 131952670539804) (lf 7181393995) (lf 7181393995)) (node (lf 1621361844068098148) (lf 9150566962934502342742) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 13624500363) (lf 3424597) (lf 13624500363) (lf 13624500363)) (node (lf 32438747488267) (lf 1135026963804553306) (lf 32438747488267) (lf 32438747488267)) (node (lf 63227623530515) (lf 1008901985317683246) (lf 63227623530515) (lf 63227623530515)) (node (lf 7718199347) (lf 8117233999950018412552) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422773267) (lf 89619861569552) (lf 3422773267) (lf 3422773267)) (node (lf 133602945179827) (lf 6715398548333900709904) (lf 133602945179827) (lf 133602945179827)) (node (lf 2040033) (lf 1080962878159061036) (lf 2040033) (lf 2040033)) (node (lf 13872528070710259417144) (lf 8117306064141126238228) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 101715631349909) (lf 119859854393372) (lf 101715631349909) (lf 101715631349909)) (node (lf 67624059232307) (lf 981877087944785944) (lf 67624059232307) (lf 67624059232307)) (node (lf 12987084341976450695200) (lf 963870387895713846) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 134151425392676) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11074183301) (lf 3178801) (lf 15570108476) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 136352529547384) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 663565) (lf 1080959575597105180) (lf 663565) (lf 663565)) (node (lf 8255266859) (lf 666609717040283660) (lf 8255266859) (lf 8255266859))) (node (node (lf 1171471) (lf 3162467) (lf 1171471) (lf 1171471)) (node (lf 8633913990596238000266) (lf 810731505474273296) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8043744303020015894674) (lf 954863187835650102) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724918087124272316500) (lf 9127297032) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 46730922074131) (lf 927848735286345744) (lf 46730922074131) (lf 46730922074131)) (node (lf 99517816152213) (lf 1135006071808557072) (lf 99517816152213) (lf 99517816152213)) (node (lf 120410684874907) (lf 8855364991469339918380) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056315) (lf 7748461254658811691028) (lf 2056315) (lf 2056315))) (node (node (lf 85232590957988797898440714) (lf 100066832859171) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570860061) (lf 9297933715856727310360) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 1117005969366122574) (lf 1925349) (lf 1925349)) (node (lf 17249050873) (lf 9003001991155533185062) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355901063) (lf 3522875) (lf 115462277578826) (lf 13355901063)) (node (lf 56628540203047) (lf 981891933633462330) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405532717199) (lf 1008922871206674460) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194347) (lf 990889780932476978) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222791) (lf 3424627) (lf 11745222791) (lf 11745222791)) (node (lf 11611226276) (lf 837748699420655632) (lf 11611226276) (lf 11611226276)) (node (lf 134705007206611) (lf 963886879764824148) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664330421) (lf 7674584201973245181964) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954862087049461892) (lf 783715955561054232) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407855638) (lf 7896161305839299887120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321749) (lf 9298239971626505338924) (lf 6510321749) (lf 6510321749)) (node (lf 16846250203) (lf 115458653700116) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127537679366701088780) (lf 98967589584931) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 827477) (lf 1116991673835913240) (lf 827477) (lf 827477)) (node (lf 7852597349) (lf 1117024661063794800) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 11945787440) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3326235) (lf 14764703792) (lf 1335429)) (node (lf 1269911) (lf 819750800632234030) (lf 1269911) (lf 1269911)) (node (lf 1908935) (lf 8855446045267516456984) (lf 1908935) (lf 1908935)) (node (lf 16040911047) (lf 9298239990318203011150) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 3359055) (lf 2885787659) (lf 2885787659)) (node (lf 128105521160359) (lf 1117009268907638868) (lf 128105521160359) (lf 128105521160359)) (node (lf 132506252353743) (lf 963864889532268588) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419314385) (lf 1044956066809110620) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 88520417976457) (lf 3359103) (lf 88520417976457) (lf 88520417976457)) (node (lf 62125695688749) (lf 810742500590714896) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101255893) (lf 7822203208151649861676) (lf 15101255893) (lf 15101255893)) (node (lf 16577781975) (lf 7748542315054057996300) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759301653) (lf 95668450738204) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107875993) (lf 1008889885857382424) (lf 101717107875993) (lf 101717107875993)) (node (lf 1826911) (lf 7896161322331974303790) (lf 1826911) (lf 1826911)) (node (lf 1056887) (lf 108862657576996) (lf 1056887) (lf 1056887)))) (node (node (node (lf 73733) (lf 3162407) (lf 111063023042616) (lf 73733)) (node (lf 1843361) (lf 107214867431482) (lf 1843361) (lf 1843361)) (node (lf 12175328519692063694858) (lf 98967589584924) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 15638257833) (lf 9298167937122211463254) (lf 15638257833) (lf 15638257833))) (node (node (lf 24740957921293) (lf 3359067) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816082665643) (lf 1117015865977405536) (lf 102816082665643) (lf 102816082665643)) (node (lf 12470512453668972429395) (lf 100067639099446) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16443662547) (lf 90169080578056) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 107213659176976) (lf 10134659219) (lf 10134659219)) (node (lf 102816619585683) (lf 8855220860888101011472) (lf 102816619585683) (lf 102816619585683)) (node (lf 1794139) (lf 7600878308063751618604) (lf 1794139) (lf 1794139)) (node (lf 136905775554745) (lf 9002776801278559600660) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416393365) (lf 131952334995484) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550665754) (lf 1134999475275661336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248821469) (lf 1116992775226589238) (lf 17248821469) (lf 17248821469)) (node (lf 2056439) (lf 936839987327270950) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1543577607) (lf 3227955) (lf 7748569368537659473990) (lf 1543577607)) (node (lf 125905692598437) (lf 927848737836482614) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535523139655) (lf 113261777895452) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250187) (lf 801722103908155412) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301739535) (lf 3342691) (lf 5301739535) (lf 5301739535)) (node (lf 33538393350187) (lf 7822104113566684741648) (lf 33538393350187) (lf 33538393350187)) (node (lf 1744981) (lf 1116992774421282870) (lf 1744981) (lf 1744981)) (node (lf 136905641320629) (lf 114358336749576) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10182981044251920580612) (lf 1008895936393117712) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 134702591025317) (lf 8855256889685120040976) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224371956933029609626) (lf 9150539918246993887276) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 909808493555843092) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111115) (lf 116561320149076) (lf 14698111115) (lf 14698111115)) (node (lf 1423205656064000028) (lf 7600842268271616311320) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 1925351) (lf 1117009267901005908) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 11408900138) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13745036271623) (lf 3178821) (lf 9003002010946742485066) (lf 13745036271623)) (node (lf 96218610196615) (lf 1135009371618508858) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092566125265038) (lf 1008923970718318620) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 12348809272) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187857) (lf 3342709) (lf 1187857) (lf 1187857)) (node (lf 11611177100) (lf 1080943082922541072) (lf 11611177100) (lf 11611177100)) (node (lf 14832803989) (lf 1117009267095699540) (lf 14832803989) (lf 14832803989)) (node (lf 9298276040563618382004) (lf 765688905688498188) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1677910023) (lf 878301993096364056) (lf 1677910023) (lf 1677910023)) (node (lf 135802102669479) (lf 8043744265628499492880) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321693) (lf 927840490962403374) (lf 6510321693) (lf 6510321693)) (node (lf 68727732084797) (lf 127553281785876) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 85837127663781805736230924) (lf 878301994438541356) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 56630687948871) (lf 7822257240352062128152) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564517) (lf 8855392018564662329398) (lf 7852564517) (lf 7852564517)) (node (lf 3178761) (lf 1044936275599491120) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 11945869362) (lf 1335431)) (node (lf 999887088542466190) (lf 927848737299611694) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1712265) (lf 12080971804) (lf 1712265) (lf 1712265)) (node (lf 15503777959) (lf 8855401042256591503444) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3490127) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160329) (lf 1008923975214694486) (lf 128105521160329) (lf 128105521160329)) (node (lf 15101206673) (lf 1116987276863143980) (lf 15101206673) (lf 15101206673)) (node (lf 140753663541456) (lf 16375513183) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 936836693155233932) (lf 3473791) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 11216124826914795126800) (lf 7822194185559232315408) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1843415) (lf 9297942734051098345516) (lf 1843415) (lf 1843415)) (node (lf 2039929) (lf 114358605185036) (lf 2039929) (lf 2039929))) (node (node (lf 10330428900450345598996) (lf 13087703068) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 136901614280873) (lf 774711505085366296) (lf 136901614280873) (lf 136901614280873)) (node (lf 778319) (lf 9298113871936450363438) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 9002947946860493013028) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2483200005) (lf 3309863) (lf 127555697705016) (lf 2483200005)) (node (lf 417827) (lf 119858848358490) (lf 417827) (lf 417827)) (node (lf 981897982089117834) (lf 1116987273641295900) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15638241449) (lf 9298240000213807661152) (lf 15638241449) (lf 15638241449))) (node (node (lf 95117487743115) (lf 3318163) (lf 95117487743115) (lf 95117487743115)) (node (lf 129205167038635) (lf 1135039058432458864) (lf 129205167038635) (lf 129205167038635)) (node (lf 12470512453668972421138) (lf 117659825143894) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16846315731) (lf 828737101985349640) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013723795) (lf 878297594512916496) (lf 12013723795) (lf 12013723795)) (node (lf 6863008549520194945170) (lf 837768496401563664) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825608357357961242) (lf 9150404810258172526636) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283577) (lf 990873288056373268) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1269787) (lf 138551552344092) (lf 1269787) (lf 1269787)) (node (lf 138001260044443) (lf 6862963498122637312024) (lf 138001260044443) (lf 138001260044443)) (node (lf 9445746397716005126304) (lf 963872586918969402) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1153058960071049438) (lf 990883183661121574) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 9003002008747719229510) (lf 4765048839)) (node (lf 99517413499013) (lf 1008913531129298998) (lf 99517413499013) (lf 99517413499013)) (node (lf 43435743043599) (lf 131953475846172) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 1044916484390510612) (lf 1957999) (lf 1957999))) (node (node (lf 5301723143) (lf 3309929) (lf 5301723143) (lf 5301723143)) (node (lf 33538124898317) (lf 8855121781696298680336) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327135158293) (lf 981886984623177786) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028069) (lf 134149546344456) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 117110136283283) (lf 1134996725959720976) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098979476296319140) (lf 8264979093723850162192) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510321755) (lf 9150548925446248644652) (lf 6510321755) (lf 6510321755)) (node (lf 8255266875) (lf 108861583835156) (lf 8255266875) (lf 8255266875))) (node (node (lf 33537051025429) (lf 123156577935456) (lf 33537051025429) (lf 33537051025429)) (node (lf 1507488) (lf 819754098428919832) (lf 1507488) (lf 1507488)) (node (lf 1990891) (lf 1135024765922148438) (lf 1990891) (lf 1990891)) (node (lf 2105569) (lf 990885382684377130) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1188963496839159814) (lf 3342661) (lf 9002956978249003581520) (lf 1188963496839159814)) (node (lf 100617059360903) (lf 981897981551394894) (lf 100617059360903) (lf 100617059360903)) (node (lf 7583965263) (lf 1008926169741606940) (lf 7583965263) (lf 7583965263)) (node (lf 16040714415) (lf 1044943972181205062) (lf 16040714415) (lf 16040714415))) (node (node (lf 26939175854089) (lf 3424633) (lf 26939175854089) (lf 26939175854089)) (node (lf 91276186993368266130636814) (lf 98967321968656) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1761367) (lf 1117010366607327318) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 76969840869388) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 963877532842246168) (lf 5838921751) (lf 5838921751)) (node (lf 828762948696850582) (lf 8855446040869469945872) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725718556701) (lf 1080962878293278766) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658288700) (lf 765702100633337892) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778273) (lf 963877534184423468) (lf 778273) (lf 778273)) (node (lf 1468220762757849094) (lf 8855364980474223640600) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16443547813) (lf 8855392020763685584954) (lf 16443547813) (lf 16443547813)) (node (lf 3375377) (lf 127550328635440) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 155653) (lf 3522835) (lf 990902974870536240) (lf 155653)) (node (lf 778263) (lf 1080958479508570156) (lf 778263) (lf 778263)) (node (lf 13893165191) (lf 9298113859841822457880) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 8043744299713359953998) (lf 7047274535) (lf 7047274535))) (node (node (lf 11342520453) (lf 3342663) (lf 9003002015344788996178) (lf 11342520453)) (node (lf 8486285992611741450374) (lf 1135020368882270286) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7584096337) (lf 1117024657037197340) (lf 7584096337) (lf 7584096337)) (node (lf 62129454063665) (lf 13556768842) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 82209907356971112272592904) (lf 3219847) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 131403384971431) (lf 963862688898400272) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038389123694614) (lf 1135030262674980960) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986667575) (lf 97865930522636) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 1116999920173121560) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 92369177509912) (lf 1515577) (lf 1515577)) (node (lf 139103322218709) (lf 8855256906177794457646) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153060609606975708) (lf 1044925280483147812) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1335443) (lf 3522847) (lf 9002956961756329164850) (lf 1335443)) (node (lf 2214797329) (lf 1080971124630487086) (lf 2214797329) (lf 2214797329)) (node (lf 6107553867) (lf 117659019165724) (lf 6107553867) (lf 6107553867)) (node (lf 1621357445551800420) (lf 9298239993616737894484) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13624270987) (lf 3293523) (lf 13624270987) (lf 13624270987)) (node (lf 1044936279962452104) (lf 1008926176385433690) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 50033618231379) (lf 927837192024866862) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679219) (lf 76974940848136) (lf 7852679219) (lf 7852679219))) (node (node (lf 1812111379) (lf 117660831105059) (lf 1812111379) (lf 1812111379)) (node (lf 11289920815357025861650) (lf 9150359758868735950864) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1843413) (lf 963869287847215148) (lf 1843413) (lf 1843413)) (node (lf 13872528070710259515496) (lf 127552744914956) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10268893333) (lf 113262784528412) (lf 10268893333) (lf 10268893333)) (node (lf 9150418326558640242840) (lf 927833892416241688) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1843297) (lf 837769598329110582) (lf 1843297) (lf 1843297)) (node (lf 909407) (lf 9003001990056021557284) (lf 909407) (lf 909407)))) (node (node (node (lf 11074084997) (lf 3391789) (lf 14093533244) (lf 11074084997)) (node (lf 1351717) (lf 131953476264048) (lf 1351717) (lf 1351717)) (node (lf 761931) (lf 927837185984806940) (lf 761931) (lf 761931)) (node (lf 9150666052579048063144) (lf 936823495659749384) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 94567664820362) (lf 3490145) (lf 94567664820362) (lf 94567664820362)) (node (lf 6862972516324592599178) (lf 756688309945827344) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 133605361377491) (lf 138550546071676) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867123) (lf 97865662087176) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7748434236364146507923) (lf 837748699420712976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 1008905282241953808) (lf 101716973740197) (lf 101716973740197)) (node (lf 138003542139083) (lf 9297996777246626889772) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018041) (lf 97866467393556) (lf 17249018041) (lf 17249018041))) (node (node (lf 3959644179) (lf 107214062026798) (lf 3959644179) (lf 3959644179)) (node (lf 1126002723126591642) (lf 8264916047727113371672) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 942187) (lf 1135009372759359546) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 8560226090190170095654) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 114362765934666) (lf 11208351879)) (node (lf 8412526037914533249156) (lf 927848738104918074) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912858300559) (lf 963883575726948380) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449960527) (lf 11409285162) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892722831) (lf 3482023) (lf 13892722831) (lf 13892722831)) (node (lf 11068262641749675245580) (lf 783705503086903312) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14832804051) (lf 1008919577503727694) (lf 14832804051) (lf 14832804051)) (node (lf 136905641074869) (lf 6272631652368769122316) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 954846693886673028) (lf 107213659242520) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772796967) (lf 8265069165716397735952) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369947) (lf 9150593961442522431532) (lf 8389369947) (lf 8389369947)) (node (lf 16980598971) (lf 114359142055956) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569877) (lf 136352529449080) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630403) (lf 981883685014552600) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 1080987067951743072) (lf 1597603) (lf 1597603)) (node (lf 3260675) (lf 127554758180906) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1106053) (lf 3375385) (lf 990907372917112880) (lf 1106053)) (node (lf 1319063) (lf 98967723819043) (lf 1319063) (lf 1319063)) (node (lf 1712327) (lf 9150548914451132366872) (lf 1712327) (lf 1712327)) (node (lf 16040927463) (lf 8265123242996786741326) (lf 16040927463) (lf 16040927463))) (node (node (lf 6198790635083801870468) (lf 3293515) (lf 134155183489116) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 1008922875703066708) (lf 92919941079177) (lf 92919941079177)) (node (lf 15101206735) (lf 837764099965665324) (lf 15101206735) (lf 15101206735)) (node (lf 111225898279995991730552880) (lf 13959422032) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429036952849055752) (lf 3441021) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 130853629149326) (lf 1116985076229275664) (lf 130853629149326) (lf 130853629149326)) (node (lf 16577650887) (lf 810743601981407276) (lf 16577650887) (lf 16577650887)) (node (lf 16712130743) (lf 936825693676208140) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026202252887867526) (lf 13087604764) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639145) (lf 954846689523630104) (lf 12416639145) (lf 12416639145)) (node (lf 138553499295962) (lf 7822347324439237607470) (lf 138553499295962) (lf 138553499295962)) (node (lf 139105000128732) (lf 101166076067876) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 872488965) (lf 3260709) (lf 134152364916786) (lf 872488965)) (node (lf 1319065) (lf 1135014320159031342) (lf 1319065) (lf 1319065)) (node (lf 58829979639883) (lf 136350717116444) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803303) (lf 9298140915524447191126) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1155085) (lf 3359063) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 1135026965952036954) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 63228026216531) (lf 1080959579355742254) (lf 63228026216531) (lf 63228026216531)) (node (lf 111830139851395719213236274) (lf 81372987424776) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5570256915) (lf 107212047613968) (lf 5570256915) (lf 5570256915)) (node (lf 102816485367955) (lf 6862972500923845558288) (lf 102816485367955) (lf 102816485367955)) (node (lf 1843353) (lf 1116991675178090540) (lf 1843353) (lf 1843353)) (node (lf 13872528070710125199416) (lf 90169885884436) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10805780629) (lf 123151745048604) (lf 10805780629) (lf 10805780629)) (node (lf 67623924949035) (lf 1008898685709058072) (lf 67623924949035) (lf 67623924949035)) (node (lf 106390194929471084095471648) (lf 981884786405228598) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105591) (lf 93469628776486) (lf 2105591) (lf 2105591)))) (node (node (node (lf 738671712145571973) (lf 3244337) (lf 16375513148) (lf 738671712145571973)) (node (lf 1315106069256880132) (lf 138550546030716) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 761869) (lf 1116988373152940060) (lf 761869) (lf 761869)) (node (lf 7181262891) (lf 909804096918732812) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140973579) (lf 3195235) (lf 1140973579) (lf 1140973579)) (node (lf 8633913991695749628042) (lf 6715299469142098378768) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929188018558074372242) (lf 963870387090407478) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936101522781798484) (lf 108860778528776) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 15944596496389) (lf 954870333050617872) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702322573477) (lf 6863008529720864587792) (lf 134702322573477) (lf 134702322573477)) (node (lf 9224371956933029675210) (lf 9150512896649229615148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615731) (lf 8560117993903508357140) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550627475) (lf 107214598897718) (lf 12550627475) (lf 12550627475)) (node (lf 68723570745373) (lf 810743600639229976) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990885) (lf 1135020367875637326) (lf 1990885) (lf 1990885)) (node (lf 17249050865) (lf 127554489745446) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13356032135) (lf 3326269) (lf 9002956974950468698186) (lf 13356032135)) (node (lf 10847144907794593103878) (lf 1008913531397734458) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8781650092566125297862) (lf 1080980466318344220) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194343) (lf 11945893938) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706439) (lf 3178869) (lf 13892706439) (lf 13892706439)) (node (lf 95119165653132) (lf 954842291477118992) (lf 95119165653132) (lf 95119165653132)) (node (lf 121510330785941) (lf 981901278274338900) (lf 121510330785941) (lf 121510330785941)) (node (lf 134705544077493) (lf 90169349013516) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954862087250813060) (lf 878297595049787416) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93696104730989123407757334) (lf 8265096187314162008080) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057749) (lf 9298276000423524368428) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250171) (lf 9002956945263654748180) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280084) (lf 98967590559788) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 696325) (lf 1135006072345427992) (lf 696325) (lf 696325)) (node (lf 860261) (lf 1135039059573309552) (lf 860261) (lf 860261)) (node (lf 3326211) (lf 101159096746032) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 1098999263142838320) (lf 1597573)) (node (lf 1269903) (lf 878301994572759086) (lf 1269903) (lf 1269903)) (node (lf 1630345) (lf 9298239960631389061144) (lf 1630345) (lf 1630345)) (node (lf 16040911015) (lf 9298276019115222040654) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885804043) (lf 3408207) (lf 2885804043) (lf 2885804043)) (node (lf 101716168319113) (lf 1135023667417153620) (lf 101716168319113) (lf 101716168319113)) (node (lf 123709085573265) (lf 981879288041783340) (lf 123709085573265) (lf 123709085573265)) (node (lf 1153054011731804368) (lf 14764703807) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 114908697043081) (lf 3383707) (lf 114908697043081) (lf 114908697043081)) (node (lf 62125695688721) (lf 6715389541134645952528) (lf 62125695688721) (lf 62125695688721)) (node (lf 1761493) (lf 8264925065921484406828) (lf 1761493) (lf 1761493)) (node (lf 16577781943) (lf 8117477196528920117260) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619751945) (lf 107214061027356) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416622761) (lf 1080947480969052184) (lf 12416622761) (lf 12416622761)) (node (lf 794719) (lf 8265096203806836424750) (lf 794719) (lf 794719)) (node (lf 1056879) (lf 111061680865316) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 114361557975096) (lf 1409392645)) (node (lf 303139) (lf 113262785364046) (lf 303139) (lf 303139)) (node (lf 129207314800843) (lf 819749693805658140) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803301) (lf 9150593986731289870426) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1946296333) (lf 3391835) (lf 1946296333) (lf 1946296333)) (node (lf 96218878664843) (lf 1135030262339436640) (lf 96218878664843) (lf 96218878664843)) (node (lf 12470404365078758055954) (lf 102266662355002) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16443662515) (lf 91268592222216) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403094675) (lf 774708755769425936) (lf 10403094675) (lf 10403094675)) (node (lf 133603213631667) (lf 9150368766067990708240) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278171) (lf 7896026213243641315372) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130793) (lf 891794094777827348) (lf 16712130793) (lf 16712130793))) (node (node (lf 10805780617) (lf 131954482479132) (lf 10805780617) (lf 10805780617)) (node (lf 94905178124558541550600218) (lf 6420241640352802766872) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101304993) (lf 1135007173736103990) (lf 15101304993) (lf 15101304993)) (node (lf 2056431) (lf 11140464678) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2617319431) (lf 3277107) (lf 114362497499206) (lf 2617319431)) (node (lf 99517145063557) (lf 954870335600754742) (lf 99517145063557) (lf 99517145063557)) (node (lf 61028331806791) (lf 116560312827932) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846250155) (lf 81368088805396) (lf 16846250155) (lf 16846250155))) (node (node (lf 3154239499) (lf 3178857) (lf 3154239499) (lf 3154239499)) (node (lf 26941055131661) (lf 7895891089861657165840) (lf 26941055131661) (lf 26941055131661)) (node (lf 6241820755) (lf 1135007172930797622) (lf 6241820755) (lf 6241820755)) (node (lf 139104664576213) (lf 8117513223126915891208) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10182981046450943836164) (lf 1008913528579162128) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 134702591025301) (lf 9297978747454954586128) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956382669815962) (lf 9298113870836938735660) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255332443) (lf 945837291111677972) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698373275) (lf 117660831776854) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 7822203197156533583896) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 1135023666410520660) (lf 1990887) (lf 1990887)) (node (lf 2105593) (lf 97867943788586) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13745036271621) (lf 3195205) (lf 127556905664586) (lf 13745036271621)) (node (lf 127005338443943) (lf 1135014320964337722) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092016033906830) (lf 1080981565829988380) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 120952655151164) (lf 16040943791) (lf 16040943791))) (node (node (lf 9346855575561) (lf 3252619) (lf 9346855575561) (lf 9346855575561)) (node (lf 1433647) (lf 1134986279256293392) (lf 1433647) (lf 1433647)) (node (lf 16443416725) (lf 1135023665605214292) (lf 16443416725) (lf 16443416725)) (node (lf 9150688575524852891828) (lf 6789167508031340363788) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3691192343) (lf 878304192119652376) (lf 3691192343) (lf 3691192343)) (node (lf 100617327796375) (lf 8265105194513416765456) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 954862088726675502) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558077) (lf 134150351650836) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 270363) (lf 878304193461829676) (lf 270363) (lf 270363)) (node (lf 47834057990151) (lf 8855274908481676066840) (lf 47834057990151) (lf 47834057990151)) (node (lf 827429) (lf 8265123229802647207990) (lf 827429) (lf 827429)) (node (lf 3211529) (lf 12348489776) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 108863597101106) (lf 1597575)) (node (lf 1318945) (lf 954870335063883822) (lf 1318945) (lf 1318945)) (node (lf 15638077577) (lf 100066832859164) (lf 15638077577) (lf 15638077577)) (node (lf 9076870068535266164902) (lf 8265123246295321624660) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403029131) (lf 3539279) (lf 10403029131) (lf 10403029131)) (node (lf 828755251310133384) (lf 1008923977362178134) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16174948497) (lf 1135001675372658732) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011731804368) (lf 5460866824533992112136) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 936836693155233928) (lf 3506559) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1369155862660481040) (lf 7895981161854204739600) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 16711950551) (lf 819754099771097132) (lf 16711950551) (lf 16711950551)) (node (lf 66528440393833) (lf 9002947933666353479692) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10330428896601853558792) (lf 100066497314844) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416524441) (lf 783718704340123672) (lf 12416524441) (lf 12416524441)) (node (lf 1843423) (lf 8855446057362144362542) (lf 1843423) (lf 1843423)) (node (lf 1007727) (lf 8117513238520078680100) (lf 1007727) (lf 1007727)))) (node (node (node (lf 172037) (lf 3326247) (lf 134152767569976) (lf 172037)) (node (lf 1351843) (lf 119859855130714) (lf 1351843) (lf 1351843)) (node (lf 1053955576127045770) (lf 1135001672419213340) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712081641) (lf 9298276037806919712880) (lf 16712081641) (lf 16712081641))) (node (node (lf 95117487743109) (lf 3375457) (lf 95117487743109) (lf 95117487743109)) (node (lf 102816082649227) (lf 1135039060579942512) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410953392339) (lf 119858848399450) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315699) (lf 74770817613832) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161207443) (lf 98965710462992) (lf 14161207443) (lf 14161207443)) (node (lf 8929061901273753084066) (lf 927840488949137424) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825608357357895706) (lf 9297978762848117375020) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712114409) (lf 1044916484390125588) (lf 16712114409) (lf 16712114409))) (node (node (lf 1946378259) (lf 94569274638371) (lf 1946378259) (lf 1946378259)) (node (lf 102816283967642) (lf 7600833261072361553944) (lf 102816283967642) (lf 102816283967642)) (node (lf 843877) (lf 981886985428484154) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 11140562982) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9597689991) (lf 3408183) (lf 127556637229126) (lf 9597689991)) (node (lf 125906229502117) (lf 1080971125167358006) (lf 125906229502117) (lf 125906229502117)) (node (lf 100949364644900102929465358) (lf 136351522422812) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211051) (lf 9932890132) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301985295) (lf 3342697) (lf 5301985295) (lf 5301985295)) (node (lf 33538393350181) (lf 9150269686876188377104) (lf 33538393350181) (lf 33538393350181)) (node (lf 7852499029) (lf 1008908582387449914) (lf 7852499029) (lf 7852499029)) (node (lf 139104933028053) (lf 666609713886167052) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 99516071190661) (lf 1135014318145765392) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098979476296319124) (lf 8855274904083629555728) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057755) (lf 9298122878036193493036) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 7674755343157132083220) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537051025421) (lf 123158389915744) (lf 33537051025421) (lf 33537051025421)) (node (lf 2097336) (lf 837768496938434584) (lf 2097336) (lf 2097336)) (node (lf 1925315) (lf 1008926175378800730) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 11408998442) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1188963496839159812) (lf 3162439) (lf 120960238452816) (lf 1188963496839159812)) (node (lf 127005875364007) (lf 1008919572671741987) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465169) (lf 1135026961187029020) (lf 5436465169) (lf 5436465169)) (node (lf 8855513644349823500462) (lf 13288333382) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 26939175837705) (lf 3449251) (lf 26939175837705) (lf 26939175837705)) (node (lf 91277957943850287122169870) (lf 819747500822282256) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 65426781003847) (lf 1008926174573494362) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147479) (lf 936825693676109836) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893331) (lf 981891931351760920) (lf 10268893331) (lf 10268893331)) (node (lf 1107986675685277862) (lf 9150593946049359642640) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8389369885) (lf 1116991675312308270) (lf 8389369885) (lf 8389369885)) (node (lf 14020102025499227422780) (lf 93469494558756) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 221207) (lf 981891932693938220) (lf 221207) (lf 221207)) (node (lf 1468229558850871302) (lf 8043735262827291246616) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 134155989721252) (lf 8265105217603160948794) (lf 134155989721252) (lf 134155989721252)) (node (lf 3440913) (lf 491568) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 155655) (lf 3178773) (lf 13556596784) (lf 155655)) (node (lf 778255) (lf 1080971124496269356) (lf 778255) (lf 778255)) (node (lf 15503909063) (lf 8043744270026546003992) (lf 15503909063) (lf 15503909063)) (node (lf 7449927751) (lf 8265105228598277226574) (lf 7449927751) (lf 7449927751))) (node (node (lf 10268844169) (lf 3162443) (lf 127557442535506) (lf 10268844169)) (node (lf 8486322021408760414342) (lf 963886879429279828) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6510223377) (lf 783720904437121068) (lf 6510223377) (lf 6510223377)) (node (lf 13577380161132323209296) (lf 990906273606893648) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 82209907429028706310520840) (lf 3375485) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 131403384971407) (lf 981877087407915024) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134471) (lf 1117024660258488432) (lf 14430134471) (lf 14430134471)) (node (lf 16712130803) (lf 828739301277106188) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 1134996726496591896) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136281) (lf 774702701744455704) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135030266232520916) (lf 7822257252446690033710) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 140754468946164) (lf 11006246948) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 1597587) (lf 3178789) (lf 120958225186866) (lf 1597587)) (node (lf 6509830169) (lf 1116988376039227438) (lf 6509830169) (lf 6509830169)) (node (lf 7181295691) (lf 119858042454044) (lf 7181295691) (lf 7181295691)) (node (lf 1621361843598311524) (lf 8265123247394833252438) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 11476885643) (lf 3342675) (lf 11476885643) (lf 11476885643)) (node (lf 1400875) (lf 1080983770423492698) (lf 1400875) (lf 1400875)) (node (lf 63228026200147) (lf 954858789789138990) (lf 63228026200147) (lf 63228026200147)) (node (lf 7986896979) (lf 666607514862911496) (lf 7986896979) (lf 7986896979))) (node (node (lf 3422724115) (lf 138551552344099) (lf 3422724115) (lf 3422724115)) (node (lf 102816619602099) (lf 9297933711458680799248) (lf 102816619602099) (lf 102816619602099)) (node (lf 2040021) (lf 981883686356729900) (lf 2040021) (lf 2040021)) (node (lf 13872528070710259515448) (lf 134149814779916) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268893321) (lf 116561319460892) (lf 10268893321) (lf 10268893321)) (node (lf 1531963) (lf 954855490180513816) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695248) (lf 927841590876684342) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 909375) (lf 127554355527716) (lf 909375) (lf 909375)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 1044956066809086012) (lf 10000375941)) (node (lf 1315075282931302404) (lf 131954483036272) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 614413) (lf 954858784151683100) (lf 614413) (lf 614413)) (node (lf 1925227) (lf 1044909887320743944) (lf 1925227) (lf 1925227))) (node (node (lf 94567463469188) (lf 3514795) (lf 94567463469188) (lf 94567463469188)) (node (lf 8633913991695816810658) (lf 6346364587667236257808) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 120410953375891) (lf 837769597523804214) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867109) (lf 828737102253850632) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1220629) (lf 837759150552727568) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 1080962876280012816) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510733373595) (lf 7822347323339725979692) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712016057) (lf 9002812830075578630164) (lf 16712016057) (lf 16712016057))) (node (node (lf 3959644171) (lf 12080971811) (lf 3959644171) (lf 3959644171)) (node (lf 33539064438813) (lf 8855211858086892765208) (lf 33539064438813) (lf 33539064438813)) (node (lf 13060808272824844976162) (lf 1008919578309034062) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 8658034785) (lf 114360350015526) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 9002947967751213940810) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 954870335869190202) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 131405532717255) (lf 1008919572671741980) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449960495) (lf 778288) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745222795) (lf 3506545) (lf 11745222795) (lf 11745222795)) (node (lf 95119232770189) (lf 98965710405648) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443416787) (lf 1080977171541786702) (lf 16443416787) (lf 16443416787)) (node (lf 139104664461525) (lf 738667307924226060) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954862087250813074) (lf 774708756306296856) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93694038668630720082395158) (lf 8855364976076177129488) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241869853) (lf 9298167914032467279916) (lf 6241869853) (lf 6241869853)) (node (lf 16846315739) (lf 9002947938064399990804) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569869) (lf 138551552704636) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663171) (lf 1008905282778824728) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1117015864970772576) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 134151828045866) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 14093533232) (lf 1138821)) (node (lf 1319055) (lf 98967724777518) (lf 1319055) (lf 1319055)) (node (lf 15638077639) (lf 9298122867041077215256) (lf 15638077639) (lf 15638077639)) (node (lf 16577798375) (lf 8855446074954330406990) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3342667) (lf 134155988795496) (lf 1138699)) (node (lf 128104447402149) (lf 1008922877850550356) (lf 128104447402149) (lf 128104447402149)) (node (lf 16174948559) (lf 927836092513239084) (lf 16174948559) (lf 16174948559)) (node (lf 13577380161131920359472) (lf 1044950569250971730) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 79724190736521) (lf 3506557) (lf 79724190736521) (lf 79724190736521)) (node (lf 130853629116558) (lf 1134999474738790416) (lf 130853629116558) (lf 130853629116558)) (node (lf 135804116164807) (lf 6715398563727063498796) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 9395732492) (lf 16577880279) (lf 16577880279))) (node (node (lf 1253401) (lf 94568939094044) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 963853888912588824) (lf 12416639129) (lf 12416639129)) (node (lf 138553297944788) (lf 8265069182209072152622) (lf 138553297944788) (lf 138553297944788)) (node (lf 140754468896988) (lf 11006345252) (lf 140754468896988) (lf 140754468896988)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 12348522552) (lf 1409359877)) (node (lf 1319057) (lf 107214598996022) (lf 1319057) (lf 1319057)) (node (lf 50033081278475) (lf 138549740404764) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175145191) (lf 8855446079352376918102) (lf 16175145191) (lf 16175145191))) (node (node (lf 1140957195) (lf 3408215) (lf 1140957195) (lf 1140957195)) (node (lf 90068884532266470469812234) (lf 1080987066810892384) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033618214931) (lf 1116988376374771758) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577896691) (lf 738665108900970504) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570453523) (lf 92368640696336) (lf 5570453523) (lf 5570453523)) (node (lf 133603213615283) (lf 7822203192758487072784) (lf 133603213615283) (lf 133603213615283)) (node (lf 2039961) (lf 1135006073687605292) (lf 2039961) (lf 2039961)) (node (lf 136905775554793) (lf 91269397528596) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 101715094446217) (lf 123156241842204) (lf 101715094446217) (lf 101715094446217)) (node (lf 67623924949019) (lf 1080956279747117080) (lf 67623924949019) (lf 67623924949019)) (node (lf 12987084341976450596896) (lf 1008906384169500726) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105583) (lf 91263492030502) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1105927) (lf 3309873) (lf 7674755370644922777670) (lf 1105927)) (node (lf 99517413531813) (lf 138551552802940) (lf 99517413531813) (lf 99517413531813)) (node (lf 1495245659191197708) (lf 100067638165532) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 16040943819) (lf 9396019212) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973575) (lf 3260771) (lf 1140973575) (lf 1140973575)) (node (lf 1417261) (lf 6862873421732043227152) (lf 1417261) (lf 1417261)) (node (lf 8929206032956583854226) (lf 1008906383364194358) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028083) (lf 8117477194329896861704) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 46731190542357) (lf 963877532305375248) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573461) (lf 7896026197850478526480) (lf 134702322573461) (lf 134702322573461)) (node (lf 8191345281055680184474) (lf 8265096202707324796972) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615723) (lf 9002839851673342902292) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698111123) (lf 107214867333178) (lf 14698111123) (lf 14698111123)) (node (lf 1423171021246398492) (lf 6715398552731947221016) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 1876163) (lf 1008922876843917396) (lf 1876163) (lf 1876163)) (node (lf 17249050849) (lf 828755793683021866) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 8560280153176907939914) (lf 7305658333200028598407)) (node (lf 10847144912192639614982) (lf 1080971125435793466) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8191291231262545068174) (lf 1135023662652096540) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194319) (lf 11946156082) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892968591) (lf 3277173) (lf 13892968591) (lf 13892968591)) (node (lf 11611226252) (lf 963849490866077712) (lf 11611226252) (lf 11611226252)) (node (lf 134704470319253) (lf 1008922876038611028) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298276040563618513108) (lf 747674507984289804) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1237015) (lf 98966986489880) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 8855391997673941401616) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555767837) (lf 819754099905314862) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846119099) (lf 120956211920916) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280076) (lf 107214464712748) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 178127595274244) (lf 7822239225953552613400) (lf 178127595274244) (lf 178127595274244)) (node (lf 7047258149) (lf 1135043457619820664) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 891813885987192880) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 15570108464) (lf 1138823)) (node (lf 1826971) (lf 837765199141748782) (lf 1826971) (lf 1826971)) (node (lf 15637995657) (lf 94569274638364) (lf 15637995657) (lf 15637995657)) (node (lf 16577781959) (lf 8043744303011894837332) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033385995) (lf 3440975) (lf 5033385995) (lf 5033385995)) (node (lf 128105521160357) (lf 981902377450422358) (lf 128105521160357) (lf 128105521160357)) (node (lf 132505178595473) (lf 1008900885806055468) (lf 132505178595473) (lf 132505178595473)) (node (lf 140753663541480) (lf 14764728412) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 114909770817677) (lf 3408255) (lf 114909770817677) (lf 114909770817677)) (node (lf 62125695672337) (lf 6862963493724590800912) (lf 62125695672337) (lf 62125695672337)) (node (lf 16711868629) (lf 8855220876281263800364) (lf 16711868629) (lf 16711868629)) (node (lf 16577650871) (lf 111060070252556) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759285257) (lf 12079882268) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416622745) (lf 1116976278524887064) (lf 12416622745) (lf 12416622745)) (node (lf 778331) (lf 8855392014166615818286) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 8117504231320823922724) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2483134469) (lf 3227943) (lf 9002956965054864048184) (lf 2483134469)) (node (lf 319523) (lf 116561320247380) (lf 319523) (lf 319523)) (node (lf 120410416439435) (lf 1008900880973791260) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175145189) (lf 9298167939321234718810) (lf 16175145189) (lf 16175145189))) (node (node (lf 3020038157) (lf 3440987) (lf 3020038157) (lf 3020038157)) (node (lf 129204361732267) (lf 1135030264486920288) (lf 129204361732267) (lf 129204361732267)) (node (lf 12470512451469814947858) (lf 113261778632782) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16577880275) (lf 8117333079141820743688) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 878296495001272336) (lf 12013707411) (lf 12013707411)) (node (lf 133602945163411) (lf 9297942718657935556624) (lf 133602945163411) (lf 133602945163411)) (node (lf 67626072629275) (lf 8264961094718503436332) (lf 67626072629275) (lf 67626072629275)) (node (lf 141303956283625) (lf 936830091722620948) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12416393353) (lf 136350381572124) (lf 12416393353) (lf 12416393353)) (node (lf 94905178124557991190806554) (lf 810742501127585816) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 141302345474257) (lf 927843789899939898) (lf 141302345474257) (lf 141302345474257)) (node (lf 2023663) (lf 97867675353126) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4764803079) (lf 3309875) (lf 9002947965552190685254) (lf 4764803079)) (node (lf 125906229469349) (lf 963877534855512118) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535523106831) (lf 119858847760412) (lf 44535523106831) (lf 44535523106831)) (node (lf 15772246187) (lf 909808494965243924) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301723147) (lf 3211625) (lf 5301723147) (lf 5301723147)) (node (lf 33538124898341) (lf 8043465042451602014224) (lf 33538124898341) (lf 33538124898341)) (node (lf 7852433491) (lf 954865386858905658) (lf 7852433491) (lf 7852433491)) (node (lf 139104664576181) (lf 120955406614536) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10182981046451145187332) (lf 1080971122617221136) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 134702322458773) (lf 7600896307069098344464) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 8265105209906579554348) (lf 1810525) (lf 1810525)) (node (lf 8255332411) (lf 990873288056471572) (lf 8255332411) (lf 8255332411))) (node (node (lf 981886983751221386) (lf 119859855032410) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 516151) (lf 8264925054926368129048) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 981902378591273046) (lf 1892547) (lf 1892547)) (node (lf 17248952545) (lf 828755793951522858) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1188959098322862084) (lf 3260741) (lf 134153975529546) (lf 1188959098322862084)) (node (lf 100616656707719) (lf 954876383787122766) (lf 100616656707719) (lf 100616656707719)) (node (lf 1712209) (lf 1117010363385823260) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 516156) (lf 16040911055) (lf 16040911055))) (node (node (lf 26939175854093) (lf 3375481) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189349415) (lf 774711504548495376) (lf 26941189349415) (lf 26941189349415)) (node (lf 134705007206549) (lf 1008923975550238806) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298262528114529304756) (lf 765688906493804556) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5838675991) (lf 927848735823216664) (lf 5838675991) (lf 5838675991)) (node (lf 135801968418983) (lf 8265123208911926280208) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369941) (lf 981883686490947630) (lf 8389369941) (lf 8389369941)) (node (lf 68727329235005) (lf 747687702123823140) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270359) (lf 927848737165393964) (lf 270359) (lf 270359)) (node (lf 56630151012359) (lf 7896134288639582126104) (lf 56630151012359) (lf 56630151012359)) (node (lf 16443580645) (lf 8855446061760190873654) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 114354578489392) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204363) (lf 3440927) (lf 111062620389426) (lf 1204363)) (node (lf 2214830105) (lf 963877534318641198) (lf 2214830105) (lf 2214830105)) (node (lf 1908873) (lf 102265856147484) (lf 1908873) (lf 1908873)) (node (lf 1908841) (lf 8855446078252865290324) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3162451) (lf 11476770955) (lf 11476770955)) (node (lf 1044936279962468516) (lf 1080981571400237142) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 132506252353681) (lf 98967724818478) (lf 132506252353681) (lf 132506252353681)) (node (lf 140753663492304) (lf 630578718649188360) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 936836693155217544) (lf 3539327) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1466419) (lf 8043555114444149587984) (lf 1466419) (lf 1466419)) (node (lf 15101255833) (lf 837768498280611884) (lf 15101255833) (lf 15101255833)) (node (lf 66528440295481) (lf 8117513225325939146764) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10330428900450345598984) (lf 107214597963804) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16711622825) (lf 98967322034200) (lf 16711622825) (lf 16711622825)) (node (lf 1827035) (lf 9298167915131978907694) (lf 1827035) (lf 1827035)) (node (lf 1007711) (lf 115459727441956) (lf 1007711) (lf 1007711)))) (node (node (node (lf 303109) (lf 3162411) (lf 13288128572) (lf 303109)) (node (lf 1368227) (lf 123157383241824) (lf 1368227) (lf 1368227)) (node (lf 1053962173196812426) (lf 98967723819036) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136905372803241) (lf 666607518017028104) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 774698310208405636) (lf 3408225) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129205167055019) (lf 1135043456478969976) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605092925651) (lf 123157383282784) (lf 133605092925651) (lf 133605092925651)) (node (lf 16309182643) (lf 936823494652854280) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013756563) (lf 98966986424336) (lf 12013756563) (lf 12013756563)) (node (lf 8929043885775664726162) (lf 954862086713409552) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510733439179) (lf 8264979109117012951084) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905641238713) (lf 9932505108) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1946378251) (lf 94569275613228) (lf 1946378251) (lf 1946378251)) (node (lf 137451504287914) (lf 7822194189957278826520) (lf 137451504287914) (lf 137451504287914)) (node (lf 942181) (lf 1008908583192756282) (lf 942181) (lf 942181)) (node (lf 8658067577) (lf 8117459196424061763622) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 7748569370736682729546) (lf 10134560903)) (node (lf 6641602578041397330052) (lf 1116999922186387510) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100949364644900102929432590) (lf 138550545711132) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211047) (lf 990882084351082532) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956875) (lf 3285391) (lf 9731956875) (lf 9731956875)) (node (lf 26941055082509) (lf 9297843639466133225488) (lf 26941055082509) (lf 26941055082509)) (node (lf 6241820693) (lf 1080966176425508922) (lf 6241820693) (lf 6241820693)) (node (lf 139104933028021) (lf 7674512144379207122956) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117110136316053) (lf 83565232750616) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098977826827436180) (lf 9150422809263519252496) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332555816989) (lf 8855419034664868462636) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 8117477200926966628372) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537319477269) (lf 131952670957680) (lf 33537319477269) (lf 33537319477269)) (node (lf 17181376672) (lf 927840489486008344) (lf 17181376672) (lf 17181376672)) (node (lf 1925283) (lf 1080983769416859738) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 114360618450986) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9731907719) (lf 3211591) (lf 127557308317776) (lf 9731907719)) (node (lf 127005338427527) (lf 1008919579315667022) (lf 127005338427527) (lf 127005338427527)) (node (lf 62128917192783) (lf 1080987063388209180) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 945866978798223434) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 3506553) (lf 44531361882121) (lf 44531361882121)) (node (lf 91277957943850287122137102) (lf 837761899331797008) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 47834326425623) (lf 1117012565630582874) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 1044912086343614476) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893319) (lf 1008895936929988632) (lf 10268893319) (lf 10268893319)) (node (lf 1107986675685277846) (lf 9298167898639304491024) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123709890978005) (lf 1135006073821823022) (lf 123709890978005) (lf 123709890978005)) (node (lf 14020102025498824769596) (lf 90163980402724) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 221199) (lf 1008900885470511148) (lf 221199) (lf 221199)) (node (lf 1468229559387742214) (lf 8265096191712208519192) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1892455) (lf 7896161339924160348238) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 134148203708464) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 155659) (lf 3293461) (lf 990906273405468720) (lf 155659)) (node (lf 86441664369572614215221262) (lf 1135001672419213347) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023109831) (lf 8265105198911463276568) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986798663) (lf 9150548944137946316878) (lf 7986798663) (lf 7986798663))) (node (node (lf 11342585993) (lf 3195211) (lf 134154512400466) (lf 11342585993)) (node (lf 8486322024707295297670) (lf 963886881576763476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7583965201) (lf 98967590600748) (lf 7583965201) (lf 7583965201)) (node (lf 13577312605488242360368) (lf 1044949469739343952) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 82209907429036952849072140) (lf 3391869) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 96218677297294) (lf 1008898685172187152) (lf 96218677297294) (lf 96218677297294)) (node (lf 16577650899) (lf 1135039058768003184) (lf 16577650899) (lf 16577650899)) (node (lf 16712130791) (lf 101164465455116) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 1135014318682636312) (lf 14429642887) (lf 14429642887)) (node (lf 12416639157) (lf 783709901133414424) (lf 12416639157) (lf 12416639157)) (node (lf 123160135155924) (lf 8264979110216524578862) (lf 123160135155924) (lf 123160135155924)) (node (lf 1153060609606975708) (lf 97867541135396) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 9003001997752602951730) (lf 7158066364012550996100)) (node (lf 6509830161) (lf 1116999921649516590) (lf 6509830161) (lf 6509830161)) (node (lf 5302214667) (lf 123156577386524) (lf 5302214667) (lf 5302214667)) (node (lf 1621361844068098150) (lf 8855419057754612645974) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 13624369291) (lf 3391829) (lf 13624369291) (lf 13624369291)) (node (lf 32438747504683) (lf 1117012567442522202) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033483997203) (lf 981880387553411118) (lf 50033483997203) (lf 50033483997203)) (node (lf 8255332403) (lf 666607515668217864) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570207763) (lf 878285499884830736) (lf 5570207763) (lf 5570207763)) (node (lf 100617462112403) (lf 810743600102359056) (lf 100617462112403) (lf 100617462112403)) (node (lf 1745049) (lf 1008905284121002028) (lf 1745049) (lf 1745049)) (node (lf 13872496543863466164280) (lf 738671705970737172) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416393367) (lf 117660831105052) (lf 12416393367) (lf 12416393367)) (node (lf 33539064487979) (lf 963862689435271192) (lf 33539064487979) (lf 33539064487979)) (node (lf 12986944728738600452128) (lf 954863188640956470) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 115457138689183988937637950) (lf 9003056033251550101540) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11074117765) (lf 3506479) (lf 14764703804) (lf 11074117765)) (node (lf 1315106069726666786) (lf 136351522775160) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 761937) (lf 1008901980485435420) (lf 761937) (lf 761937)) (node (lf 8255266891) (lf 9127583752) (lf 8255266891) (lf 8255266891))) (node (node (lf 94567664820356) (lf 3539297) (lf 94567664820356) (lf 94567664820356)) (node (lf 8633859947400709554314) (lf 6420151563962208682000) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929206034056162730178) (lf 927841590071377974) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867093) (lf 990866690986704904) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15944596496403) (lf 878304191582781456) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702591025331) (lf 1116991673299042320) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407855819) (lf 8265069181109560524844) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445854497302812360888) (lf 7305739396888977145876) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107389979) (lf 13087703208) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860077) (lf 9150359763266782461976) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892581) (lf 1080977172347093070) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 120957419880486) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208417415) (lf 3506491) (lf 8117513259410799607882) (lf 11208417415)) (node (lf 1368103) (lf 963877535123947578) (lf 1368103) (lf 1368103)) (node (lf 113813078204559) (lf 981901273039798300) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 936846585403932722) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706443) (lf 3539313) (lf 13892706443) (lf 13892706443)) (node (lf 95119165653132) (lf 819734300642738192) (lf 95119165653132) (lf 95119165653132)) (node (lf 14295916693) (lf 1117005968560816206) (lf 14295916693) (lf 14295916693)) (node (lf 139104664461493) (lf 738667308729532428) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7822230218758660702340) (lf 878296495538143256) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407855654) (lf 9298086833846011674640) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605853) (lf 9150666019036560490540) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315707) (lf 8117513229723985657876) (lf 16846315707) (lf 16846315707))) (node (node (lf 85835946946058649289785356) (lf 783720904101576748) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1728707) (lf 1080962876816883736) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 1135030263480287328) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 828760191729549360) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 1098993765584617520) (lf 1204357)) (node (lf 1826977) (lf 107214464729134) (lf 1826977) (lf 1826977)) (node (lf 14027382921) (lf 8265123213309972791320) (lf 14027382921) (lf 14027382921)) (node (lf 15638257831) (lf 9150593980134220103758) (lf 15638257831) (lf 15638257831))) (node (node (lf 1812045835) (lf 3391821) (lf 1812045835) (lf 1812045835)) (node (lf 101716168335497) (lf 1080980471888609364) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027448465) (lf 954857690277511212) (lf 14027448465) (lf 14027448465)) (node (lf 132507192074449) (lf 14093639762) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114908697059469) (lf 3539325) (lf 114908697059469) (lf 114908697059469)) (node (lf 26941189365777) (lf 6420241635954756255760) (lf 26941189365777) (lf 26941189365777)) (node (lf 9076798001593970114710) (lf 6862972516317008347180) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 108861046964236) (lf 16577880247) (lf 16577880247))) (node (node (lf 13745439023113) (lf 95660598911004) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622839) (lf 981868287690506264) (lf 16711622839) (lf 16711622839)) (node (lf 138553499295956) (lf 8855364992568851546158) (lf 138553499295956) (lf 138553499295956)) (node (lf 1056891) (lf 1098968476816998436) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 108863999754296) (lf 2483101701)) (node (lf 15100813457) (lf 102266662314042) (lf 15100813457) (lf 15100813457)) (node (lf 58829979607051) (lf 783720896249823260) (lf 58829979607051) (lf 58829979607051)) (node (lf 132506789404841) (lf 9150593984532266614870) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1946263563) (lf 3424599) (lf 1946263563) (lf 1946263563)) (node (lf 90068884532267569981440010) (lf 1080987068958376032) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 63228026183699) (lf 1135002774884286510) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846332147) (lf 738665109706276872) (lf 16846332147) (lf 16846332147))) (node (node (lf 82814444134824463330082835) (lf 92369916657680) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 133602810945683) (lf 8264925050528321617936) (lf 133602810945683) (lf 133602810945683)) (node (lf 1117015867253227672) (lf 6863008545114027376684) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16712130805) (lf 93468420816916) (lf 16712130805) (lf 16712130805))) (node (node (lf 10268876937) (lf 123158389325852) (lf 10268876937) (lf 10268876937)) (node (lf 67623924883483) (lf 1116985076766146584) (lf 67623924883483) (lf 67623924883483)) (node (lf 15101305041) (lf 1080963978207559734) (lf 15101305041) (lf 15101305041)) (node (lf 2105567) (lf 891803990382477350) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1006706695) (lf 3162419) (lf 8117477228414757322822) (lf 1006706695)) (node (lf 95119098552453) (lf 878304194132918326) (lf 95119098552453) (lf 95119098552453)) (node (lf 1695823) (lf 102266661453852) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 765693306889125908) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154255887) (lf 3309923) (lf 3154255887) (lf 3154255887)) (node (lf 26941055131685) (lf 7600743184681767469072) (lf 26941055131685) (lf 26941055131685)) (node (lf 8929206034056095482002) (lf 1080963977402253366) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641320661) (lf 111059801817096) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10182981046451145187346) (lf 981891930814890000) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 101716973625493) (lf 8264961079325340647440) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675162) (lf 8855392013067104190508) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 891794094777925652) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627467) (lf 113262785265742) (lf 12550627467) (lf 12550627467)) (node (lf 1423205656064114732) (lf 6862972505321892069400) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1876131) (lf 1080980470881976404) (lf 1876131) (lf 1876131)) (node (lf 2105597) (lf 93462515286058) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1122313) (lf 3547567) (lf 120959835799626) (lf 1122313)) (node (lf 100617059377319) (lf 1116999922454822970) (lf 100617059377319) (lf 100617059377319)) (node (lf 8781650092566125297806) (lf 981902372551442460) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194287) (lf 1044936275599810616) (lf 16175194287) (lf 16175194287))) (node (node (lf 7600842263877932630150) (lf 3309941) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 95119165653132) (lf 1008885487810871312) (lf 95119165653132) (lf 95119165653132)) (node (lf 16443482325) (lf 1080980470076670036) (lf 16443482325) (lf 16443482325)) (node (lf 9298276040563618513076) (lf 91268860657676) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1677910035) (lf 107214464548888) (lf 1677910035) (lf 1677910035)) (node (lf 135802102669491) (lf 9298113855443775946768) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389402717) (lf 837768498414829614) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 9003001981259928535060) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663780156267462668) (lf 819749701120606252) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630279) (lf 8855256894083166552088) (lf 1630279) (lf 1630279)) (node (lf 958565) (lf 8265069186607118663734) (lf 958565) (lf 958565)) (node (lf 3482023) (lf 936849882931986480) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 16375513136) (lf 1204359)) (node (lf 1237135) (lf 878304193596047406) (lf 1237135) (lf 1237135)) (node (lf 1908945) (lf 95668786282524) (lf 1908945) (lf 1908945)) (node (lf 16577781927) (lf 8265105231896812109908) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033517067) (lf 3457359) (lf 5033517067) (lf 5033517067)) (node (lf 128104447385737) (lf 981902379597906006) (lf 128104447385737) (lf 128104447385737)) (node (lf 16175079633) (lf 1080958479844114476) (lf 16175079633) (lf 16175079633)) (node (lf 132507124957392) (lf 15570108511) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 720655664502898824) (lf 3441023) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1369121227842879504) (lf 7600833256674315042832) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430150809) (lf 9150368781461153497132) (lf 14430150809) (lf 14430150809)) (node (lf 9150697582724241866934) (lf 7748569336651822268428) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330320810210796666888) (lf 12080930844) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16711622837) (lf 1134990677302804504) (lf 16711622837) (lf 16711622837)) (node (lf 778327) (lf 9150539919346505515054) (lf 778327) (lf 778327)) (node (lf 1056831) (lf 114360215797796) (lf 1056831) (lf 1056831)))) (node (node (node (lf 106501) (lf 3260711) (lf 120958627840056) (lf 106501)) (node (lf 352291) (lf 117660831875158) (lf 352291) (lf 352291)) (node (lf 1053962173398212802) (lf 1080958476085461020) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132506789388457) (lf 9150666047623862812768) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3020136461) (lf 3473755) (lf 3020136461) (lf 3020136461)) (node (lf 102815948431499) (lf 1117024662070427760) (lf 102815948431499) (lf 102815948431499)) (node (lf 12470512453668838203410) (lf 116560313516116) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16577880243) (lf 93467615510536) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 783715955024183312) (lf 14161191059) (lf 14161191059)) (node (lf 133603213598867) (lf 819754097892048912) (lf 133603213598867) (lf 133603213598867)) (node (lf 104575551798932480008470554) (lf 8855256905078282829868) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 17249018101) (lf 945837291111579668) (lf 17249018101) (lf 17249018101))) (node (node (lf 6789122479188201341064) (lf 136352529055772) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 102816351084699) (lf 6715389545532692463640) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890896033) (lf 954865387664212026) (lf 123709890896033) (lf 123709890896033)) (node (lf 1958111) (lf 891803990382575654) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4764852231) (lf 3326259) (lf 120959567364166) (lf 4764852231)) (node (lf 125905424130181) (lf 981891933365026870) (lf 125905424130181) (lf 125905424130181)) (node (lf 61028197556295) (lf 123157382692892) (lf 61028197556295) (lf 61028197556295)) (node (lf 1126030764498567338) (lf 990873288258060308) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3154239495) (lf 3260777) (lf 3154239495) (lf 3154239495)) (node (lf 24741897609229) (lf 8264825971336519286800) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933397) (lf 963872586113663034) (lf 5704933397) (lf 5704933397)) (node (lf 134706483601589) (lf 127552476479496) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99516071190675) (lf 1116999919636250640) (lf 99516071190675) (lf 99516071190675)) (node (lf 828761849185206420) (lf 7822257235954015617040) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332555817045) (lf 8855401020266358947884) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255266907) (lf 9932603412) (lf 8255266907) (lf 8255266907))) (node (node (lf 15944730714125) (lf 123156577386531) (lf 15944730714125) (lf 15944730714125)) (node (lf 516143) (lf 8855220865286147522584) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 1008923976355545174) (lf 1892515) (lf 1892515)) (node (lf 2105585) (lf 909820588183748650) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1188963496369373188) (lf 3293509) (lf 115462680232016) (lf 1188963496369373188)) (node (lf 127005875314855) (lf 963883583041880142) (lf 127005875314855) (lf 127005875314855)) (node (lf 6510223439) (lf 1135024762163740700) (lf 6510223439) (lf 6510223439)) (node (lf 16040911023) (lf 778300) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361898509) (lf 3408249) (lf 44531361898509) (lf 44531361898509)) (node (lf 61026049777679) (lf 783718703803252752) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269653364884) (lf 1080981569588297814) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040562678857908) (lf 93467883945996) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 5838659603) (lf 963859940656201752) (lf 5838659603) (lf 5838659603)) (node (lf 135801968320663) (lf 9298140877041540218896) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820701) (lf 1008905284255219758) (lf 6241820701) (lf 6241820701)) (node (lf 14020102025499227619420) (lf 91270471270436) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 270351) (lf 954870334929666092) (lf 270351) (lf 270351)) (node (lf 1468229559387799623) (lf 8265069170114444247064) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 15638241445) (lf 9298276005921082507318) (lf 15638241445) (lf 15638241445)) (node (lf 3326217) (lf 120952453562416) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335435) (lf 3473695) (lf 114361155321906) (lf 1335435)) (node (lf 2214830097) (lf 981891932828155950) (lf 2214830097) (lf 2214830097)) (node (lf 127557309087880) (lf 113260972589084) (lf 127557309087880) (lf 127557309087880)) (node (lf 66528037642343) (lf 9298167936022699835476) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624254603) (lf 3195219) (lf 13624254603) (lf 13624254603)) (node (lf 1044928033423917192) (lf 1135024766928781398) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1080987069898670224) (lf 819750800967778350) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1990771) (lf 7674476113383164837896) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 13086515228) (lf 1204243) (lf 1204243)) (node (lf 63225878437907) (lf 8264916043329066860560) (lf 63225878437907) (lf 63225878437907)) (node (lf 2040023) (lf 927840490828185644) (lf 2040023) (lf 2040023)) (node (lf 70926621122665) (lf 120955675049996) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10330428900450345582600) (lf 102265520603164) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16711622809) (lf 819747501359153176) (lf 16711622809) (lf 16711622809)) (node (lf 1827031) (lf 9150666020136072118318) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 9002956954059747770404) (lf 974959) (lf 974959)))) (node (node (node (lf 9463472261) (lf 3244331) (lf 13556596796) (lf 9463472261)) (node (lf 1400995) (lf 123158390014048) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 819750793317302300) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175145129) (lf 738665112055087112) (lf 16175145129) (lf 16175145129))) (node (node (lf 79174300680324) (lf 3440993) (lf 79174300680324) (lf 79174300680324)) (node (lf 129204361715851) (lf 1135043458626453624) (lf 129204361715851) (lf 129204361715851)) (node (lf 133605361361107) (lf 131953476305008) (lf 133605361361107) (lf 133605361361107)) (node (lf 9224480056519836713138) (lf 9127198728) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161240211) (lf 107214464483344) (lf 14161240211) (lf 14161240211)) (node (lf 8929061900174174208146) (lf 963869285968166928) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003542139091) (lf 8855274919476792344620) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712114361) (lf 1098959680723877908) (lf 16712114361) (lf 16712114361))) (node (node (lf 3959660571) (lf 107213927809068) (lf 3959660571) (lf 3959660571)) (node (lf 137451504287898) (lf 7895981166252251250712) (lf 137451504287898) (lf 137451504287898)) (node (lf 876647) (lf 1080966177230815290) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 108862791794726) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208302727) (lf 3506487) (lf 8117504252211544850506) (lf 11208302727)) (node (lf 8412526040113757855906) (lf 1135007172595253302) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912858300615) (lf 1116992771199516700) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211023) (lf 1044925280483532836) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956871) (lf 3441009) (lf 9731956871) (lf 9731956871)) (node (lf 33538393350157) (lf 92368640638992) (lf 33538393350157) (lf 33538393350157)) (node (lf 7852433429) (lf 1116994973444538426) (lf 7852433429) (lf 7852433429)) (node (lf 136905641205973) (lf 8117234002149041668108) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117110136283269) (lf 107212584484888) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098979476296204436) (lf 9297996761853464100880) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6241869909) (lf 9150566939844758159404) (lf 6241869909) (lf 6241869909)) (node (lf 16980599019) (lf 111060607123476) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537050976269) (lf 131954482937968) (lf 33537050976269) (lf 33537050976269)) (node (lf 2097312) (lf 954862087250280472) (lf 2097312) (lf 2097312)) (node (lf 1990851) (lf 1117012566435889242) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 9002956957358282653738) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11342520455) (lf 3260743) (lf 134154378182736) (lf 11342520455)) (node (lf 6715398561535624495238) (lf 1080977173353726030) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 53331750412305) (lf 1117015860944044060) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856913457) (lf 990902975072010314) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 44533509398541) (lf 3539321) (lf 44533509398541) (lf 44533509398541)) (node (lf 91277957943849737030778894) (lf 927833891879370768) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12618104422856248672278) (lf 1080987067146436704) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986896983) (lf 9395634188) (lf 7986896983) (lf 7986896983))) (node (node (lf 12282175639) (lf 1008913529116033048) (lf 12282175639) (lf 12282175639)) (node (lf 1107986675685179542) (lf 9150666003643397701648) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 139103322218715) (lf 7822239238048180518958) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245789) (lf 891802890870849572) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 778267) (lf 1008913530458210348) (lf 778267) (lf 778267)) (node (lf 14430101703) (lf 8855392002071987912728) (lf 14430101703) (lf 14430101703)) (node (lf 7449944167) (lf 8265096221399022469198) (lf 7449944167) (lf 7449944167)) (node (lf 3490065) (lf 13288128560) (lf 3490065) (lf 3490065)))))))
set_option maxRecDepth 524288 in
private def p36033 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x97e11d825e88e7168423942c3847e0b0a163c23f058d0b1611f82c48a9716742a5443f87ca10fa21cc3e5087110de1f2843688db1684236446b8b4211aa238c5a108e1131e1f384c6850b08f41424281847a0a02143c23d050d0b2611f82c88673090419c433d84820cf2267c3e7099d13261f384c884ff08f413f450f8b3e143a1a0c24106810cee120833a867f090419f42cb847e0b2a204c3e3081110ee1f2843a887b0f9421e44cd87ce13322a9c59d0aa5153e2ce854e8a9b16742a645518b3a15422dcc59b0b71464e1f191b2a30f0f9c8c35173847e45ca2f1c5e3232544e62fc9138a1f3090487c51d78bea1bba8eac14d1ba1474e08d8063050547460cc91cf917e203647d880ca39b09fc14286130615472e01d83eca393466c0a951c78ba61bba42ec8fb10b947163378694a38708a408d51c183be3a8a8dfc6c907da46f643b88eea37704940a851b989e205928dbc22b07bd46d640388eea36701ac30c8408a36303a40728026a35f004c2e680c689970f9c26551ad81c2432a8d5c23b008646242e380c6a35308ec307913100160a128d2c1bf03d522b63e28597234a128c45888b31226242445d88ad0b5207d427f51a78f8a15b474d8221118e07ac40cc86f103146960e3875b094614e28d1c229036d46863b183bca33f444c0f445ad8b2616b2753c66b0cd21792750c8bf11f323ec47c4e9b8b2608842b685a883c3078475081e303ca3a6a750cea903be3a8274ec60f0c8507867538e9d03c23b1a8cecf6f09ae420a0a8c03b02a2466e8ab83ec89971af426551998f961e12807cf3f09ae403a265c1410995465e3e59101230a17928cac3e50caa17928c9c5d500360a128c8c04300be022a420c86d1081463e09b84cca31b004c00d808aa317005c045518980be0a128c3c59d0b3e131a8c2c6170c261ee28c1c2b107790c8611c8320a3030f9c09b84caa2ff1d8c1df51018f9644021eec7cf07b945f61f384caa2f723643fac8b90fe945e611583dca2ef033c17e51758ec60f028b9c65501520b228b8ceff1e1a45be1688ef6a14b0b7c852516d8bd618928b5c30922d319dc33985e4a2cf3c7c2218f14a2cb17ac1f6516384760a241be8286a2c301240b0515f8f7e1de2156c237012e0ab243bc8b910ed45762fc86ee900f22e4403515b808e0972132c04704c9456627786f0a2af21e4404c86d101142c630c90b0a2ab1f6487d51538f9e1e228a8c4890f8e453e33090aaa29b1f6411883de85f719841eb8313019e0bea8a5c0e1023145263e783dea28f198434451458b261f1c24485aaa28708b41ef513984760d5489c5141845e447289fc097055544f615982b50879213e480884ea27708ec1a791398092098a89bc5ef20fd44d60a084ce86d30f541b451338fe621ca898c5f7018d44be1f1806501da102219ac02703020cd41be512d8bee44ae1729129808e031a893c09f087121164898844a24b164c2d581e9224722f440ac909102944863af875d0bc9447e116911d81c2046a130c64d0cf5031e11d82608187030c00680c6850708f4141511b813e10ea858c23d216144663e9838f07c1445e83184451e3144562fa873d0c85444e0fe8106a2230f8c116811b00ca038c204411d845a0472887c1c10a7511be2d080ed08dd443604f843ca2171d9425f854ea213112c78c48c3918a230a883c22d0235441602290bb004d440e3b591018cd21ee287fc59d0eda1ee287ec6db0f0d43ee11883e0a1f31af40a0833ca1ef038487ac22d022d43ce35685e50e0e1bca878c4df024a054a877c5ed049543b6304805907f943ae12490e980ea240e41387f392061fca873c66f0d31439608980bea1c708cc412824aa1c322ac489880aa1bf1f7443847e58fca23b436550dd8e2a06241be50db8d761db419f50d989b2049c0a947358442081c2d4881b122622ea396c72d0e6a1ee286bc1750df643560ce872921a7203c46288fca1a313cc0b250cf8cda1a62866c20d04160c343da837ea19719bc18650c987aa05cc37e836b0e52431e42c891311e943163b0854e82d717dc12f416582d6003c0b250c39d620b747514741813a02f2399c7330e821ee234ec3e521851a5e34b87ad0d39430e32a80a90875430681682891f7542fe3b583bca17704cc0988218a14708ec1a7828904b920c685d883088df19e4237478d8b4219e4239478b8f161ea43c6488584820d34851483b8b4211ba3f6c7ed1075220645c888090f7240444247dd8fba21ea85ec87b21772404469483d920220f2443c87d110d22863f288a091ab18041fd488b8c4a1f863f088d490a71f94429487d8fc221f2419c90310651fa63f4888aa1731f0c39250b7920220c2428c851107f23cc41f50b584760992859c10b0ffb23040c3c8e30ff9060e0c18187004d06060c28181004d05f62ce80e301be009c260854f0a9a194421d417b82fa05ec01350b180d60a12857c86312262412856c66109061f1c2ca82270b5642ae46087ef8fde238434446f785660c2a378c6f70b961bc2854cfd1214f0b741678ef6a14b0b4c7ed50398d0640e2851c1350d660cf2850c7af0f5a0f8c1f28472a0631114818509f87ca4276222903e849308cc124509b847a174c1998286a1333fec3419048a12f1ebc84ac06300ce0862849c28905e142463d787a903a6153a847c04502d1) (ReplayFast.packedGroup 6 0x34ac9128dc09ba3316c5a387d707be0f6c1068dd11af6432c14891c49ba31f5c91e8be907b60e2c6d8817307aa0f7c1048571019e37446f69273038206fc6ef8dc10ec245fc8ba919922a643e435985810aa61bcc34e84610c6e1a52939c593043e1fac45d85a69ba3033c6d8817307aa164c10f9271117622443f5848d038206fc6e48ddf1b82199c22d876d0842497a524cc5b1bca2d1c6f4849f148f49946f68571228a22fc42e85a10f8e02cc5248a470f9e49bc1ef83db17d208341c1838b1b6205cc9398315062634ac6bd8679061a4894133827305220a246e0836b037e1be448c87b9029a44846e886e50bf549ce0b98571228a23044708187117e21743e380b3043e041c0678d7b0cf20c34133836b0f3e1a22932c571228a23044708187117a205445d8863108a1f1c0599273062a0c4c6958d7b01da19e49128dc107924992939c21f2226041c34483cb0792032406786591a5637049128d7aa4e315cc3e085aaa4df1f3c8db526d85621ea43d683c104264892935c5550aba1e243b08ddea2a30c4c8a85269a44a499e3d983c0a4cb15cc0df91fb015648e469582ed054a0bec6bd82b11b82498e0df92618ea20eca92fc55324bb43e41df525b8fae1a6a92cc7d92479495e2d691cf033949560378267053d494e183830d0ce60b22928c1bf249f07b4926c815117a169a925c82f10f149263ad84230a75491e15a8656a48b06041bf524381b6117291cc573247149063b68552a47f18fc34d523d84560e6c1f0523b810e447a91cc22109120c54058914523f623040fe8187020d48de05d80b9004d48d62a985510976163a919c1bf0ae6088445e8815016607b2918c00f067948be02280bea45b037c08d522b8876445a914c0d10205489e070922585620c2a911c087228148863bd88199032243a90fc63f0d2d4876071811aa437071c3ad83b2a433071c29d46c9854a0baa1fac7c1044215cc2d588bd11d2223c40a88bb112202dc90981ed03e211343be879b0e9a1d3c3a581fd037606f426f86c911d621ec41087db08620fd422e52178802179290ac05f0505484e3e0856f23bf477c2d55113a22607b2908c60f0505483e0ba819ca41b197c22d520b8382159c904c74f0a75481e209811aa3f708848fd51eda3da1a22902c1d30eda15423c9c3ff08d91a360a681ea8d0f1a343c98686a40708842d552018ef61e6c34451ff81c20c2a8fec04304c547ee8a291f9a24607b28fbc8c3108d47d60df81eca3e7027c06251f183da448c2d551ef808645da8f6d1e90b5947ae0e0874f094614e28f4c8c311c9479e337830aa3cb19e418542fd8cce0bf28f1c8a110e947863a78538a3bf1dec8eec8e91179476e8a287fd0211473623a85aaa37f21dc40e51979082207a8bbc5f704c545be46488baa2cb1fac45d50b3844e121405a90b30b55017602d805d0431458e3f3881c91cf081c4664801820e1a2440088e6a28f19b4238513f817a44f600a808aa24b17bc8df45c591ba1712887c74f11894426336869aa203010c12e50fd8f8243c62b991d8a1df21a446350eb82821af419f50e3847a465a864c5ef21c505f606e817ca15b458c14147358b261cd248ec5592159246e11e91cc915b1bec45649198442449248bc02f21d5245616f916e8b531f142d449138f7e451a488c38521912426884907a920f00c48b249018ebe440247dc3d722ed23ce325913e91db1f5c34c48e387ca44f2462c595221d22e611990ee913300ec878486f8f9243f2122c23304890abe11b82ae855708dc15545ab8b2616aa1b5c3d506d509b611a826c84d708d413542fd87ae0bf217cc3d705f10d9e1ea836686cb0f541b242ff87ae0bfa125c2330495091e1198246864708e419145378b2a14da29dc5950a75116e2cc845a902321bc408412f90de04ba434c86f10d121864378860900321bc4004207918a081a40bc8c5102d21b646288988fff23143ff480f918a203a0e4c86d03910026436800890d721b4435482f90da20ba3fbc86d0fed215e43688568fcf22e43f348a39172228a470c8e311c1225e47188968d5723ec35548a991f622a2457c8fb115d23a648489069167242445948a79212229a447c909111d219648488649087242442148c9922623223f5c9130fd522c648988b09157244c455489192262242431c91310c52166489885891bb2374476484b91e6212a410c90110411f6e48087da913b240444e47a792321e9a468c91d0f4d233e48a87a6919b246c3d348cb922e1e9a464c9110f4d1aae47486aa8b8b23342e2482391961712410c8c90b89207e46885c4903b233c2e242079042081a40dc81f040d204641182069007207410347eb9036081a0e4c811039104be401812e80131fac00447e78fce00223f1c7e300111f7e3ef80088fb71f6c00443b587a60ed21d8c3d307610ece1e983b28a73165429c44ff8b2e13fa281c5970a0514062cb850088bb166422e51d98b2616a22d2c5930b49169e2c985a6a3570a2c8d551a9851a46a2862c59d218946461459190a31308f48c45195847e46528c7c3e7231d46ce1ca917884cb08ec132515b8476456a8a2c22722890ab632582aca29708b48a5512787ca449a89ac6bd226944361f2910ca1b7090486d416b847605aa88dc3e52235442e2ce910aa147012485142638476098a12ec23b04b9)) (q (ReplayFast.packedGroup 6 0xe0c3e99297254a37dc9818477090638426fbcdf71c76384c0b9847924ad4c1697d822d07be1f4c9529304a60708942d688bf10ba4c0a982c475044a16b445f885d1a124c0e97a8cd2a6030a1497fc00b0189441604e823f22094bf604e80c4a5f708b41c983d8a5f3105c15151f9844207042ae91f923b14ba61c292e8a5ef34dc97ac38502e61bf41b552f39f4a405416e8f22a5e313a42a94c5b847e0aec62d83bea5df062428752ed844a0672975c6fb0e4934ce0b981751a654ba60b992e2a5cf1744164506fa2ce1114837413b827e04ec10c4c7b8ade15c42ac8c7a972f15bc2b88b9698db15bc2b8856918d94b9687b841922954b8e3e29257844a495a970c00b002a03121b9d09b06e54b7e33c80ed08e13be67be8ef905ae3f3a95dc179257548661a492949c6f1d6c90c4b7b9c6e2dec2418b7e9c6f12142438e36a5bb1acc379528b8af61efc110848324e24a2c8ef5113843e1efc059927a8fff087c3ff881722254b6e059821f090a4b5a96cc0d1043e11fc96bd27125ab1ff408352d381d209e418650918f52424240dc81b020d4b4601f80bca2cb164c0ba91650b594b3e029826ca57b19e495e52cd881611ca965c221090649c2344c3130d1131fe2b7857b18fd436e19f90db0d7a153a964c45b258f225c46052c5862a3262961d1d923ba1de2468c86111a1477e3e091dea58346c418652bf87ce0f942a652bd81da0c3295dc70306d14ae623791731bd94ade00b8160a56b073410c52b18aa2084c41d51e587160f843d587ad23c94a9e330826711f548860df8751244207b2950c1b102c94a2e460879b0fdd206640c8778a513011405e526987a6218c3f583b102da499618e837ca4bb084c2a851e584de0c3410b837ea123074c92e90908387070c1d84ded81da47926f4c06f04ce379630e82a09b83021c08d4db18fb216e26bdc76b05720f0202ec05d011534ae8ee91d8968f084c08d41dba512076c5a3928f090637a2660c221029a4a8474d4b47968e076c6608231090a3792660ccc1252e37a2660c48703b5316e09c802697d3074c1df4a498b92176437948e384ba097c00685c9058d076e0ed92a511c5076e62d8a491bda076c69583cb2081076e62d8ded24ca15ec4718a4924d20f246e0914d045a450c1ec91d51bca1eec3d483831af6164c2d583d7117e22ec660880d07160e6c6d88be902e64ab40ed910724db03243f5526b856e4ac2934ca49208149961109288a4b722bc45f524b829a07a2913c8b3117947ee06881069df717e43794ddfa4960fb26e4c0d11001291e3e590e691c72d1c62d88e31bd21f5c1ef822b17d2083c10483db229a37942c9928b1492291c45f88bb10ba37248738d7a9b9322441c187d707ae033c660838b1b6205cc3f581c1037e377c6e0876d077e0c7487c83690aa61be43cf84210f72116c3368dc89d3f18fc336925a948f49c46f6926b0b4d238e62d8b471492238c69580b1062a030c77d48e3a29a379462d928b244e35ec4718cc11d3e02ac8ea8dc1037e15c48a291fb117649940688a471b91475693682b107be082410692689d3f33049138d7b229a37949458a4923aa37040df80b30ae247ec8a283c9117637b493287cf0192034407c83db1b923a7c33c92a6a3ab49b48ea9281841a0f7a932d14d1bca164c1e981bf07921fac6f6926f0f9e2fa41ed8173071636c28ead26d05620f6c1738289060d238e62d92271af645346f287c72516292494080ab0ae2451480388c1030e041c06481fd01a224646e4846f24ca19e46f6830b24de238c5f4858123a94a065248c5b01663bea913d14d1bca4a2c52480cf0626489c0558107030e23048a292711bda1f3c935522786263fd477d928103ca4512524ca490936489a959c8ab117616b2958c331004d4aae46185aaa51f1f5c8a15227949212649135273856245d2913cde5149208b41ec9227044a4aac5f452279bca292493992a51bda15bc6f487c70b5622fc45e885d11d2489c695928f18b5489e6f48de5244e316a957c8530fc54aa60a28198a44f1f1c52492a51bda15bc2d588bb10c608b41ef87ad255235ec0709227061637041529261837e4982954c7c714924a946f6856f0b5622ec11683df0f520f641c1859307ae33041cd838b17d236c40b981db25521faa956c06f0339076e6d888bd11d2223c45f885d037207040df8ddf1b820efc18e90f906d2154c3cc84210ef6076c22652739bca49cc1108c5aa5570e6c66052739bd249cc6f252a981b64aa2939ca4924e6316a954c48f1b9149ce3e385710b5622f446088e911c208b495283df1bda1eb4344879b0cbe19843bd8dc91af60f241e580e324e54a9e147830ca51f08b41ef87ad254a37b41ec8311079633046bd877b01c21e64947830ca4c30f2493052a5845a45221b9c3730679206e0c3881a912722cc44952a38b5a4a868e7819ea53f1eac3d887888e1b1c343dc529d88464a6e333845aa5331adc3dc52978fae0f7a94ac04921694a4e31292918fc2209a947c38304ce09bc1cd8db117d205cc1b5528d8f5a0c32945c227251345346f2528788320a82942c65305954a0e3b583c0a50322ec42282fb24ff0a94176527d8ec215fc3c4527b819e19844004a49a29a292293cc21f24e249de1e492329ba3061c46085a6949333046f28dd1149149d631f91c4a4e7) (q (ReplayFast.packedGroup 6 0x1d842a553cb8bda09229e4c2c7278f174414153c58caa10f29e1c60100aa0fea9e0c36d05094efe3b18784a77b180431253ada75a09229ddc8330fbd4ee63738784a76f029c05483c0a76b1c5497753b3856e073c1dd53a5825a0c8c9d28248a5bb0d3496e53b1909620d29d7c01d01894eb64198826a75714f48c753a9919223d439453a7803a03029d2c84f10494e8e01f80c4a7434d2c466539f862609aa9cec73f0de54e6e1918857103d4e6627892a0a72f17242ec86ec8fdb1fb443c53958b1a148c2c553938fb620129c8c00f003a02fa9c7c5530b154e360299132a717180402a862300ea12041fd5389803a0d029c2c60127094e1e03a917b0c454e163418622a707234c31153818c02188a9bfc6b122f94df62ec82caa26700c41f6913300e94d8601e9360a6f713948be5379910220729bbc7e510fd465e325919705594dd62fc835521694dce00580c6a6870b149a182c2a6e32174401536f82ea4bac9b6d0d303314dae29e84c6a377137c8dd516d807a45b4125536980aa01da9b3c72103b54d962ec86eea6c71ac409b84ed22f945b641387e122d94d866ef824aa6bf01540ca8076a6bb0cec19c85d326b7005c1435359813a0b2a2fec5d10bfa446c22783faa6af1f843115355889e23529a9c5d1050d4d4632a80a905954d3e01788b8a69b228443f4903920609229a5c59901b6081a9a4c87d0fbd4d1e3f3882ca68b18640358286a687174400a8286a683005405f533f88be1a7299ec60107ed4cee29e910ca673137c1f6533790be203c0cc53358d621bb2999c1410d7a0d02364c0ab0d914cc6359833aa65f17d4379532d8c0201541fe516d8c0245b2995c6a9025a12d2415c8dd10554ca6358918ea64f010c992c5f904c5451e02f827e8d1319843444495892a451a991c3d30ea22322990c23f047a0c2298fc7d724794c7625184230abe419a94cc7d10c7a1a5235dc6bb25311dee3a8877a8def009c8d886f6923b0c4c48e531b8166087c0f653198faa08bc24e85b8a62f1b4c3729168a62b0c2c18682b504e6179294dc0db2535485e2199216a6271eac3da8694a6231bec0ba8500a593089c06892c90b594c3e11583d8a58700bc2f880771206092a931c1d30eda153a910c7c1258547ee06e80df004d47360df8751076136c61188db0a2571c4c1c050978f82156c2d54e3b8ab2108c23b905e9c27089c23f91fa9bef1c0c0bc836a98c308b462fc39d18bd316e1e582a724c50ece11680e10766384c18549d78ae607b21fac1750df613fa1d9c3b307ea4a3c97d885ba29a33fa1d9c3f5045a4b9497d80ab254a0ecc8ea914d07be0f643dd83951a064c3c5d543b3845a0ecc1ca83d8876745341fa822d25f63184680822d01c24b9404e8e3b25f637dc8e687bf19060e1c1fa826701560f7c4eb8c95199a4bd442f885b102e219447483b324424bfc14285c70bfa44ac84b8c5b0052309c2bd83cb0ef61df47c690490e961d342f588212191425e0dc81d3184e33ec10e83cb0ace07b21d9cc95054a0b2466d85d10ea20f1c14283b30372425a987cc2719b60874981c57b261547361fa92fb254a45346814df787ea4bec8a68baa87eb08b4630928f01c24b9404e8e3b06064bec05592a507ea320c1ca83871bee08845d88bad12c21f042b9930b174248945cc9221079647340058029008e0a142fe8483242641247c685eb0e961d3445c882f103d4c0618e86c106b9488630793009bef320c1ca822d18c20fd497d8b82990708b41ec4c7f8be60fb2630c39718bf1f4c1f043f5a6224c0c6fb87c1044a063411680e125ca027471d826725f608fc055928f07ea02ec17291d50ade0f7c1ec87ab0f5e0e1c2f190b118fe320c6308c5f0ea2120c0b985ab117e22f442e88e906ca0dac3bb831d0e061b0463a835d0306143c85d84e702c531fe2b787c1044a4c2c66f43f5a60637dc11292e525f602ac91083f518560f2c98743f5a4424c0c6fb82250b4608b407092e51c764bec1ec838718fe30ac3e0809d01560f2c8e68029007e011c88f8f8d08ea08cc2f983f4a39b178c11683df047e038462d81b9039607b4013881500be22f48e6911ea4434a3c98893031bee1f04112822d01c24b9471d830304ce4bec0558d67187215cc91083df07b21ea41c390b11a7205cc2b992cb090622fc45e885d111e1134210847306ca352c18e8423077e074c6af5221a44235041e48c38a62308b41c183d8a44335049108c38a61f1f0466f8c2b261b15cc9105303845a0f646fb87c1044a08b407092e51c76099c97d80ab07060e1c987930d045a038471d8303244a4c0a987c22502e64bd442f88c3101e16b40ce847500de447a986c7c1198a306c2b7930b87924882973c8bf118223e447092e70e514c2687791d8a60708b407092e51c764bec1c38df70f82089413380ab2606002c01f8047050a447c2fe860f08ea16b445f885d25ea08943e085ad117a20546448c1b139215bc1e581f11f1a41247649213029a241c2f9874b0e9a46fa981d2fd25c94b9e3cf868498b7178c3d787a9212e08641428c5b25cd37de9818df6a60f16b4982d2f510c321844635303845a1eec1ef4df7845a038471d82671bee0e1c1ec43278302009c193837c9c770c34709c7ad07bd384619583be9bef4bec070822d07be1eb41869305223e01bc85892df07b2) (ReplayFast.packedGroup 6 0x3ec588509da13a5262a50c7b30f5a1e14a4a4fc18f661eb43c285c91f8a52544688fc1088a3bbca4dd2fd29330f040e780c4a92b34b468e83c918610f1e3d987ad0bf21e1412b82930706179c860904b1d92014c1e390410d0604046b4949b22650f1e2e483c71fb63ddc468903f088a3c3484ec09d058e030417980f129053ddea1a9173107f427478643c785ea522ca41883501e203ec41f8f0d11e6030404f903e87570eac2e48f8d078e1a0c64b948d05a23dec04e82c70cf2110434e8f92878f0eac7cb8f8d0b92179c1e3948d05a23deca3d809d1eee0b1c30182f326ae3ac4a009383a90642dc18a9382a90700c49dbc0532802504c03a43c78f661eb41e387850dce321a9abc11325a123463d98461276e10ea1e3c3ab1f1a1ecc3d68c9b2902234464583bf078e0d1c64343c7875618742fd43ab87561a0c3d987ad0bf21e149ab83c7192d4d5e34194830bf2179c8258f570076137ca4a83ed1f7621cc3019356a8e3118488d43ab8f661eb42fc8785075652641e3c7ad078e521ca3883432925521e3d69486878f521c68383c719b95266a4185f90bce41048258f570076137c1f6887110e642dc3f094951f76180ca4583110c455256a418f570076179c2fc904b09be0fb443a88dd10e2213c73b8e750cb2099ca4a946d20321a8c092949887571ecc3d685f90f0a50641d5549f82ea495aa0cc7b30f5a326c4688c8b29020efc1a18c8691a30f2460a43aba082325c2e385f92096520c7ab803b0bce137c1f68871216e172434083ab1f76522c17983130cf6123c57a43aba9063d5c2fc904b1cee39d42f3865904ce51eca4a8fdb28da322c80c83ab0d46137c01d91250e362344a0c549d8a4a353aa4dc6c71a520e646b35499a24a0c8c19086cb0e3e1bf4a0c875111a151c63d987ad28e1525e3518125064552562e585c90f6651eca3c83c106da0d0c09e833ca92737ac1e58c58a9230e4c694548f84aa34a2a46cf8d05be3baaa45d401288e3b2402c840f207951ee2e485c728f5522668383cb1851521e18a83df045a2c341e58adea90b0d0c1df548380920d3c12e542b824a50aaa40c20907bd4e2e029887110f221cc85b87f70fc24e2aa3fc3130c4551f682082df1e3151ee1818283002a0b1aa3cc7b3077a0efc1819477814a0b1aa3ac303058951ce5708b1507922c92a38c3df28df08241df546d8b96171c1b693c1002e0d029d2d04105a23f720bec21302f94dee35493a4a30f461c9bd46f7a6421bda98ad16926294a8e11292a2a2cb08948b2527b862649ea8a7c315229d0cd62ef8334a7a71ef49e952c988fe4b228b6c5eb22d90dce03383728efb1efc3be49d78442275a889c487222524bea32892e92f308844bc52d5844e4b52a17c55d285d51ae01c824aa69717ac8e5529d87ae4d2a924c0db253948e60e39248a3d70f2c91c45618ac247aa2d4c5930b51244e188891292231f1448854698fae0f82a24c18528914bbe38a92eea79700bc9e553d58cda4f52938c3c9239947be110927091e708dc4794297852e47baa26c04328994ca62769328892b038c24a54678f9e46caa32c30f1379518e29e843ca8c3494c161545f8bd6517601e824aa8b7182c30687b8a8b31acc1a386f2a8af1bf41b4545585624f7aa29c09d01320c2aa28c5ab258e1172a27c01d001e045405f544d852e44c2a25c7b50f661afc753406580ca0862a24c27506fd511e301826aa88b2c4468f847f1a4d510e35d833e8b4316840718218a5df139497749798aba47624bbc97712f21792a20c5930b2e38baa1fc4a30ac23d9aa1ec6710bc94b5618980cf09124b548a2543b81a2120432f845ca8731acc3765437814e151421e5435813a0b2295ac7ad0f661e0a2cec59d25694f663e993d8a86715648a2542f838250baa18d2270b4d425e113847f212d50be11081eca85b1f14975542b8d460c82959c7c5044a4acc1fa5429868e0cf2a13c6b30ddd50962778586a84717e41a8825ea84317e41a8828904c547e63e291f8a83f11e4671539d8bf20d449ce535f805a4d7aa0ec13502d1439601f809d21c9506e01d9338a83300ec1f68871109e049419092f502a120ae415824aa82f0a8c1425415851e4622a09d0b70fe1504604e82c6a81f1fdc441540d86da0ceaa05c4f10b0d461e2729186a81304b4354939aa80f00740b0540580a6245aa01c45127ed5006301805304d512be3ed84af10414ffe1d382aca7fb1acc09a834d067d4fee2f98246a7f317e402190b4a7ef016430483fa8fc722843f153f5844a4fce3e291d927e33a8439453ef82ea08943e091d123b11f9602987da89fb1f9443a44fb8152195421f44598d660cfa22bc4fd09f6116422b88e6a7db13bc3c240d989062fe206ac0d501b21f6a9f5c8f90e514fa62fc8264a36b46d436553e7a26a13da9bac04926e94f968f4868a9b9321e43fb8dc926d14f8e17a826a91af237446b47af8f5e083c1ef539f826a45828c3c6b1230d44d61f39134a717188c9cf80749b9321cc3f088790fee21c43ee860127164f0c02a862300ea197c18a82231b914f863e0877ca7bf1db40e983c0a7bb1a9c3a88322a7b715bc3928ea123b14f66115839f07c14f5e11e823b05394f562468470a7a7164c2b586c70b523a84392537b82764dea9e8c36d21360cf29e7c05904d5228e4518854a79b)))) (q (q (ReplayFast.packedGroup 6 0x3c1a123c1d30396133207fc257018653ec1238257018603fc4794e89833a434c39248f38f5a52441ed471d820206722dfc0910b7e0aaa324c2f51f89103e0c4837e81ff53ec3d680ff07b61eb491e8679081e01bc31c828f07160e74a5e948f0c9211d424594c506262b149748b1e8c93179c3248035049220943ee8449089e3f149fb841320a5192679186831e31103e31c824305460e4ca4340ffa79e17242e3867b05e618e43d682430bce1964207829d22aa0f84181821b2a0200d412488251052209c41e884b0fc20c5c07f80f5093e41f481c8e8b1d123f74340809111e60aac2df86490c4a1c7446688c310da16b422d8d46881f0bcc31c85e7051e4eb401a82491052212c18b80ff2456103ca81522ba4560394183869d222d4eb62f38f231dde1a0c78c840f1e1e4eb4a7053cf8c7217242e3867b05e6179ca7e93cf049220a442583172952522aa82d2f51a6148ae2e4922aaa07092441290b72a06541420c907caa0b538420c8fc4aa07106482955019e461a0c20c8f18a9fb00bc01a8ea2a98b2ecc9748d12a8f71ecc3d68788a79f1a0ca628ed6a75b00f49d653b98c124f3a979d073088a3c8a123c7ad2286091a0f9c7ad228507c682385af208107be0f781f303e100e601c8248a1871ecc3d693b8848f095c0618246833f45346b0419b833e07d40cd4247848e53ec64b4247a9fa17d4a6082f30486091c85382dd062a4bcca3d86831dde3c64a418419218507ae0fd81ea848f1eb41ed94fd29e61b9ca7894c10cf2179c1ca914d048d53f63d683db0bce53f2a7fc751299553cea798cbea9fb530433c87b30f5a45341ef8785045653ec64b8c15048f321c1cb8387048d53ee16d82dd1e19091e1198af5191a53d464a8b991936091c64c8c8901a21f1c2b9882d07aa05cc974873500e601c40dd91dd837a1f9a3bec57323de47743be54f990ba515aa7bc57323de448c0f854f595ea120464654f3990e0c5457c54f195be0c5460a54c19956530464b512fa32644bc18354ef9b8e2d1423f8de2a9db53ac18a94e696ff367c1878b7ea9d7076c5648385166d53a658583151a09539e0ed8daf070a2f9aa72c1db16862d048fc8ae4a07340e481954e399ca11dc67f54e180b2511aa6fc09f01813bae77584451f2532ae655831506222bdaa6ec4491dd5536e1499100a9af128c95954b79f26110c7d0406b80d60a0aa5acf7b05a63baa5b2c0e5296920c630194011062188a520cb6508ee2de2323c3830f5a19640ed8a411bc6371c91e838b0b26089c3e280d117ce36bc96485ad29ae0f540b986fd117e22ec42e87eb11924bd4a2b81290c8e52daa6cc6fd27a5535e0ed8de31b8e1f14113847f08ba4b1c2d64cab96120c3c65554d5968a0c3c6bc54d3966e2b245a181db02e61bf497487c7044a16b445f880d10ba23e40cc92f50e524ede01693b6a9a31fc403a54cf9ec653363418f70a9971bf40b988e6a9931f14a63c2250b5953160808479162d1fb63f6934aa98720e444090eca76309ac9d88316a9832bd41898c84a97f3e943418f96a97b34341898b12a977015489954b981aa23aaa5bc6a70c120eb49cd54b5813a0c1aa59c4a1256552c68e885aca58b4b1459152f784ce09bc97b54af826a0cf2a55cc8919320e145cc54a5a1760582a51c217022d45ee8bd8074a94308b41f0549b8cf2127aa49c75b22dd523e5918d178626345aa45cf1901f63b42a43cd0b06262c42a3ec48f023551e69598d22a8eb4fc42d65419831209bc1bf53eb88c21a727bbcf770b594e0e37e87289eef22fc37e93ea8ee711fc6a443ab9d4216b212bc3ab0ee6095c46847738bea17e47d2425787563ddc3b982570c723e9246fc6850e5223e446f4f8781c20c1a12bc7b30f5a1e142fb82571f0e0b7c1688f231fc60f7c11687409f0f17dc1498ed704aa095c3d683df045a3e1c3a094a31e453e1e10487b3078252523b9c7b30f5a1e141d58f770ee6521ca4447738f661eb43c283ab1eee3e1c7d48773192d43062118c928ee73ddc3d68659229a0f7c1168c9b192a2bd43b98775228a122484ec8c111c21a127c3c7b30f5a1e14a0c4f77a09217dc7c648d18f5a0f6a1d5c7ad07560f6a1e3c3030cf50eae1d5861d0b920f1c46885f91f1a52341688f7b013a0b1c181829f007e021c06048d1878e0eac30e87b30f5a1e142fd83830b920a24149825704aa3ddc7c388d1293620fc16f94931dde3a8c18a831129053e1e12a87b31f0e524c341831506223b44a418fc49f0f095c2e490c11d924104224909d1e193dde12a829305120e0c2e494751f0e3ddc16f82d129260c541889383286a3bbca418ea2a7073eaca418eb69eef17242f390c11d923ddc3018fdb05ea4e0ca45547584aa0a4c1c185c90d06524c8608ec91eee04047ed8fc185ea520a7c3d3a5286a51f21e3c3ab0c3a1ecc1e383931f0e3f0414f947508323e5aa3ac449010e020c775874129313f062e585c90b8e1ecca3c836d067a005c0e5828706060f027c3c393078e187469486831f2e3e1c20c829e9f0f3e342e585c928ea3deca068f87074e34721e3c25704aa17e41448293078e523c3418fc129421ecca52949b0b92171ca558b1121ee123c33d54ad8412084c08b54ab81e20c4c68586792953453424f54a7a0ea1114792549b8f66526aa52c5c91da2427478c811d2947) (ReplayFast.packedGroup 6 0x4746112814d23a23a6a903c40b240d55360ba92b325d61364a5854f58eb6071c29c52c5844a560c45f88af101a1bec0ba850125c606641f9802d00e9474eaaa8bb4a18313fc95d84a1063a1afa3c8d4fd1d3608945c2472b8f5a450c39587ad04560f841ca866f29e51cae8a690c08e4f1cac3c88726a183474c29291d3218232528e9c66f0cee03fc8e986430f5a4ad63a283daa18319bc33c8659258a1f144de8c972a722bd44df94f525924c5c95a85812181552637d8728a9eb19bcad682250cf253d4962958311761f142c986730cee0bcc07f87ad0cb226f464b9539137e326c2f2851319221bec9918c8b2a964acc25082252b0622fc47c87b30cb21ed4a1695490d820ccc35f51d3a3a61eb4aa6873f07b55536337954d29e5474e33795ad192a19e4339867705e603fc29792c5044a53d4ac188bb11221f1427c89bd192e54e457a89bf287617941f7951b260e32249da86bd23a64372a7ad4f52a7956b6aaf8bc4a58b4b146b355ab8f8256aaad2c5a32b4907d63e286fd0e4a23f447a88c310da21642d681f703ea11749dc836aab5715bc2d255a9995a0c3c58555a7991a492464940ff8f5a46dc07f55a5890a48a2ad1c0a1058d568691c889391264922acfc5530422143aacec14d1879566e11281732aed47d645e80b7102a47d2accc6c717bd565e7ee82cf1f2d56563638cb6ab2711dca284d2b9a561deaac8c4e30aa5563e0ba87c124ad56363a682692735562e1df8d3c9eef08847bb51d3990e0e1c64444bba42a474a07fc0ff251e12eaac3c1bf2995559e2898d22aa43144c88854b5837e05cc39a50a7a14e52d2a72c14d03dd12ee07f95670c6e560425d5229962e11dc58f44bbaace03fc3d69521097635d6a8981da89774534ac392291aea559c07f80c32aa62b24a90866d0f661eb425d8b4929f61e142fc948c89771ef459d8b4315ca08942b791ef016e0f2c98588bb29ca53dc59c889103a6053494d8b3d0842154c25084bb25662cfaac4d36d0e49561eab38d750f5a544c5885585837e1d44934524d8dfa4c8a914d5670f5a544c6ba80ff0cde2c9a6bad5670f5a544c926830f01fe35d4337866d229a121423d8d8c9aeb493418780ff0cde2f2c6ba924d061e03fc337914d1aed35d6ab380ff1aea54840ed4d758446493418780ff0cda19bcac188c1030e35d461e8d71016248a26bac0fb01f2088cac188bd102a22ec44887c5249a0c3c07f95670cda19bc3d98659187a35c4964845d0ae2108421191f51aea35bc0e9855309424acca8d93072afa35b2926d5670f5a544c92655838f8a16b2926c0ff2ace18dc926958188ea1a5aabfc1db25d2346a926d24d176955ce8a68bc281df007400b80eea49b559cab980c3249a30c2a90c6372a420e742fc86972af71064151524d81fe493469380b30a465554abd557d8f5a550aabdc4971b6246e476e5579892e1a5a926c0cf01fe18dc33685a31a3e27a40598571249a076ca9086d90dbe43442c795551dbd49362b880b304461eb432c87c50b4e4b244608427030e040c0398071249a179c0a68147001221e41f6524da49a552cabb524d83f649340f45577a3a2169aab9d56701fe1eb4a89866f1a1555ae0c48380aacf03fc337956b2ad2430c06195672ae62b7c1e59575816e3c32ab9c30f182e02d41e58f0caad703fc31a8697092e19b4337956b190d55c62a8956f8aa655b6271858eaad7430c0618b9915ea32146468c9b182a02cc64a80cf07ae11d43d9876f0f8247bc45d8891253649242108c93192a459c2c784e30a26154c64881b922c955a657c830f1939559e657830f1619559610e87bd0ae64f8669593e0a073021481c55638f5a46daab0c4991b61557e5cc83151585557641087f0aab705e427f555996ca494aaabcc59029a373aaaacc31029a3482aa9c39311a15546a8994c0aa9f358c1c28d34aa9b1eb43da83970e8d552e1c183daaa270e4c1ed53b7844a1f1ca7495392a26552418a8afb02e623cca8093b72961552611287c70b5a22ec448859315ea26ec64492c901a250ec1ea817311e654043f593b900b252c40398123012a4eeaaa3c7ad070e0f6aaa2c47f19c9495692a92e8aa771224a9d554387160f6aa93d5271ac15506a438311062a2c9aa9fc38f0e8d54f63b98b20aa7711f458b553995fe0c546465537960e0c5464a5535844a088c58354e9a9d24b12a99d12323b154c63e28d04aa5f31340a68da6aa5b349ca808d1aaa5701549969529a81e01d2323c6471689549e5bc830f1b355496578830f1891548e6f192e91b5d54863d687b5073a1d1aa47d48f2a3f0c4418a8b32a97b52f4188831516515476a8e83150626344aa8ecb2f06222c7aa8dd4c3277154660b987c325d24bb4341880f11fa4e0aa8bc7c10ad64762a8ac1870205544e23e8225245554460a284f6aa1f0c948bf550d83f62462a85c17328ad1fce03a87df8fe61f7aa84c31d28ad47d611083c523e9541e2a8854b039a45f2a82c5550f0d540e3e29501844a4c1aa7ec7c70b5953860b98198a98b1f1c2d248df8f86237a2e2c5c50d9552a62c08786a91701548bd9380a79f42ec0c553ad8dfa0e14394522b8f8e42742d640ff83e603fa6a9c56f1aa5470e37585faa1a716b445f88bb10ba224422e95051a9540e6071848f238540c61ff867a91e711f49744257a062)) (q (ReplayFast.packedGroup 6 0x54162e985d90cf553e639285e90375515e31f95789167166491c875b116506ee37e817307ae1ef410e88590fd6232497a9457037656320a4d14d029152f60b986fd2b1151de23b9248a1c744a4063804302392f063d987b70f6a3a9c871823f04822f02a32c37d06f606141415445a8ee0efa0a4c1f302914f76a7c8802a5ef085c08d4bc1a5ee0e020fac2252b063a840fa4bbf89422efa0a4c7ad029235d464c49658726076a0a4c7ad029256c464a41498f5a05241ed41f58f8a54b20a4d3dd03ea03fc4b28bc1029230525e0c22507061f141c583931a3634a44f689eb0cda3a9ca229583117e34e4ab3414995ea03fc0a494c1190e48cc33682250f8a1ecc3d68bc1137e43347538c9b0dae1e1c2b8858123b2569445d8c851122569a919c7ad29022eea866c7c5044a15cc8ec8c8b079248cc6454bc1a8ca279a5ddc6690f660efc1e08241065a0b1c0108ea692cb1f142c981f5029203fc5e28ac5176625944b38b85173219b411380cf1d4e0e2c5dd847f219a12f45e088bb0ae216aa5e0c3d70cb21ed4448924317820fbc3f5816d0a1d4f763d693dd07b550f62058696a833102c28753dd87064f741c583931a4e076c5da8d211862346c3e2817323a14f761c18c99182a32543e282211732323c2b68e9b029a33048e888bd03f605cc40a81e901f62c4c1c38c86a7a705140f453b1a39e476297bc211078548ee25083f4a44708949e950c1829a56226f2c04502c1356611e824106f5343e327941083d708748ec88bf117a203440a81eb033128169918751079224143bc48b39166233a501c18d0b4614ba4ffc60b0c8507d60f981f48f230e2ca50472b8e56550ca5e472b844a1f0c2d688bf11f219f4a6083850dfa5464037930704ce55041c98de50e5119de33a943c86330c4c68741f582921eb433e94c12a2655020a4c0ff0e5607d43c881490a4a19bc4ff866f0f5a35643378d670f8a280c50291690cf2352411285131aae226c69b83851a7222fc23b958282931cac3c88c610cde07d439582f30f2203c418c8849109e03fc3d686771ab219bc6b38d4f1aae27fc33c866f1a9216645018a0522d21ecc3d68659044a1f1444d8d37070a052469c8d69117e34a436a950523b119de33781f50cee22562908bc48cef19bc0fa8d4f0e561e4407f8a03140a45a433986770f661eb43da889513ff352c6b0414982e61bf41ea8d5f11fa23d4407885911920664a2b814927b922566b38225112a34dc1c286fd27a634a44ff8d688f2319bc0fa80ff0e561eb43c890c11ab147962d690d39a7222fa860c66f2182148c6b050c18a4a19bc33c953d1642088c5018a0522d2359c3e29583117e144c6ab889b1a6e0e1469c4791a29a1e427c3c32d077d37dea8d845c9abf1ef436387249a670e0c8aa479181fe1cac0fa87910cf219bc6a48d612a7a2c8406886591ace089c3e285ad1176224422e88bf10ba280c50291690f5a1ed46998d59a47a2f12699c3ef1ace0bcc0c692f70a5e13e4a8d92f51a6e062469993b49aa3004c01080c49a97126491141f5a29a07d269cc8f921821b049754d338d7a0e025e0c7b30cb207f40dc81c108b62f0421084c30aa5237e31088de9a6301140b14bbf8d821afa44ac08704de06247c38381112a0ccc9da9435081604725dbc7b30f5a1e124ffc6d50f09225612083e70d7a17920fac7ad0e560fcc0fa47918e5614d63d683f3873a0f6a0fac72b03ea1eb4ad841f58f2219e4395889511361eb491e82f30cb2164c3e381f51ab22f1c6a58d3902ea08941ea87030b5a22fc45d88af10ba232427f850109420fcc1f8853516464ec4a5083831bed14d62c987b30cb2034496487eb084214d40dc85531abd07d63e387910cf21cac44a889b0f5a48f4339867705e603fc32c8d3101e2528418b83831092213485b87f51a662eec5db89ff177e07d436090c1117e53f41108b849a6708946999257296200b403a804f00aa014c8694d318f8e1e4433c872b112a226c3d6923d05e643346a88d30a19b164c3d9865917762edc5628bbf07aa05e437e822701a216b496488bf1176108445788c90fd613fc29a81b90942154c5e04d518cf21cac44a87ad07b608943e385ad117e23e4395889b0ce619dc17980ff07060e4c68d86fd2a021c94a8d89ed13d61b0486085e491370e2c8f2826f21991e4628f87910f6a1caca0c87ad247a2f1c6b18d390f8e144c0b9954b1aa2474461c47918cf21cac44a87190f21225623a88951a8e120491d8b1e912b11d423e848924762c5a3c8c72b0f6a50643d6923d0cf256bc3c88bc31a8e34d4aa78895163e0ecc69348958dfa05cc1ea85990f861ecc32c80d1044650ec44a889b112e217440887a728ae06e41d6831d2b1534c63e182250b5a22fc45d88f9112234c4ad983852a5b54049748de927051e46ad787c30e561eb491e86790a2654b45dd8bbd0f2222ec448943b158a0ecc5da552d8f5a450ca9655b5882e0a7aa96c7ad0e5648f43e182250b5a22ec44888bf11f256bc3da94190cf20bcca9682671a624ba403795b3070a37949c155b387060e4c68f943b29a534c6589943b1a6156c6a898d26ab5f13e4179951b2a5b1ed439594190f5a0f6c91e8393176a1f0ca9649ff92ca259c2f249fd93fa27fc2f2541987165062ad6c32906f9430638181790f661ed4457885d2181) (q (ReplayFast.packedGroup 6 0x2efa8fac2510bf547c611f823b05d547963d987ad0b021e22869c2ed077e0b2a857c22129ed37de2e4867a9b3b53646264d878df636a20bdc7b30f6e1eb40bd4d818c9a10ea6bac6b322b934e604d80990431316e242847715fd06ee3d691b703752df604d80c496ef193c1634b678f8a08848f24b59814a08620bdd185050d055e0bd8157004d281637d8a04968f08245a34b5584220df25a9c64d223506ee0f981ba96971ba43c34b2f801a0b1a576c045018a2bae00e816295d313bc271944a95cf0e14aaf48cf8f7a15bc8ec464788ee169a0ddc1490f5a06ec323830f15861caea898ac88e3b15cc38e46478c8e06ec39548658f661eb43c292970d6608248bf472b97361eb4a898bca8e3b0f2c62d86a7a15e1dea0ddc64702921eb40dd8d752b510a9e369878484d315b4abb41bba29a06ec95281490e3a0c3c3d68269160e544c5a142698d4e06ec38e864702920c3c3d683db04d22b941c98ade84d31eb41ed83832ace1f1411285930cda1dbc0a4830f01fe1964869872b054e0e4c57f892d15f609a457e42a792762cec59c8b3704d30a9c0df817304d11cae3d683df041219b433483d70f6648cc1e0917f16762cdc16380a921f2036c0b9855318862d02353c1bb0e56191c95286a68eb3164ca4989788b8b038c043947c84d31bf41eb80db253a211c47e88cd05fe4e0c39287550eb209a42f485c48d4f1eb4a60951329aa05220ddc71d0c8e06ec353928f0cda052418783d701fe1eb432c87b516fa254c4a88b63160e1ef4753859916860e4c9198aef07c22d641058c5b0ea256b44328b4f0dfa233a353c1bb0e56191c3d691432a4d06ee0a4871d061e1cac32380ff0f5a06ec3538b2f24664a3c3d687c5044a164c1eb86590f6a24a45798adf12562ba475383930ea20f8410595ad15ce1bf41c294d911962bac69c851315d92cbea928c2912870e4ca5046a78e561c740dd86a7251e05241878ae48d4f1eb48a18149061e2bc20ddc71d0c8e1eb459791430f8a08940a4830f01fe1eb46c0923303760e0c1c283e104161a9c5a98b4b0ae64c2462d46a78f6a56b41be8d591d4e0c744ad894724e215cc98441bb81fe48cc33687c502920c3c1eb87ad0cb2434caa381bb161a2dbc4ac895b16ce2d7c5a983931d4e036c0df817307c2310c39a8209276e2dda0ddc7c5044a164c1eb857323b222fc45d885d11f2218c62d894316962d5437e950b01b6232439286a70d8a06ea6c0c7ad2aa12cbe38e87ad22862cba621c55d03821cd25ddc3e724c62aaa597c1490e56191c3d694d52a9619b43e282250b26052418780ff0cb22d24ab4893d127e2cec49d85731d4e036c8ec869f117e22ec47c886318b62ce45978b370dfa53e49c14b2f8f5a1ed41c5833307c2082c1be471d8c8e052407f87ad0e3a2cbc95283db07be0e0c1c9821b041232ac60b8bbb194232a43d987ad0f8a434c65286e90f0e15548fa91d8965f191c6bb871d0c8e2cbc6218d71870a35b2621cc430c8e1c7459792a50cd619b433487c501fe19645938a0d141e35c46b6847f2a5a17940689501117e22ec69c8df69887191c3958d78965f4a94ab148d18ae247c238ec7ad22861c741c188d08e3b1cac32395670e3a3124623866d187a2b8c61f8c1718860e4cad2471daace052407f87ad0cb2087438e866d2b1a48cca5a8b2f1b3a36346c08d870f7a1d442cc80d107aa561aa5ad513296954ce2b9953313ad569623f81f4a96b1f1457b8caf1946327c650857301a20f54a5a558d9aee2c9c6be87c50cda087432c85731ada28345078d7123b23a9c23f80d1117e34e4a80951b28a11c7610e8d9b1b4253045988d830f8a15cc0b994d523b20e4c45f81f5101a1c72ab3d5472ac705243d695432ad1434e3e290d2a91f193c162472b8c8e1eb48a1948f0e564534a8e472b890619f4a6087ad0e55434e112856d21a6053474d91d105be542645e81fb102a07a29b6d36d0e51191ea8486470cde1eb48a69562aabf1ef4aaf556399fe544c6f1555f843a0534aa2c6c7297954263d691432a1154e60a68cb6aa1354243d695130c8e45340a48315168554de8a68952aa13191c8a69536a9df05cca8454d3808e1d029dbc555221542968529170a34f15c448c50d3a3a207ec8694bbf844a560c45f88f90f661ed49598bbf25d5191e3d691430c8d434e0a691a6948b15cc39a4965870a07d2323c8d1148a25949db8a450cde0e4c5a28a45276e434c1c985a30cde19e4a77822707261f141c185a30cde19e4ac188bf11f236bc37e93830e4a17a432353b78292434c522838307260c5433c93b708fa2cea9dbc3150b460bcca6950d3913629161c18a450cde53a4ab193b7175a19e43378ce516121f14337867905e61964a96953921a6333aa9cc7c52a8a54b40688ccf117654046fbc8911bed4ede337867905e61964a9c955f08fa4edaab1c66f070e53ca522d56303e629129f8d5830df64fc2522c66f029203fc3d6956722d22914468558b92820e144934a458726291418a893eaacf08fc11e8307041a0f841c98a43062a24f2ab1c1f301fe19bc0a495630f5a08fc11e9281060d558e8b4954f92620c544ef54f1a9e230a2a74d4e91a0914d66838315161905260a485350f5a0f6c0a48397190d55066308c9682af055c0db553d8c7e0a8aa96c22708fe16b20a4d5630291) (ReplayFast.packedGroup 6 0xf6c1ef838b04123694a7783be90930bfc3d69513090a3174a3a82ff11be1eb4a898d7d07ae552c32c87c50cda1eb4a898dcb2592108406882252b0622ec2c987b3016615c421192e32a1237840c787eb037248d42a994b31bb10c6e10483e085ff07cca3a8d8d05fe1eb4a898ae485ff237c33e81bb059a0c6c42687f510921f7441e87ad03e6552c3d695130cda2c9c59d847701b608943e28a0b1176224442285730b261eb4a8982cd0cb21ed45e6845b258a43b498382ff166e0ab41c583c92b0936363d69513169109b602c826c97ab49a445d48df8f5a550c46f468d8af21a32505c7bd21e11a9e353926091bf45343d6954b11be06ec6c6824d1b52237c0dd8d8d049a4fc446f9475037636341268485044e560c45f88f910ba22ec3d683df04121f142c987b3141636bc62c8d7907aa1bf40b992e92a16033c39294b101f60c743f586c1077e07645db8bd491bf06ec6c6824d03e62d0c0dd8d8d049a07ccad888de9b870ffc28748df83e606ec6c6824d29d6370c46f8ac89b8706ec6c6824d03b536360dd82f102f705ec3d6923c8e5703440678d8c82f745340bd872b0f5a544c5f24bbf807e02fa0bdd14d0e5605ec3d6867baa26315a305c09d05d105ee5df860b037607cc395866d0cd2446c33d94750f6602ac3d69513168608745798d771b8a033c23d817b00de00fc08180bf0ff61fe404d88af112249246ed92350aa648ec6eb417b8f5a550c3d695131bce1ef43d986591b5a05ec0b9829f2ace0b94a4083c08cf72bcc9a087ad0d2e0f6c33d838b05d205ec872829e9167157c4594dbb88f638326dcc68321192f4683f85af21152d9e6d48b66977f1cac5df9553229a36a25dfc1f30e561eb4a898b67a29a2d0a395c60b23ba56043d683db0376435c17287b30f5a0f7c10483c103e6168c8ee823b0c161a5c33d866928e20944127838b07061cac1139513247a19b433594750f8a02ac2d688c1030e2f4407c80ab272202fc19c80210bca089c3e285ad1182061c5e888bb1162164c32c8b672b660f5c6278bbf24ee2f6a5dfc7c50b5a22ec3d98bbf1b71313e626924d189d36e62d185930ae654240c787eb1b7606fc91a8db896cf168c3d98c5d1b66370c5b392351bb1435e1c583830e56089c3d6923d23ba19b4a3a87c50c1602ac0f985ad1182061c5e8806f2a311cae8ee860b2b021eb41ed87ad03764774a3a85a30c1607cc3d9872b04760b9434b83df0cf6086c10483c101561eb4a898ae516722d241e490d68e570e2c3d6923d28ea182c0f9872b0f5a544c92a8b36ab6f089cac155b3987a49e46b755ad8ad213825e8c22702064b8c06880cf17a154561ab83590dae058a33dc24f0cf656b28eec7ad247a47729c6c251054547763d691dd07b54b8e3e285ad25c623041009514a3bb4e341c1838b23ba1eb4a8993f0aa332bcc98451dd8f5a06eca8994750c161ecc24282272b0622fc42e88bb0b26282c6bc8daf18b20f5c067817324aa542c3f582e5063a06fc1de8dbe9417089cac188bf11f2217445d87c50b260c4c5058c3d1ada0f540b995192a02542c9c194b101f201c40399401024a1fac8ee8838a71b07cca3a938d0e571eb4395538d8f5a544c9c695b189062d129c6c38b07061eb4a8988df8cb21f145728b37168a1bf40b9950125d2237c8e8938cab5f23a43bb52558f8a4954a8055ad8cd251c43d987ad049e09448cc8789017e3a9c04d82a70d62154c2c35509844a169ca849576a8eb554c0ed530d8f664bdc8618ea697ab1f145ea8deb1b7e4c3462c4bd58626122461e8d6f17aa35f29f8cbcb06262f9a305c7ad0c160f6a86bc7c515ca2ce49868b489eef1f149f84befa72237920a0c14109992d561928b55077d2f562b992508c1718fc3054bcd8f82514233dc021017d182e1cd838b072618e414a838303e6076c7bb914d0822105c305861d03761eb417483df21ae0274327935904360824106852f0cf653dc236831d21f2465435983371bca13dc2aa8bef17aa12145e64bef97de36a66bb83131bc52fbe3e28bef23b222fc42e950b1b513dde0f982950c720e4c1c5839b03b60e0c8a68411082e06ec7bb90d78f5a1ed417483df013a082410594f721f2143a7bbc1bb0a5e182c30e87ad05d20f7c04e864f26b2086c104820d0cf653dc23690f9232a1acc19b8de509ee15545a187c523b23a84ad641ef902e07ba5f7c7c5044a435c37d810128e92f363e28f77044e16b445f88f927062fbc1898bcc9eef1f145608f771595240e4818076ab5b1ca49c18b4d8df62d325eacbd518220c4c56b55a985d20f7c04e820929ed4d06008801f017d2446341891095e7002c9a041e583ca2bcaacfc7b30f6a567aad3c0db05fd56961e0833e9a5715cc695558d864a4ecaab3cc571aee379c6e28dad2ace36f2ac3c24d05e155a6052947caacf08741eb81bf0ea21bf42cc93a0aac713942a7555f826e058a1b2c17306c9442e885910caaa31ecc3d6878523ca1bca6e1cde11b96370c2b29238898313042a955479dae1a0c76855278d660cf2a92c0e308d913062a884c10b1d53e606f806ca9ef1ecc1df947ca9ab015448b54b5805e43a412254a389a2163aa49d449064d51f632782ca9b7707040df8dbaa76f082ca514df78b8e37da984c17b053d0a9e3d987ad054d4bde36a9198a467082c97b4bbf8f8a))))) (q (q (q (ReplayFast.packedGroup 6 0x578a740c53d08823a02aedd5db1d31578e2ca85970b26385428c8e1aa31f13ac8c753ab89d64eaa030c5990b2e013403095e2a3c713548f155e387f239eaaedd5db09b6135422495e188825782aedc5e70892111c22095db2bc2478e1f691e32bb957862e495df9d2a3934741933b1d1d57762ca85970d4212c2aedc03d1d2e17dc73055d9807e4434233809f0a8a086408880beabaf027c01355d58132027c41d533d8b32165c99e55d38b2a165c09384b2aba31f7499655cf80aa0fe2ae6c82f27950c863548320ab971f3c1ed525b805601d2280d4fd24b61402ae4c7c70b554f768fe85c7242904860918121024a4f72ae3d48f26a220eaae2c57f1b61171611685c4ab871c2c3dc53c581524f123eac7d50cda16e41068470a74f003c9d35095a12a0a1aae0d5c1162202dc57255c1816602d461855bbab760c22adfcf6d08863d7a074c30b01d20a12adec6c703b5039634e80e508751ad635c86b50f713e6e26a8f9a81cb039418555bb81ca0b22adcc6af0d5a1ee2ad9c21f079602c40f650e18bf21bd217ec0db05f91c1e0a6819921c213fa382c7070e0a1792ad8c24d06bd56163e994a0aafb012412e407b8f8e089c24485ac80f301ec0008078a36b17bc44c86a3236955a630a87b8aacf4c8401391b100be0c32aa9c17f036d404e33088c89e7f3cfc80984df1e71402e80584d71e7155462088470aa331ecc3d48694aa1718b431a9120aa134d64174534781560bb231bc7b30f521a62319c6330c564482317c5550b51055631786372241053e0aa8003029d09169a38244a7e30f8c9f854ef81524d447088026a227137c6ef437382720dca853c313222522b62ab88ac85af429c16b43c78c9e0f1a928c5f324a135d61a58d74a73f0d249cf52f78eba4bdaa71c7cf2a2552f61c2950aa487199c921440f8e2a103a035c61900d551c6326947088af166422b539b84724e6a9edc7bd27b54fc630885e4a22f4fc488b54bba066112478354b3845e16e2a3ac1130d2d42a620e869685af3e1485482d71dfd507e7ee8f1905ae3e5aa04ca9d154a128c54753f18892110478a53af992a32346448c99173223cc64b50f18aca15c470d500f814e15240ea4bcda1e22f348075307a9c6120ca0f4f3f89ba136c79f46138c260a02468c7c711a142763e3909d0b554b8e9da852e878f184c1e350318bda015481852c78bee27fa957cc89192a2e649748c98a4d305cc134c221029a09a292fc3a726f53e9e11683dc9bbf4fec2f9803d1bbd3d362f78fa69e933d3426a8f489e6f08d43018f36932b0d7c4ca8358a4ab3b442208ecea4a317ac7d2524f88823e4a926c613050548ee80b84df1e7947b6273955ea06b137c26b9034a3d3016411a809722c5477602284eb2abd459ea5d8f7ea1e3137c80750ef801e4eba876c6a10d9543a6110924ea187430c36a8ea6a1cb19c48869524a1af014c81850ab86062dda818c02f21d2092a130c46504c13ebe02a80531f7d3d9e01d84df22491af602a80531f5d050635e81409e6f0e9ca044be984422fa26f0cde11ff5383637385fa9bc33f4416a8f849bb30b647e84dcb8f661eb43c290c30daa19da6dac22124a136ae963929a9b5308ec12980269b4b053410e838529792fa63e38be89b1b3c6482082d91fb9314609d84c8989f004400f80c497d3120c8f64be189aa3d9a1b3c6fd06cd2f3626a8f36967747a43434995826a058a46fc7c723d9234685585a690db0874925486585620ba242fc1370d7d21263d987ad0f0a430c36a91688f6f47bc877926089830734260472b8c2240c233dc7c5075650b2323c64d08c210da04ac7ad247a025217fc7b70c9e0b2cab480a1043107ce11382fe8393459c225906e82f711dc4a44129a4924b1c323409591be02540dd817b05da04a48a687b322a647c4336866b0cd21a740e4947d03e600842c382a70bc907263d683df04120f6c1c5914d2b0e21940e4917f004a0cf217fc0b311a107268f8866b0cd21ecc0949199039217920f9c1bb02f6561c3d9812923320bb4aa895690d62154a0e4c7ad0f661e2415386b317d2161a04ad14d012904a612882f0812b1eb4a89809517ca02543d6951311be19b409481c908f637120e4c0950f5a19ec3d6954b11be025409481c90cda1caca3a822303e61ef43d695132a8635dc1eb85990f661eb432c8dad02e6559c1ef8209077e0c7487c950b10be21b4103845b038210842a98dda83e71eb4a898dc483931eb4a898de6825302543d6951303e62d0a04ac8df012a04a40e484850cda0bfc3d6951317110bfe8f788bf10ba15cc3e082270f5a544c3d986590f6a2f7493b80d128a22f6c1f783db07be0e0c1c5820904162f641df831d21f24aec2878be083931eb4a898bea82531eb4a8981f31591025617f94751092121446f866d16761f143d695130cb230f462883d7019e4b24abe8c4d070a26541129583117e23e442e88bb0f8a164c6268c4f0dfa05cca80950b27060e9446487250fd6180c35181290e9e1d3436280950392207a59dc7ad2a960894ac187ad2a26237c32c8b3b01a22f34aa186590f8a4b2421087b324ee108c6d18dab03a6497a5e6c2252b0622fc47c885d11761f142c983d50dfa05cc97495012a164c8c39287eb00e201cc11a86a302520c8c0de92ae967722fc42e87ad2a2619b43d992771b6a) (ReplayFast.packedGroup 6 0x1a4e0a68d332b110fde03085970b260fdc3498c710b2e164c71885791d2914360e98e2f09961432349c4d10b1e0fde2ca85930b2e018471284d10002164423a87610d2625f441d846b01c60fdcadc917d2722445a4bec5970b262a6454d8dcb1bad1a4e2cb859300c2000434985f90bea38346eb46938b2a164c2cb80611c4a10cc000876115322a6c6eb86d51b9617942ca85930b2e38942c884751cfe516c30a869308e238b40718e7c92a3519c297479383a614363b683be87f30fe42c980610b2e1434603852d28811c1626b8e8e8a1b165c1fc859300c20004a20850d18e11a362c895b88a1b165c2c98a991536165471286c10f3a07fc0fc87951bae1b8436e86d11c6219dc34683c9079637ec6aa850d27bd0fe6030800108ea0fe2286c2b90e0a43fa1fcc52b0b2a165c2948e29181631d42bb814d07f215fc2dc8e5704124d8c86243f989a21bc4a8983f880c3018428685190b2a164c28f8e328a1b11d42c98795040607e42ca87a100021e4c07380eb00c214641ff850d0a42134400086c10f4216540fc82030f2a164c6078e490e324ed435881410de643741c48cfa8a1b2a8455186c10bea107c290806f181e3a241c283831be6376c67d871501060c9a234c5f50d25018628c846908ea1e4c556850d08d610cc1f287110e121c542c880012b72038c26885930a422d3c2f2895112fa26b4011934100c12d3e00086c10f4207e410187950b2611d42fa8693083e2dec0378df5090e2d3c7488ad69beb37d47488c108a1b1ec428683f6955b085c2c884750f720ffc287854708d511a63c984692bbd20661c183e08f27463c28c879308ea164c1ff846d27aa11c440c8aad090e4a944a84819903257cc29e95da903310d41f285091032060a8c7c51909a2163caed45cf8b9e178437650fb960e121c67f50d5886a0f940c18027098a57ca748c3851d1139fe2c884471cfd206674784d70892396c0228e4c8d1b15e440c868c9cff1ee42a18e948f2711d43c98e9109a2000436087a10b2a07e410187950b2611d41f285190a42147c1ff8e7f154238cc6078471028219dc2fa841f00de57c474450c78bea1bb274fc675080e11c2748c0010d821e842ca81f904061e542c986b11cff1464290851f07fe303c71993b51c9337cc1c29589029a31e20e6c1cd004d0fde10984670aa501860a680b31c9100062cc85950b2e164c23a800107ee01847128e0b1cfe1414235846d1d031eb49404e7f88ea00041fb85990b2a164c0308e0b0b2e3894af48e0988d611b43da8b71842e143a030c001231e3a6423a8e0900c257b4235846d0f66130e109855280c33824000847516e211ac23a80011c122dc4a9283e707ee01842c9866d1cfe130c33b8aad090e254273fc5970b2639fc7164b7196e2463c74c841109b63a047484e7f8b2e164c23a95251cfb121c5b94e558ec2154a725c46b08da1ecc92e4e2f83a64902704c5990b260fdc74c800116e2165c70285211c952dc61fb800100c211d47048b709c574eb486394bc9c1316642ca85930a2637fc5458e1b151a0ffc746959f098619da5b8c3f70002463c0308e990b3216542cb859308ea2a6c7128e051532385c5b887b30cee12fcaf68553042611b25b8c5970b260fdc70b85251c5e149c60385991c0a00048c784751076083470443f78a5214648c78e990b2a165c29583f71c52576460286c71c561f34637814d16e20e0c87d43f780020fdc22084471cfd0fde29585230a32000474c8e4b1d320fdc00085971caa11d423595250cda2da42438e189cab463c74c84111d0257b2725c44709aa112422084df1cfe392c72a91dd1cf93a36235883b0a0a101c10987650aa539e6acf846a8ecb1d943b485e48003111c0008e949c8310042384e098b2e164c704838319ea1714a348b73090e38b2704c5970b2611d486a806f243a2dcc2438e2d1d3e33d25b8c7a103f2080c3ca936c8bcf038c23843f98b2e33e21fbc5990b2e164c70285e70a5215fc6fe8e070d8e3822000cb710a7a3a3c74c918f16e214f4af68e79083a0fdc000887f11421354aee43f7abc63902000c5990b2e0fdc1fc85bb0002478a73cd5ed0b32165c73c8e8d0bde13548f195dd00024d341fc55ed882610447228e8d2bc700c4713c5ef23c52dc6af18e990b2a165c2c98e252bb214a471486c71c5657b47138487254a2dc2af6d5e308ea165c2ca85991c0619b42c98e250b621a62af1d5ed2bc557d6053843ca1ab1e840fc82030f2a4352af9c7b508ca143aaf8c383070a43746f955ed8a32144c74c853d2bda135474755efa54a02faaf6c53d1d1e3a642c795dd113a23ac2f7876f21d9008e008802302c52bae0068aeaabc7144c28c8586898f1414271853d28c6176426355d98b2a165c2c995d91c29463e2248e990bd2463c26a91e32bba00c444f8e4710fa4cf42098e7aa31f463caefc4411d05463e22384211d1e3a54aef853d0bb2463caf18e5aabd716642ca80970c9610c2af4c5990b2a165c2c98e2507fe382aaf3c5190811579609a81669ccb1a0c73255e1859a030a030c0612bb7111c74a55d98a4638922f3c5990b2e164c2918e0480c31124aed8e990b9e17342e485e70b223934af084d523c6577401480310076227c43e933d0882396c73d8e471d06018404f911b004e04c4aec55e18aaa5782af1c4df09c6)) (q (ReplayFast.packedGroup 6 0x38a605184630871386e3ee93c29c3305cc9b894bc9c2f0e6c9874e15843e02cc93d4e0f837e0f240f64e0d84421574ae492270a7137ce16180e72b8d300e29e93288e1b1764266459f8b3e1c32600c20d252d2ff693081bf0f6e219c23a8817023202ac4eb48b7854a4d1a44bc6bb068107de211875b038e48e429d88b703ee225c22d4bfb9f9a3f9c1d38fea82170154304807528264b3a082c10503ee042a5fbc3d502e6204206cc0d9182211e45fb40d988ee03625dec559084614ee2d592270a752e965de8ba497e31f4c5f6c39707b52ef65de8c0107e71f4c1f94bdfa59a11ba5decbfb15a22fb45ff8bf1177a2e2c8a68bfd23d6300c5ef94e317492fb68a68df317162ff45fd8ad117e22ef4058821f2b0623040c38e0717a61f5c45f88f9174a226c5f686fd2a961f14394861d2389381e18780cf020d37ce5fd8ad1090a37ca702c7d707b537fe23f91ee9bfb1d9c7c34bf1974a2fc41c98bde9bf71d8c8a941f3890a07ca5f8cbfb15a22e2c8aa8bfd2b96300c2b98bdf2a2609343eb8bff091245146fd8bf10f6e0a941744dfb97f62b448ea915117a537ce8a68bfc9baf1f5ca504bfb97f608b41ec838b17492fee5fd92a518052fee1168b8b251e2ffc6eb8bbd1be60f241ef8bf10fa62fea6f9cdf31beb1f4c8a14df3a51e2ffc6eb8bbd1bea37cc3df8bfb0ef62fc25fdd14d17fa30045c58bfb11764b2a5fdd14d17fa164c8ea8bd30cc208b41ec83df17da1bf43df876f07aa23243a78ba517f60e4c2c790909beb2e2c48688c3229a4b2c5fe4dd7a51e2ffc6eb831117a60ecc5ef4df38af62e2a6ebcdd7174937be3e983de9baf2e2c1e5876f18c2300497d86f12b323ff26eac0531b9717ac8994dc18b8e174c37a4b3b89122cec8a24ce98f8e4aaa5acc2c301422d6263bc3130cc21f1c03d848927c931d63e3807b0912453a639d0351e9131beaca8cc2981f303c7924c6382824ed2190c12d0641303e224907e981b112483e4c0b9e461c847924c098f620efa603d3cf043130163d8850e97eb173c1ac4ba78bd617bc8464b718bd63d325b5c4491f2d2da62e885c90c852d3e7538694955b445c2d781c895434eec1354a998bb24e22484c9090892111c78f4a95809244c2545c23701221f6a542c4831a8d25f604e9356905717c441590ec9217120cae448a58f824f8242bc12709b21e8635084b68f3b1e747a284d51e811e7626f84d720451b7e2f693cb25224ef2367c7d70d291a4e2b98221244116e6067881a87ef082c1f041d18dbe1b3c2f24061845a3702000c599000201842ca81d10b2e1464701420387264552000d5db03a2018400086c10f4216640fc82030f2a165c2be85190a5214ac6318dfd17ea1a4c70341d180c216642c985971c0a147c2cb85930b3201847028c6507ee00043d081f904061e5470781d11bfe1e7436086b30a422fdc2dc90c083a301842cc85930b2e144c70241cd83a207323eac03f2bad1e762cb85930b323814289851f0dda1bcca718ce28d1b028c21d45b987060e1486e8dee8b230d2c1df43f7abbe1724030911b08923932030c00100c213bcaed4061800201841fb95db08d31e042c741ff83fe14ba1fbc7d900c107fe1ff8b7108e1018600095db09de00040ff95db07ee01842c9868d0cda38742438b6b07f34a942c741ffabb607fc1fb80610002164c23a83f908d213bc54585910cee3a3421985e50e222ab474f45918b260fdc03080012bb613bc54583f903fe11d42fa91091c3a577c2438b6b01c60ffc20f847100fa020486a446987ce0f941f18e7887f3576c1fb8061000216542c984ef1c3507fe1fb8061000216542cb859308ea389454d8a991c2e07fc1fc8e310da61d843728677256210cc2f28e410b26165c1fb80611c2e00041fc8e310b2a38940ff87610426558a1fcc3f70b26165c63885930b2e00041fb85951c4a0fe40ff857b1ce507fe03083f70b26165c70b85951c4a00042c08e3118e207fc1fcc3c91bae37ec0e9876d077e0d1c1ed41ff80020fdc03085930b2e385c2ca8e250b0231c471885550d821e740ff81f90f2a1de44868817089207b21fbc00107ee13bc28c80610b2e0fe470c848716d2171467443f988ea0004336859700c214642ca8e1507ee15fc2c895b90cda11a429486ec87ef146403095d908ea52cc03083f70b2e148c5b443f788ea16e410492bf00c2083400085910b2e121c2918a851c3219b43ea84692b72485c41d40618b2a165c23a806107ee215c1fc95c518dd0fe623a83f71b620fe41fb885700c216542cb857f152e2a546e58dd487f3215c1fb83f924fa215c00085f90bea383403085950b2e37521fcc85707ee0fe438c806109a200042ca85910b2e11d4ae295b90de64554a338353180a053472d48578b2e215c03083f718ee0fe400086c10f4207e410187950a561a4c6064857800213441fc871915421bb4358869f28720fdc03086c10f421e742ca87950b2e25f42ba87771d1e39b4485812d0a5623e425c8b8d0e4a22941c28857064125f600084d107f21c6455086ed0d5a1abc2c887b907ee19b400084d107f21c6437880610a5625f2550c475000217d488480610b2e2a846398e651d2d2a861fb852b07ee11d400085f522120fe403080010e321344378897d80021b043d081f904061e542cb86931812121c5698943174d) (q (ReplayFast.packedGroup 6 0x87c2cc80d10fd6081c40988671c1e22dc930490f843e2a0c5398ab50b3203440df847f17ee231c8a294c915762afc434c3971c0914765268a3102e60f5410f8555037e0f24519859901a21fac409931a82f305ecab1817901a225d48118a3282f3558c28e81ed23aa05ec10f855502f221a44c3897112e61d441e481bf12de45349df838707b625fc4c087ab17aa4512434c5df004a408c19f8a2d02ff08ac1c6817f26520df20bcd5630a3a47541f283e702f206e40e081bf14d225cc2a987a9236d14762c985970b3229f44ba851d14ed05e68ea956302f2231c434902327b228c4526890f03b61ef4ac9486992ea261c8a68dff12fd05e61ea836123aa087c2ef801b0b9a176c2ea83e307ce21a4408816d02f2259c14289bf13da25cc4bb92610a1e0a943da830893db408c2908a36937f261c2908a9e92cf177c2e685db0baa0f8c1f3896712ee143c4b787ab2a25259e1f183e7247a408c3d5850f146d07b60bd821f2ac6177c2e685db0baa0f8c1f381ed13ea28242cc80d1137e226c4f883d5229a27f423f91ef1176231c4f68bf70fd6259c0b68179247a27e43d5850e93db0f941f381c1037e27ec71789f2937f26fc0f6c17b2ac645340f689db0aaa273c058821f08fe0f941f389e5079647bc45e88151c1e50bc4e68e2f13a907b693a81ec8bc725ec717897283db05ec0588021002602f42aa95630bc6226c0f683151dfd07b605883e507ce29fc55d8a5b08f60f2c0f68aa51c5e45345368aaf0ea2477a0f6c3d501a2166410f81c103da204c40a87eb117a05cc84b898124b22aba2f1c021002602f48d785db00420f941f382d7059238bc9ca420fabda0084009914d248202f42f189ed13b6558c0bd820f2bd2008400980bd0aaa572c2f189ed0f9e087c00d85d523ce0e1c1ef8285041a0c3432c954f11a2277a8f3c9c713db177c01285cd0042176c009889b29c60cf485a959f05920b5a2f1c9bf29c627b2107ce050f9e177c01280210bb6083c44d94e3067a567c8f3420f8f9e0f7c337820d041e576486587b906e2178a920c7cf0b9a008400995cb07be083498290cb238a0a442f1838704c64902982c021002602fc98253c194b24ed454d5305a29a558c1f2849f222d39f61f28aac82f754dc00d85d507c60f9c49582211cfa25543eb930502f6471430e93c112b6572c1c19297041a432c1488285276a0e3c4a68f7712ad4f060bd91d5128e1edc15295c682f7558c0bd53059cfa25543eb80210bb64c148f3c2c92502479a982ce7d12aa24ac2d1801b0baa0f941f38e2f129e4a5c702820d21964c149e09501ab3e162a982ce0511360e744a0930512ad39f673e89570fa62fb449f4e7d8f8e155449582212ac6252423e85ab1186197c2cc83e307ce39f44a383d32a0257e646686fd0df6562e4a093b5129954061f283e70e921d443ad895b129e1f3ca4085529cfb1f1c2aa892b0442558c4a4847d0b56230c32f85992a0224c444d8e7d128154061f383e51c5e253c1d285550e9e1d5c3a9895b0f9e24fca80950f070e0c6aa80c9410f8e08842d588bf11f22174a3389272b16566ca8093ad297a051c3018621273557de3e285a4a60b45344a987c50fae4a5c8db820d124e432c133930512f14f2e3e993caabe70e0cae555f1abe22ac43e38ab6abe31f0c3e28aaeaa9f553c0a455ed8042004c05f93e0abb7576c55a55e988fe122453f41f5870a07d41c98998abbf26749da89a6abbb1ea41ef55db8aba2aaaaecc0210bb61ecc3b182c906154f361f283e72799575e242847b14f9571e60091e6a4eb1f5c93a55c588fe1edaacfc7cf290245fa2b3d59f0ace15cc551559f935e156c4d45599ab3215e42b98a8cab3326942b589aeab2b02cc707559387921deaac1c227021255ae0c388c100f5558e33c83e307ca03b4239546987ca41baa20c66d08d5504e24b8db0a7cb15d42af8aaaa7c30f940e453d5a29a2a329e7d17f0ec60d343c34a8781da1e32529ca53276a2a1a9e5c38f07b544661c7870b06fa082c88c462b8b8e174c3158b4ea78f120c4684861844a282c43094bca77f0e1c70253bba1624af22a3c7b90a8e4dc2353c3c90d4d4e261169118a6e31ad42665365a6ca33fa9b6cf4d222d319e2ac85710ad2319a8efc5730442477a9b2cb07062632a29b1c173070a4bb29b0c0db0cce564a9a6cb9b06262b0a9a3cfe707bd4ca63d583e0a59f555c5f352cb8f521afa3b9cb210ee63582948d2bd1b024a42958c5c926c94aae10687ad06154a4634e8308a4bb0ad41745241817e0bc236cc6b109991b3636686d90bc948766f184851689485e95e869ca3c74264820519b995a0c4c585518f8f520f02384c7090e2a0e8a8b8c7cf277d43fe16382c321ab194c1df50c186a60592848c35105264c9a606cc0d1e4540d629e858aa0470e549874ffd8982162a7f3c20d06193f36a1c83569f0f11ec6714f4d81c6037421d4f498d460c8a7a2d45301893d0633780948c17182c1784e9f85ca5042748c2f300d53a362f993609d1303841864e0d8382383273fc2210aba16aa73ec3d50dfa23326ecc4870d11053e8cd814e922b45c448a8dd89cf339e416d948c9cf33e141708efe9ce7052434a4e658e2a55aa72bc53d028139261ff8e41891e179a719c22b2aa538c621e8e2d278d150e3288543087938b69e28ded0871) (ReplayFast.packedGroup 6 0x71611287c10b260f9c42e81c505ee26740b986fd297a4eb497a81990e4a08e409285e90c06014c0a2802d21b213dc4028555216e213c41091d9288e1f9445d866526450bde35286c30e49071642e88af044a0fd40e2819902e6577a0e2c2250f82164c26883e7028a00b427b855523b222ec46382f70246054c402884f038a1e440e395df0fcb1bf4a5e8f490e4907161f283e71c5e268448f899d038a1f9497a42f79162155401684d107ca0f9c8f087911c5e2684910899d26461ca4a5e8bf725ea0bdc2ff8125009e09ac0a9880710711e462898a9681a7034c4dc40d7864a0e1c1ad40d387ca0f9c06981c1037e2aac7178a7281a7261c1128abf0f8a034c2aa91d91176261c4ad82250b26035c07a8a2a81af0f5c3f580cf01b6576a069c98712b62afc3e28225124a06442c983e307ce13dc0a289b912e222fc45e880d115e205440c879103d2243c0cc8197070a00ac07a8a6114564ed41eb8a9f18860fd406980cf01ae12b43f9495b87c60f9c0ba817317a9243e40c83e307ca0f9c5558bbb257e152c539821104261ec43a487b307a6143c23980f5153e2a0c7aa8a2a903306e40e092bf15551e462b889b88323064455f89870d8226e427787c5044a164c1f183e701ea28ac1eb890f11fa20641c289e514c24ed454f817512e222ec6ff8c430192033c06d895b150642843c84dff87ae2aac6ff92bf0f2206e44ad80cf0fd525c63e282250ae24762487c7c5044a0f8c1f283e7118625e4a648aab08ea4afc2a58e4b037208443d88a83253a143c0ba8a9e90331f141f183e70e4a50b40f0c6fd17a9064607a881909de168c1f283e71ea6152c48783e707ca152c3e086c10b26394c0f087ab0fae06444c1897b12be25ac4c0874f12f20f241eb86611176232437d86fd2b5e25c20c8c7d707ce0f942a587c10b2608948ec88bb117a23a480983c903b20644553874f0eed064611291d9117e23e43d58191285a1c9437e95af2bbf144c52a55af87c60f9c9da838716aa299aaa5c3e307ce284c9da8a1c83231eac1c183850322552c50b8b551425552e3d583d70e6a032406d90a114c62d545285013936e264c4d489b324420f5c3a7901283c30784a89898a83c31b0472995650f8207648a19513231a078449889c3019e0f5c39a41e1828a0084009818f017e07827a9c5a30f523d4c95f890f2a965596a898962aa971ea4aa5951313c5552e3e086c1044a476445f88f92aca552c39255658df61bf4a8993a187c60f9c4e993b5139548861f183e70df61bf4aef4f5582ea1bec7a74f5384121ea41f0839322864a5c4f189631262262c4e18225141645444ef4f5181ea264a7a7c6672741394e1f283e70d261d243a7854b154e26a4ab2897a903313bc40c4a6f952e4ed452b481989a213cc40c46938d264884112895e90331f042d183e307ca0f9c40c8f511e9e394c7a98f550ae6159c4af92bf0a9608940dc821104261ec43a487b30a1e11cc4d38457134520663e086c10b4620644878a6f12be26a4112874f23b23ca6ad788bc94df1f0436082210796476445e88e90eee1d3c4fd89d51d1a093479448198f820f8c1f283e71c5e4afc2a5820904221ec43d4850f14de0f244af89b71032269a537c7c114de25cc53388198df605d411288192b11576e4ad88b7150533a667488e4abb34b544a642ad8d520ab2ae3c0e308e5553e32f866114fa558c510553788fa197c84e545d82ba0e541ab544181ea2872a17ce2f0b0d38562438e14a653121448c531b81664b52887c423221d4c161eb80f5141d085610a87b8a5cb28b49da8a36a4eb17cca2e48518e160dea156c12d074e0c8c42882ac8973165c2ca84b8a4b300244468430a48303448f38a332ac6283a913c7c11885479e06780db127e22dc51951af8042004c05f50978f8254ca7fad5d110e13f9e2f791329cab15542b78559157e4f345534dff87ca0f9c3d487cf0a962aaa136c60904d92ff63d8878497ab29849da8a9e957711dc5194a5987aa0f5c5094a098ab2568245bc3e307ca22da4fcc3e507ce39524b3c66d07ca0f8c4b349ed87c60f94a2049bf844e122446845618ae608843e08561244e47624b3c48d08d522de247952489230f8c1f2866d092211aa0bdc4932a4903d607a817b01c208b41d988b723aa45341ef87ad23fe0a944cc8a4d146228fc1e48bfc921f159caed89b8916f3544972417ba54a03d207bc57f279903d6af680f502f603da433c0bf155905ee0bd899883eb0e74702417b82f6262c0f6c7d72a2505ee0bd81ed1366262cab189a309020e4c8aa89af03ea26dc409c7d307b503de07a80f6841f061c46085aa83db408c4af417986e20a1207bc98b1136267207ad5ed02f6155410781ed02f203d407b8a2d1136271a07bd1d52ac60f8c1f3914d01ee2a0c5398a61156a03441e981bf276a4efc23f8a9f15761f1c8b240f7aac603dc528889b139d03de07b914d1026296444d89da9027087c23f91ef0f6e22f4152881505da14760558e0e81ef4754527889b139903d60bc81ed23aa05ec10f85552ac6006c2ea83e507ce0d841ea81730a3a453448780f514c629ac2cc80d108fe47bc45d87eb0372070453485530f521ecca8983df050a3f9a07ac17307aa087c2aa9563037e0f244098a7d0f821cd4a9980f501e603dc7fa84191d75204e0df817307aa)))) (q (q (ReplayFast.packedGroup 6 0x160c118915509ee1e1c1c3876314b207544878c07038e49b20cec05701a60584374817507ce03cc2ff81970b06455427b83832551065e3e7951313b503ce95280d280af034c0b086e902ea1bec3b784d107c60f9c3e2822500ae03c445b80f3032e249c0ce8199028a13dc2aa85a9117e22bc47c83f526221c9439484ab00aa18742f488cf083e1b2c23a88ef0fea4b120cbc06f124e4bb2079c2250f8a05d42cb880b101a22ac45f83f5262216a4a6489790a6624944d184551005035e8e785a880af058406982250f8a1ba40ba859707c60f9402b814501ae532495994b1117e22ec49f8383101a22bc45881c10aba246407a819726221f3c1ee8209041a13c43c393cf0e921ecc4628473038a310c22b80f3129107161e983d7142d035e06b81c51255035e11287c502ea07044bc855d117e22f44068815032e07a407e892080af08943e286e902ea165c1f384f70aaa16a445f88c7115e4c4449f81c100ae035c23a83e307ca032422a846d090a252249fc8bf10ba22ec4958925127e1fac06880cf1346558c4c9493f8372071c4d0917f2a1e0c74a5e899c924b0f5c7a84057844a1ba41f384f70aaa16a445f88af07ea12ac46387c502ea165c0e0805701af310c5fb83d307ae03d450b80d71425015e37483e709ee155426880571243538c4984057844a16a445f88af2622015c3b780d12be619ec7bb88cf8bd24ddc46a416182ea034c31793051332058451d893f0a4628fc3e29241188518be2c093cc82c3004c012816113321bec0ba821d119e148c51f92b30f8a248498280d30ede134445b8a33124e18bc492867b1eee052c0a385810d4217a451d86cb2972310a493c3831f4d233e467847507c60f94242893f2a4a2aea492c17507ce1f14112867b29621b04a88462f87ce1f14112958903321b0440684f7117e18ba0e2c475091211fc0e289b28bff0874111892a81a7034c2ff8a4c83c30f8c1f386fb03c1247e7fa89069227148c55845ff8a4e034c48f81db12261ef498285df0b9a1bbc1f183e712de03d45078927147e17fc1c28a2d276a28dc0ba91e7124a28ec6218998924f25bc982802500260f9c2888a370b2e05d40b0899909ee08742d789270afa28cc51d81c11e9d249e1f183e52a4a46bc73e45ff92de247c0ed87bd12424c142688a3f044a144c51b817523ce249451d855b1886476445f88c3101a22bc47c85fe924b4c141f283e71c5e28c44cc81bf1489247e1f283e70ea21d3c5188e2f1475244e1f183e70df61bf497245ff8b261ef437d8175285a4fbc1fa9549119a4bb436286c30bfd233e2918a3e90cf08944674819864a0d5a0e2c9ed1345034e29380d3038a148c4d747e588ea27b4aeb4663a51e254a2f1c5131535159e1f183e70df61bf49e041c581a607142918ab4838b034c0e2445387ca0f9c2f141c583222ac43de897f043a06441f383e50af607142c58e2f14d6177c2e685db0baa114c4fe80b72605114e0c883e707ca15ec0e2858b1c5e29ac01080f50bb60b2c176857b01564c2a0e2c1910042004ca3480bf19060e4c4ed41918fb2008400983e52286219a069c3e507ce168c0c880d3038a114c2b38e2f0b1613dc0a28663154e03d43f2456788a6034c0e281910ae61f0411091d9117a205407a8819028a1e9450b890f0ace38144a3931b14d9206607a85730f8208848ec88c111c222f440a8819142e243c1af89cd1c0a093453689f30906244a487c393139920661e4909f1c1d1f962b987c10442476445e8815117e20341f183e70f4a29a43f2819927de05cc53747e58042176c1c1838513aa295c1928359049a0f641ed82c70412463a3d2c3c923491e461f183e714a24ed453b473587c60f9cac54663838215cc3e0822123b2231c2c980f50cc6289c2b38957019e45445fb8ab7277e2972331c5730f8208848ec80f503821d3c45f880d0cc61e4439a8173070a066239aca591426033c39a81752bbd1e463e08573038208848ec88bd102a03d43a7866303d222fc40683e307ce0d849da93bf0d4a05d40cb80fd01f603cc39a83d70f4a234451146a5953a4544aa546638f82476445f880d0cc6159c4aa8e05277e0e0ca7089408cc71f048ec88c30b260f8c1f3856712720f5c33095f88acf08b43e091d9117e20341f183e722861eac1ec8383070e06649f7816d02e6143c52a445381a607140c885730f8208848ec88bd102a168c1f283e708a6249caca80b312e638bc4bd858b03824f4c27b445388a622dc4ba44538ae61f0411091d9117a23a445d88b107ca0f9c887897b1c5e564c4b941c592be07144db42f788d6123455b41c5844a034c3e085a30b260f8c1f283e7038a202c40688ab117e53248ec84750aaa48842b38e2f257e152c72589a104221ec44d193230a1e114c98889a6838b034c0c883e307ce07149da86a505ed17fe01685ff024e436440287dd113a208425a866327864c4217bc2250f8213441f183e7123e48844d3817525da06640378145005a13dc2aa91d9117e22ec45788f911224c441fa82f70e4a1ca43008055024e1b1486c861d100a107c3ee889d10421f6c23a88d50f4210bc06a866308b51a961c180f50d4a320c49546a593260e0c70289b30ccb454403d41c5838a0e144ce41c5844a1f041f3866509ee15548ec88bf11f207149b1899c8ccb05140cc81731339) (q (ReplayFast.packedGroup 6 0x65e8a680570322299407987bd07ce0f947178a890ac61d3c2ca853307c62a340cb8161117622c48878a752ac6286c1eb88c90cb219842398c01151d065e02b89a48323015c0cb81911349071e2b784411e5256aa0c8c7590bbe173402b81c70dda0e940798025003600842ed85d507c60f941f386c70aea198c1a080f505960a1c349819111dd1a4e838908320b2409c7f08fc90d5204b41f483eb0c12192c8f446638eb215d407986c70bbe173402b81c70dda009400983e70cc646740b181690a561a4a331c7ef07c60f9c9da875901e61ef43a8819707a623bc4d385970f3a232432c85af0b62198c4d9869b0c7e262a477c057038e163a3f7c0f3032e48823f2c44117a11e7636387bd11ea34cc9754693832e03cc3ac8057134a03d401083a50bb60b2c36385df0b9a071c376802500260f9c3498fdf09ae3cc481181628d27065c0798759135e015c4d286c72b321d442ef85cd038e1bb41d2802500260f8c1f3902302c614bc34993b5074e0d043ce4779870a488a3acc197038e26e20f7c5991e9d065e0cb83c90ea2071c02b87ef0b1a22cc2ef85cd0dda03cc0f78191032e0f2407987bd037e015c54682212a6602ac3f241ef8f7a0f941f386c720e2420c3bc844509ae07bc4864197838e015c3f7858d11660f4c07980210026078455588ef156a1f140b087591176196445892391506065c05f87e491df015c5498aab004a004c1f3852b02c6261c0a6943f0a322a7a459c57b0aee2a4a456c5b307bd1fbe8a687ee9007165c50247ef838e015c1f183e70b1e12b495f87b10f52084428787ee8feb40fc22190468fdf015c8db852e8fcb015c0e3858f27c11f7e3ef8076838f071c4fc87a7841245223a9c3e507ce419c26b8f5c8a6703cc02b83e307ce14ca331c3e307ca196432f846b1345071e8a681c685ef0bdc78b41f78042004caf741c7874a03cc0fb81c71546198c4fd80210bb603d416587528cc74a3c4a7875701ea287a0e3c1f7251e198c07981f701ea00841d285db05961d4c0e3875b0fde1e9c3f247ef8f96015c2ef85cd07c60f9c98f94e30b0e0f7c379820b0f0e301429747e58f8a24d42428227177a259c4fa47a7938624c43abc485044e56dc05a88c1030e381a3a9c02100264a9405f82ec8cc707dc02b8a8d0abe03d4510875313da29f4ad087e50cc51d4e07a8a210abe11d4ad0848d14f9159e251955a8a671bec37e8a5283ef4a94079805707c60f9c0fb85332ac6159c5478aaf154a288c4aa88ad0b26071c0678485044e2a74adb93b5118e296c5fb85211301159e0fb85332ac657c41e980f30ea616543ad87570ace2884aa789530f4e0c4c24387ee8eaf071c3ad85952ac657c41e980f300ae0f8c1f285590906169446388c30eae233432c866108e6286c49c80c9115a089caa58a1d17ee14844b547578df61bf4aa5891d0e691d4e02b8a891546287c4a7856909060c4c330875683ef57c402b80f50ea6197c23c81f715122a8c50f894f0ad20c4c3abc22711a11d4e5578aa514461ca623b8a088c5f0f8c1f386fb0dfa29ba0fbc62f0ab211dc0fb462f87a603cc02b856711662a32299d5f107a603cc02b8a7514fa29fc53c8593115a120c2ab875b0f22169437e88c3119a198407a8a1881e703cc952853281e7453402b858f01e514ce8a68ab100ae2a442b485df0b9a008400983e712ae14cc37689b7017e163c0598f1d09aa3c82299c9570a66015c54880250042004c93789b7017e260c0b1814d1dc117fe7a086cf082e23b22f1c0bf20dd12b61f283e70b1e152a24dd0bd27790bde26a8f1a81e7015c2ef85cd0dda03ca094c3e507ce4c72079c05715220f9c55f857501a7420426a908a80af015c489805701e6255c17b8a8108fe03d451385271306088c069862f154e395409442f78b460bdc4b395f085ef015c293898301e6255c11182f70b5a54b403d847509362a0217bc05701e6255c4608187095a2a0472a848505ee14ce05989b685ef015c079895701ea289c06785271306088c1f183e5020e4b544f1809505ed12b645d889100ae03d451380f312ae034c3178aa708fe492224dc9ed156d0fc61f884ad22c5015e293805687bb1f3c91e41d5844a52c202bc5130a46075402b80d30c5e177c2e685db0baa25dc54b83dd153a14cc24194c9117a223c24183e5222e02ac24d4533953a18bc54b8475299222ec4488559134e14ccab188b7143a4c6c4a6453388ea29dc924944089371564226842314ee558c45b95d914390f7629181d50bb6175402b85cd0bbe25dc11280d30c5e2a5c49187c509a20f8c1f283dd083227b453b85591c7611dc21191d9209a22ec4d3841d09e222c446290611eb61d5c3a984558bd64d2c30091be87bb148c0ea85db0baa015c2e685df12ee0894069862f152e1f141ee855523b2269c45f88bb038223e4448845508ea126c246894d14ee03442118bbd08af1e6c22d44558f8a0f8c20f861d0c7e4eb49d043dd8c5e2a5c26883e507ba27b471d8a7687bb0f8c1f2848d082e29dc2ac8423209e3b3448f906c83ab015c2f141c584564a5a0cec09508d5015e2938056832f0f8c1f295c680af034c02b896f0f9e55920b0c7c512f1015e069805702c218bca7189d480af015c0b080d3033a202c07985ff0dd205d42cb84f90c5e009400d802107ce03d43e781970b36) (ReplayFast.packedGroup 6 0x1f4ca89401b80420fcc010852d003603cc2ea828505c2277c4e58197231a07da0cbc3d5025200841f18495235a273c4e1859901b606440cb852913a6258c4ed81750e061494976822513a2202c40688ab0fd622fc2b381b92a2e27544fc89e485c30084296806f03ef0084294852501e604a41f1896313be272c4e889db0c7605cc112841f08ea15a4abb814d131503ce010838f01e5078617282a2838f0e0c70241978a5a00820c8c51f004105ee126829a82530e0c07940f78f824762079c8130041034e3a6874b1045015e37e87788043064407980570bbe00942e6801307ca0f9c0cb81c708ea008437680d301ee38bc53986c7088205ec29584d702c63d8207bc02100ae065c0e385df0b9a1bb4299858d01ed034e02b8197004214cc2ef85cd0dda034c0e3847513da06441f283e7025238bc2c280f788820fa2010c0d3038e11d44f6819100ae0f941f3802101ee50bc094ca6b08ee298a07bc0f7095900860f081c701a6008400983e5089204a498c80bf08823c4a094c1c708824f3406981c708ea27b4094847714f207840cb8057004a004c1f283e720ce1d4c25181f714ed04a606981c708ea27b49e681e1032e015c0128013154629f429b81290ea62a6c0fbc52102c507860cb85550ad2157c1d293cd1545071e0cb805703ee07840fb81c7032e015c2ef85cd05c21bb42c783e885c3034c0c880570bbe173417086f30bc628c2170c19101a6071c17b82e10f9607dc07985e314d6114cafb8a631176105c44891c52536285a1f4c3e507ce419c26a907085c3071c1f283e720d2065c0e383e509ae3d7c0cb83eb07d2071c0c880570b9a0f9496e8355207e40747c9937b059a0b846a88f1485ef071c1f2906283ef071c02b83e5074a0bdc07b849103ee417a248c49701a50bde1d281c701a6065c02b85df0b9a0f941f386ed05ee125c26a905c85ef0f9483285af20e1071e0698197032203cc02b85df004a1734010801307ca0f9c0e383a5092238bc07b86ed14e61b1c17b80bf093a41e426b86631ec912460e383a501a612440cb80f300ae177c2e686930dda1a6c36382f70042004c2c69319017d0bde31785af088a0bda34dcaab08462a0a349c1c7095b12b402b81f6895b504c06943a581a61554a0941c7832e015c0e381e18aaa0e949e68532838f065c0c880f307ca0f9c0f08e2f14d61f142d288bd102a071c4fc89a103720884222924b12e6519c51841c781e606441f383e503c238bc53587c5032e015c2568a730e921b1c0e341e181a6259c0f0462f888a3c822f1c7632331114e4b380d283c3078402b853708a629e42c380f30f8a065c2f18a830d8e1d3c0e345e38322298c06980570bbe1734317445383c2034c0c880570bbe17342118a690bc6114c317c7630f961e1ca3386f288a703cc31787c50b4a22fc47c80d3032e2aac6af83831bae114a2f1c0570b0d114e010801307ca178a0f0c0d30322259c0f089750846114a0f0c0f301a6259c29b819703c21a4c21194d70f211a4e02b83e307ce4b8c52b45379546108c53e41e181e60e1437e81970f8a1694acd88bf11f2137c392417b87ca0f9c835844120f1034e0cb80d307ce0f940c88a6d1c5e2a942af80f300ae26cc0e08693155e05ec53f84230a32502454e8537116a22bc29583f5130105ee0698693155e0f9c1f2819114da38bc0cb805703c20f941f1817a83c326cc010801307ca0f9c05f89550166078434d94091e2211042d78f168d370f8c1f283e70b5e38220f0caa50abe078428c94088d27034c1f383e5032229b47178aa5136607040cb855f01e6015c01080130b461f1474d85871176224407a8a2328ee29fc45b80bf12aa078405984d726510bde1f382f68a6722cc2ba89b883c30f941f39067088a3c72069c1970322078434d80d30a664f34534855f202114ce2aa869b03c2065c1f38533179a1a4c0a280f30f86064402b8025002603dc4fc8a6b1342058c0dc82090426120c48c80ab0166251c0d781168a671e04299948113f114ce02b85328d37078434d83e707ca38bc02b914d0b0d1a6e0cb901107ce0f94717855f0aee26a2349c057004a004c2c386638a56058a299c3e50b0e401422085af20110ac63e7878483c3065c0c880f300ae177c2e683e507ce198c37d86fd0d3638bc15893e50dda0784363853320ea1f942c242b181e6198c1f381910df61bf434d86f907c64534349875913e22954287821122ea0ac4aa58313254a1cd23acc05707c60f9c9da926f0a5d1a6e1f183e714ce4ed4527466383220f941f380d30cc638bc518819129c62732331c0f30f86453406986630906065c1d285a5117e23e4079805707c60f9c3e785872b9649bc1ef83830a5e082c392850f0d821ec43c3469386220c5407a92a51271198e07a8a21254a0c4c4a943a58ad2157c55140d3a29a065c02b85df0b9a0f941f386ed074a38bc9f2858501a5176e64180be81a70f9c06945338d8e422a1d2c5df0b9a015c37680f30f86065c0c883e514d629cc2b786c720ea422c0e385850e9212b20cbc05727aa015c0c88a65032e2a3c07989a507ce0f947178a8902c2120c45d889101ea286c924915114ea22dc4a541f78042004c1f285872bde2ab20cbc057032e2a4c0c88a650ec603cc07a8a1b251e252c0fb83a513ee1d5c9ea43a58bbe4664702939d05e1))) (q (ReplayFast.packedGroup 6 0x25ae113810692d3087c2bd959492cf15c498d4963918601ea4afc17302ea189a449c8152b651bd6449877c80d317d437a406580d201924adc7c724051ffe05987fe8997074c3b6926309960efa4acc56f1215255e3e78b4a92ab02a432a82c692a703b433c8bde929f1ebc8c240eb81d6009a4a6c3972b95252e970811692931ac4123c24722fd14ee0e082210a75251e244822723b525162f6802f12830154080917b270924fe14a913a87f74de41fd44b7824e12da49ec7610f0924e633395a691ef446c717455b8e9e156c46488bb01ed229e3da87ad0e8d13ae2759180848b08cc12246298ade4f1a313d4c304d916ee31485bb0c4d1c9e308956889c31c9c27088a711ed004e00994ee8d9b004c366462b802618aa49bc01325812126009884883a3004c0e847d580261f523b2c0130ec924d60098b4e839b004c0e649338026559a0aac01302a918ce00986329263004c922492f8026542a495c013218524a60098da8924f004c9864925802649aa491c0132925055e00981568cef004c33b492180262f0248ec01315d1244e009944a921f004c98b46f780261bda477c01323f522de0099314864f004c19348b580264412459c01322d1214600992369047004c7534801802645aa3f7c01321e51f9600991208303004c0c0417d802605f20c1c0130305009e00980268bcb004c2f2479daa3e2dfa3c8c1250d464e6a317c2210c5d1e1e11090968efb158c88747798ec252a23acc09d29ed0cd62f083348eaf17cc5b847538fae439a39ac38d1c651cbe2f6946a8e3b0a2c9ee40018002390a381c0011d0d1b8e0008e848d4b0004733469b80023a2a349c01305e60d8c8d84663844a5532317c7c11a55178e11293da8bbf00f486445d5a1ca179a2e7c7c10e39173616694f28b0b0f2c3be45678d62461a299c237232d0cd63878334893b15dc8784495843a282a229cded225d0b5624380b5100107de3e381f681e706d404540bda99200961c283e7117d008e3e6927c803f082c1c04011a29a125407980110ace26f2008c025004603cc11d801f0022114c16a82d9254a02f47724453989e114a012c023004a0b44167849c804b03cc01292a512650096079836301e21612011c0f306c6007c0088023254a009449980bd0a6616164978567a9c627aa299c98d047e02cc778402380460b34120823f01e646841b1801f002214cc05e89450b9a0c3c7784023847e08ec01183c51ef20b342b38c4f0921159e11f8023078a3f3a299d2a501e5008e01182cd048208fc07991a10ace14cc7d383931311159e1b1928f13620c4411f8fce80470b34120823f01e646841b1801f002202f42b389ad1252161429980230eae26d22c2c23f016a3bd22b3c3c508a512761b1823b047a08fc7be8f7905ea3dd21c7c63f053d03ce24e849501e626f21bdc241047a0e3a079c37b093a03cc94789dc893b03cc9478495045a0f641c989eb14860dee1b1823b047e0c446f040f38ace03cc2ea837b004a266c2c289ee81e7178c11d824101e60d641ab802309e6173a079c5d50bc638142b38a430f7e0d8c3309155127a28f4067822709120f6c3e981db01e6385c4b640f3893a0d8c1eb8241047e03cc1de83bb0bbe28e22f1c5d50ace0e4c012899713d616161e585848acf17544ac85670726292a2b3c37b14be0fcc7028ab90bc6159c525437b848208f41c5837a8bc7261411183f3157a1f0c1b183130cc2033c120823f070a178c538914d17f62acc1c984890939178e3e183630cc20f5c120823f01e60ef41dd8aa90bbf1d240dc8595299517560128363047608fc4978de113790e3e1c788508b9b267c05889448b1b1f042d64585859a007c00880bd08a5159e120823b072a519ca2e8bf48a6f1ba43c54023848208ec1cb93d906ae0d6437180228a6727ac51783c5132d12b611d823d083256d224ed4c9117e217446388bb0b260f5437e94bd17ee28bc1d688c886c70d8c11e823f26423a041834453847608fc22984911dce0b4c7bc4491859e0b7477a4453847608fc77c436386c612544f34363893a2844248896906c628941c289c108a628341c9902c86c72704166849d1422114c120801f047a00441ce8c61126e264405e80b11dda3c141b18f00893b12741c589c0893b090411e837b86f60de43d583f68923408c5064453941a12442298a15048208ec506835906ae127451483c91321127637494670045125611d823f05d112461c989c088a7090411f83eb87760824aee83bc81e7074c079439f873e0e54378431b8f621eac18d83be87d31f149c143e78dfa05cc406885d11f20664a5e8725028a4c021f2c6791b010f8e1df83bb0ca650421e1c72f0e6e1ee21d2c09f245d064630185ed0c4904a62f985eb1f0503d607a84470882400a07ad0010886401a079c241047e1db41e14025a68247c2010c5530a9a1d842c7401b890e11e45674013804214a40098a3f01e6276a009c0210a4a004c51a80f313a1004e010852d002625bc079896280270084292852d0252177c01285cd00260f9c00d89c702ce0e7463995cb0de9006e00d87c701ea0084292852d032219f4094802500260f8c1f3839702c631cc39d83a51d36053466091d11e8e3d2c0b9817500621a94a9543a5804203cc4c542f78bde0fb2170c0551b9507de113848924f5065e3e891c481e7) (q (ReplayFast.packedGroup 6 0x4bf20d9c01104aa26320c8c2891905017e0c88f8d059e03c402f81911d6206cc14d8417006249447d2948b05b90a6e02f829b223e0b3a0d9c19100be3ac40d982d11ef6027414d82cf01c203c405582cd018a011419b911f022a105c9288fa50d0200c42058f912a5601546e484f92266274426b8fa90ace3e7219bc1911e550b762058f90859f0b3406181b280bf06cc14d82cd00be0b3c08990a880bf220416881b3007e0644166805f0226282202fc1b3007e0a6c00882cd00be2d9416e80e100fa556401381cb066d0b760d9829b00be2d9416e43378022556418687b301fe0efc19b88b280bf06cc01f819105360044166805f12fa0384088841325be23dc04e80271f2e3e4409d84151f2611444fd841d297d27ee1d98dc692fb06cc01f82cd0e8223de44082d103223dea440c1911f19105604e865522e623dc21f42dd859a4b4216dc65307850b3e337945325a106cea46819185360b6c16782dd1e1a3f6c0c889fb12fa02747dd92bd01e20bcc01e81b31d92014c03a87f1252242dc81f93b9088240f420690408367044c20a9041207a4ee441c8881280606ca4bec29b13f6064416d82cf1fb6105c820830301c2554422081b38d3a40fa0c8c2db05360bcc1669049141e3eec0d980e1061a06ec38c897d216e234c0c8497da8024ee47648413207906ce16d8a0f1f760a6c82482f303663b24418c623062a520a0d9c2db059a0b7478682cf1fb60a6c1798a0f1f7625f416d90490bda0b3c7ed82dd1e1a0b348208683106206cc7644a0f93f60b6c1678fdb05360b7478682cd141e3b241809049142204540789031240e40f2508d11f141f02749d149fb85b627ea4eac3370bc912463e7934685370a6c24882cd13aa0b447bd89551f26105c2208f96941726842f2429b8922523414d82cd141627541688f7b1a1e50442e886cf141e4a945089489062232bc1e58c1694230a7c1c592e1050d283e16694110ba232ac14f838b050e002c3a04a0da29a4c1a505c419092252341668697297e282c043811108260f7c3d685e713aa0b447bd8f971f2225545068f9294171244a46803f059a27541688a098e823dea4eac4911f19188e0298603006217ac31144918922105c16d82cd141225544a2d03f08824102248c2cf05b60a6c1668491128a0e2ca7d8419053e3f6ca08809d0ba24bfc143494589220b3c16d82cd128a53ec7ed8ec92092343ca0885ed0d9e1744a6080f113aa435c7dd49d5a5c20a0a311c8310c460c3c8bd4945a9f6044c505449185b60a6c4ea838b09220a7c9a28ec9208241244a2903c8923124416689d5007e021c3a0803f059e0b6c166959729be11047eb449185ba0b6c16684911e1625542208f0893ab0b6c16694fb141e57840789233168e08b44d1821901be28249e48ec9208241247dd802f0bda180c029917b13a9283e16d82cd0826282c088928f021a0f7c3d684711412255481f9041207a114484c8ce4941b11446724a0b807e0b346559297045644fa08cc22d0231282616782db1fb528160298603270d06ce01f8740834b06940d982188537320c14d8f8d053627ee16682dd01863c3214dcc8305350f8e4a7828685370b7c16882db05365784771429b940a320c1668e79013a0b0ca0885d105b627ec98783d90e824a24968820900163cac14d8eb107c60a1c0ca832515920c3c5e54a05990627f67028caa93f740b416d8f8a93f304d401349f7967a2b240a68ae48c93192480449f583b635c45e549f38cce4b222a5c7650a9527c63d587b50d3127be931935093db1f5c8d946bb8d760cf24f5c7650aa1279e1a182f0839f073c4f2c1cb004d278e80489df888240124eecdab23dd1da63e8863d2389130e2198769098611ca18dc3250635276e15d81cf24ce0c2a4eac61d2132188a4e9c06700c608624e8c5e92671273e17293e8939b137c74649cb88f22a124e3c73f0745270602f82930086271c38e89c11eae06b404580e1045a26ba4e0c9c7052e41241b6901906c24244825942b10aa21dc4e049c786da40641b0909120960d3c7ab942b10aa21dc4e0841d2091270e2f791ca938317a4a0d49b98c064e2a44cc4df1132455c17b49b7803a059a4dac4f5211d26ce02089ae936326c426984db1ed526c65f08f6e8e171c2ca9f49238712248a3d7c43b087219442a740658f5e019202ec7af00b91c9e3d7872687871ebc1e149af8f5e52922a3c7af0a8d26b63d793708e671ebc39949a98f5e2d6244bc7af112d269e3d78c50934b1ebca2149a38f5e34e235ac7af0d6926863d795b8933f1ebc84a499d8f5e570a4cdc7af28b51aee3d786ba916b1ebc45a413b8f5e04ea480c7af12011cb63d7872c8f731ebc88146ff8f5e42ea27fc7af0f7108663d7821883af048c0eb8152895712ac37f84fe933318244104997904e264e3f093809323172c321498d9bfa17924c5c2e528221724132498986a24c924c3c5ef237526162e986f28fdb1fb4136498380164ada0a7c03b029d2606460818712d525fe0ba81d48b37166c3e687630e4d25ee3e5869887ef15fca59431b870e0c6c5aa837d0f520fda370c6e10da217924bcc7cb124e1a6249fc5f7127d126e24d932c896b049c26b84b492ef17d439e942692eb074c3b693df077e255487c8e2e92e702c496b49718cc218a24b7c66d091a48fa4b6c7bf1bb1) (ReplayFast.packedGroup 6 0x55a3dcc4ff0f722702513c159004d228e451932a899f04ec2674a25a66613da511c7cb0d2928864d180c485bf005416f4a1f85860b1400685c921691c2e3e9870a943b0e2c1514a1b93421bcc2e387169433274c13f4a178f5e072250ad35b067928461068a109427045408782189423568c2e8899e941f17448c44a0d8b1e162c2718e2e933b1f244ce4a098ae64fba4fec10126c527ee67d92052ada38ba4edc4df211526c626e89b093a326c426f919c93831d9c2f2459f8b3e1c442f2498d9b660e145f54405880a186a4bec1db1b4e540c6e644bd83b62fac97a8db283171afc09d84bd0315114e229841e922341fc390907c914f13949ce4831827645f23cec4451ebd1c4e96f84fa8e1f1c4c38785e48f1b07342a8473989061ce23a0c65109fd1ce62428a408e6315a4acd45cf8e621ce427f45358e2e13fa188c13b0d7d0b7e00e818a85a3120c5a142cf827613da14dc9112a0506ee74f85c9225103665d3913280bf068c0d5821880bb017c166829b00ba456c880816b05bd017614d805f059a0b4402e80d92262003485282c70586194c0dd8e05252e0d0ca3741bba9822da407fc3971905036602e82d100be0b3414d90a505be010c06385c901fe0b1416386cf014a5304641822d06860b3c1ef405d85a20a6c06c805f059a01748528451072e0c440dd87d7268d11461ec83db041a4a32188d131001a0d0c1cb81bb16d20c349a382c904260b3a02ec2cd00be036414d82d106220b7c02180c701fe0c34109820d07b20e5402e43118022038418680ff1166031c006804324a652b46fe42d1859a030c14d805f059a011c89891290b9203641888e9f05a2104c07f811328ea179c50693a4862303fc186830901c21d02169c40b29f10a6e06c805f059a385c29a85f7052a18fc3208c8307b20f6c0dd8209041608343d587a9061a0dfc14d8265216a0034007831129da0b4a188d461058e0efc187c5d906790a6e29a805f052a320caf090a5229a385c02f82cd0a6a513414a863f1906572c1ec820907b61ea406c864103760834186820b0f560dfc3ce95e1053618c42288ec90b9e0b0c18880150f1a0404187840d1e15173e32081bb061a18c4a26898d12fa104403645359c2e036441888a70b9e14d470283d907b6082c3d587d306fe53b4228453580be0a4c16fc0d905be14d22e7c831114e385c8a680d90726538ca8982a11c0a0f643d587a90f5a1f4c03f8209041608341bf830d0f3a104c30d90a5061f017c16682a512aa11cc228897d131a0c4418783151b4231246c78d892b8a366a188c5cf06222b1c1c28b28931b0b040d9497d9252384416148a780be0b3404390f7190608b4a56838b07260f7c08b87a901ba429416182c7077e17242ec9231216920c6166883101850b4606c82d10a6b3eec764853520911e1e0df87868b9f2bc45ad8b791702173c598429b8536229c1878da107963122453caf107962e02418c05f008e385c8a680d9059a021c641822d254a17146308b7d07160e4c1ef81bb04ca1ea474485c92822031497090ef2236268c0c592350b161fd4168c2d11f563f8c29a8eb68d03105c08e462387821dac0d945cd8d3a445a16fc2df1d463c8c777853590620c4431140d980be0b3406c85f7051a46a40b583872796381474e433780221f2c4978784859f1ea41df4191914e4a6206cc2cf0322017c16680d90a6a32ac4fe90a50d9e0cdc00a8b768a6b036416781910a6a161633786ce8a6b453416694f10b9a572c1ed85350fa60f2ca7484511e1a0f2c058904908921c845848585160d1736aba805f059a428c16f83cb1e463b8429a85cd0bd600ec9378351072e0e1c8c88f2529d242c475184df0e3e3c3c30bcdc9120d05e630b817881b30b3c0c8805f05120a2c06c845112fa3814ae5930f07b20f6c10587ab0fa61e7434089c11d92412407d872129d6263482549c1859e3c32340c29b0d02539c4c6cd7506f925f6167805f0512114406c819104de381498783db0fa653b23c6c0fb1d911a064be81da81b3017c14482cf03220b3406c90a508a238141ec95130412082c3d587a90fa61a044c6879c882b00443e589270d29036602f828b05120b3c0c882cd04e609bc13890a508a20c0420a91731c0a453498795130fa620fc16682df1e463a8c3c692b91e321a0c0808b7b01b20e145a8478d893e102c3c6441593b61054494498d92fa4124390904a92fb0b7c6054681869616441be934288a340b416f8f0685a70b4c16882df1de510560e582bc859f0644af0429b862a0c4457183cb1669064602f82cd08a21054166829b059e0644641822d0d02045c06e80df27924292169cf0505a63f5247bc58b0b1e1d94ac848818a26141438ec0210b0d1a0602f82cd138246aa20ac05f059a1054228c5f7051a105c871441585be0b4402f82cd05360b3c77b8c83045a0cdc03e94ad13a50cde1448283279209fc2e3800d070e42d2167c29b00be0b340c8912922b6320c2e38387050106460c8805e85370a6c20c82cd00be43dc0c88047225203fc7a2429b80be0b3414d82cf0e3a46ac16ec38719050b3e02f829b083e0644035429b81c20464070805f00220b34023829b051646ac08890e30b9203fca29893323fe0604a1a81cb04310af615e81b285370b3420f8619053647fc229851f03750a6e166805f008e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x450c3d487ad022204340088851027604e43d5835d0d7e096c17290150bd600448a38a6b0bca19147fd8fe91f663f4479b900c9bc3060c209850e9bb3022c03e801321de004400981130faa278a6ebc4132769274620287e48117004c01f8af30115059e37f8166936326c44e84dc990960c5a6a8ccb31aa232f26d5cbeb17121edc5ed4da99a4e55fc5da4da18f3a3b826cdc05d190d35c62f69293049134ae02e8dde95d3193421b4a5f830216742c54139827a04e410c40138832004a499cae929911926326843c8b9b40442258efe82331a7402dcd2b2009004e08c8013156a016c8a58d71126617342e885c9242a47f4178805d0c92321202dcab514be445c009863d00b646449488b7e80b72ad431e805b05e2530202dcab508260174009805b05d6321a5b5cb6b1dd1363e8899054954b2a942c74ce5a69a2eb208cc41d023235c46724a6f8f9e29ba08cd117002618f434e8d8f02323d342e48ab5181a47f402e868305d6325a6c7d1170d3a004c31e8a5f0876172455a8c0d23fa017434182eb164211ec6a44741aa0a2682326c64d0e8135c607181189ab33cfc29e8bcc899314f42644d538e7e45626a8ccc30c5e3062672d14d0c7a307e87d848509062c22312c7190c49301e0cd822527612f066f184771b8d2dfe65f8af90626327217fc46d08d64b7c106821705fd173e329864f0b9d020660f89548027106466084130026455431e806f222e301c0a48b7f2b0a020403e94a10766046449985e70f56255406e85c9064e438c9838bc096ff104c88b8b7f180f0f6c1ec82ed0f5a0834238869c96ff53040a4805b0616039610683d880b74b7c2e640139982039411d804300b601f41d9822d07be1ea45bf82ed0026106488b4b7f8086031c2e4841912674db408c405ba29a0d0c02184130c7a297c5bf91911266022c176805b141e445c0e4849f1a1e2a1c6034a0fa5223012072ccc100ba0e1c31e841d08320bc488b8c0d01ca0ecc8a38955192e321434186498c923f72072c14914be53046729291141e039269cc793278934ae2228efe9a1f1e4ca804cfb8d3a0bb2672d3bb25bd330620c8ab4996b36042a184fe99571eac1ed43b7876e31fe9be834097770ad45dd4c739bda45cc5434c518a5e437472b93b49267052449994c0989f13ec1764c1fa5be1a72603d47d08e513ee27d9350980b4f143c9935098031ed43d986bf0ced13ee3c984fa9323174c4c8454b897e152a479cc2711e630aa5fdcc15192a326c3178c8a97eb0c4c64f4be9a3363412479cc1f183623cc5c14be199ee341c67f958f17592f7e33b8470861b22cc1864bd58f9e4a025e0d41f255d2ef62c78f3e977709ec2f24b818e1e24c25bfc00f231518f620c90a8832318f40c8453b8aba14ea578c7bd15e11c1e10e870696fb017480a4a1180ba42ca4a4c3011421226601d889883af00cc0eb44e989d225225bdc05d17d124de9908936909300444244b7980ba39ca5b8c4df23692d9602e8de0916f004445b480180222002171c05d05c50c5e02e831693831f0c4e04b5985ca534a5a8c22121f906ee17281ba898719c42614b4f8d6650a21fbc7cd07ed2d2e3e28e9a92ef0d1c4bb4b35807a31fa597c05d27f5020e041807f14892a8600885e4862b08d455042d5862a0b520f7c3d703dd2bc61c2954495d31f0c9734acf87aa386255fc477177904861ea81208e0f05d438346638f8a198a492c24112490c9e6ac8326957b139499a446f88de01aa0a4c05d02912aae6368aab18d10ca61948356803f007c94b4a5f801a44f24eac1cb13a9004e32a8a5f00252aee3eb917895730ba41048dfd26b129fe3598a7e956f0df46ac8180946728cc11e8378956b3bfc224900895672114448893925360a94210865693d70ae417444eb8aa613ac4f549319ab224c2558caab190215d463449d5802227541e04aaf98f6296a173c69d05cd2aae2bb857b1c3d2aa65488a0d25092a9e3c58aa5927a161a551c6e51045275615c89d5077d2896512835c953f1a741744a9da6a237f48ca42cf839a009c2c582ce95370044319873d23312a5e75184451d9d2a4e05282ca952355bc2c54a8f830614140364a8d8f823ca42d5415582aa13fa315c63d27ae1f2c989862b032224043664a8982da4ab49194a858c761a5a2cfc59f09fd2a0e3e8862a8c5f0f243174a818f961e2253fc6b1028529f600887e4947f0a0451f827e94f3029c21c47b98f720d0253bc6350bc929d669381db28f22ed2539ca671a9929c64d0932e94df1d8427f4a6d8b9656941c04a6ba28e104c30d4a69929e0a02533c5691aa529962f48a0494c715642b88c2494b315bc52c4a618302009c10c813d0701297e0e695f494bb15dc6134a5b99f615946134a598af6309a394ccb3196a32f464e872919751c46388861a880b1c442024a5780221b343c24a5589ba276a529c23b234628e4abe4a518b8e174459780c6949f17442044a4d90a63d2251dd44514751bb62e385d30dd9292e02a80531f6d291600880269487194c27f4a3f8b8e4dca51ec25f04ba1724006843a94770b1416185c9001a031a48ac91500ba3fea51cc22902ae468a51bc05d1cf23fea51ac38515f528ce387837c946305cc99b92f4945f195c2f24a2d93364452515c07d245928a62fb912893831f143de8e3882b756745e5415782b6) (ReplayFast.packedGroup 6 0x2c7c2408d469efb316c2d445ad98b616b27bdc05d1a322c941898d689a6334c45c14f799a42314c1e58dd286770034a03413d867a04f419d4da583b634b45da8c311a42346cade8da49edf01746178313186d3dae02e94871a513d96098850e99af25fc66b49f593ea539c18994ea9ec33404666838517553d76771879318e51cc65da8d211a4e346caaa873098b7089462d4f5b8f9e550a182c3052b450e461c895529ea73d4c7aac483090a2c827a9cb1f090e3582349c69311660c2a7a8c4d521d9020e04182a292634b4c13c87b51261386e70d88709cfb1eac73e4f4f9dca2aaa7a5c40d08e53d266ef8f989e8f3b1c41d4f0185663c02342c7c30d093ce620c92f8867304e419c4f37a4de0e8a71ac57b1c693cd6200867508d53cc62ac857118a9018e8588a8700c51ce61a287388def09c437b4f29853206d21a0c00f06813c868a6858e9e3b377c7bf4f1b81d611c278bcddf1f053c161598f0481070adc19580829e2700449c887d4836b06d40094087810e02140094d878dfa361a788cbe715920c4c5e54e01995e341c1898b0c893b12745b6847b1c013a061838e81061138d62b28e348c5f2d0c5a48ae50c5e2ce217fd35105fd3c2e90b93509e131e6c4684f07989a2e24a818c569e0b1a4c1834f0184e2009a611cb83184e4acc6114edf9dbe3ce2753cd091a0215cc6154a25944a481475340bd844a02f26d5cda317b6540c6de436786ce315c1e48de686cf076c2d28dab117e22ec1d3885d10c60d9c25e9271189925f64be8ba49df352b44cf4ef78166305a4c0c9810b492fd65fa8cce9b5716946d588bb2a06218c6d98c4d24c2368a77ac38b26113bce3e287249de3259c6564eed985602cc5854edf9d5203ec76f4ee987a653fa773c3450f2526e64dc89069dc737b49e28a869bff08fc1808271056637fa766cecd00d53b161b6935c9bcb37945f781310266284a633c7410de510166338ec508093b4e9a2841e8e7306c4af2459d8e721672766c38926893b1e966849e96c74e7c8b081310701217e7fb88019f723b1c7ec8fc120891ece1848801060e1ed43d98693026a217a520c6930615184e9ef93b30879018e035827f0c26018c239459d8b3a2d8c23c8a409d831984466446588ca107a075c0e701d53ad66ef8f9494b7298c52d4ea7a7ce0d7230dc7ad0c351c467538ade880f101c3884defa86e37ba4dbc00d136d06060c0838093a31ecc4e84ead9d5a3b8a156ced31d823b1c75a82ad1d993b962bb857518593b8e7cd8fa2880b319c2024ec58abe15dc63c414182824f7c875413f827e403a756c4db09a63e7a2dcc3d70b713a9e58683c915f93a6e67983c919a93a2e05981049d0f00dc7744e859bce315c1e48dbc9cfb1ec43da859e9cf331646f583c91b7d0b46168921c8ca3194488d4e7383b6349c68d8965176931be63781da9ccf00546c04e57963e02cc61a4e55891a44224b9c22712e5394e7f58ec501f63c126dac0b31b690eae3e283ab1c971f143914e438866161a71dc7e50f0938e628587169c67112483b84d71ec538c60a486989c33105c55a4e0990461a626f7c4630431378681d8775206d1936326910c81fb3b6c07e8f349bb32c1c56f8b0d0c5e2bf2507c0a9141d2dae5b593809baf2b145918b1f12ca2c4a521ca43286936ee051843c9a6330ac1c28c1a99d3326464a8b99182a326c4308c88994713c42c74c69843e2b5a62dc22704422b025f0c6d30dca17923fec5a70ffa25ac70980cf19452daeae688da96c3268c05f4a8984b617ea535c04722ed298662d8f87160d297e2219004945f04e419e4a27992a2bd460a8c9b1916279693b8b50937b266c2f2470f8e1e0dfa4d9c0b7016a2b7a479ce8d1d591c5e27f87270e2d1bfe37f8d3088df11bc8c948df82be289a45acce90d0d202e33088de827b04f41e042d1890e0b4236bc67708d51916277858e8bab34042448b0a85770ef41df82bb13c9133e2c584cf09ed07be10e81ee8b3b121c6dd449d88f2121c5b04405893a31a20eec48308f23712088d4dd16d5004e20e8012811707342a9407d80ba26f2009c08b00fa004c0888dee83171d942a7407d831601f41d1864481eb171c8e3407d8316004c01f81dd01ea104c045811300fa044408680b91366004442881810276167410c8dd70baa29e4952914d14be14bc26882cf264e202a07ac1dd002600fc045811300fa044408680b9254a00448a6914310a2060452f87ab0b3a298471880f483bb37646cd818b8116320c0ee801301160434088807d007e0d3c1a2835300220e1c1d983df116a1bfc8a387ab0f521eb401387d502c6268c16f818b080a17ec51741dd83ba1916641808a83bb004c04581130c8a104c086811100fa00fc03783831c1202e41c3914307664a948a687bb0f561ea43d6801114d6179c428813b1bc214bc26881dd21221b5c37584ef05d24654405cd2b296d0776268801110a204ec08f80b9251e0b3c27b82191ffa05b42109307226e2f848f194cf11e607740a88a8924ae202c6718ca91122036c9064e1180764722704c0130116044c322841300ba4a3c03781490bce0e1c8a693ae9c0f11dc6a44645811619146414dff8272009a322c08b0766004c086811100fa044c1c391471bb202e400888510272191484882e9141e278a322c013011601f41d983871bb2)) (q (ReplayFast.packedGroup 6 0x17642758e9a84bb0e54114811701c209744cf88e3146e321a12ec395133e08a408b94ad0a4e386c12e825f001e17242e5852122fa3d340108e9b8b0e072270dc99f1c0f0b5c6434a39ab7a34b24cfc229022e038406f80dd023a4edca568417095a0e6c0db8a391e720a8402492950482171c0bf899e94874c1c83d4215842a0ee45214ddb9d3630826dac021260e161c634c40520f529ce76a8fa120ae40c484449dba0a63b447cb903120f9220644084fe814f029c21d45758aea29ca4c2c5c713091d064ed8f6c8a6b45643a086f30efe171c6fb8534984739f42874bc18f561ec49f6929e96c73b246e59048969b3aec7d680531d76372c7fc4aa99e262aa230dc61b0bc929e62a28a7892eb45c44ba858a95d3386c48344fd8bde13f255ccf2308964222554cc5d0ae2379a0eec1dd1781244e7988912947752b487b8a189397272c7038d6093e3086409c80a4827b28bcad1813c9227315c2b28dda91ef34aca5f47838dfa2d3235fcc9b0ae632520a1c217028603aa34cc21d18d112fe66e8ca106262bf200fc4bf002213c400f87cb0f060d164979518803f1a6431f8697003e12fc24686990c7e139c27885230a4e0d143eb8f9316f2404200fc6990c7e007a34cc4bf09ce13c429185250a4e0d1426888f700221f5c34b86990c6a244c1d180110fae1a6434b863510460ccc09a90cf13e24a5c10490db0d7d23de1a285270a4a12fc27884170d9e23dc0a480c30b9923de20b86cf0fae471498983a317de260c178924d16c512fe47b84bf176e23b225fc4bf11ee0d1434b863f0fae433c4f8852309a21afe57483b70b16445c5358a6101860b3475a44bf802223dc34b8635068a149429387d70c6e27c427f88230a4612fc27b8a3b0d2e18fc1d189f1002218d43eb863709fe208c35f83330cd21d4c5548a6b2a112aa634b863f0fae433c31b89f109fe2aa434e8d8105d600348bb4aa98d2e18d43168edc91ef1f5c47b84172a321e1247bc8f701861f5c20b91c511ee2de4292848d092e0d14554838b157225d41db858b20212ae61a28475092e23dc20b87d716f22ae43eb91c50d9e19a416284f70aaa245461894951a3a349c6da8b1095531f5c5bc8aa91573138c2e64aa989ee2aa4506858b0d3a4f7a554c7d7238a1b3c33482c50cb2546494b891504122aa45484a938c2a1022536c04704c523de20b801f8832149424b80110fae546436791c5176e19ac00f8f4114da51c45798ef504a2093c47b878d076e4042536c6cf1e822edca8c85cd252e0bb410493eb1521007e20b86cf0cd21f5c8e293130a4a149c1a28011074629b42fd893505e22bcc92695090666007a536c3450a4e14941d184170fae471436793132a322a4c172939115e6011c94b924d04c608241058a6c9527105c3678bb7092e2a4c323858b03912a4e20b86cf176e546424b8a9327be074c9f595709527105c3678bb70cd21f5c8e29519092e0bb49f58a932ae10d163eb834491b3316c9f9434591b20d1451dc0c30d32052455a45b9844616e21a2c5270689046602e811905ad0d161c98417147617ec292849711b2004455c84e7068a244c3674ab98bf60d743eb8011082a24d436791c5065a030ca4782d715711ff611387fc95732e6460a8c9519322bd48668c9a947723640618393082e54641a18525091a125c46c86cf0cb219a40a4866f1476245402d8aa98842326457a8c8d192a1f149644a6988923c3248ecf191ec6077c82048d98c7a0e4c46c8417002218d4534801111b2105c4bc86350a461494293851306860044476866d123a244c53084a1184641ea534c75305e223b494b86691572208a512c7d7219d236629182cd0cfa134434b840b144a29a43ab8f1711e63c749c088d910ee241a534d5192332004412d83430d9e24744898f9b2021289634b848d0a46144c53482e90d3a0bc4305922f06ba0ba4a8c91990d9e0e1c9c8866f144a02945544a6980223e641a784f704b654648cc84d114d23e6c7d1ced521123e7e4b98fc69f330d0c12d80111f313e6e36783b7097e208a7ccc91d0d9d29a6a8c86cf0fae0e1c3378a689a2f345c59146bd8d7a44ca68bc05d1a2e359a2baca670aea359222ac6a308a93e4e3eb83df04120cec1db854d8f5e15327c8c1db176a349ca818d1a9f1b07141d141ad835a004a7c5c0cf01b62c5a76ec01111ef4a5c10488f699032e5c5f249d5803a27541654c7b8a4e14b437841038446040a30dc7ab0c3529663de877692e717ac4b9456394b23b7461643b7876e31ec640856318f10b9e88d82e69f0f06a402281a116c10ed60df83b49e2715bc2bd8c5698473a9c6118a591dbb15c4681436783b63c1c6d5836707921f146f34e3581f63b725c8cb911b9a15d46f34b918ad215bc6e94a8f95d648ba541cfcd06bd10062008bde8147028c5ef49b9972e2e424b9c0311371252602e89728ceb2bcc78943b78ae238d2052c0a5076d0c36008830c880f19d4203464f842625222ebc5d715050c16327830493f315540e44241848227e2167c209059d0f9e1c283e689d71d942754a1b80162a3a440c7ab1435188e28c88808ab716542ad42bd857a188a52bc7c914ad0aee19682ba9f07196c32e8820881b18c42f2406d881a01b230cc631083e186414f4ed39da60a7a201c4031e353dfe1ed92ab07b11dce3b98481aa76) (q (ReplayFast.packedGroup 6 0x29608a8a1901e202941b3813905ea305c65083c9195d04e67598faf1b95029618884c520b5019e268810f174e142448d804d01e244cc7644065817200441ae85fb05d204e40338851014a31fc03289eb1bfa186a249c52502c90eee3d592ca873f1f1424943679d6e25cc7d543119fc63b5c7e58053073d04f609e83670d0104f61b3811d09820e4c1b3813d00fa126411692a507be045ca5687a901ba038c1888049216a45842e481371e9a3ff450b4311845a0d9ca56811721ee4a941c584c1072604f41888a37053e17442e984cf1e9a52bc1dd9495107d133e32790f489830d9c1c9813d05e2424c03e9161273e126495282ed141e08b41ef87a907c73ff40e4437389fe0dc41f1436786e604f41c9914d254a17141b34373872604f403e8de483ff07fc34e4367a51e4e641b9413d827a1d1409e8681027a0d9c1c984c1229a0a5430e83830b8a133c02e8b6520121a744ef44cf80fa4a3c4e581db1a4e34a44998bb489834a941c9813d052a0ba405d914d00224a3c1b3822d07be171488387a90d3a23bc7fe837289271f1c6b3439fa7c60bd46e4883486e72aa40ee907a86cf105c09e422f845e038c249811a85a73f1476890d71f2d04f61c5813d05a6447c76942618c22098219ccd4f08f23512188cef9053d0b4e205822d254a4534169838b18be0e4c09e829f04ce1d5c23a807d01e23e4402e817d82fa13445de42d3827a0bc41c5822d18be0e4c09e829f04ce0e0c08780bb05d20f7c3d587a90bf60c44169833906e627c2169d14d01564a940788aa905a6343c53942d3955211d403e836705a50c4611e8dff1e020c4445b42d380fa11d40ed8f071b5606fc247807d251e076c5548f071b5627048748dc51aee2f946f18de71b5a166432f80db043a3ba20bec8f31d1a459a033c23d02720ba44f8806710a104f61c9813c82db16bc79f413d82fa011c144838309d608b462f838b229a4a941ef87bb0f521eb4744816d216a17242e58e9f027a0fac26880f1073e0174169439f80fa4a3c6968d1b1a5234745da8d0b1a4e076c43383d50dfa1d44330859322dd05b61168c5f008e08ec172816d023623bc116811b0a26107c1cf84f713c50e7e952822d07be1ea45a3811b229a1344289841f09ee2a4426083b71f4505b611683df0f521eec952914d02d90b4e80a8fb31baa3afa0b6c509021e02e4267816d04220b4c167416d8156284c0b6847515521344078840b0a820e7c76a454180fa155454884210a8201f407883671d0a495c0ea802d00a601d43fb8879174e0fb22a0cbe50b4a14d645e888f0899142626880f1081614d227bc0df01c6293c7a644cfa7be02e42c584f70276214450d84cf226a1ae41de44eb82fa0a241168c5f07164a948a684eb0b1e08b41ef87bb254a03c42848f3f1ef22d32284c07d00ba3692275c23b05ca03c48a692a50b1e2e4442f822d07be1ea403e8741174a13ac1e083eb03960c74428804d0a1203647544509aa5e314c6e681db10c2374a275cc531b6e0f246e943f98a1220c2142c775202d05f627585cd050a13ac27b84a10476047423a93b7295a01f402e822d0726317c8a681170b42037428983f902fa093c53a44eb850a134408e828901e216bc2a08b4d09d60e4c1c590f7254a25d450f89152929150608e85af050a134414480f100ba13ac0a48e8907260e2c95289750816525429acb6314963b22275c11d0b5e08ec9db94ad049e0bb411692a507be43d42d087a911de1a747fe44c58c123f2a202c0550fe50fe621c81c8873f2e9c899805500a63ef2142c39305090c1e2838020859316bc5524285823a1264205828518c201f4297811d08ea4edca568383045a0e2c87b83df022e1eac28790f902f224543984285823a123c176869d09320a12114c73b13224cba0d3c28922b505e6ad190d5135101a6034877f0e59021600885fb1c7501f69878e170a5a14ac042807d0a4e08a494781790022069c1838b69023a441c8a180bb207228ac7a687a90f1a0b22183c52b0a42385c0bc81a7251e0214293841f220e44448a190390ba2174c3d48f4d2a0e0b262028a42834f14ac29383f882f30e54247807d05920ba434e81a705e2284c0d8852b059a149c95281790b1e0c1c4d88ddf296d0c1e2958527021e385c2908229134e074c6a842c982f20e540d88e170a4214ac29382290592043c53685cb10624a942c789b1196d0b26247807d0a56149c176869d050b4a9412ec58f0391085614482e5060d06de9e2806282f3149c952839e82af1314010407d810a01f2094cc6321b901f62968c8300fa08a40d38129008e2882094ce17072a321c1148157168e447470b8179071a2864295805d025208a408d80e3251e03c49838f811d7a435c7d8417980fa43bc114811b01c603745a38e170a4e4a3c4c88b690a5614848be843b1b69055e0ab83951c2e321a0abc52b00ba01f40d38a130452268c1c68395251e385c08781b10a4e4b84290903902ae05e448d82850d3a0f1c10a85d10ba626143e782c9106228345e68f790fe9055e02e8cb702ae161c2c7854103a61f3c5e695590a69055e0ab8f3f0ace402a0abc56914b901f6295899f0452045c06f80dd276e09740db84eb02ae177403e8f4d00b513ae290825d133e4edc114811701be037452981b701c252b42938e07047e568c4aa85d10b92) (ReplayFast.packedGroup 6 0x1dfc36e899b0c8510163c0877f134226f21fcc04716c90fc63c58789130a17e43f243e387f208621f0c13114250b7e39f9458803f2ed411287c50b461c644f484f90df605d400f8d2905be120ca648a750a0219eca4f8f7703aa22ec30085e909b21a8402a802d024e224445883530fe22014475807521b243b42b983e127860fec441887f001222840de84b7085e48221f0c4a10b2627a432f92c92646108468e8e2f1a4a10b421583f086a7049c01686010fba22747c18821278612dc21580d508b50b7e00f8d29190e0d4c244847d05be2c421a9c01f1a52321c5da83851a36226c68583830f8a532446088e10d12320c58842df8b8a347a00fcc870f8a2ed438c928f162208943eb896f1a3e11fca9688bf11f20b7c1c1867b0cc61b0400f8d2085bf4a3c5888bb502ea1f5c4b78d1f2a5a22ec44885a309f211fc53a84a101a239cc09f889b1a160f5c94d9165188610840df8d251c5e3472094c51302510aee947801e82b309c413982bb0bc904fe09f8c3502b214ac5c2413f82b204fc5c24159982a056461c87d32a2630c20acd14d02b230d20f5c99d0c661c2a0acc159182905c646095b6827f07ac03e813f24de30ea0acc2df02b205c44b28c3311360d4c7b78c8315c10d4e0b88e0485bf05c416f8e05186d0b7e16f8b8500fa04fc1ee8c3a85bf05640b88965044a0564619889b101630ba0f5c1c5186d04fe570856f0f82056411385ab118223844b68c2f0cfa168c09f86290f362a343b790110b1e07ac2928c3883d71a1c3908c1502e23fca09fc5a3029253c444d8e1718662e1409f87d3187225940b8c393186104fe70b889b07b64d1c1ce8267027d05662418485186e4a3c57040bd8f8a1f046b5405380a601f4085822d135e004405e85a300a60b7c085822d0426037406f80e101c623bc120813707be15343d483bf0e5102f616f9561197a014e16f810b028a08b41c1807d251e03c41c3839706a60ecc1a78013254a0f7c8a687bb0f5a02f46548ccd19fe2eac6138d011a060f5c33081730dfa0874573958907ce28c467682670a26014c67a87710b2e232a05ec07d0706051494780bd1a0a3a9c5d78cd11a124fbcacd8cf908fa392467340bd8b260d3c1a9838300fa4a3c05e8b9b175a2e7c5c18bb107ae198437e822116a2156c45d8ba926463b9c5d040bd80fa47b40a280f1017a306c66985731412301c06b81eb199605c41e58513296a3ab466440bd802205140b980bd01ae11d47a7836702b223ba1b3c07d0026046a16fd14d05bd0c4618887c72a610c4667f87c31a01035e11280d70331014e7468eaf1f1e3dd40298fe685bf4a94651428180fa004c08e410b8502011402482f10092011408582d705be0104a56822d276e168408e90f719323214646807d1732305410e928f192e1f0c23a81450706126464a857126c225fcacd83ef192232249da838709ce4a82085c2df008a08b40208117019252b49db85a1023a43dc02483832b4628dc329928f0082011487b800d16ee255423a8029028a01f40788c991732325c6428c8d0f8619845568c9529924a8c0ea88bb02e62244559810b08b90b7e020807d0726434409e428180fa0e5c24941ef98c21bc409e41c79bee319a0d6c68f0e5a29c20b7d28f02de0a04585416fa51e05bc58081ad0a262c0a0b7c16f251e27b457c416fa51e2b0c34b848d15fe071c94795790d2e11d40b7858515ed05be9478b070ad21f14a6388bb112224b4921929b084e07bc60381d502de00c420241efa51e053456f41ada51e06b40f78b0c835b0a043b781ad0d9d0a0614087d1059f1a5433485d72a32295a140d28f15be1f4434a866d15fe471457b869708ea2c34abc8b0713ba1084292858f08462c149028dd8835b4a3c3378af707ae196458685970d2e546458587bd0df60a0446687510e9e2bf458281d3038a2b0c0ba914d03590a0694784751186125cad58b0683df4a3c0f781c5158507bea8c86970d9e07bc1c181752af24a3c56f86690cd611d40088b0704d22c045f0919883df1f5c9478abb22aa0f84561820902ea572c0d6d28f15be2c1c3378af707ae19b457f80db08ea2c3491389dd160a1084ab84183851e06b201ac035049105f6017890282f3084c0a1413f970a30d46199503187104e63e280bc818b087c05981e8814b50642974067991232645cc80bd19290196952813d00ca0e1c09c83b3045a0d0c24c83df0f520294a5693b7022e52142d08179122a019a052ca3f00fa03c48779129008e06ec2e580c51442526404f809b05be48d41db858b0a2613344d880a5202104e624c8065027a0d741c3807d063a33a402e80f108161d5c0be406780fa4a3c0338b9881b3037c4a540679932322c6448c9b182a321464b8c8d0f861bf43a881bf02e607ba032c49900ca0e1c008813d22861ea43e7822d21ea0bc451d89e705da037406f8259141e0f8c0134065827a043c08a838707664a941ef87ab00ca0d0c17283eb0816019a052c58f1556376c400406785ca02e408a810f0176123c24c801100fa019c29781830a1e284c09d813f10a201342c780d91dca1d02033c10f01e213440338ebf202a2e9c35e8dcb009a246a033c4d10172043c05d801100ce029410882cf009a53e414085d1014e036607880d91b963b3c75b8eab1d963b0c76c864b046e115206cc0d91dad)))) (q (q (ReplayFast.packedGroup 6 0x3c3473b811f000a050c30e87f51fb6137c351802d024a08e444c89870c663d9c27e819310e21ef4427804f2856525c0df8532823f00142b3814306a23b64764811f1d6e0e9c003d497000e215208fc5671d92050c1a18351069e1e1c0ef808d1d45024e01d84df09f902360238800800f21dc3194005800a0a5430e834306a240ac2b38143070640647618e6b1cda00b42088745203617bc26f83ed00aa21c43ee808d07fa13e400380471e06184c049844b2049023626f85c10c0e18147b384fd0f7a1dc49d440078686050c1a8902b000a40642b38ec3005a104480d8055052a44c41668007204a137c2f783ed10f21fdc43887dd0e8a17dc04986130fea3f4c11b808d0012051c9b4408d811a025c05f901d251e17f4321409389be00b42f783ed10f2202486c8e11029e408408f818d09c645f429789910b664a5a003c4df0bde0fb443c886b0eea078c1e8400586860d442b38143012600148148ec3205617a426f890710e2227443a88dd000e40843ee802d0b5e138c38f81e5023e45f434f84fd0ede163a0f2c151031a2a943a1852e800f049c3d090ed0a621dbc2d7858a800b0d0c80c834306a240ac0028775204900161a181430ace0d448159029069e3b0c2f4802d09be40940f1844b088607941f684f7203a170c2e08e1110e221cc3f98007000a20f43f08fe91fa60174155947f1b95024e1a18093203e111c812409386860d44815814309be2e9c2b3841f0c6621c443a889d11ba131c8108505012611bc8148ec31fd225cc7da44c7824e43b43d0876f0a624e52049c4e309920074263404f809e024c3ed4207837e1dec98586a7121a2a2c02782068e3f13e4282932d203511be144846e8c2740640ef8f028a672fdc47f93ac89fb13f417b4143872e050a275c53d0c8e13aa0f2c5e91031050e1a785671d5600c40a18f7103ca3d8c1a88f730bd23cf4a678101128228147ac8f2d05120e1c85841e588ea07941a781431ee23d5c1a18f4306a23dcc1c187f1059a09341728f2f074e14cc7af861319be1c7c4188cd50a4e144c3968cd7174120c626884d509b63da41248f6c8a673cbc1d38f730bd21a8c299860108163d623f8c1e506a20d3c0a1856700ca030a0f2c351069e3dcc0a18f710bd2159c7558ee100563cf407d883100ca07942d7840b1eb20154304948b0fe219f43ee9355093d07967708f571ee63db43c5877503c920c602e8697023a533c590824d161120663ba84db0fdd050e2fb829506a20d3c7b9834304763ca43a284111d563d0c7ab84171ec6110422484471ebe3b847b680470fea28a479e8f2f0c2604041d3881913222da488d94372676050c5ef4819a51e0aec19b8b5d16ae1b1c5af48058b5e14f42c34713a2e625543c9871290030b9497e47f5852a44b23f9c2e50caa34e4a1a47ef8d9646f448347879d563b0c44c8ed88eaf07ec45e881510d91cb62918cda8d73095c54b81951b410db61b68b4e8b6b272c94786b8897702fc30580c288d30b243e7858e87c316d423441a3808a068c396813307c24e420d1c04503450d9e1b384ba8ca7004432944c1847e1302201c5eb2701006600c84028a97174c2a540f78ad603da0d5c7b503551a6611086988ab71f042ad44038016100a349c0110d25152e2e5854a8c2742fc3094755a29a343a3a0c23f17751bd65cc807d15e911e623c86f48a3b15cc8f787b7117a0a9440a851d05d51b7e12683891031198e49c8627248503de11280f68bf7149c690440d936604fc0598af4814710f40518436867b18e42064277a136179413b833c8677021c33141d786760902091c1232726075a124d33b0a7a176471484cd289e04ea0bec055005e05f412489170dbe17ec11188250f864dbcae846bd80aa4d2499643eb89e248bc02281a315d50de61f580c2850b3fec1429010830b06141bc4673871632ac55b43eb87d6385c1268bee899f19cc26743eb85ca1d043ab834f04b60d2435e83ea8e6313c457546bd8eaa0f642e8820b14650fae3ab8349069e1d0489c873105ca02ac8a68bf12b960fac7bf83d907b608243d486bd1fe61e1c6988f610ae61fcc3f78d0516164b5465647f397362eb496a8ac28fdf0e1451a8c9f25aa333a3c3cbb119a60e1468446bd815638043c386bd074a47749c747878f0e34c41e484be8f0f34c425f878726c91e265fa8afa8eaf1d045f7475587b63dfc9cf87ab28c91d060d8930e8e6338140d8834f17dd0f0e3d587b10f6a0f0a396c4f102c51af66f0902c8d774d4c16541c38eaa0c7c0e1418183020e0405d93b686cf03841b346b9a45211ec2428d46860b11ac182846c8d033a347ca4663827a0a8a32cc1db1a4e007c6914653839e45d2327d5391831192e534904083571eac1b786ba834701f40d581a316c118ce26f89c28c37017448b46118c062cbc41387e1104a42dc2f9805d280251fca02460980aa496a2fdc5ed16d500e62f6899700710cd6987801284b308ec12d825905660cd45dd45dd852a45da2d2c53d2789159e14981b48a9b0a4c09e45418ea20f248ef4509a51e030a27bcf0316e23b82275c649003a26b2273d0151d7e2ba47ff43c389fe0f0c52487ee89b3268477d44cf8ebe491a262d1f705f51306459947c88fb2edc511445d86020ba222dcf4b1075115631887e522a510be2898a48885b1eac5fe442b8f02) (ReplayFast.packedGroup 6 0x13846cb8363188a02c48f58ca51c2636641c98d8b0f9e2a9c36086e70daa19ec77986771b221be437e83ff14de04a46bf46139fde105c205852f08323fc47f684f9123e3ae2304d0231ae5138665284e11c2e2f4a270c16700ba34445968ca51b2e088c8a68d93091201ec1a995cb12ca36646228d7f0ae635cc18d824d08d236121a9c3931ae5046e08e80e502350cee37386d5116d059e1a981671bea138419d8087038e07bc64141c7810e4a3c7d387cf027a29c42e281c686774a9427086091bea0d4c378833a8c130d4c0b38df5194a021c2e28c83251e07bc2a687cf0bf2319a270cca502cf08b41a980e102ce1382303c7bf2605059e03e81670082011408b44e186a601f45d284e1254a021c64181ef0c9d13861168087223a1264952858f15563db2224c05d11a10d4e1d992fb194900b611281750df61f0ca7e850124ae22fc45d805511f222440ba86fb044a140495987c325d63ddc4bf92570d421884016835329a10f469e180552a510ee68e9817c86a309ec895430d84e60c32167c3b906a21f3cae582cf070607144ec83a3000a105417483450c3a4bdc680929704122eac61387cf22a646644cd85550d821b9c374919519da1c740a684a109c10ee62848c9513b20d147028a37284646621a8d3bf19790c0677784491f890b6e1098a79286e17645ef41cba53e51ec2358a6f0c9106ce360878a82b3072c15181cb03c24fa404e8159054242ac16d823f058e09cc37041598396078404e823f0de21bb49cb9435058e0a8c12a825303660ee40ac82a083971cec86386ad0d5e1bc42fa9439272e1bb4303930f013a072c172817b15060114a8a813102660d441808219045a48ba0e5c09d047e50d46fe8b550412084c0e586ff150646a4129892916b20f4451546078e7617d43768e050c8518161a6941c8bfb0c74360814506b5179e38d8a8c8b8715cc11091ef2246383a1a1c4dd06850d3ea8286b482fb3c9c7998f3b1d4a0d3c0be45678b5e4042186d5bb0619150e10e94e089fb003427e4533863a1b041ad4469917a205445d886308d2383a282c6d50dce179227ec01d1e0913de37b8936859f2a6c16744e3804a1252264cb51117e23e433088c3117615cc2c987c3070a218437e817305364eb499190b902ae035c30186210e9a1e420aad31302a9131e31f931282ab1f2c0aa869488df003c1988ab688d31b2493044098d62229a1fec23f004e0adc85a43d1877e073c108821300d90606492827503010d9e09a89b486bb418c221907a86b70d6c1ae4305a5be2554182435180221794165876713a90d0e26d8f7284c70a3474e416b852a05aa0d3ce91062d060615c82b71701055e1eb8ec080db106c03641438c162efc17840df841a037c0238143047623bc10b821314fe001439f914922b9037e00280470bba08ec47780df021a038c0878213027a098c2e385c91e9a060420f95e70812144c0ab862318d1060609e80df01c64a3c20f95e7260d050e10683d90286001411d804711de04d4086810f01ba083409e957d04c6171c1b3807d1bea450c1d187ab0301039610682cd068603941ec8005034d03961068343059a03941e893e881cb0b341a18351000a03921adc00506b50d46086915b04ca17dc1a843d1800a0f621a8c54d05410d3e2f6901486870b345b280e112aa017408789e285bf19bca4d42d98b76236c41793fa8123024435e42ab858a2a6416142978dfa3bca140c77f0f02253a11cc50526fd05ae002816a840f3d0436740eb81d611b2079c04301e507960028989001e11620f1ca6d05d9053e27782de828700140d890d0815f001414a80af1831047e20b8752815f001414a8a6b127e0a5c08f8eab1dc202bc07d8f3c815f24fc08f8005052a29ac77082971d56177400581431e5e1e74224869d1ec6113c99f8f59029e3cb40579210829f4fdca0786088287001414a8a6b24fe05aa08fc11f000a0a545358143082e0a0457c80fb02023c6208fc005052a29ac14b811e82873fec0ef8efe823f4704764409383561acc4bb8b4f08b21e043bf84ff124228b2027c417222d001e947807d1759001608f80050286001c002811f0d46013c0a180930792226208fc04f028600140928351023e053c79281df174e529c708844b09a2135c84590870a7a161c2248bd0829f050c0278351023e3c940ef814f1fca0b64176813e829f0d44208811f0686053ca53418f9a7245ca08fc11f072e063a08fc04f000a0d440468fe5074e047c0238343017e030c12693b31839063e0c783510ace0d3c20b8064823f0d440c78475009e047c002814303c602345e8908b1fca0e9c234812509a2138c84386a90646215443b8907082e42320c7c35120fe063c2209074831f0d4483f818f088e422a0c7c35120fe047c80b8101009e00141a187f31fca0e9c04f8543077a063c14a84110e8a2bf49478b69258e179c21d418f86a241fc08f901702021a5c6dc8b5b0a9a063a0c9c16f1611063e57e928f19b9013e1a8804f2095053e602869d015f105c96f404f809e047c0028143113202ac225864b0d46049411c80af107e053c3b78092829f11d4823802d03e2102c81a858b207a410c29880550fc6215a027ce751cee00143518143023e00b409285ef09be013c82487ef120e22644c38f670f7a21c40c9818f109e525c2bd8206809f)) (q (ReplayFast.packedGroup 6 0x370224dc04906aa05a2245c54f218a37043b242d9a3ae17d43e58e0883eb149c009419783ea065c70242c98c9e2e720cbc73f0c76065c9478af310d21f4434a866d16a6546400884970a4a0b645ac8047017e0b2404d878d07821ca216cc7d10c761a5429284970e7e14243368b53059a1c6433e8bb70b1e3d3ca5b82d92111112e196835a80d70a2403544478022208c3dc41a196462c4c0968b1e820301140d08bee81fb03f40808e34888b0b345b282651229110e1c58012834b017c0d2804a8507253c141443f8022208a1a2d2b91be5055e1a28a80800300040ab441b800216e2201c00111cd0f8e0008ace879f00045fb4121800204821e2c00126450dae000881a86cf00043f54363800220421a9c00111910d3679e84dd20210b5636a86e70ced08e68048447202108166938d0b162231dc69441f988163b8a0d4c33708f90436086829f01be0a82096c7c5158a08940b98385025a22fc2d4855503522c9409f91d10aba2c6458e876112ae2c420d4cb51027d04b637e838502e61f14406885d11f24bb41b593ad162201bc133861d15ea0e4c150411596261c642d18dd70dfa2b141c285a3022a2c9409687d71ea504b623a871906c62c8409f86830ae6236208ad4e31621044e089811500ba0e2c57a4115822a05340c6811309a201749c48387254a05943788a391ee50456089805d022a01f41c58b98822b0e34562411387060174089838300ba0454096826902e60e4c68d412d872601746934115873601741c98bb482271bd464a9269191102b63e3950d04d10246272937e80eb17d4505403789ca08e2000c69b0002188a001d1dd00fa48ba000c0011d1e1a6c20c8003022601d425c8e4511061fdc417803724ea39bc2048e5e80eb105c34d403780aa00c401b807526be49d407885c08007000c08984e50d6217ac300933d0fba234c0568091022a4cf4441882f025a517c71f412da67a220c417934f1cc2045699e87dd11a6220c43587f70bd6000c08984e5006e1e8c0fc82050f2a165c2048355069602b43258e4700aa04547ab8e5109361c6403a8403266a03c416a876f16b20f3c1d38e4e822b4cf444187f726be39c2056c4190d35024631286f28007024499e88870005024608985f51d2d000e08985f90b921394358869b006e4cf444187dd105e21c47308b3501223a0c04f910d2236000c2a4846309ba0f8c72d8115245d024601b95eb1cc602749fd82cd269e4d5c7234003a67a220c41781130bf2139434d80370492397420c934f1c8d000600084d309ae134400180910885000e72d80370226011400181a30c0a39a2001c03702261a94371834d06cd000600188710fba0002001c5950b2e024425984b1000616f41f64091913e21f4000d33d01220d4c25c84170001024620c841d0e0500de34d80370b5e112a01bc5950b2600dc63c85991c161a6c726848f09c100de72680370122396c0ef8e76806f1a6c2cc859318ca00dc2478aee806f39342c9859918ca26ac2cb8c710896024434d8037015a10fc1ff853d1cb63a3c73d8705078a06a402a8e970836391a048ce4d012204b221fce4d025b111474140918896044c34d809108be300c21f8e7b1d1e39b4221889f10fa0d4c35640918226300c34d843f1c9a00dc2cc85970b261a74245851914f6106420b8e7b1d1e39b47318e971c8e04b404845198b5e1a6a245c40b0d3510fe34d8e4d0226165c2c98885069a4ff4304843f18065074006851908be122c24793b516e602cc638451994f210ec34e9282887f044c34d888527fa1824302800d069a10fc35991810a3616642c985191b89146e08988850d661a6c9fe8609069a1814006843f23021c5409a84610a3e151c3e786f0889739342258e94887f16542cb859324c610fc22f848b0a35182627981128a374ed4712443f822616642ca85970b2610fc7058e030a362922270c0b316e912e699e83531c89110e354812d097106a6270934a834302fc0d081a91345044e08986430c121a841d284431d051a863508e948d5b106472345c19cb20de472f411382261ab42e046b580fa47b22e0ce5b0b823934022807d0d6a47b474746b5abc63a62356ce9902261ab4311869a8d5b0d4c86f863282271a6c32181131c8d1a86321869b0346182634d84190d361824311c40b1cf5182674c864b1cb6137c34d8e990c12188a325c031007638f2321c5c11c99038e07191068b831a6c311840b0b823a6422280371d0639ec30484d109b6201474a4623882e3a5a2e0ce99006e389c74742f78bde0bdc89288730b82222a309d1550b1d182617b84e1a1be4cf21e2d5d3024e1f8a1a9c5990b2e573a118c04716c1079e2fa873b0c85059e12682e8825332941f9812902ce07145e941678252059c6c98231252d059e501818d02521f5c0f38167165a14646c98ca50c7e25bc6c5847f06a6081c30943639e8248fa0f3c3831c0a04a66ca8d9702ce2cb43048bd3044645346c9807b0252079c1c18385194a35cc6bf8c45049a0c6cae58d851b3215cc23441e7a29a364c0b38b2d0912138465283530c2504a66ca860917a645346c98167165a01ec4608187117a205424484e11b2e34446b98129070a35fc18d8d85188a088c05881bf078a04140ca81e6825335cc6888d950c122f4c8a68d9302ce2cb403d88c1030e22fc47c84890446) (q (ReplayFast.packedGroup 6 0x25a474581fd0402033406780cb0062322c8d3831b0f26322418e8527173206540a3836906ca1c0418a4327827e32541108067251e325c9528c9b190e0ecc4b88c8480c7162c03192a515e9018e031858683d705345cc9467190d018e078858b027e324c64a82210aaa103424283270f1e1e5c3e287c70162325c36d806328622312031c1c100ce10842118c8d0cda07ac64480630a6a0dac0b993d9173114d606480cf21963212193cc95090a03c411080670aaa16ac4608187020e384c06480cf191a321433c9009064e10842468f46864f088429a85aa839f0ccc4f583e8830b0c9436f958d030a01140e78c09064d014e09e80528bab27bc9e2454b832e1a5a28dd2eb1d4216a2276c59d201108fe0088684822708fc089449b8d6e146a005c00b126111fe1c995b081e70a4c0794235846a2662200c5c708010d3e3b5834e88df007423742638bee098a00cc01700310fc62f0854a84ef13b424d423d800a536a091c23d04ed023e0478122847708ec1f844059dea0a8a0f7c39303dd0dee2fa840484b3001412c41eb86f607aa0d6c691035901a6034932e8803174c20041f380fa3e1a0dbc1b50669036e6f681b7257902c6058914d1a0102c60328c990b4602c47538d091856036c682928f1616192c0dcc94923de07f444988bc81b702c46848c2b00ca32641e580672515019606d8d05090630ac0588d0900ca150466f40db9856019466f81bf016234241e487c1251e07cc58540658baa036c029806481b717541c191d508fe2ebc65680b11a121f0461589e11616259c68281db063600143eb929719a227ac10481731bfa47441f48cf1238624d2032d1d508fe32b400981db00ca032406d9107091e339a032c0b1251e08b41ef87a91a1230ac1108d0512b2475465686610b463a9c241909d0c3a175423f8013118e18a41c18baf0f820c6c0028cd102e60f3c8e881b9077e0d1c03288f68bab47542ea8c83161517566568c2b12ce3814682447f995a30ac03e8b0b12ce071468240b1a54a2c2c33a80b1193211fc6828c2b23aa3bc2058cc2b0ae2017433a847f1a0a30ac11085a3254a2c2c2ea80b1228a22f446081db102a061ca338107175e07f44368cf10dd245c234ac4fd2b9519d6615867519e215b466f81bf08fe3414110890b117a20549528eed10da49bc5d7467599be168c23f8d05254a17545858c2b12ce15c4656895b1176076cae588b1070e193c67e8e37247210846738063257911fe0e287cb08fe38141c189e10cea1a1436781db0dd20cda342cbb70da62a8a23fd28f161611d423f90cf19cd19d65d78c2b19e24a3c1108eed0c85193e3b0858112ad192e32584851615192e94784831a0907ee45f88bd101a20540cc81fb03d1190e2b682690eae169a0ebc9830c06075a224c3cb044215cc224879b23bd189604386748c472bbc63e896d188d180e0248602821701240858603808a0bc22e7c60f050d042e08595cb0092019c8aa80451e72328c484410b80ce0e742ff810b229a034a085c0670726042c7b544cd80ba345a1f4c62d14ed0d3e15c83bc853700f474340eb802203aa09dc34f099903be077813a825b1cec8634121a3a60482069c06707260e6c1c5839d070601742e786231a52034c0ed805d1a3601740708d270dfa017409695b71d423bca069c05d1a5a0bcc0ed87bf00ba1b1468d8d271b5227a414d8bb507aa1bf4a6483e92802180c45d867f1066034c1a9462380ba03847a943e9a99222fc47c83e91a35182695084191dbd173e033839d07160e6c2e7826702920a44367829b80ba2ed468d81db1a4e0a6c69445cf8f9e05249a343179bbe3ac2089c5cf0d9903860a480671d12352c04390f723fe0384030847505e603c418b884d10ee017409f808d1e8a00a408982910c11044e03382a324a2044c1f6460980ce023479c46058f5a56a22a6c00522b64fa42a645dd8f3e1a12234c46916a1170651c8d20826b11ac0758135180116fe03390088b7b017480445b9859a020416b45998c0235c224dc1370935165e0d884f3218105a627981688b2b02cc05a813e84f31bc4ade8f7284b309e412c4593aaae05947ab454f978a2b145d98c771785152606883668a8f038c983451b86ea28ba00dc01b17f211ec56c42ffa5be0bfa28cc0050bb90c864518320807f00fc02182f089fb001417843ad89fa4a42135c05d27c60bd42df412182ca3dca033c05d190e2fc46cd805d229a019c270831b17f5019e28c806700ba2bd48a68c9500f622fc47c885d118e22ec24482270cfa53a43e194c105e632241ea86fd204652ac5cc83e921724ba497a94bd02e619fc30f807101f209ac0ea835302420d8c41b83ad1499019e11683d9045a0f7c3dd807d229a146402e8c95190e0e1c002848300cd14668a6805d0a32325c4348c868a33017464a8c97038a2e6428d8c8902e63264a5587c50a32326c09f91d1191e151c1d18e048a8f017464b87d702921ba419b86948a33017464a8c97038a2e6464c851b19121bf4a5587d702921dbc09f86bf0a324fd228dc05d0a36326c2708c868a37017464b928f0ede321c18d838722aa289a28cc61d0d2913861c395ca89a7144c6a740ad829a15b405644b98fa64ad2259d0170e42405213ac77f0f0213fa0c2c275030912c627782ba834b1234512404b809606940b242818502) (ReplayFast.packedGroup 6 0x4f403084ef09ca03743d781dd06b9038e29184d10822105c14a863f00ba039496f80e281cb190404a85230822105c14882950c7e3dac0728295082e104454f8471041a45241748c0512ee107409e85270a4a144c29180c1082218fc1c58f6b012a0a541c1861d153e11c4106914905d20f7c6028f111552076c3dd831d1b0e38ac46c8dac81cb134402e80e5012a11ac07140e589a2017495e80e38b3a377c7cb40c1883a0394071900901ca08e44ef8ab5013e289420892df018217d4277873b023604b437986b3180a02fc061824f05d104b607282392012277c51280c1023618c420880110bea0b6c96f900913be2ad40618a9d02cd046e27785f5045210ac0a540c1882203948048a250182046c8a68c1e81832ad480489df074a027c18293a70182011c5b28f5301aa148c243812d1631046e20880e50472004480489df0c720b6c3188a2525be453408d412d9ab22f34386910c8237046c54e82d08237059c16840e58472402420e81f3251e04744ef8651013e2d4c88d869d0e6617645b480e5017601a409e85da80d313bc0b3806881cb07cc947841d023a40244ef911b16a619443998b690bb21a7489380e509de04b41fb91f307f216d2072c11d2012046c2da80e500c1046e80489df023a449c29e809f00fa4a3c0b085b302362bb45e6833883e740244ef8ab522360e9489385d903e61674291857f025a356424e41f3a012277c55a81cf96a623b20d6c2e90585067e00281f305e1047e0e2841702ae0b0c174860b05e2047c008863f07461f5c1ef88ed041251f40e7875882af047c31f80050a3217dc535800d082e0b0c31d863f038a18dc17683a30fae0f7c47682090cd251f421f833321a5024e16180110f9618b419b819f05d2024c33782b500e9024e161819f05e24a3c9c882e90c1600440ab83370c6a18fc20b897b12f251f4049959e833f00441618157125e0cdc31a862d0f9618fc002851914d6003c1768093033e1a3c24681ad00ea1a742c084cf069e1ca2161c63f00ce4a3c0618e18845f105c33488ec833f1464006800500221cf44bd8a4705b251f4359959e833331cc161417580ba08920b0c57d045e10e20a5c73b0dda079a06ac0d50a52008a06ac0232a82035206bd1230f4903566b0813f01aa15dc1938bc5029a08741128b211ea616542d388bd118220540c3919e804704fc06a8577064e2f140a6821d033e355c0ba8d67004635841cf85a923a222f41c183851a52205469b831b1a7e06fc3d280c51ad23e9c59040239ace0c9c5e280d5033e355c37d813f029a08740ba8d330e0e0664251880f1aba23f46af80231ad1035609f819f1aae0c9c5e28175044a353c06a80d716421654a4e8d67070a34a469b8c970636226c69f8d15037e106c2918f5281af03541c180d71ac2561409f857107060c9c5e2821d033e355c6b3839f0df616a41c288bb1a5234dc64b83b31f4e0c6c2e28d151ad234fc6a486670789035e6948c970fb2250a06acd4f0a460c9c5e2813f033e355c5008d6101aa35a406b83431acd035e10e8b51117e203490788bb116223e44578a0902961f0437d85e30d861b141fa93112a92015430080d7096e228443a83ec81af482c3be842907f503566a78d291ac204fc2b8819f1aae0c9c5e2821d02ea28043b7864f1aba07042928d67073e1bec28d85a901ae05849fa88bb0296051c40688af0bd22244907931109561b2c02a88cf11d6108c23b8abf01aa115a1a1c7d317da34a2193c343064e01f47aa4327827e149c6a7807d1642067c6ab85950a5635841b28d69064e15842e18d5d099634fa1b2d4671a510c962bd87fe841f083c745419f912a34a41929155064a067c6b4813f070e0e5c69b8d6715ce0d92192cd29064a0e4c64b4325833e35a46b0813f06d2353c69485151ace125445d8863117e23e442e880d0f820c9469b92f5275a4d8c133861d00de0a8464b4325864a43721b4c13f033e35a42b9821d01ee053445e88150f4a34fc694813f029a067c6b4821d063634dc5788368833f34a44a6819f1ace34a409f84d30ada05345a588bf117a203440a836b1a6e0e1c18d8fa71a7e2c840df80c486d70e142a14161917e05843278d5c86d3147c6b343658a22353a112c225033d0d0e2958d60844b04fc0339491044a0d92192c31d064a49c469f422586862f142938224868715c40c680f100ce0da46b38f7d117e203469483932b9635a44f28d3f06360d0a1b4c525044b019c1f9806729224c3c112836599062c82112cd4f1ace15a45e282250b5222fc406806706ca0d0e1a18d3686cb353c6b38569178a08942d48d290636572c09f8d3f24ee35a21a1c9fd12c90c9e26885a30b1d0c566368ab082770d0c7b640ef81de04ea10fc21f0166181a0adc15b0251055631f8f4102a907ae18a81eb1dca30842bd8cf2862b07ac291856283d715540f5810714b507ae0f585650aee1554083852319d507ae18a8c210abe30940f58023184d0c560f58523184d07ae2aa8a63020f1d848a94063992a018c242848315ea4a3c64b406380c604fc64a822100ce15541938af5062a16043b0840d191e07ac1b281071c2607f40678c8d234e321433c87c50f8e02c464b87330d9d0d961108dd0862b321c09f8c95193647bc4608187117a205445f885d0f820c9c57a806300ce528c647840d25b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2b40168662804b01f46168bb119060b7411094c9000a0094669421da51e4bec00380d91906123c00282e90d3a0bc405592fb0766126403e8c271756340c6548ce3043a181c23c89fb19b5036697d8067010e03c411683b307b200141c38f851d7e03642f990d704fe3eca112d2fb251e001a10bd25106aa2e9a0c5c6ef07e20eda053d2b101ea10dc053818a809b01341434205a486189c17e41ff932a05920b1c1632abe3d9429741e7a7fe407a0f1cc7b21a1073e27c932c839752fc80441c7a50a13fa0bcc603048105ae15d812c822b4a94043813d03de18640309521083d03f6030835e81cb0e4c69640c7819e0c4c4a3406d844211a2013c4b90c3a17dc131816b22aa009c85a826507b60f646418451001a003c3d5820904160dfc03690ff061e0b1a036c9150409009e0b591550972098c2fb83db261e572c1ec8c8308a21eac3d48209041608340138a9524320efc0368379152a098c0b5837f122a008c20b8f532011008e011951d099a0454244831317662594686406d86fe0a94162895501ca01b402e82251ef6547409f84811bae1edc18c406d882e13b2013c16b07b20834105820907b61ea425c826308a2320c008835b018e0cac1e0832d16b2255407e8b690582094c013806d222d03f62fb833d14a21792063c35b0972098c0b583db0f560f64105837f08a20aac25c826302d60f6c3d583d904160dfc1ad80c704a61eb42288c83261e4554a2681790186245401180110c3a105c208854f1e3603f20bcc4b904c605ac1ed87ab07b2082c1bf835b018e08342288c83261e4554a2685f70022187419793a7122a008c20b84110a9e2f7c07ec4811da240cc6eb819501f9031e2fb89910682031a0a5c1e305d104b60b2832682370f9413040e78ade2cea072c67108b503065f2814d18ad024e076845a80eb1e048ac406982f22f7a030c73b082e1044008914d01ce13bc03092df00d219142c3877f0f0214f4261899b00ea141433681c7045101a620b841100c2039c277914d002217d436b846d0d62084c38e4061a29a018403480e7023613bc2fa873b0b1e1e04a8980e480d3039c277914d0126163a030c0e700c2046c34e841700d2073c176406981ce453432287810236105c71880c080c30184073869d025a446c5a980c30bb201a2096c41701ce04b434e801105da052c1bd81490181052e07384ef0e76538c524412da29a1914073c41712120184061841701ce17d40ff890900c21cec55e914d0822052c060812d03f6072c0b3c167256104b696f812d012a1754238821302ce475c37892b12215052e166841701ce07fc48480610e76453400881e716d2052c26881cb0802083410b8231183e0d721fbc56f0af6188a1aec1eb1d6907fe8a68061082e18fc48488ed034a2d4c530835c81cf0044073892f1501039e8a68061082e1cec2fa87cf03fe079c4ff80e7121218341ae8a6f0c9907fe00885f508a9072e2ce911b06b9071e04a80c080c34a3c0e3956100c2046a0e3d28f0822105c39d85f500c227fc5b4811b1c82242488d928f260e0d72030c41d082e447c39d80c119060e4c03081c70de1039e3e780110822105c0f3859d0802039c0e541fb8d3a067e24f81fa805337b414340038c72105c1fb878b085a2edc8b885f70b92183c17882e90c1610749ac802906b20d6c0cf8003245e45045a3940b0ec216042a98a5703fd00a62fb82f1176e25ec305878b085a1dbc16692a50f9e453453780bf0f0a2a94014874909a20b447a48f971832001c65e8cbb105638321fbd17128da572a049c0931c090e7e5f883f3196d0d0e1a1800686cb15c44c043438686388ca718dce86870fcc710839f18d60d945b68e1717fe373c1c9914d1c3a259493c83431be10e7e1b28b6d090a453470e43698dfa0e14779436598d601f45ff914d1c3a4a947118dcf17e2320c7108387000a0a546f84343863637e219cc27325790c9e63782c91ee50c1656f8b070ae62c3213cc76f04f10b0e17882c285b7057488d85cc81430284054847285b31f5c72a42b180ce034c1c98f6a82431704090429980220fa20fdc59d06b9057652f901081ef453439f874508fa14943a282c90a963d3c34b816f0b1e1822003ccbf185207ec14c8bad02ba33bc00383c919ba0c6c6678ae717e202c2003c1fb02ba33bc2bc8299175a001c584914d19fe03dc45e8815016653920fdcd070f9e32fc4a680b107b60e0c614815d19de453467f856d05322eb40a680071612088c2d480b303f50a668118cbe82bb05741c182b1261e2eb20aec2b1175a148c67f82991a0e30a45a888bf11f2217429280b1000e2c2465f89e502ba337428b831b19ee333ca16853325750ac62918cff0532341c6148b51117e23e4406852501621f040038b09197e279466e831b199e1bf4430838506d617f439241b98ae606e214cc5250532149c5d64299800e148c0588c1f0ede572c1c180071612148c67f95b7117e22bc11384d10a2633dc33d92b31eee4c442f490ed11ae4e02003c85b254a341c3e08007185208746418df50162125465f88bf070e00141f38cce852b1ef410e84e283e718447e2419daa8e03ec78c40ef8b6216cc27f853f01dd05863f282b081cb13bc072412da5be0672072c6f10f4e1bc4071c6f30d621abc8a6871d22a501862918417053218fc0718b470b8a) (ReplayFast.packedGroup 6 0x21c03e806500f2037c000806a80fb453403e808700024a3c2a3410984b6098c38740ffa5e2154207ac7d1126903ce315815481e301241a4941c81c3572c0d48021002201842c280e1252e4534104951914460bc417691530cda19ac334823f0bf2044c2f294590d6213ec38e40e1835203840789423004228da078c0e1035201842c280210726288c51b85f9216a00345bb891481c306a439f80f3035201843e58b79038a0084947801101c245341c581a1144619ac3348be102ca474c2ca8eda81c307145cc80f31f1a0d840d487cb00c239545bc858507064a3c57a80b1190a32347c580e108f602ea070c667251e2bd411189bb08ea125c0708c9500e601c43e294c903d64b24a2880f1117503ce0d48061002224ac511402181e6018401040f3866e008623e85090042487c51194710cd6131c480928f15e64e44a8c94570f964714079801117c2161c07a8251049e24d4358808a81eb4a3c0a1860b05d20e3ca9e82cb06da1e4a010c0210f9614248e281bb14462edc20a85f902950086084928f015603cc2aa87cb238a395434b8475092e065c05880ff1c0a4a5c0e2847d059e105425882091efa0b2436080f50b0e008445f84a1115256b469541098d2e51c451140ff81e61a5c0d180111446249c70284b11e56071416440f5a51e19f43fe819281e71e2ca3d8061144503c621383d7108a22ac17e862704da257c1fa883906ce04ac3f340e1844604243fd87f9101a2114448920f0409037e0438001083d029e2858a9280fb01f464180f3010e000407a80650396320c05380870002153408e407d800203fc83e85ed010e090c07889db021a3d8c74680df09a2320c053800100fa059480480e11d99043604380011da200bc07f907d0bda092c416887701e2090c4ed8079014e3a3431984d720fe41dc877803681ff00040538c83010e01942df40f5814e00042df40f380024a3c05385bd01a9037e00080f105a502ee05d869701be0044702875311da12e40308669023e055c1f493bf06b60ba4305832d065e31fa06fc0bb01be4a3c07983eb20f503ce90f81ea81bf0bc406f8696817702ec34b40df8c763814002811e81bb0d2c0a040bb8c7e16fa03fcfff27ee3eca01ec52d083e00f4043801300fe03cc409403d8a5a107c009921f00ba1c6405d905320fa3e5c01e85988177107c2968013010e14a4292871901be0e7406e80bb249e04441d28f2a817714942968529083e004c04380df0e32147c1ce80dd297e0d0c0a284dd09ae493c05d8fa11f3a4dac36892ce81bb107c009807f010e01749fd8441104e1f8407a8c0d20e62a3c06e82d081eb1a0c2dd40df80ba05243b98471041a317a06ec0110026561c3ea835705d2167419582fe81a7093422e833a8183572c8a482ed041a0ba4185804728422eda05dcf2b09be3ea205cc0610545029e053808700023b42053c001059a02e405380d30176018420891371f2e000407894d50182377a05dc07901761ad2069c0a701720b340308411000244dc0788f631f2e53546c740c1a0a2135482a40a78172021c00080a7022a0a8a053c001014e402405c94bf24a20b3407894050182021c9fd88291096069c20f40c183e63f0a05cc079010e02e405d8001220e037c2ed40a7a51e001c03c80870002320c032841f00d7447c883811500d6043203cc08700020472029cf09151901360608dcc80030004043822d1bea029c0268053254a01e402e8c83027a07bc95884d1062e153408b8f4d152d01e6043804d1d7d014e0338ebe809b029c20b822d000201f40788053021e37946419207009a019c9528139202a0b847ff404da54a021c02980a71906153420b829f071604f4928848f1bea000424c928f01e203d4958915922360b6ca5b80d3009a186a029c079010e062c0298c8280f3021c0538df5082e00040c58079294e016c979936700ce04f412b40798242021c116821d022e03749db94ad0b4210e429e8119082e021c24c818b174e03c409080790fee21e49db8df500fa52843d580a509a203fa10ec0a7000201f42e6805d176904862058121023308b4043811701ba4edca5685a1014e000424c818b027a019c02d85cd0876018c2e4825f0231062e1168087022e37d40008499254a4ac43228f4d039104e626880a71bea000404381ef0de2019c91d4121810e105c116811701ba4edca5685a1014e37d4000807d01e23e9c35c843b08724ac45d3813909a2356402e8120814f029c6414139a26601547ac8195205d03fe01883ec814f4a9404380ff03de13440008df5027a4ac424782cd09de029c6ef8138814f00046fa92a5010e03fc09e92b1091e07bc27782db09ca12b426882cd082e12646ba85f90512029c0e4818b139e42247cf82ac81ff123c95282cd1bea000404380ff0de24ac426884e509de377c09c8989001a02eca568a168273182c21d94b681ff01f400092a51bea04b426880b1251e001c1c1849908ea03c428989c5197a2e740168cb881b3161c537858e80cb018409e4001a54a0002012c05d1169000697d80ff08ea036410e82250f8e019401282cd010e01f407883b319060b741c1800505e20ba424780ab054a04e45c1896117362e7c5cb8ba3044247bca6c86fd2a6e0c5c4ee88c30002188430f8079084a1d2caae4139a99204e445d8c1b1392331c64f88451122)) (q (ReplayFast.packedGroup 6 0xa5411f406d802203dc033811f000a182c17883170022018407b811f000a019c17882e9045e4d6422582988023084c00883131c0a001a008c21301ee019c0b780b1229a38141ed95cb261e0f6410d83e9060a001c5b487ab0f5208fc1f8820b0992116c1a0801116aa01b4215416f81ee02c410d876f042605bc003914d07b64c3c1ec83e90f561ea411f83f10416125426488bb0682116c4318b5506fa10ac1c7831d2399086eae5810e842b005417e90d2842703dc058914d1952084c1a0914d1952090c07b80b10426001c244902307e2532445d886303aa2fd41c384e106360f6c1ec83eb08561eac60b820b0ea206fc1e4926507610756a6488bf11f221743e2838502e652f414b85fd03a9084e3e28243044e07140708e05173632bc60b8495193a22fc9df800507ce327a07bc81317e24f6424980f7000e1d1439f870b27b22fc41c18c1919622e740b98525073e0b24a668269229a32f20bcc35902f20d7a07bc63b0a5a08543e88213262603dc3a34215842a4c4c3e882130e8e019c542819713ce0d6a10ad3130fa2084c3a38067150a065c29284fd2541084e39f8e048423548c5f341fb87ae033c1b141b18d2e38140d6c745023e001431a81b100c207ec1ad88ed0cd210fc0d6832d0cde4d620fdc005058506c603081b11c0a24fc15d847b058506c60d88e0483d324242d888ac80bf14f49d585d9286e518c6dd805f0e61071e02686e90dba45344a841018286030a026c04d000a030c06982e881b7407c83b8f971fba497c82040d38186040402686e90daa1b9c04e84c101a61dfc3c08275066e19548a685872292082418340d3813a030c080804d00c2454c3d492850ec2453494f809d0dce1b5426080c3004207a40fd874101a6036a080c04d0dd20d1c36a86e700c200848bf8763048e1e4c1de9183069e084422a93c508e20ecc766830b080e166c13a8064809b01340808047139e0bf4329418992261a02080c04d0ec60184010847905fa0b3c061803f10ca0ba4080829f08fa0efc602821303120dcc3c087cd08e607ea0c4c763077e084414f82e90f6a51ec1e384e91b850406010804d018621940c4947b13d60b3423c803f02020b3c3aa926f169e0d0403086c107061cac97782c902f90626167804d1bf61d5413a836f169d013602680c3059e116417e806100421f3c8a4926f041606241ce838b038e011c4c5828904a202fc04f82150f6a10bc39584090a1d08560f487b10cae0eca0f4c3b709fd071e0a1860b05d21aec14f418989161c2430582e90c0a071a026c5210312030c1678061229208344e3821502860ba492e829f060609cc1ae804d0a0e29bc36c404d818645340c491490416271c106821500c2050c14f82e90606008402682751b8607ea026d14d2292083410a925d00c2050c14f827306ba1f3c17483031342099c1ce821b0d82008405583830df21ec494f8e390aaa107c23a81db1b5625f478381bf04de23f44618817169601340f4426fa1723bcc6f1418981860b3c22c80210e2a39940c4826f04f6122c290914d0f9e44648a480c10c16083415a830306ba09d453781fb1c5a26b4052883a8917011c4c444819a4e4b54685447387fe11ca23ed3d11d8900e6a5b95bf0072415a0d0c5af010d042620f84970962163a008c011021101a6008806881eb004407a40f3802203ca000c001034111ee0008a8e88f3000425d40238002008a1fbc00107ed0ac600082b083f700040fd430580020c1223bc00116cd03be00080ee88e300442824161802205820c2c011030911b600084cc826b004409a446b80025702080c001020111a6008848a88bb000472b42d580220b5200dc0010035050e0008142830300440c0440d8002103216fc00105bd0cf6008833c81470044051445b80021e221e1c01107850de6000837886f700441bd445780023b1a22ac011184510e600086988857000425f442980021e0a213c0011ed5108e0009472883700042d6441580023d4a045c0110115100600089f487f7000478843f9800218ba1fac001177d0fc60008ce487d7000470043e980024d92168c00105a10ede00889d08767004473e43a58022237a1c7c0010e210db60008c5a86bb00445f04357800216721a0c00116fd0cee0008be8866f00442cf432f800227da193c00107490c5e000922e83a300440e8430f8002307a0e6c01103990c2e00893f085fb000457942e18022248a16ec0110ced0b4e0009534859f00049c842c78022243a05fc001017d030e00080c2858b000449d42c180022b42156c00115b10aae0008b2a850f000459e427f80022ce2136c001169109960008b3684c3000459f425f80022d0a129c0011591092e0008af48487000457b424180022be211fc00115bd08c60008b18845b0004592422980022c42112c001163d08760008ac4840b000459141f380022c520f7c00116bd072e0008afc8377000456641a980022b8a0d3c001161d068e0008b28833f0004593419380022c5a0c5c00115b9055e0008b6e82ab00045a2414b80022c1a0a0c001158504f60008b1c82730004563412b80022cca090c001163504760008ae48233000456b411780022b4a08ac0011595044e0008ada821f0004586410d80022b0206fc0011661021e000849e80fb00045a0407980022c12035c00115a901960cf80019906) (q (ReplayFast.packedGroup 6 0x362013c24d07e61bc43e7823a802b0084013801506f200bc80485f700921464208806105da12e4131804122aa11449cf91ed06ae301409a404180420124293852b01e20d5c5078040809f4c3c0b14027804200540308026808303ac09b8134805f00542fb80490a320de420880611212445c27880f1009e44c4020828d005d013e010801506f2445c2fb804f002203dc74e83ac809f00541bc80491212445c278804f051a0eb427880f106f2313a027c5f70a32104403092df002218c40b08612808300443208411006f0084141805d22aa3144011402f8e261eca00ac01301fe008448484f100c2042c178828303fe07a41584013805e3e1400984d11d19004e0209017002a3afc01b8061005e06bc00985972af640242209005064e2ad2020c0151d7e025c0178f850be21b0400a8ebf006e104c7ff823300821874300804f09663fcc0c187391fd21a8c2ef8e8d0fba208426a84db00fe4034808805f084a4012027c0151d7e104c7ff802f22da3e12017c03706f22ad400a84191d7d005600a80211f0a00bc027901500b63bfc2e68ab50b5e102c0438fff089e4f0c1e88883016a573202dc0ff006d013e01b80ff1c3100de0278037202a018480b8f3d015e27347c2403781223afc01b805a809f013c04880151d7d013e79e8ff31f0a037480a872f006f024475f804f059e00da06ec0911d7e3cf40ca8061202e4b0c02a84111ffd024620e8f3d0832024401d8f8501ba2cd455a89e30472135c04f836f0b4a403206ecf85202a21e441788b8812f107480a409188320382027c021104a1f7455a85cd0b5e102c0278086806f20b443b88250fba3cf4483923b09ae403401b8091039e3ffa02dcf3d002a3e149a7901500c2273480b40158212005480a80611c320de491d40158042042407084d1012e016c2e6840b0b5e3ffc0438055089e118446a88830fee037402f900d09aa405c1aa80150071037679e923b09ae4d7c80684091fe5025e01084d100620de40468f3d24760d347e884d70b5e102c11b900d010e3ffc12480dd089e01548028fe92786025c0929348821301bc07080210816105c273844f010e159c2d78a5f0b9a03d604f8047017d038655a804706c6278a05ec4830231013e22793c31ffd00e64d084d9060e4382010c0bd0042013c05e8021007205ac02d40bd834a008434e810905d607140d884971c0a059c20b803901ea10840708397070e16140008c95191a321405e89f282cf00e434e810900420bac07a8c86821300e470280050d3a28f401082ec81eb03d4010891481eb069434e40f38ae2083a010c02108321a5c20e80218042105c70281ad0041039644b83871349008601c85850022381434b840b034a008436781090cd20b6a05dc2e506bd00e6702921f01e6065c010863f2a3200e402382fd06c6125c072820702b900e631e80f301fe03d4010921f017618fc33e81a5092e102c18a80c302120b34174869d007103fe022837908f103d670284b101ea381490f80f3032e008406181a505760b6c0ae865502cd03d690f80f3032e17fa079c63f0b0a069407980ff0d3a07b431f86cf1b020bb400680e11c0a42d42fc82bb01e903fe31e863f0d9e399c20240f381e6016a07ac0f328ae163c18a901081e717fc94c866d0fa20c3407a8cfb0bfe064407985d7253219a40e8945704b903d62ff87d1061a1c6431e921f017618fc33e80ff0e7e17ac8fa80f50d3e064c20585bb11a62a5ca5387dd039a3c3c9e18eef1e2a109411a41cd817619f407d802b14ca522c7df40ff8bfe4a6433687d119f60c32072c58f0b160aec0e680fe817718fc70281a50176487c26380e507420e643e88769032e14940c9901515724bcc65a869d09d626dc7f18fcb1ee2421417a84d70251064e90f81972125039631f82070c7e405205dc5090c7e560405d863f25e502ee31f8585034a0d6409f84210176125c7028381016611740d3819301c2277407243818c7e3bf40a486ce86df0ba49d14363813e02fa1acc63f16f9058e40983db0f56058a1a7cded00210d063388656843350dc6f7868d04310cee18381da865b15cc195d145117a23a43e09592863310540d285b4861b019c31f8b7886171e6c7064307860a1f242928529154d0c1639f88128607021c7b142e79dee090a13cc5ef1ea10616268827881270e240c240758cf2024a00ac73700e9000e2fa8002801700540054095812a004216cc30d15410b2e1108642858706342c9408f9c7213fa019c033011d0a6624192128507385c033426980ba0c640f94247891255ac4b5422f8912560a10dc46108c9085648c81fd1301075e6f58c5913ca36fa0b7c41308324b7a0b5c5850021047e05f804705d101b68ea8e81281a3dfa008c067023e07140b7821503ae004403686cf0cd20b64070867d01ee07ac0b58d7505ce50f402e8d53007242220b5c0e102d50856036811f00221b3c3348067252e082c10487d701ee05bc7c693132a320e0410a828282df01b4008811f02de019a109cdfd1af62a820b7c00505e2182c17493130fae1b3c9df866b0c0a51f41a3832b065a2a24223411f8682001c08f83f1229a0fa407b833b00220e1c22d848303a9047e811834080db01b41a0806d0022018407b8b6900ce0014174860b059645c41f59023070e453419d8213000e0fa41f8845b0626) (ReplayFast.packedGroup 6 0x1840518581060a010c52487810a8a4534014877f012a10ec0228039014e2684054806908ce0c6400c83ff05ae1c5c4aa9173031e0cc4522816f009502a62dc831900d1029e08d81490b720c64804403980724fe410d4045860a1e043bf8029229a028c2c08043012a29242a282f10bf200e437986b30089025621a80a901fe0bb4034c46b1e3101161f28095180a434c80489150631010e3c0877f0dce1b5402180c3013e01a44cd9195008901a63c080a30086189417e809f00521dfc20f8727023611c413a8433014d010e36a86e70f02028c29e8581229a00a43bf830501b605d41a5816d01fe0b54219827506f611c430a841f008601a20b6c17d059a05b46c6417d9ec6247483b813f09ae09346104175860a1e043bf8029229a028c2c0853d0dce1b5406d82f102da0b5c0ba416d82da020206dd2dd06aa1e4c06d82ef0d3a0bfc0b6c7272329036e1aa818f05ae0c6414d8061042e036a051d14d01461ba42c340a3a78a028c0b682ec81470c140518a4909ea17249e2914d0052030c2228175827e0c6448e40a3a29a028c372858681474534014877f0f02161c369835d0e4e028a0b6c09f0089008601081d682d7008413741678042084208dc0210235008e010802282c700841fb40078042001a0b0c02102e9035601080d482bb0084236415780420b0a00dc0210035055601083108277008421341378042100209ac0211edd04b601083fa823f00841684109804239e207fc02106ad03d6010830e81df00841e340eb80420ab2074c02118b103960108dae81c700846df40e180422fca06fc0211af103760108bd681b300846e340d38042304205fc02102a902be0108be6813700846f1409980422e4a04bc0211b3d024601080de811700846c44087804237aa03fc021189101b60108d8280930084609403b80423772014c5af009200a401d80c300c228dc031829d053e003c660403b804216bc0438029257a012401d827505e20ba41678c052b96071c0d540498042068407a8029007609d402485d10c1a50dc03f85af122a0bb4036407f805200ec3bf87811e164f142c88581007101b6182806309de26140029286809317e43c0803b13422a8421985af284900a63c0877f129e00a437484710b5e00847218086805300ec13a8bc10051011608f82ec805300ec13a802906e2572a014c02100761e043bf894f060a00a4043845f00da29c426c8881008a063c0a182f105fa034ca0b4045804200a4043845f00761dfc18287811102148413a89a1129e2924231806d00921364a1b849b2662549ca279273146e005c20c95cb05620112024c049180901b6182878114e213643bf894f04ea1b045b282e92b9649bc1c1859706e2505400783b880930dd450a4029860a292401d82750f0250dc3bf894f0afe16dc9e284370432274c1bb802880770084230803b0c8d0116010859700c20e0c360808708be086c0be84ef06e6474c1a38f5c807715fc043400f80420ac2001c03b001e0114ae580030dd21f3c5db835b0f0a1d8c072400d804e0ba2001c02100760034013914d008e2f043e7864909a20b4400184ef28f606245ea84568007009c29383072b960e8c02487cf0f0a1d745db849105d209ec3a08003010901263e787850ebe45c40139508808f1d842c09152807711e4013c047004e012401d807f0b06012401d82cf011601b401080071832090465e8967193901fe3c58537264900ee8a68021008e009c024803b04a20d8c05f8099012240241ab807f10750246010804706c602fc04c808708ae01fe15382dc80774534010803b00920c1c167808b012a011c05f809906c6115a01dc049059e022c008804705ca0d8c013803b00fd022e024802705ca011c52082c7176d01fe183825100fe1a4c15384f680ff025403f86d302c100ee024804705ca0bf432982cf06c6009c1bc82cd0b8e17442e98f350d260044126833f128a0cf401084d10a460d5c83e8303007617ac1f68871107a3f740f3906280ff29f432b8aa080cb008422b404980260124126802705ca0fcc03f8047017e004c172804900b60fcc04a83db0f5245341b1802101360264045883b15220192045c0210132115a03fc05b012a011c28c8289052600840238363229a02fc268807f03ba010492a907d12e63f1203fc0210132115caea405f804211da024c013004e0b940248a6d14d6171c0088ded00be148c020405f8a2607d422940418042021a013c05f008217e41728047017e0d8c04d8027060e01fc12680e280ff017c020804700224c944249452804f00848a6858f004e0d3c032406d800a572a02fc04706c6278c8a680410bf20b94023815d0042163c2c383e10efe021c16782fd01160d049bf86b105ba0cda017c78b176e00ba020c02105ca010402f806d068602ac03f828502ae453470f8247019e33cc02d812880ff0104790806d808e1e2c5db842d06c6278c2d780d880bf0104172804706f2017c3c58bb7085a0b3c05f8a4101b200845e6816d2baa03ba02fc37900823c8479f404180da0b94020805f229a0de42c78a55027501b63c58bb7085a453406c405f849a00841a1805b02520c4c143405b9d020a247bf404180820b9400880f700923a04060812c8093004417280051efd01068118e1700220b9453685c70b963a0403691b702fe1eb4074402f885a)))) (q (q (ReplayFast.packedGroup 6 0xbcca8d92bd2876347a019c0210102012c0438bb5009a017c03481db0142346c1c2959b02e608a404f8071228a231c11389e9001e342c240803303f50286025802100be08a40438069190e196402691451176211444d838b081e342c09d92a6813f012c010805f0452021c0348c87009a02040638da91136342a034c04b00d1021e007804b0bf50136025804d00bd01a600785251a4101362b8813e8077003405182f0801f003c02f811d044e00ec9ec926f03b631749878383071a367201dc00f183200ec01ec3f303b500ee02f800f171200f4010811d228a22fc47c803b187a020460c889b189a3c1c02b8385052e099c62e86c1176e124201ec56900bd00ee007805f007615542ab803d22a61d8462a403d807613445c8403b801e012c09f80210102017ca6288bb108a003c08e803b05f5003e00781db007a0fcc120403d80be15b401e802104420204ae488c111c21f1c344403d801e076c9ec805f0ada13440b2804d0b1e00f40ad8f6c809b003c19d403d807a134402f8221004202042b695c9117a223c2c780b320f6113402082df084203b4032403d801e076c0258229060e47541fc403b854a0032017c661018e31dc6f488fa801f00ecaf9803b005e017c1108021010215b4ae488bf1152134401e800f09a2161c3b087cf24de0f7c55382090d8200642a984a1059256b2007c7cf00be08840409037001e454c0068aa70ec24f1436081c90cf6013465c400f8186003c2e6403d8f9e48f47ad80210102017c5ec8265016602b201dc05f0e3215b4268858f00d2134402f858f005e15b4010826d1b66259c6be889b19861c642688068805f017c38c856d09a200ec01786f10b1e00f4390908a807b1344017858f00be0884040856d29b2330c13680b305962fac1cd9036805f017c1108021010215b4ae488bf11f257cc14b86c109a200ba01dc02100be0884040856d2b9222fc47c86fd06c213443e3938307560e0c36086c7007a330c70b898c8043047c010805f0096035401d81db0f8a001c70b800d015e0a94a6488bb013e099c07480bf044e021c06f91d511364af407180e501b20f4c0df81730a91021e04380be813f532445d8845017e540c072889b01be033c17c4087819e01be059836480770fcc0034021800e0fcc0ed805f0096035404f8007017e385c05794c91182061c010803b014e059a01dc05f0096035404f80870142001c70b80af017e008407494c9117a205403780fb00e601c48fc90af13ae00ec0ca8147037a1e4c122831d10c203941c58f89004e394a050c09f0096035405481db014202bc70b810923aa0042054c3f301ed028602580d5001a027c02f80bf044e532445f88c7101a02a4037800701d2042405091d505720f641ed89650412082c3d587a901ca0efca24837f08de0ccc091833d271902a602f94c91182061c0c6804b01aa027c0b38109014f003405f91d501be0044067838b02060f6c05587ab05e2512423780a384a2093c1fe409f80be02fc11395cb060e49bc1c181db015e03a43e294c9117e2304463880d030e027c0509257033608040ef8102814302fc07c8007071603941b581d9079d027e074926f015e0c1c0ed80bf00be055c04f80fb23f2011c01d409f860e076c93795cb1d92110c0b3409586162dea004c7c700ba45144df8b3b016a284445f88bb117a231c8a7879f0f36197c32e865b1302218c4588843111e07f410080cb019a00c422685eb013e026c29c843124b222343f48095103a0c7c0e180090d55026e04d843124b221ec3f48871103a12a41f6409f846608dc171409b895e21c41f684a7094a458a004c5eb013620bc04a934f05c608dc1d38009013e10c4444887b11ba21c413c8633025d027e29c84af11d609e204dc88d11e210c413c8538812b210441782af269e0b8a02fc09500be0e0c04d95cb1bcd026e62b809b04be429c10f8d7723aa36f202fcc57013e32f41c58dad073a076c37e839b17ca012c693809b0102097c009805f23aa36f40df821f1bce1f3c0508dc5257a0ce4133829105124bd442c808511ea1b040b540a182e60f5437e87c30446113c32f80d10082100c1f183a92081027e04f805f0025027e12f809b0096349c8ea95cb18ae36f410f8de6812b012c693408f920a2962040d14d023d003600682ec80d31bc4ade908a8087182c021405980960352021c0432a2500d620c841d011e00d40db80590526303455a868305e2058202cc1b7006a023c8aa811f0096561c18c403780960c6201ac035036a00da01ec7cf22aa2a9a01bc335006b01a420c808f0826107480491171212052401e8081006a0444145823d061252ec01b815d09de244201ad009181a3c6482985eb222e02047ee803d1212012c01a8ddf104a134402c8fc5051e3dfc01b4059a16e20f402c826a80d30224047841908261074804803d20a60bc48048c0d1212445cac38f1905160a4c1d6830129764554ae58137237240d4322836100d2533c71987ec811f030c013810080d301a40138161201101a6209841d174e30347b18c0f0c66414c4c98872809701740094015882e0052022c345081602840cc40218042026a021c7ab05c100e601382ec8053001c6138489047d006601480610032189420f8781014600642c083050c4a027c193914d0efe046c13a89a1011e142c39a852e8033) (q (ReplayFast.packedGroup 6 0x3c0029154803b11440084019802a0a8200bc4f306aa17e41e1827706f2004c0858169003a04cc00b84690392192421e87371491005e27980f10026042c2cb83550bf20f0c0b48131002e018401a913905424dd414090ad03c6006413a800d12a603ba035cd63044e0812034c005001d019636385dd1c95017e11380f280ab131403d4051806a0a8a026d3df12aa143201fc7df00a20154280403d86be003a01dc31b001d00860108058805b017424387bf0af60f2c19288e5121a4802010c04b2ae6007e00f85a30036121c06185951e3201040fb8021027e2ecc2b8895b05be03b445e888f089a009621080648043006c24380210ae247ac00440218b46006c2438f1900822e3c0108555137215a43b08b8b10de2e542d1801b090e3c6402080210ad227e422f8f0f02e201743e3818711c2041434380310c42185a010c01b03ee2e1c4ae805d089e089c3e38487228a009450889bf130222fc45e879f0cba196c10080cb019a00c4457888f089a17ac210809b150e0fbc1ff85031719007e00d8595286622f42438559111e14c406185a3089a3c7c21085870b160c1c3b784d10036165496a85a3090e030c78c8041001e00246ef86e9178e2ecc7758075000a302c12b401b81d6043400d806b038200ec8a6811908721f1c241801f043a00fc05b8095004a161c48c85eb09a2049c0a8401f801e007c0c5914d023200b43e7951300061a5200fc0eb229a0464241810d0076006c3b784490b16150410e8e93037600b48ea8021003d00b600d806b005a062c07585a306da1624007804d0376475418d8139022a0f5c3308bf1007a044a026c02d0316043401d83c9208d00ee00d806b021a157401d401f803601ac3a780eb0f8e043473f88bb06a6007c2928112803f1bec28981168037006c00f403f8232087408680c3016e15c478f401b81d6006c05e802d031600fc02682c1065e05942948184809b006c23a857d1b6100fe01f8203028100fe00d80bd01d5006e00d803ba29a046200dc00f003600b40c580eb021a0db401781bb0eda074c1e083bf0ae604e433081410726093484e861d010500be8f788bd11d2205445d88630ae61d441e492710f4a457c2fe800e805b1f3c00795130281006e007801b03161f3c1ed8695038e24f200dc01b005a04640179455037500be086857b079207c200dc10d003615ec33c80ed01d61efc0868ded244a0a9435381ba805b03ac241810d23aa15040dd40218cc204e200fc04b0439003e8a68013001e0e0cae5803a801f00b4007802f050e007c02f80210f8e020408e803b060e011c93791492b96076c006807d04a60824152855d1cfe22fc45d880d10c622c401f827f0eb6486c1da94f503be0dac4bf8320807f003c017828722e237ec8bf86e5029d00ee017811d005a02ac00f802100be09b401d91d5033e00441f98e17001a0bc4128824f03b6094c15b84c904ca0e2c0c08672807700bc1fc402d805e00ec136804d03b6017c0078287058a008404095cb24de0e0c129802d0a26098201dc04d03b6017c017811d0442007c01080810b8609fc8ea819f0cc209040068e17056e094c03484c904ca0e2c1ed87ab08de512401d8a45004e00fc50e861d245501a60108661005e047402f82210c510136017800f0a4a0a1a01ec6fd0ab500be00f802f0042017c00682a505f601a4423402f805e0134040805f1afa0c1c0ed803d1796532464e88bf1eb623e46b6807106d215540d9403d809a00bc9378d7c805f01340178011002500be017803c80e70c4c330884711ca23ec34582670c3a00d4150402f9c2e00ba034c8c300d24512017c04d00be00840408073005e259400983131ada30f4042832d1add021600f804d001a0f6c1ec82b705721eac3d482090416512423783bf06fe291401d909b007e0cf40f0402f80e61dbc026802100be2f2c0968c81228a22ec422802e80e701341c58073025a004a039c08100be532446088e100e615bc038407392da0082038c04d001e0084040805f006635b2026c04d00d3155455481071225013600f91d5009a01a46618cb300be00841968c18809b01a40078cb72b96007c0348003009a47543e782f1001a452415a820b041a01c43bc8bb7278a019488b407186ba07941a840699136013600f800f009a369c0348db3060e1f3c93795cb22920e8c1068071176e1244139828905220212038c6e50da622da034c05f0042451402688bd11d2007c8ea8da300d23132026c04d00e2330c1838f372b9501c60268c19009a007c8ea805f00420cac65940338066540a026c05f0042451445e88e9117e21740078071009a385c03980210102003c38c897d003e47546d5827300be3c1c03484bd0f9e572c060828905220ad41ae808480d31f1cac9404d80e2017c0109145117601a4007804d00e701cc0ed404d87aa020402f86fd2a060132038c00f00e201ce292839e80e3099c1ea805f0042451445d82f3001e02040ed86fd00660134034c39b08a1013600f92bd23aa003c02f80210f8e2f6c5d28bdd0cbe0f141a98beb0eb612448f28be28067451445e88e9117e23e442e880d0f8e0e14a5e93632b360da49d686a3024a01cc3109401107220dc40388dd10a6054c36595930645007e01080810096017c114804d228a22ec4488087176a01a40ed801f0142346ca8182670066) (ReplayFast.packedGroup 6 0x5602d801480470754007401fab0e003a00dc47f001d00662288014802f005415e800e8027226c00a401184e60052003c393000d002e00280fc80134c3c0014007872a000e00c914d0012000c0088013000e1efc014841b117a230447488e1002e475460e8751000e1efc0f587770d82003c006838705661144005825902f1005e11f800712da0052009c01701ee004a00bc00f002e02c4004914d00350066004914d184d004600480228007000c616800983d6000c004801119c2003c0df914d021e012c64d80071a06122400b9145117a20540598967018a21b400a8019028a33cc5f8800d004e02c40ea8cd3070e114405d83290dd61d0200ccc9b000e043c244801517e2003417884fd016211440ea825919a500460018009229a043c0258c9b000e340c8ea8967002900268a680f5002e0b4c00380110096002403380251929002600387bf229a005c16980f50022385400a821f016607ac00480030026475407b8cdb016247bc00f88bd001e33144478387089a0f641ed842104121ea4ab84011800e052c2248541049600440e54009a29a03d400387bf002e0b4c00180090e9e00640a584490532092c1c78011a3aa00540088970803345340018aaf0b1603d4003907b00821efc70a81f90029002600380791c2a087c016801519b247546494003801e005c004914d0f9e1a540018aa7038e572a004d14d0012012c64a4009a29a03d4206876f000e006411f813f03d6002200cc04b00ce4534183815500c6092c29b8019191d006e613802903aa306a00bc007003645345d5836d0912005c5c1804b173247545d0802f1762572c3e7800f0d2a071c0018aa68043008401b824d001d008602582f1090e035200bc015229a005c010804b192a012c125800712ce04fa010c02b07ba005c010402b802e00849ec801700b2005c8a6802b0072012c09f8225214e0052015c0170056005401f804b002a005c1418045044e122440540458a42149c1188121009a04fc2b0813c807f012c332822c805700543308521002e0a0c8a683d7008a1f1c02380490096356c5038d6b045a1bec0678227091201ec1238055045e22ec154802b06a600fc1d7817706cd01266a18c7503dd011e00a914d002e011433082830092012c02381f28093005402580490a42149c53387510f8e1984029822700d608c402786c7078a023a029c661050618a2027c42904090126044822b07220514293804b027e15d45a8822101ad011633085210a4e012c09f85751a9a35946b18d3d1aaa1b1c3df88028073012c6b24017802e385c01c403d8912258c0394039a29a005400880070cc200e401e8045047e30b4023c2270c5101168a68039007a00540088221000e19840228967000d0116314810e807b00540a580071a06429c6134039a4de005e8a68015002e2eac003801b12ce2e0a00bc015229a00c400b80d3003612141b68049001a003cac3824d0726026404e831707ea147401e82a307b2056407086eb0c620824109401780360c4c0094015a29a005c1f98014803315b40a68214802b005401c801880871d4414c4015802a00e60078039002d0056021801500963462021c0170063538c0074023809604fa00ac0150046012c0d34023802a0244241812b002e003c12681a90a820aac811831b00360a540d14015802a312c009807f0912089c00b8023117600c433f8043008a310470b8b87003e003c18d8c3e808b1f043a885e70789010e01188c111c2168c0b14031844e01fc2448013026a008c01881291182238445f88f90b46010c0b1804480871f0400b86c1001e408c126847f170e057c9d68043187d011645f88f90f821c8c3cc8a8c8063230447088bf11f201fc032856b0d8e22f4474805d131e01fc310861f14b222943a6874b0ea2207c43583cc804701ec03f401f8912015c0194015890a02cc0dc85c3002a00c42d18017001e007c0c68393007209a418d802280730e4c12695870c160c5c0a180b908fd007e00b83932046007c5e7824d2b0e0c6c17e814302f6173c1514031812e022c0078161002e0934178809300da075481180dc802b1214113858d002e003c0128097002a0c6c811839300da259406e4025890a1f0402f92db0062033406580b325b215cc10a82270b1a22f444788bf115e039c4df8053089a1e6c32d863309be21c443c82f70fba21ec44e87f70d8623542188077262212d470640198096344a00bc017229a32a200bc00f002e00640948c170b46001c3e382430912004401c8caf00061f3c02386e9194e0b9c5db878500de3c643a480c9004a14ea01cc019025214940588c170486089c00384890ae600bc650831b193e00cc8118b9a803300645cd801da046003a00cc243000e12243e38c170ada00440a682e70429005e0258c84802b01fc0489277011500160078013000a019c1c98014800b0014009810b08f20bc200ac005006a00541514005802e003c002930e802f003c00280350026005c00e801900cd0076002803502f6007200bc071001e0d2400280170026042c022824d04b600e400882b3056a096485883db009e47b41dd83a504fa2a82022c01300ce0a3400782550292012c06a80710692001400b8379006a042ca89881307b247b43d587a907760824105837d077e008c00082d904e23dfc15f8045074a16d4052819c80e3))) (q (ReplayFast.packedGroup 3 0x7e011804b043e007a007c04b004615cc019832d007d003600380691025002e025800d0f6e00aa003c0070016003a016c965007a004c01a401b8096008c016832d0035008e025804c800b007c0158023007d00060028000809b001406a4049800a04fa023c00508450116002824a80830014116403f800a34ba01cc005044900de0028d64806b001469d402f800a35aa016c0051a8100ae0028bb8805300140f94027800a2f22012c0051a69007e0028d3c803700146b1400d800a2f0a004cd4d000b0034030800500360022006c035001a001c00481e1003d00260038008801f01440014007800e003a005c00b001d) (q (ReplayFast.packedGroup 2 0x11c02140058096000c1f980448007007400180230096003400380692b96001401b8027005e1f1c244802c800b012c006800700d201241ec8209003e004c00a8019054a02340088021002e002c00d800f000a1edc004401f8096008c85380488013012c0128ae70011003e02580230092134400f8489001d) (ReplayFast.packedGroup 0 0x453400e804b00060114011804b00060014000803906da00c401d80410052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36033 : (runProg 6 (evenMask 217) (s36033,get4 s36033 0) p36033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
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
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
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
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h34 h38 h54 h78 h88 h94 h96 h100 h102 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u98 := (R u34 Z1712 34)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s36033 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3399,(R Z7539 u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z735 15),Z4301,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1797 100),Z5040,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2597 49),Z5820,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3649,(R (R Z7838 u54 54) u118 118),(R u100 Z180 100)⟩,⟨Z965,Z4644,Z965,Z965⟩,⟨Z2040,(R Z5189 u78 78),Z2040,Z2040⟩,⟨Z2877,Z6619,Z2877,Z2877⟩⟩,⟨⟨Z372,Z3866,Z372,Z372⟩,⟨Z1167,(R Z4777 u20 20),Z1167,Z1167⟩,⟨(R Z2214 u44 44),(R Z5308 u20 20),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3036 63),(R Z6960 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4112,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1393 u95 95),Z4902,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2380,Z5439,Z2380,Z2380⟩,⟨Z3215,(R Z7208 u88 88),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3465,(R (R Z7621 u54 54) u118 118),(R u65 Z30 65)⟩,⟨(R u15 Z762 15),Z4356,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1871,(R (R Z5066 u20 20) u78 78),Z1871,Z1871⟩,⟨Z2658,Z5850,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z232 65),Z3703,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1021 u88 88),Z4694,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2083,(R Z5210 u20 20),Z2083,Z2083⟩,⟨(R u49 Z2920 49),Z6727,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3918 u26 26),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1259 u26 26),Z4796,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5333 u26 26),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3086,Z7033,Z3086,Z3086⟩⟩,⟨⟨Z594,(R Z4144 u78 78),Z594,Z594⟩,⟨Z1440,(R Z4925 u20 20),Z1440,Z1440⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5507,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3242 63),(R (R Z7288 u54 54) u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3525,(R (R (R Z7716 u54 54) u94 94) u118 118),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4409 u26 26),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 (R u34 Z1925 34) 38),(R Z5090 u78 78),(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R u100 Z2693 100),Z5995,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R Z296 u102 102),Z3761,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1069,(R Z4733 u78 78),Z1069,Z1069⟩,⟨Z2116,(R (R Z5233 u20 20) u26 26),Z2116,Z2116⟩,⟨Z2965,Z6814,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z452 65),Z4000,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1287,(R Z4821 u26 26),Z1287,Z1287⟩,⟨Z2328,Z5361,Z2328,Z2328⟩,⟨(R u108 Z3114 108),Z7101,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4194 u20 20),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1497 u94 94) u95 95),Z4947,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 Z2515 49),(R Z5530 u26 26),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3267 63),(R (R Z7375 u54 54) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3579,Z7800,(R u65 Z118 65)⟩,⟨Z913,Z4468,Z913,Z913⟩,⟨Z2006,(R Z5136 u78 78),Z2006,Z2006⟩,⟨(R u63 Z2815 63),(R (R Z6227 u54 54) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3829,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1093,(R Z4752 u78 78),Z1093,Z1093⟩,⟨(R Z2159 u44 44),(R Z5257 u20 20),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3006,(R (R Z6899 u54 54) u118 118),Z3006,Z3006⟩⟩,⟨⟨(R Z506 u78 78),(R Z4053 u20 20),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1341,Z4876,Z1341,Z1341⟩,⟨Z2355,Z5412,Z2355,Z2355⟩,⟨(R u127 Z3153 127),Z7151,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z689,(R Z4246 u20 20),Z689,Z689⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z4973 u26 26),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2538 113),(R Z5580 u26 26),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,Z7485,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3420,(R (R (R Z7550 u54 54) u88 88) u118 118),(R (R u1 Z18 1) u33 33)⟩,⟨(R u79 Z742 79),Z4312,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,Z5044,Z1817,Z1817⟩,⟨(R u49 Z2610 49),Z5827,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3666,(R (R Z7849 u54 54) u118 118),(R u100 Z187 100)⟩,⟨Z998,Z4656,Z998,Z998⟩,⟨Z2050,(R Z5195 u20 20),Z2050,Z2050⟩,⟨(R Z2883 u54 54),(R (R Z6645 u54 54) u118 118),(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨Z378,Z3875,Z378,Z378⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4781 u20 20),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u108 Z2219 108),(R Z5312 u20 20),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3050 127),(R Z6984 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4122 u20 20) u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1422,(R (R Z4907 u26 26) u78 78),Z1422,Z1422⟩,⟨(R Z2397 u78 78),Z5451,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7227 u94 94),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨Z35,Z3491,(R (R Z7630 u54 54) u118 118),Z35⟩,⟨(R u79 Z789 79),Z4366,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1879 38),(R (R Z5070 u20 20) u78 78),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R Z2673 u20 20) u36 36),Z5855,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3710,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1037,Z4706,Z1037,Z1037⟩,⟨Z2093,(R Z5218 u20 20),Z2093,Z2093⟩,⟨(R u49 Z2932 49),Z6744,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z423 1),(R Z3978 u78 78),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1265,Z4800,Z1265,Z1265⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5337 u26 26),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R Z3096 u44 44),Z7049,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z603,(R Z4172 u78 78),Z603,Z603⟩,⟨Z1454,(R Z4932 u20 20),Z1454,Z1454⟩,⟨(R Z2477 u44 44),(R Z5515 u26 26),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3248 127),(R (R Z7292 u54 54) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,(R (R (R Z7730 u54 54) u94 94) u118 118),(R u65 Z69 65)⟩,⟨(R Z887 u20 20),(R Z4416 u26 26),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u38 (R u34 Z1937 34) 38),(R Z5099 u78 78),(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨(R u49 Z2718 49),Z6031,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z300,Z3765,Z300,Z300⟩,⟨Z1074,(R Z4737 u26 26),Z1074,Z1074⟩,⟨Z2131,(R Z5240 u20 20),Z2131,Z2131⟩,⟨(R Z2989 u26 26),(R (R (R Z6837 u54 54) u94 94) u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z463,Z4020,Z463,Z463⟩,⟨Z1322,(R Z4825 u26 26),Z1322,Z1322⟩,⟨Z2339,Z5394,Z2339,Z2339⟩,⟨Z3124,Z7112,Z3124,Z3124⟩⟩,⟨⟨Z643,(R Z4201 u20 20),Z643,Z643⟩,⟨Z1510,Z4951,Z1510,Z1510⟩,⟨(R u113 Z2526 113),(R Z5564 u26 26),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3291 127),Z7394,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,(R (R Z7806 u54 54) u118 118),(R u65 Z129 65)⟩,⟨Z935,Z4496,Z935,Z935⟩,⟨Z2019,(R Z5174 u78 78),Z2019,Z2019⟩,⟨(R u127 Z2834 127),Z6435,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3837,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z4756 u78 78),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2168,(R Z5292 u20 20),Z2168,Z2168⟩,⟨Z3010,Z6910,Z3010,Z3010⟩⟩,⟨⟨(R Z510 u78 78),Z4062,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1364,Z4883,Z1364,Z1364⟩,⟨(R u38 Z2359 38),Z5416,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3164 127),(R (R Z7161 u54 54) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z693,(R Z4257 u26 26),Z693,Z693⟩,⟨(R u38 (R u34 Z1729 34) 38),(R Z4977 u26 26),(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨(R u49 Z2543 49),(R Z5584 u26 26),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,(R (R (R Z7499 u54 54) u88 88) u118 118),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3449,(R (R (R Z7562 u54 54) u88 88) u118 118),(R u65 Z22 65)⟩,⟨(R u79 Z747 79),Z4318,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5051,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2632 113),Z5836,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3680,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1005,Z4668,Z1005,Z1005⟩,⟨Z2064,(R Z5202 u20 20),Z2064,Z2064⟩,⟨Z2902,Z6691,Z2902,Z2902⟩⟩,⟨⟨Z390,Z3880,Z390,Z390⟩,⟨Z1186,(R Z4785 u26 26),Z1186,Z1186⟩,⟨(R u108 Z2269 108),Z5320,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3061 127),Z7010,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z568,(R Z4130 u78 78),Z568,Z568⟩,⟨Z1428,(R Z4917 u78 78),Z1428,Z1428⟩,⟨Z2401,Z5488,Z2401,Z2401⟩,⟨(R u63 Z3233 63),(R (R Z7263 u54 54) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3498,(R (R Z7665 u54 54) u118 118),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z4376 u26 26),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1897 u33 33),(R (R Z5074 u26 26) u78 78),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u100 Z2683 100),Z5859,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z261,Z3733,Z261,Z261⟩,⟨Z1051,Z4716,Z1051,Z1051⟩,⟨(R Z2104 u33 33),(R (R Z5222 u20 20) u26 26),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u113 Z2946 113),(R (R Z6762 u54 54) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3984 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1273,Z4810,Z1273,Z1273⟩,⟨Z2295,Z5344,Z2295,Z2295⟩,⟨Z3101,Z7081,Z3101,Z3101⟩⟩,⟨⟨(R u108 Z607 108),(R Z4178 u78 78),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1470,(R Z4936 u20 20),Z1470,Z1470⟩,⟨(R u108 Z2492 108),(R Z5519 u26 26),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3253 127),(R Z7313 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3557,Z7776,(R u1 Z90 1)⟩,⟨Z903,Z4440,Z903,Z903⟩,⟨Z1978,(R (R Z5107 u26 26) u78 78),Z1978,Z1978⟩,⟨(R u113 Z2743 113),Z6119,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3774,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1078,Z4744,Z1078,Z1078⟩,⟨Z2136,(R Z5245 u20 20),Z2136,Z2136⟩,⟨Z2995,(R (R Z6867 u54 54) u118 118),Z2995,Z2995⟩⟩,⟨⟨(R Z483 u26 26),Z4034,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1329,Z4835,Z1329,Z1329⟩,⟨Z2345,Z5401,Z2345,Z2345⟩,⟨(R u63 Z3128 63),(R Z7120 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4228 u20 20),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1526 u26 26) u32 32),Z4958,(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨(R u113 Z2530 113),(R Z5570 u26 26),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),(R (R (R Z7409 u54 54) u88 88) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z146,Z3632,Z7814,Z146⟩,⟨Z949,Z4510,Z949,Z949⟩,⟨Z2028,(R Z5179 u78 78),Z2028,Z2028⟩,⟨(R u127 Z2846 127),(R (R Z6487 u54 54) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z353,Z3849,Z353,Z353⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z4765 u78 78),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u108 Z2175 108),(R Z5296 u20 20),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3014,(R Z6932 u88 88),Z3014,Z3014⟩⟩,⟨⟨(R u15 Z517 15),Z4072,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1376,Z4889,Z1376,Z1376⟩,⟨(R u38 Z2363 38),(R Z5423 u26 26),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3184,(R (R Z7170 u54 54) u118 118),Z3184,Z3184⟩⟩,⟨⟨Z697,Z4264,Z697,Z697⟩,⟨Z1782,Z4995,Z1782,Z1782⟩,⟨(R u49 Z2550 49),Z5635,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3351,(R Z7509 u88 88),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,(R (R (R Z7586 u54 54) u94 94) u118 118),(R u65 Z26 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4340,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R (R (R Z5059 u20 20) u26 26) u78 78),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u113 Z2636 113),Z5840,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3686,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1016,Z4678,Z1016,Z1016⟩,⟨(R u100 Z2074 100),(R Z5206 u20 20),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z6711 u54 54) u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R Z403 u88 88),Z3884,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1205 u20 20),Z4792,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5326,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3071,(R (R Z7020 u54 54) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4136 u26 26) u78 78),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1435,(R Z4921 u20 20),Z1435,Z1435⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5493,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),Z7277,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,(R (R Z7685 u54 54) u118 118),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4402 u26 26),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1919 u102 102),(R Z5086 u78 78),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u100 Z2689 100),Z5870,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z276,Z3756,Z276,Z276⟩,⟨Z1058,Z4726,Z1058,Z1058⟩,⟨(R Z2109 u33 33),(R (R Z5229 u20 20) u26 26),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u113 Z2955 113),(R Z6794 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3992,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1282,(R Z4814 u26 26),Z1282,Z1282⟩,⟨Z2318,Z5350,Z2318,Z2318⟩,⟨Z3110,(R Z7091 u88 88),Z3110,Z3110⟩⟩,⟨⟨Z618,(R Z4188 u78 78),Z618,Z618⟩,⟨Z1493,Z4940,Z1493,Z1493⟩,⟨Z2504,(R Z5526 u26 26),Z2504,Z2504⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7349 u94 94),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,Z7793,(R u1 Z104 1)⟩,⟨Z907,Z4456,Z907,Z907⟩,⟨Z1990,(R (R Z5112 u26 26) u78 78),Z1990,Z1990⟩,⟨Z2806,Z6159,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z318 15),Z3799,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1084,Z4748,Z1084,Z1084⟩,⟨Z2146,(R Z5253 u20 20),Z2146,Z2146⟩,⟨Z3002,(R (R Z6883 u54 54) u118 118),Z3002,Z3002⟩⟩,⟨⟨Z495,Z4046,Z495,Z495⟩,⟨(R Z1336 u94 94),Z4845,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u38 Z2350 38),Z5406,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3139 63),(R (R Z7143 u54 54) u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z677,(R Z4238 u20 20),Z677,Z677⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R Z4966 u26 26),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2534 113),(R Z5576 u26 26),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7440 u94 94),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3641,Z7822,(R (R Z166 u20 20) u36 36)⟩,⟨Z960,Z4632,Z960,Z960⟩,⟨(R u38 Z2033 38),(R Z5183 u78 78),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2852 127),Z6591,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z359,Z3860,Z359,Z359⟩,⟨Z1150,(R (R Z4770 u20 20) u26 26),Z1150,Z1150⟩,⟨Z2189,(R Z5301 u20 20),Z2189,Z2189⟩,⟨Z3018,(R (R Z6948 u88 88) u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z531 15),Z4100,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1388 u95 95),Z4898,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2367,(R Z5428 u26 26),Z2367,Z2367⟩,⟨Z3200,(R Z7191 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z730 15),Z4292,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1787 u33 33) u36 36),Z5033,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u113 Z2576 113),Z5690,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3392,(R (R Z7519 u88 88) u94 94),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3410,(R Z7542 u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z737 15),Z4302,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1798 100),Z5041,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2598 49),Z5823,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3651,Z7839,(R u100 Z183 100)⟩,⟨Z966,Z4648,Z966,Z966⟩,⟨(R u38 Z2044 38),(R Z5190 u78 78),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2878,(R (R Z6623 u54 54) u118 118),Z2878,Z2878⟩⟩,⟨⟨Z375,Z3868,Z375,Z375⟩,⟨Z1168,(R Z4778 u20 20),Z1168,Z1168⟩,⟨Z2215,(R Z5309 u20 20),Z2215,Z2215⟩,⟨(R u63 Z3037 63),(R (R Z6969 u54 54) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4116,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1394,(R (R Z4904 u20 20) u78 78),Z1394,Z1394⟩,⟨Z2386,Z5440,Z2386,Z2386⟩,⟨(R Z3224 u118 118),(R Z7212 u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3467,Z7622,(R u65 Z31 65)⟩,⟨(R u15 Z763 15),Z4360,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1873 38),(R (R Z5067 u20 20) u78 78),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2670 u20 20) u36 36),Z5851,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3704,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1022 u88 88),Z4696,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2084,(R Z5214 u20 20),Z2084,Z2084⟩,⟨(R u49 Z2921 49),(R (R Z6729 u54 54) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3950,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1260 u26 26),Z4797,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z5334 u26 26),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R Z3092 u44 44),(R (R Z7034 u54 54) u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4160 u78 78),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1444,(R Z4929 u20 20),Z1444,Z1444⟩,⟨Z2454,(R Z5509 u26 26),Z2454,Z2454⟩,⟨(R u63 Z3244 63),Z7289,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3528,(R (R (R Z7721 u54 54) u94 94) u118 118),(R u65 Z64 65)⟩,⟨Z864,(R Z4410 u26 26),Z864,Z864⟩,⟨(R u38 (R u34 Z1929 34) 38),(R Z5094 u78 78),(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨Z2695,Z6003,Z2695,Z2695⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3762,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1070,(R Z4734 u20 20),Z1070,Z1070⟩,⟨Z2121,(R (R Z5234 u20 20) u26 26),Z2121,Z2121⟩,⟨Z2966,(R (R Z6816 u54 54) u118 118),Z2966,Z2966⟩⟩,⟨⟨Z455,Z4001,Z455,Z455⟩,⟨Z1316,(R Z4822 u26 26),Z1316,Z1316⟩,⟨Z2329,Z5362,Z2329,Z2329⟩,⟨(R u108 Z3116 108),(R (R Z7105 u54 54) u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4196 u20 20),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1499 u95 95),Z4948,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2518 49),(R Z5531 u26 26),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),Z7380,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R (R Z7801 u54 54) u118 118),(R u65 Z126 65)⟩,⟨Z914,Z4484,Z914,Z914⟩,⟨Z2007,(R Z5166 u78 78),Z2007,Z2007⟩,⟨(R u63 Z2820 63),(R (R Z6343 u54 54) u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3830,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1099 u54 54),(R Z4753 u78 78),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u108 Z2163 108),(R Z5288 u20 20),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3007,Z6902,Z3007,Z3007⟩⟩,⟨⟨(R Z507 u78 78),(R Z4056 u20 20),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1343,Z4879,Z1343,Z1343⟩,⟨(R u38 Z2356 38),Z5413,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3154 127),(R (R Z7156 u54 54) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z690,(R Z4248 u20 20),Z690,Z690⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4974 u26 26),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2539 113),(R Z5581 u26 26),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3323,(R (R Z7486 u54 54) u118 118),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3432,(R Z7553 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z743 79),(R Z4313 u26 26),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5045,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u113 Z2621 113),Z5828,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z188,Z3668,(R (R Z7851 u54 54) u118 118),Z188⟩,⟨Z999,Z4658,Z999,Z999⟩,⟨(R u100 Z2061 100),(R Z5196 u20 20),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2884,(R (R Z6647 u54 54) u118 118),Z2884,Z2884⟩⟩,⟨⟨Z379,Z3876,Z379,Z379⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4782 u20 20),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 Z2223 108),(R Z5313 u26 26),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3051 127),(R Z6985 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z562,(R (R Z4124 u20 20) u78 78),Z562,Z562⟩,⟨(R u96 Z1425 96),(R Z4914 u78 78),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R (R Z2398 u78 78) u102 102),Z5481,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z7236 u54 54) u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3493,(R (R Z7632 u54 54) u118 118),(R u1 Z36 1)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4368,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1885,(R (R Z5071 u20 20) u78 78),Z1885,Z1885⟩,⟨Z2678,Z5856,Z2678,Z2678⟩⟩,⟨⟨Z247,Z3716,Z247,Z247⟩,⟨Z1046,Z4708,Z1046,Z1046⟩,⟨Z2095,(R Z5219 u20 20),Z2095,Z2095⟩,⟨Z2935,(R (R Z6746 u54 54) u118 118),Z2935,Z2935⟩⟩,⟨⟨(R u1 Z424 1),(R Z3980 u78 78),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1267,Z4801,Z1267,Z1267⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5338 u26 26),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R Z3097 u44 44),(R (R Z7051 u54 54) u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4173 u78 78),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1465,(R Z4933 u20 20),Z1465,Z1465⟩,⟨Z2478,(R Z5516 u26 26),Z2478,Z2478⟩,⟨(R u127 Z3249 127),(R (R Z7305 u54 54) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3547,(R (R (R Z7732 u54 54) u94 94) u118 118),(R Z87 u98 98)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4418 u26 26),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u38 (R u34 Z1942 34) 38),(R Z5100 u78 78),(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R u49 Z2719 49),Z6071,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3767,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1075,Z4738,Z1075,Z1075⟩,⟨Z2133,(R Z5241 u20 20),Z2133,Z2133⟩,⟨(R Z2990 u26 26),(R (R Z6854 u54 54) u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z470,Z4024,Z470,Z470⟩,⟨Z1323,Z4826,Z1323,Z1323⟩,⟨Z2342,Z5395,Z2342,Z2342⟩,⟨(R u63 Z3125 63),Z7115,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4204 u20 20),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1520,(R Z4952 u26 26),Z1520,Z1520⟩,⟨(R u113 Z2527 113),(R Z5565 u26 26),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3292 127),(R (R Z7395 u54 54) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3604,Z7807,(R u65 Z130 65)⟩,⟨(R Z940 u20 20),Z4500,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2024,(R Z5175 u78 78),Z2024,Z2024⟩,⟨(R u127 Z2837 127),(R (R Z6441 u54 54) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3842,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z4761 u78 78),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2169,(R Z5293 u20 20),Z2169,Z2169⟩,⟨Z3011,(R (R Z6915 u54 54) u118 118),Z3011,Z3011⟩⟩,⟨⟨(R Z511 u78 78),Z4064,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1366,Z4885,Z1366,Z1366⟩,⟨Z2360,Z5417,Z2360,Z2360⟩,⟨(R u127 Z3165 127),Z7162,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z694,(R Z4258 u26 26),Z694,Z694⟩,⟨(R u38 (R u34 Z1730 34) 38),(R Z4978 u26 26),(R u38 (R u34 Z1730 34) 38),(R u38 (R u34 Z1730 34) 38)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z5585 u26 26),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3327,(R (R Z7501 u88 88) u94 94),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,(R Z7563 u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z748 79),Z4320,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5055,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2633 113),Z5837,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3682,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1010,Z4672,Z1010,Z1010⟩,⟨Z2065,(R Z5203 u20 20),Z2065,Z2065⟩,⟨(R Z2906 u118 118),(R (R Z6693 u54 54) u118 118),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z392,Z3881,Z392,Z392⟩,⟨Z1192,Z4786,Z1192,Z1192⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5323,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u127 Z3062 127),Z7012,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z576,(R Z4132 u78 78),Z576,Z576⟩,⟨(R u96 Z1431 96),(R Z4918 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5490,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3234 63),(R (R Z7270 u54 54) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R (R Z7671 u54 54) u118 118),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4392 u26 26),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1911,(R Z5075 u78 78),Z1911,Z1911⟩,⟨Z2684,Z5864,Z2684,Z2684⟩⟩,⟨⟨(R u38 Z262 38),Z3735,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1052,Z4718,Z1052,Z1052⟩,⟨(R Z2105 u33 33),(R (R Z5223 u20 20) u26 26),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u113 Z2947 113),(R (R Z6777 u54 54) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3986,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1274,Z4811,Z1274,Z1274⟩,⟨Z2302,Z5346,Z2302,Z2302⟩,⟨(R u108 Z3105 108),(R Z7086 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4180 u78 78),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1471,Z4937,Z1471,Z1471⟩,⟨(R u108 Z2493 108),(R Z5520 u26 26),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3254 127),(R (R (R Z7318 u54 54) u88 88) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3559,(R (R Z7780 u54 54) u118 118),(R u1 Z91 1)⟩,⟨Z904,Z4444,Z904,Z904⟩,⟨Z1983,(R (R Z5108 u26 26) u78 78),Z1983,Z1983⟩,⟨(R u113 Z2744 113),(R Z6125 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3793,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1079,Z4745,Z1079,Z1079⟩,⟨(R u34 Z2141 34),(R Z5246 u20 20),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2997,Z6870,Z2997,Z2997⟩⟩,⟨⟨(R Z484 u26 26),Z4036,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1330,Z4837,Z1330,Z1330⟩,⟨Z2347,Z5402,Z2347,Z2347⟩,⟨(R u63 Z3136 63),(R Z7122 u94 94),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4232 u20 20),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4959,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),(R Z5571 u26 26),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7421 u54 54) u118 118),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨Z152,Z3633,(R (R Z7815 u54 54) u118 118),Z152⟩,⟨Z950,Z4512,Z950,Z950⟩,⟨Z2029,(R Z5180 u78 78),Z2029,Z2029⟩,⟨(R u127 Z2847 127),(R Z6519 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z354,Z3854,Z354,Z354⟩,⟨Z1129,(R Z4767 u78 78),Z1129,Z1129⟩,⟨(R u108 Z2178 108),(R Z5297 u20 20),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3015,Z6934,Z3015,Z3015⟩⟩,⟨⟨(R u15 Z518 15),Z4076,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1381,Z4890,Z1381,Z1381⟩,⟨Z2364,(R Z5424 u26 26),Z2364,Z2364⟩,⟨Z3190,(R (R Z7172 u54 54) u118 118),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z726 15),Z4268,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1783,Z4999,Z1783,Z1783⟩,⟨(R u49 (R u34 Z2551 34) 49),Z5643,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3352,(R (R (R Z7510 u54 54) u88 88) u118 118),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R (R Z7603 u54 54) u118 118),(R u65 Z27 65)⟩,⟨Z758,Z4344,Z758,Z758⟩,⟨(R u100 Z1863 100),(R (R Z5060 u20 20) u78 78),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2645,Z5843,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z225 65),Z3688,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1017 u88 88),Z4680,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u100 Z2075 100),(R Z5207 u20 20),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z2910 u88 88),Z6713,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z404 u88 88),Z3885,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1208 u20 20) u32 32),Z4793,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u108 Z2274 108),(R Z5327 u26 26),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3073,Z7021,Z3073,Z3073⟩⟩,⟨⟨(R Z589 u44 44),(R Z4138 u78 78),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u96 Z1437 96),(R Z4922 u20 20),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5503,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3238 63),Z7279,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3506,(R (R Z7687 u54 54) u118 118),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4404 u26 26),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1920 u102 102),(R Z5087 u78 78),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u100 Z2690 100),Z5872,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨Z285,Z3758,Z285,Z285⟩,⟨Z1063,Z4728,Z1063,Z1063⟩,⟨Z2110,(R (R Z5230 u20 20) u26 26),Z2110,Z2110⟩,⟨(R u113 Z2956 113),(R (R Z6795 u88 88) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3993 u26 26),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1283,(R Z4818 u26 26),Z1283,Z1283⟩,⟨Z2319,Z5351,Z2319,Z2319⟩,⟨(R u108 Z3111 108),(R Z7092 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4189 u20 20),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1494 u94 94) u95 95),Z4944,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u49 Z2509 49),(R Z5527 u26 26),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,(R (R (R Z7351 u54 54) u94 94) u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,(R (R Z7794 u54 54) u118 118),(R u65 Z115 65)⟩,⟨Z908,Z4460,Z908,Z908⟩,⟨Z2001,(R (R Z5113 u26 26) u78 78),Z2001,Z2001⟩,⟨(R u63 Z2808 63),(R (R Z6163 u54 54) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3800,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1087,Z4749,Z1087,Z1087⟩,⟨(R u34 Z2153 34),(R Z5254 u20 20),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3003,(R Z6887 u88 88),Z3003,Z3003⟩⟩,⟨⟨Z499,Z4048,Z499,Z499⟩,⟨(R Z1337 u94 94),Z4846,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2351,Z5407,Z2351,Z2351⟩,⟨(R u63 Z3140 63),Z7145,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z679,(R Z4240 u20 20),Z679,Z679⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R Z4967 u26 26),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2535 113),(R Z5577 u26 26),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R (R (R Z7442 u54 54) u94 94) u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3642,(R (R Z7828 u54 54) u118 118),(R (R Z167 u20 20) u36 36)⟩,⟨Z961,Z4633,Z961,Z961⟩,⟨(R u38 Z2034 38),(R Z5186 u78 78),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2855,(R (R Z6595 u54 54) u118 118),Z2855,Z2855⟩⟩,⟨⟨Z365,Z3861,Z365,Z365⟩,⟨Z1153,(R Z4771 u20 20),Z1153,Z1153⟩,⟨Z2203,(R Z5303 u20 20),Z2203,Z2203⟩,⟨(R u63 Z3024 63),(R Z6952 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4104,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1389 u95 95),Z4899,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u38 Z2368 38),(R Z5429 u26 26),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3201 u54 54),(R (R Z7200 u54 54) u118 118),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z731 15),Z4296,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1788 u33 33) u36 36),Z5037,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R (R Z2593 u98 98) u118 118),Z5694,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3394,(R (R (R (R Z7520 u54 54) u88 88) u94 94) u118 118),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3412,(R (R (R Z7544 u54 54) u88 88) u118 118),(R u1 Z9 1)⟩,⟨(R u15 Z739 15),Z4304,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u100 Z1799 100),Z5042,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2606 49),Z5824,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3661,(R (R Z7840 u54 54) u118 118),(R u100 Z185 100)⟩,⟨Z967,Z4650,Z967,Z967⟩,⟨(R u38 Z2045 38),(R Z5193 u20 20),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z2880 u54 54),Z6639,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z376,Z3873,Z376,Z376⟩,⟨Z1171,(R Z4779 u20 20),Z1171,Z1171⟩,⟨(R u108 Z2217 108),(R Z5310 u20 20),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3045 127),(R Z6971 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4118,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1404,(R Z4905 u78 78),Z1404,Z1404⟩,⟨(R Z2395 u102 102),Z5447,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R (R Z7213 u54 54) u88 88) u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,(R (R Z7628 u54 54) u118 118),(R u65 Z32 65)⟩,⟨(R u15 Z765 15),Z4362,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1874 38),(R (R Z5068 u20 20) u78 78),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R Z2671 u20 20) u36 36),Z5853,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3706,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1023,Z4700,Z1023,Z1023⟩,⟨Z2089,(R Z5215 u20 20),Z2089,Z2089⟩,⟨(R u49 Z2926 49),(R Z6734 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3970,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1262,Z4798,Z1262,Z1262⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z5335 u26 26),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R Z3094 u44 44),(R (R Z7036 u54 54) u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4164 u78 78),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1447,(R Z4930 u20 20),Z1447,Z1447⟩,⟨(R Z2475 u44 44),(R Z5513 u26 26),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3245 63),(R (R Z7290 u54 54) u118 118),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,(R Z7727 u94 94),(R u65 Z66 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4412 u26 26),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u38 (R u34 Z1931 34) 38),(R Z5095 u78 78),(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨Z2700,Z6019,Z2700,Z2700⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3763,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1071,Z4735,Z1071,Z1071⟩,⟨Z2122,(R Z5235 u20 20),Z2122,Z2122⟩,⟨Z2976,(R Z6818 u94 94),Z2976,Z2976⟩⟩,⟨⟨Z459,Z4002,Z459,Z459⟩,⟨Z1317,(R Z4823 u26 26),Z1317,Z1317⟩,⟨Z2330,Z5390,Z2330,Z2330⟩,⟨(R u108 Z3117 108),Z7106,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4197 u20 20) u26 26),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1508,Z4949,Z1508,Z1508⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z5562 u26 26),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3270 63),(R (R Z7381 u54 54) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,Z7802,(R u65 Z127 65)⟩,⟨Z915,Z4488,Z915,Z915⟩,⟨Z2015,(R Z5168 u78 78),Z2015,Z2015⟩,⟨(R u63 Z2821 63),(R (R (R Z6395 u54 54) u88 88) u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3831,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1108,(R (R Z4754 u26 26) u78 78),Z1108,Z1108⟩,⟨(R u108 Z2165 108),(R Z5289 u20 20),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3008,(R Z6903 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R Z508 u78 78),Z4058,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1362,Z4880,Z1362,Z1362⟩,⟨(R u38 Z2357 38),Z5414,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3162 127),Z7157,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z691,(R Z4252 u20 20),Z691,Z691⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4975 u26 26),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2540 113),(R Z5582 u26 26),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,(R (R Z7488 u54 54) u118 118),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,(R (R (R Z7555 u54 54) u88 88) u118 118),(R u65 Z20 65)⟩,⟨(R u79 Z744 79),(R Z4314 u26 26),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1850 100),Z5046,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2622 113),Z5832,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z194,Z3670,(R (R Z7852 u54 54) u118 118),Z194⟩,⟨Z1000,Z4660,Z1000,Z1000⟩,⟨(R u100 Z2062 100),(R Z5200 u20 20),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2885 u54 54),Z6663,(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨Z380,Z3878,Z380,Z380⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4783 u20 20),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2229,Z5314,Z2229,Z2229⟩,⟨(R u127 Z3056 127),(R (R (R Z6990 u54 54) u94 94) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z565,(R Z4126 u78 78),Z565,Z565⟩,⟨(R u96 Z1426 96),(R Z4915 u78 78),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2399 u78 78) u102 102),Z5484,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R (R Z7246 u54 54) u94 94) u118 118),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,(R (R (R Z7641 u54 54) u94 94) u118 118),(R u1 Z37 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4372 u26 26),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1886,(R (R Z5072 u20 20) u78 78),Z1886,Z1886⟩,⟨(R u100 Z2679 100),Z5857,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u38 Z251 38),Z3718,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1048,Z4710,Z1048,Z1048⟩,⟨Z2096,(R Z5220 u20 20),Z2096,Z2096⟩,⟨(R u113 Z2940 113),(R Z6750 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3981 u20 20),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1268,Z4806,Z1268,Z1268⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5339 u26 26),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3099,(R (R Z7066 u54 54) u118 118),Z3099,Z3099⟩⟩,⟨⟨Z605,(R Z4174 u78 78),Z605,Z605⟩,⟨Z1466,(R Z4934 u20 20),Z1466,Z1466⟩,⟨(R Z2479 u44 44),(R Z5517 u26 26),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3250 127),(R (R Z7309 u88 88) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z88,Z3550,Z7769,Z88⟩,⟨Z901,(R Z4420 u26 26),Z901,Z901⟩,⟨(R (R u38 Z1948 38) u54 54),(R (R Z5102 u26 26) u78 78),(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u113 Z2738 113),(R (R Z6095 u54 54) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3771,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1076,Z4739,Z1076,Z1076⟩,⟨Z2134,(R Z5243 u20 20),Z2134,Z2134⟩,⟨Z2992,Z6859,Z2992,Z2992⟩⟩,⟨⟨Z472,Z4028,Z472,Z472⟩,⟨Z1324,Z4832,Z1324,Z1324⟩,⟨Z2343,Z5399,Z2343,Z2343⟩,⟨(R u63 Z3126 63),Z7117,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4208 u20 20),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1521 u26 26) u32 32),Z4953,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R u113 Z2528 113),(R Z5568 u26 26),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3293 127),(R Z7399 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z139,Z3613,Z7812,Z139⟩,⟨(R Z941 u20 20),Z4504,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2025,(R Z5177 u78 78),Z2025,Z2025⟩,⟨(R u127 Z2840 127),(R (R Z6443 u54 54) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3847,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z4762 u78 78),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2172,(R Z5294 u20 20),Z2172,Z2172⟩,⟨Z3012,(R Z6921 u94 94),Z3012,Z3012⟩⟩,⟨⟨Z512,(R Z4066 u26 26),Z512,Z512⟩,⟨Z1369,Z4886,Z1369,Z1369⟩,⟨Z2361,(R Z5418 u26 26),Z2361,Z2361⟩,⟨(R u127 Z3166 127),(R (R Z7168 u54 54) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z695,(R Z4260 u26 26),Z695,Z695⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),Z4984,(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨(R u49 Z2545 49),(R Z5586 u26 26),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3328,(R Z7503 u88 88),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,(R (R (R Z7564 u54 54) u88 88) u118 118),(R u65 Z24 65)⟩,⟨(R u79 Z750 79),Z4322,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1854 100),(R (R Z5057 u20 20) u78 78),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2634 113),Z5838,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3683,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1011,Z4674,Z1011,Z1011⟩,⟨Z2066,(R Z5204 u20 20),Z2066,Z2066⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z6695 u54 54) u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z394,Z3882,Z394,Z394⟩,⟨Z1198,Z4787,Z1198,Z1198⟩,⟨(R u108 Z2271 108),Z5324,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3063 127),(R (R Z7014 u54 54) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z579,(R (R Z4133 u26 26) u78 78),Z579,Z579⟩,⟨(R u96 Z1432 96),(R Z4919 u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5491,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),Z7274,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3501,Z7677,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4396 u26 26),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1912,(R Z5084 u78 78),Z1912,Z1912⟩,⟨(R u100 Z2685 100),Z5865,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u38 Z263 38),Z3737,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1053,Z4720,Z1053,Z1053⟩,⟨(R Z2107 u33 33),(R (R Z5227 u20 20) u26 26),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u113 Z2952 113),Z6789,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3988,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1277,Z4812,Z1277,Z1277⟩,⟨Z2315,Z5348,Z2315,Z2315⟩,⟨Z3108,(R Z7088 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u108 Z611 108),(R Z4182 u78 78),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1473,(R Z4938 u26 26),Z1473,Z1473⟩,⟨Z2494,(R Z5524 u26 26),Z2494,Z2494⟩,⟨(R u127 Z3257 127),(R (R Z7330 u54 54) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3560,Z7781,(R u1 Z92 1)⟩,⟨Z905,Z4448,Z905,Z905⟩,⟨Z1984,(R (R Z5110 u26 26) u78 78),Z1984,Z1984⟩,⟨(R u113 Z2745 113),Z6139,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3794,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1081,Z4746,Z1081,Z1081⟩,⟨(R u34 Z2144 34),(R Z5251 u20 20),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2998,(R (R Z6879 u54 54) u118 118),Z2998,Z2998⟩⟩,⟨⟨(R Z485 u26 26),Z4040,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1334,Z4841,Z1334,Z1334⟩,⟨Z2348,Z5404,Z2348,Z2348⟩,⟨(R u63 Z3137 63),(R Z7124 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4236 u20 20),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4962,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),(R Z5572 u26 26),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3298 127),(R Z7423 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3637,(R (R Z7817 u54 54) u118 118),(R (R Z164 u20 20) u36 36)⟩,⟨Z951,Z4624,Z951,Z951⟩,⟨Z2030,(R Z5181 u78 78),Z2030,Z2030⟩,⟨(R u127 Z2849 127),(R (R (R Z6525 u54 54) u94 94) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z356,Z3858,Z356,Z356⟩,⟨Z1130,(R Z4768 u20 20),Z1130,Z1130⟩,⟨Z2181,(R Z5299 u20 20),Z2181,Z2181⟩,⟨Z3016,(R Z6935 u94 94),Z3016,Z3016⟩⟩,⟨⟨(R u15 Z519 15),Z4092,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1382,Z4894,Z1382,Z1382⟩,⟨(R u38 Z2365 38),(R Z5426 u26 26),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3196,(R Z7177 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z727 15),Z4284,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1784,Z5030,Z1784,Z1784⟩,⟨(R u113 Z2569 113),Z5647,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3357,(R (R Z7515 u88 88) u94 94),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3463,(R (R Z7610 u54 54) u118 118),(R u65 Z28 65)⟩,⟨(R u15 Z759 15),Z4348,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5061 u20 20) u78 78),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2647,Z5847,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z226 65),Z3697,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1018 u88 88),Z4684,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2076,(R (R Z5208 u20 20) u26 26),Z2076,Z2076⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6720 u94 94),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R Z405 u88 88),Z3886,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1235,Z4794,Z1235,Z1235⟩,⟨(R u108 Z2275 108),(R Z5328 u26 26),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3080,Z7023,Z3080,Z3080⟩⟩,⟨⟨(R Z590 u44 44),(R Z4140 u78 78),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u96 Z1438 96),(R (R Z4923 u20 20) u26 26),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5505,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3239 63),(R (R Z7281 u54 54) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3517,(R (R (R Z7703 u54 54) u94 94) u118 118),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4406 u26 26),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1922 u102 102),(R (R Z5088 u26 26) u78 78),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2691,Z5959,Z2691,Z2691⟩⟩,⟨⟨(R Z294 u78 78),Z3759,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1064,Z4730,Z1064,Z1064⟩,⟨Z2112,(R (R Z5231 u20 20) u26 26),Z2112,Z2112⟩,⟨(R u113 Z2958 113),(R Z6799 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3994 u26 26),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1285,(R Z4819 u26 26),Z1285,Z1285⟩,⟨Z2326,Z5359,Z2326,Z2326⟩,⟨Z3112,(R (R (R Z7093 u54 54) u88 88) u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z620 15),(R Z4190 u20 20),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1495 u94 94) u95 95),Z4945,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2511 49),(R Z5528 u26 26),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3265 63),Z7366,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,Z7797,(R u65 Z116 65)⟩,⟨Z911,Z4464,Z911,Z911⟩,⟨Z2002,(R (R Z5114 u26 26) u78 78),Z2002,Z2002⟩,⟨(R u63 Z2811 63),Z6219,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3823,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1088,Z4750,Z1088,Z1088⟩,⟨(R u34 Z2154 34),(R Z5255 u20 20),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3004,Z6894,Z3004,Z3004⟩⟩,⟨⟨Z501,(R Z4049 u78 78),Z501,Z501⟩,⟨(R Z1339 u94 94),Z4847,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2352,Z5409,Z2352,Z2352⟩,⟨(R u127 Z3151 127),Z7148,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z683,(R Z4242 u20 20),Z683,Z683⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z4971 u26 26),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2536 113),(R Z5578 u26 26),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,(R (R Z7472 u54 54) u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3644,(R (R Z7830 u54 54) u118 118),(R u100 Z174 100)⟩,⟨Z962,Z4636,Z962,Z962⟩,⟨Z2038,(R Z5187 u78 78),Z2038,Z2038⟩,⟨Z2859,Z6607,Z2859,Z2859⟩⟩,⟨⟨Z366,Z3863,Z366,Z366⟩,⟨Z1154,(R Z4772 u20 20),Z1154,Z1154⟩,⟨Z2204,(R Z5305 u20 20),Z2204,Z2204⟩,⟨(R u63 Z3025 63),(R Z6956 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4106,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1390 u95 95),Z4900,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2375,(R Z5430 u26 26),Z2375,Z2375⟩,⟨(R Z3203 u54 54),(R (R Z7204 u88 88) u94 94),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z732 15),Z4298,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1789 u33 33) u36 36),Z5038,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2594,Z5817,Z2594,Z2594⟩,⟨Z3395,(R (R Z7521 u88 88) u94 94),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3418,(R Z7548 u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z741 15),Z4309,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1808,Z5043,Z1808,Z1808⟩,⟨(R u49 Z2608 49),Z5826,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3663,(R (R Z7842 u54 54) u118 118),(R u100 Z186 100)⟩,⟨Z969,Z4652,Z969,Z969⟩,⟨(R u38 Z2046 38),(R (R Z5194 u20 20) u26 26),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z2882 u54 54),Z6643,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨Z377,Z3874,Z377,Z377⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4780 u20 20),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 Z2218 108),(R Z5311 u20 20),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3049 127),(R (R Z6980 u54 54) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4120,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 Z1421 96),(R Z4906 u78 78),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2396 u78 78) u102 102),Z5450,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R Z3226 u94 94),(R (R Z7225 u54 54) u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,Z7629,(R u65 Z34 65)⟩,⟨(R u15 Z767 15),Z4364,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1875 38),(R (R Z5069 u20 20) u78 78),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R (R Z2672 u20 20) u36 36),Z5854,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3708,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1025,Z4704,Z1025,Z1025⟩,⟨Z2090,(R Z5217 u20 20),Z2090,Z2090⟩,⟨(R u49 Z2930 49),(R Z6737 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3976,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1264,(R Z4799 u26 26),Z1264,Z1264⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z5336 u26 26),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R Z3095 u44 44),(R Z7039 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4168 u78 78),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1452,(R Z4931 u20 20),Z1452,Z1452⟩,⟨(R Z2476 u44 44),(R Z5514 u26 26),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3247 63),Z7291,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3542,(R (R (R Z7728 u54 54) u94 94) u118 118),(R u65 Z67 65)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z4414 u26 26),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u38 (R u34 Z1935 34) 38),(R Z5098 u78 78),(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨(R u49 Z2717 49),(R (R Z6023 u54 54) u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3764,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1072,Z4736,Z1072,Z1072⟩,⟨Z2130,(R Z5239 u20 20),Z2130,Z2130⟩,⟨Z2977,(R Z6835 u94 94),Z2977,Z2977⟩⟩,⟨⟨Z460,Z4004,Z460,Z460⟩,⟨Z1318,(R Z4824 u26 26),Z1318,Z1318⟩,⟨Z2338,Z5393,Z2338,Z2338⟩,⟨Z3119,Z7109,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4200 u20 20) u26 26),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1509,Z4950,Z1509,Z1509⟩,⟨(R u113 Z2525 113),(R Z5563 u26 26),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),(R (R Z7393 u54 54) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3595,Z7804,(R u65 Z128 65)⟩,⟨Z917,Z4492,Z917,Z917⟩,⟨Z2016,(R Z5173 u78 78),Z2016,Z2016⟩,⟨(R u63 Z2826 63),Z6423,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3832,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z4755 u78 78),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u108 Z2166 108),(R Z5290 u20 20),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3009,(R Z6906 u94 94),Z3009,Z3009⟩⟩,⟨⟨Z509,Z4060,Z509,Z509⟩,⟨Z1363,Z4882,Z1363,Z1363⟩,⟨Z2358,Z5415,Z2358,Z2358⟩,⟨(R u127 Z3163 127),Z7159,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z692,Z4254,Z692,Z692⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4976 u26 26),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2541,(R Z5583 u26 26),Z2541,Z2541⟩,⟨Z3325,(R Z7489 u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,(R Z7556 u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z746 79),(R Z4316 u26 26),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1851 100),Z5047,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2624 113),Z5833,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3672,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1004,Z4664,Z1004,Z1004⟩,⟨(R u100 Z2063 100),(R Z5201 u20 20),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2891,(R (R Z6667 u54 54) u118 118),Z2891,Z2891⟩⟩,⟨⟨Z383,Z3879,Z383,Z383⟩,⟨Z1185,Z4784,Z1185,Z1185⟩,⟨Z2241,Z5315,Z2241,Z2241⟩,⟨(R u127 Z3057 127),(R (R Z7007 u54 54) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z567,(R Z4129 u78 78),Z567,Z567⟩,⟨(R u96 Z1427 96),(R Z4916 u78 78),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2400 u78 78) u102 102),Z5485,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R u63 Z3232 63),(R Z7247 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,(R (R Z7658 u54 54) u118 118),(R u1 Z38 1)⟩,⟨(R u79 Z793 79),(R Z4374 u26 26),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1891,(R Z5073 u78 78),Z1891,Z1891⟩,⟨Z2680,Z5858,Z2680,Z2680⟩⟩,⟨⟨(R u38 Z256 38),Z3719,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1049,Z4712,Z1049,Z1049⟩,⟨Z2102,(R Z5221 u20 20),Z2102,Z2102⟩,⟨(R u113 Z2943 113),(R Z6753 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z429,(R Z3982 u20 20),Z429,Z429⟩,⟨Z1271,Z4809,Z1271,Z1271⟩,⟨(R u108 Z2291 108),Z5340,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u108 Z3100 108),(R (R Z7080 u54 54) u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4176 u78 78),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1467,(R Z4935 u20 20),Z1467,Z1467⟩,⟨(R u108 Z2491 108),(R Z5518 u26 26),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3251 127),(R Z7311 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3553,Z7772,(R u1 Z89 1)⟩,⟨Z902,Z4424,Z902,Z902⟩,⟨Z1977,(R (R Z5103 u26 26) u78 78),Z1977,Z1977⟩,⟨(R u113 Z2739 113),Z6111,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3773,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1077,Z4743,Z1077,Z1077⟩,⟨Z2135,(R Z5244 u20 20),Z2135,Z2135⟩,⟨Z2994,(R (R Z6861 u54 54) u118 118),Z2994,Z2994⟩⟩,⟨⟨(R Z482 u26 26),Z4032,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1328,Z4834,Z1328,Z1328⟩,⟨Z2344,Z5400,Z2344,Z2344⟩,⟨(R u63 Z3127 63),(R Z7119 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4224 u20 20),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1522 u26 26) u32 32),Z4954,(R (R Z1522 u26 26) u32 32),(R (R Z1522 u26 26) u32 32)⟩,⟨(R u113 Z2529 113),(R Z5569 u26 26),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7400 u88 88) u94 94),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3620,(R (R Z7813 u54 54) u118 118),Z141⟩,⟨Z948,Z4508,Z948,Z948⟩,⟨Z2027,(R Z5178 u78 78),Z2027,Z2027⟩,⟨(R u127 Z2841 127),Z6483,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z349,Z3848,Z349,Z349⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4764 u78 78),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u108 Z2174 108),(R Z5295 u20 20),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3013,(R (R Z6930 u54 54) u118 118),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z513 15),(R Z4068 u26 26),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1371,Z4888,Z1371,Z1371⟩,⟨(R u38 Z2362 38),(R Z5419 u26 26),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3177,Z7169,Z3177,Z3177⟩⟩,⟨⟨Z696,Z4262,Z696,Z696⟩,⟨Z1765,Z4988,Z1765,Z1765⟩,⟨(R u49 (R u34 Z2549 34) 49),Z5628,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3335,(R Z7505 u88 88),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R (R (R Z7566 u54 54) u88 88) u118 118),(R u65 Z25 65)⟩,⟨(R u79 Z751 79),Z4324,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R Z5058 u20 20) u78 78),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u113 Z2635 113),Z5839,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3684,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1012,Z4676,Z1012,Z1012⟩,⟨(R u100 Z2073 100),(R Z5205 u20 20),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R Z6703 u54 54) u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R Z400 u88 88),Z3883,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1203 u20 20) u32 32),Z4791,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u108 Z2272 108),Z5325,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3068,Z7016,Z3068,Z3068⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4134 u26 26) u78 78),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u96 Z1433 96),(R Z4920 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5492,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3236 63),(R (R Z7276 u54 54) u118 118),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3503,(R (R Z7683 u54 54) u118 118),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4400 u26 26),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1918 u102 102),(R Z5085 u78 78),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2686,Z5869,Z2686,Z2686⟩⟩,⟨⟨(R u38 Z267 38),Z3738,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1057,Z4724,Z1057,Z1057⟩,⟨(R Z2108 u33 33),(R (R Z5228 u20 20) u26 26),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u113 Z2953 113),(R (R Z6791 u54 54) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3990,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1280,(R Z4813 u26 26),Z1280,Z1280⟩,⟨Z2317,Z5349,Z2317,Z2317⟩,⟨(R u108 Z3109 108),(R Z7089 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z612,(R Z4184 u78 78),Z612,Z612⟩,⟨Z1490,Z4939,Z1490,Z1490⟩,⟨Z2495,(R Z5525 u26 26),Z2495,Z2495⟩,⟨(R u127 Z3260 127),(R Z7344 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3561,(R (R Z7792 u54 54) u118 118),(R u1 Z101 1)⟩,⟨Z906,Z4452,Z906,Z906⟩,⟨Z1989,(R (R Z5111 u26 26) u78 78),Z1989,Z1989⟩,⟨(R Z2750 u118 118),Z6155,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z317 15),Z3797,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1082,Z4747,Z1082,Z1082⟩,⟨(R u34 Z2145 34),(R Z5252 u20 20),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3001,(R (R Z6881 u54 54) u118 118),Z3001,Z3001⟩⟩,⟨⟨Z488,Z4044,Z488,Z488⟩,⟨(R Z1335 u94 94),Z4842,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2349,Z5405,Z2349,Z2349⟩,⟨(R u63 Z3138 63),(R (R (R Z7126 u54 54) u94 94) u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z676,(R Z4237 u20 20),Z676,Z676⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4963,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),(R Z5573 u26 26),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7436 u94 94),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3639,(R (R Z7821 u54 54) u118 118),(R (R Z165 u20 20) u36 36)⟩,⟨Z952,Z4628,Z952,Z952⟩,⟨(R u38 Z2032 38),(R Z5182 u78 78),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2850 127),(R (R (R Z6527 u54 54) u94 94) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z357,Z3859,Z357,Z357⟩,⟨Z1148,(R Z4769 u20 20),Z1148,Z1148⟩,⟨(R Z2187 u98 98),(R Z5300 u20 20),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3017,(R (R Z6944 u54 54) u118 118),Z3017,Z3017⟩⟩,⟨⟨(R u15 Z525 15),Z4098,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1387,Z4897,Z1387,Z1387⟩,⟨(R u38 Z2366 38),(R Z5427 u26 26),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3198 u54 54),(R (R Z7186 u54 54) u118 118),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z728 15),Z4288,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1786 u33 33) u36 36),Z5032,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2571 113),Z5652,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3359,(R (R Z7518 u88 88) u94 94),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3464,(R (R Z7616 u54 54) u118 118),(R u65 Z29 65)⟩,⟨(R u15 Z760 15),Z4352,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 (R Z1867 u98 98) 100),(R (R Z5065 u20 20) u78 78),(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨Z2652,Z5849,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z227 65),Z3699,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1019 u88 88),Z4692,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z2080 u102 102),(R Z5209 u20 20),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2912,Z6724,Z2912,Z2912⟩⟩,⟨⟨Z406,(R Z3902 u78 78),Z406,Z406⟩,⟨Z1254,Z4795,Z1254,Z1254⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5332 u26 26),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3082,(R (R Z7032 u54 54) u118 118),Z3082,Z3082⟩⟩,⟨⟨(R Z591 u44 44),(R Z4142 u78 78),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u96 Z1439 96),(R Z4924 u20 20),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5506,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),Z7282,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3521,(R (R (R Z7710 u54 54) u94 94) u118 118),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4408 u26 26),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,(R Z5089 u78 78),Z1923,Z1923⟩,⟨(R u100 Z2692 100),Z5963,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3760,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1065,Z4732,Z1065,Z1065⟩,⟨Z2115,(R (R Z5232 u20 20) u26 26),Z2115,Z2115⟩,⟨Z2961,(R (R (R Z6804 u54 54) u88 88) u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z450 65),(R Z3996 u26 26),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1286,(R Z4820 u26 26),Z1286,Z1286⟩,⟨Z2327,Z5360,Z2327,Z2327⟩,⟨(R u108 Z3113 108),(R Z7094 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4192 u20 20),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1496 u94 94) u95 95),Z4946,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2514 49),(R Z5529 u26 26),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),(R (R Z7368 u54 54) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3578,Z7799,(R u65 Z117 65)⟩,⟨Z912,Z4466,Z912,Z912⟩,⟨Z2004,(R Z5125 u78 78),Z2004,Z2004⟩,⟨(R u63 Z2814 63),Z6223,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3828,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1090,(R (R Z4751 u20 20) u78 78),Z1090,Z1090⟩,⟨(R u34 Z2156 34),(R Z5256 u20 20),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3005,Z6897,Z3005,Z3005⟩⟩,⟨⟨Z505,(R Z4052 u78 78),Z505,Z505⟩,⟨(R Z1340 u94 94),Z4848,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u38 Z2353 38),Z5410,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3152 127),(R (R Z7150 u54 54) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z688,(R Z4244 u20 20),Z688,Z688⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R Z4972 u26 26),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2537 113),(R Z5579 u26 26),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3319,Z7478,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3647,(R (R Z7832 u54 54) u118 118),(R u100 Z177 100)⟩,⟨Z964,Z4640,Z964,Z964⟩,⟨Z2039,(R Z5188 u78 78),Z2039,Z2039⟩,⟨Z2866,Z6615,Z2866,Z2866⟩⟩,⟨⟨Z369,Z3864,Z369,Z369⟩,⟨Z1155,(R Z4776 u20 20),Z1155,Z1155⟩,⟨(R Z2212 u44 44),(R Z5307 u20 20),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3030 63),(R (R (R Z6957 u54 54) u88 88) u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4108,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1392 u95 95),Z4901,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2377,Z5436,Z2377,Z2377⟩,⟨Z3209,(R Z7206 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z734 15),Z4300,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1796 100),Z5039,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2595 49),Z5819,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3397,(R (R (R Z7537 u54 54) u88 88) u118 118),Z3397,Z3397⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36033 ok36033)
