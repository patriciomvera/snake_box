import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s30203 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 107212047613968) (lf 8117459212916736180292) (lf 90117)) (node (lf 131403384971431) (lf 1134986279257047056) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441748167) (lf 1004421473286946824) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926621122617) (lf 7969840193544191967244) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1140973575) (lf 864783498371137576) (lf 1140973575) (lf 1140973575)) (node (lf 33539064487979) (lf 7600842277067709333544) (lf 33539064487979) (lf 33539064487979)) (node (lf 17248821465) (lf 13154115652) (lf 17248821465) (lf 17248821465)) (node (lf 115457138689183988937637950) (lf 891820483057057828) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10478020867438799962124) (lf 1008913531129298998) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 106115557171361) (lf 8855301941074556616748) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129454227497) (lf 945866978798223434) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309861) (lf 8707755008982864412714) (lf 3309861) (lf 3309861))) (node (node (lf 1384489) (lf 1080987066810892384) (lf 1384489) (lf 1384489)) (node (lf 1941701) (lf 9298167919530025418806) (lf 1941701) (lf 1941701)) (node (lf 16175194343) (lf 120955406614536) (lf 16175194343) (lf 16175194343)) (node (lf 3490139) (lf 9002839868166017318962) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630618117) (lf 981874338628845584) (lf 8560280150977884684358) (lf 4630618117)) (node (lf 3825623077) (lf 864785690750451740) (lf 3825623077) (lf 3825623077)) (node (lf 15101272279) (lf 990868890211549196) (lf 15101272279) (lf 15101272279)) (node (lf 16980599027) (lf 11140382756) (lf 16980599027) (lf 16980599027))) (node (node (lf 1224996691971784712) (lf 1135014319756378152) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9224227824150620029082) (lf 8264979106917989695528) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 15839256684) (lf 1990891) (lf 1990891)) (node (lf 9445859000902036996286) (lf 1062968266563715108) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269903) (lf 1008913531397734458) (lf 1269903) (lf 1269903)) (node (lf 1613893) (lf 1008900882584829996) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 1062968266563772504) (lf 7315742795) (lf 7315742795)) (node (lf 3375413) (lf 103366441533496) (lf 3375413) (lf 3375413))) (node (node (lf 101166412513416) (lf 981863889643995152) (lf 101166412513416) (lf 101166412513416)) (node (lf 16040714439) (lf 9298140903429819285568) (lf 16040714439) (lf 16040714439)) (node (lf 132507192107241) (lf 9002839845076273135624) (lf 132507192107241) (lf 132507192107241)) (node (lf 3342691) (lf 9003056040948131495986) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1122313) (lf 95668450738204) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855638) (lf 864793387331960860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 122610042732580) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 11945787428) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1761431) (lf 1080958479508570156) (lf 1761431) (lf 1761431)) (node (lf 8389140541) (lf 8855401018067335692328) (lf 8389140541) (lf 8389140541)) (node (lf 7852564517) (lf 1004413779926663224) (lf 7852564517) (lf 7852564517)) (node (lf 17248952513) (lf 9002812839971183280166) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319057) (lf 1080969474624847936) (lf 1319057) (lf 1319057)) (node (lf 7047159879) (lf 7600923345159537033262) (lf 7047159879) (lf 7047159879)) (node (lf 68727060930667) (lf 9002641686692668473352) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506497) (lf 134153036005436) (lf 3506497) (lf 3506497))) (node (node (lf 129204361715851) (lf 6420241635954756255760) (lf 129204361715851) (lf 129204361715851)) (node (lf 12470404365078690807826) (lf 8265123247394833252438) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443662515) (lf 9003074032256896827400) (lf 16443662515) (lf 16443662515)) (node (lf 3252619) (lf 8707755016679445807160) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13624270987) (lf 131952334995484) (lf 13624270987) (lf 13624270987)) (node (lf 4362543159) (lf 131949449314332) (lf 4362543159) (lf 4362543159)) (node (lf 794719) (lf 882798991828877354) (lf 794719) (lf 794719)) (node (lf 139104664527037) (lf 1098976173398310948) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12416458889) (lf 1008901980485435427) (lf 12416458889) (lf 12416458889)) (node (lf 138551150198956) (lf 783720901215895596) (lf 138551150198956) (lf 138551150198956)) (node (lf 6912794663) (lf 1004421477313478724) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 127554758180906) (lf 3457297) (lf 3457297))) (node (node (lf 30239724216359) (lf 1135020368882270286) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698537163) (lf 8855446057362144362542) (lf 14698537163) (lf 14698537163)) (node (lf 132507057823917) (lf 8560036922513145774088) (lf 132507057823917) (lf 132507057823917)) (node (lf 3260747) (lf 127556905664586) (lf 3260747) (lf 3260747))) (node (node (lf 59926403915789) (lf 7084369458605781860368) (lf 59926403915789) (lf 59926403915789)) (node (lf 1777861) (lf 74773166325768) (lf 1777861) (lf 1777861)) (node (lf 8121147495) (lf 103363488743436) (lf 8121147495) (lf 8121147495)) (node (lf 3539325) (lf 7969876248729490063420) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 286739) (lf 878296495001272336) (lf 8117513256112264724548) (lf 286739)) (node (lf 1071961176664260774) (lf 837761893560287260) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571270) (lf 122604942032908) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66527500640313) (lf 8560172032700990390284) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731956875) (lf 963877533915988008) (lf 9731956875) (lf 9731956875)) (node (lf 94905178124558541550600218) (lf 783718702192640040) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 13557555274) (lf 942183) (lf 942183)) (node (lf 2105567) (lf 1044942872669356068) (lf 2105567) (lf 2105567))) (node (node (lf 10478164998020239958028) (lf 107214598504502) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 9445602264933595545760) (lf 8855364991469339918380) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121032745) (lf 990902975072010314) (lf 8121032745) (lf 8121032745)) (node (lf 3227943) (lf 9003001993354556440618) (lf 3227943) (lf 3227943))) (node (node (lf 31338833174537) (lf 1135030262339436640) (lf 31338833174537) (lf 31338833174537)) (node (lf 1941645) (lf 9298023806540972556346) (lf 1941645) (lf 1941645)) (node (lf 16040943791) (lf 7231925392399170682888) (lf 16040943791) (lf 16040943791)) (node (lf 3318163) (lf 9002857882564526833714) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617434119) (lf 1080953530431176720) (lf 8560280153176907939914) (lf 2617434119)) (node (lf 7852154917) (lf 1080958476085461020) (lf 7852154917) (lf 7852154917)) (node (lf 67626072694859) (lf 122606955348004) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315739) (lf 972868784883023908) (lf 16846315739) (lf 16846315739))) (node (node (lf 88520417976457) (lf 837764099630121004) (lf 88520417976457) (lf 88520417976457)) (node (lf 4362575931) (lf 7896071247040891846696) (lf 4362575931) (lf 4362575931)) (node (lf 1990819) (lf 16375513183) (lf 1990819) (lf 1990819)) (node (lf 8658067553) (lf 1062977062656868388) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564823) (lf 1135009371618508858) (lf 1564823) (lf 1564823)) (node (lf 5839118407) (lf 1135001672419835948) (lf 5839118407) (lf 5839118407)) (node (lf 7181262891) (lf 1099000919389798492) (lf 7181262891) (lf 7181262891)) (node (lf 3473719) (lf 115461069619256) (lf 3473719) (lf 3473719))) (node (node (lf 1044936279962468488) (lf 6346436645261274316816) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8781650092016033906830) (lf 1080969471739166784) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177961) (lf 9002857859474782650376) (lf 16175177961) (lf 16175177961)) (node (lf 3342701) (lf 8560136028093227171896) (lf 3342701) (lf 3342701)))) (node (node (node (lf 92918464454791) (lf 102265520603164) (lf 92918464454791) (lf 92918464454791)) (node (lf 135802102669491) (lf 1080969471201902620) (lf 135802102669491) (lf 135802102669491)) (node (lf 1567320846489067610) (lf 129757338239012) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 114852675792886373586534460) (lf 13288128548) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1237129) (lf 1135001675037114412) (lf 1237129) (lf 1237129)) (node (lf 4094009373) (lf 8855419032465845207080) (lf 4094009373) (lf 4094009373)) (node (lf 15638241477) (lf 1062950674377728056) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 8560118003799113007142) (lf 3219847) (lf 3219847))) (node (node (lf 15101075617) (lf 107215269593152) (lf 15101075617) (lf 15101075617)) (node (lf 5973254153) (lf 8855301942174068244526) (lf 5973254153) (lf 5973254153)) (node (lf 13429734148749317144620) (lf 828737101985251336) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3227973) (lf 118760409858116) (lf 3227973) (lf 3227973))) (node (node (lf 8633859947400709554314) (lf 8264916043329066860560) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16309248211) (lf 9298167937122211463254) (lf 16309248211) (lf 16309248211)) (node (lf 16846315699) (lf 882782497342259212) (lf 16846315699) (lf 16846315699)) (node (lf 3424633) (lf 8707773031077955321912) (lf 3424633) (lf 3424633)))) (node (node (node (lf 7453250302387237781643) (lf 138549404860444) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524816023607) (lf 6715389554328785485864) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843423) (lf 990885382885965866) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345131196) (lf 909828284765110308) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 972878685320429704) (lf 1080959579020197934) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 516151) (lf 8264961094718503436332) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 1062957271447494724) (lf 15638257831) (lf 15638257831)) (node (lf 3391773) (lf 6936777505910978658346) (lf 3391773) (lf 3391773))) (node (node (lf 96218610196615) (lf 1080981571400237142) (lf 96218610196615) (lf 96218610196615)) (node (lf 14698504331) (lf 9298239972726016966702) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 7231889363602151653384) (lf 16980484325) (lf 16980484325)) (node (lf 3440975) (lf 127557845188696) (lf 3440975) (lf 3440975))) (node (node (lf 130304812884109) (lf 7896071233846752313360) (lf 130304812884109) (lf 130304812884109)) (node (lf 2007237) (lf 14966390792) (lf 2007237) (lf 2007237)) (node (lf 7986798647) (lf 120955675049996) (lf 7986798647) (lf 7986798647)) (node (lf 3441023) (lf 8560181066288524214332) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597575) (lf 837759150552727568) (lf 9003002007648207601732) (lf 1597575)) (node (lf 1466419) (lf 981877083783626780) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 9396019212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643491687329514818043960) (lf 8707754992490189996044) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 11745222795) (lf 1008913530189774888) (lf 11745222795) (lf 11745222795)) (node (lf 103916399583387) (lf 8264961092519480180776) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925349) (lf 14496292952) (lf 1925349) (lf 1925349)) (node (lf 2056415) (lf 990900775847247908) (lf 2056415) (lf 2056415))) (node (node (lf 188431) (lf 878307492936286266) (lf 188431) (lf 188431)) (node (lf 565315) (lf 8855401020266358947884) (lf 565315) (lf 565315)) (node (lf 1080992019110461608) (lf 1099000918181838922) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3244331) (lf 108863597101106) (lf 3244331) (lf 3244331))) (node (node (lf 57728185999397) (lf 1135039058432458864) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695823) (lf 7896134310629814681664) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 8707664918298619166728) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473761) (lf 8560172053591711318066) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11208302727) (lf 1134996725959720976) (lf 9003056061838852423768) (lf 11208302727)) (node (lf 7852236837) (lf 864786790262095900) (lf 7852236837) (lf 7852236837)) (node (lf 120410684874907) (lf 105015708942372) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 11408850980) (lf 16846119099) (lf 16846119099))) (node (node (lf 720655664502898824) (lf 927836092177694764) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4094124077) (lf 864783495485456424) (lf 4094124077) (lf 4094124077)) (node (lf 7315726437) (lf 1004413779524010034) (lf 7315726437) (lf 7315726437)) (node (lf 8658034753) (lf 97867675353126) (lf 8658034753) (lf 8658034753))) (node (node (lf 8191210140627507527822) (lf 963875884313002048) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035945575865442498) (lf 819750797746552878) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906726059) (lf 6272523563778688778248) (lf 15906726059) (lf 15906726059)) (node (lf 3440955) (lf 129754720993336) (lf 3440955) (lf 3440955))) (node (node (lf 90068884478223274941366282) (lf 7084306408210998558736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16175079631) (lf 8265105228598277226574) (lf 16175079631) (lf 16175079631)) (node (lf 1990771) (lf 7969885227341442498568) (lf 1990771) (lf 1990771)) (node (lf 3441009) (lf 7969876246530466807864) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2885787659) (lf 113260637044764) (lf 2885787659) (lf 2885787659)) (node (lf 135801968418983) (lf 981902372551442460) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810651) (lf 882796792805621798) (lf 1810651) (lf 1810651)) (node (lf 139105067180221) (lf 14764703780) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14563860617) (lf 837765199141748782) (lf 14563860617) (lf 14563860617)) (node (lf 106115557187757) (lf 1008898683561574440) (lf 106115557187757) (lf 106115557187757)) (node (lf 1099008067021611204) (lf 1062972120223285308) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3293443) (lf 8560262118987189125158) (lf 3293443) (lf 3293443))) (node (node (lf 352291) (lf 981897979403911246) (lf 352291) (lf 352291)) (node (lf 1477237858288320520) (lf 927837188803641390) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 139104396091627) (lf 972852292208590856) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162439) (lf 134153572876356) (lf 3162439) (lf 3162439))) (node (node (lf 33538124898341) (lf 6862972500923845558288) (lf 33538124898341) (lf 33538124898341)) (node (lf 16443449555) (lf 9298167939321234718810) (lf 16443449555) (lf 16443449555)) (node (lf 8121131123) (lf 6789149493632830849036) (lf 8121131123) (lf 8121131123)) (node (lf 3539321) (lf 8560262128882793775160) (lf 3539321) (lf 3539321)))) (node (node (node (lf 24740957921293) (lf 783718697226534947) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639529) (lf 7895981175048344272936) (lf 8120639529) (lf 8120639529)) (node (lf 1843297) (lf 12819251250) (lf 1843297) (lf 1843297)) (node (lf 9445872510601273245884) (lf 1044936275599491108) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6107144219) (lf 1135014320159031342) (lf 6107144219) (lf 6107144219)) (node (lf 1564855) (lf 7084387488397454164012) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 1004413780866187334) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 6936804527508742930474) (lf 3359007) (lf 3359007))) (node (node (lf 100617059360903) (lf 1008926174237950042) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663173) (lf 8855301946572114755638) (lf 1663173) (lf 1663173)) (node (lf 9298240007368016167084) (lf 97865662087176) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3162451) (lf 129757136912476) (lf 3162451) (lf 3162451))) (node (node (lf 1062952877763674252) (lf 864770301345923088) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48934106587159) (lf 882780300131205128) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880247) (lf 8560090967907697573900) (lf 16577880247) (lf 16577880247)) (node (lf 92369916026920) (lf 8117540273311982485564) (lf 92369916026920) (lf 92369916026920))))) (node (node (node (node (lf 872488965) (lf 927831143100301328) (lf 8117477228414757322822) (lf 872488965)) (node (lf 1089973376620322978) (lf 1134999473395925020) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8120901719) (lf 1004411577950584844) (lf 8120901719) (lf 8120901719)) (node (lf 8389615731) (lf 9002983962463372509196) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892968591) (lf 92369916461096) (lf 13892968591) (lf 13892968591)) (node (lf 138001260109995) (lf 7084387486198430908456) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 14967079004) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 972892974139195428) (lf 2023615) (lf 2023615))) (node (node (lf 1319055) (lf 963877535123947578) (lf 1319055) (lf 1319055)) (node (lf 1614019) (lf 8855419034664868462636) (lf 1614019) (lf 1614019)) (node (lf 131957033566376) (lf 1062964968028889170) (lf 131957033566376) (lf 131957033566376)) (node (lf 3408175) (lf 120958225186866) (lf 3408175) (lf 3408175))) (node (node (lf 101716168335497) (lf 756683904920027152) (lf 101716168335497) (lf 101716168335497)) (node (lf 12322920488879339913230) (lf 8855401031261475225664) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657386792662171752) (lf 7969822176946659196936) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3162467) (lf 8117477217419641045042) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208417415) (lf 94560953065500) (lf 11208417415) (lf 11208417415)) (node (lf 31339772796967) (lf 1135002771930857500) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 111057050353700) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889558109) (lf 909820588183601188) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5838659603) (lf 981879287706239020) (lf 5838659603) (lf 5838659603)) (node (lf 68723570860077) (lf 8855364989270316662824) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852630117) (lf 1099000916571226162) (lf 7852630117) (lf 7852630117)) (node (lf 17249050865) (lf 118758396592166) (lf 17249050865) (lf 17249050865))) (node (node (lf 6509830173) (lf 1008911876090232867) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489704943750) (lf 8264979110216524578862) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 6936606350433440595976) (lf 16846250155) (lf 16846250155)) (node (lf 3375425) (lf 118759872987196) (lf 3375425) (lf 3375425))) (node (node (lf 102815948431499) (lf 8264898028930557345808) (lf 102815948431499) (lf 102815948431499)) (node (lf 1974417) (lf 8265123242996786741326) (lf 1974417) (lf 1974417)) (node (lf 7986896979) (lf 9002983960264349253640) (lf 7986896979) (lf 7986896979)) (node (lf 3539313) (lf 9002893914660080746552) (lf 3539313) (lf 3539313)))) (node (node (node (lf 10403029131) (lf 119857706909724) (lf 10403029131) (lf 10403029131)) (node (lf 9076653869361651925142) (lf 119854821228572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980386013) (lf 1004421475300212774) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719037) (lf 828760191729549348) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1777825) (lf 927837191689322542) (lf 1777825) (lf 1777825)) (node (lf 105565801365676) (lf 1134999473396580392) (lf 105565801365676) (lf 105565801365676)) (node (lf 7047274567) (lf 1004413780731969604) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 107763548586026) (lf 3293453) (lf 3293453))) (node (node (lf 1466531) (lf 1080977171206242382) (lf 1466531) (lf 1466531)) (node (lf 12175256455500754599946) (lf 963865985822670894) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104127639725) (lf 6272640657369000624136) (lf 139104127639725) (lf 139104127639725)) (node (lf 3457353) (lf 127556637229126) (lf 3457353) (lf 3457353))) (node (node (lf 59927477723179) (lf 8264925050528321617936) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728709) (lf 9298240000213807661152) (lf 1728709) (lf 1728709)) (node (lf 16980549875) (lf 7231889365801174908940) (lf 16980549875) (lf 16980549875)) (node (lf 3391869) (lf 9003002001051137835064) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11610988683) (lf 878301994170105896) (lf 11610988683) (lf 11610988683)) (node (lf 12416639145) (lf 774711502937882664) (lf 12416639145) (lf 12416639145)) (node (lf 106390194929471084095537184) (lf 14966784056) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1007735) (lf 990895278289027108) (lf 1007735) (lf 1007735))) (node (node (lf 14698373275) (lf 963877534855512118) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705601592) (lf 9297996777246626889772) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7584161895) (lf 1004421477447696454) (lf 7584161895) (lf 7584161895)) (node (lf 3178789) (lf 7453367404769078444074) (lf 3178789) (lf 3178789))) (node (node (lf 8486322024707362447522) (lf 119854821228579) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15906463941) (lf 963870383869182006) (lf 15906463941) (lf 15906463941)) (node (lf 7584211023) (lf 108860778528776) (lf 7584211023) (lf 7584211023)) (node (lf 3424599) (lf 134156257230956) (lf 3424599) (lf 3424599))) (node (node (lf 61026049810471) (lf 981863891657768976) (lf 61026049810471) (lf 61026049810471)) (node (lf 47834326425623) (lf 1004413776705437704) (lf 47834326425623) (lf 47834326425623)) (node (lf 1112522164304265398) (lf 7969822179145682452492) (lf 1112522164304265398) (lf 1112522164304265398)) (node (lf 113260637044803) (lf 8560280145480326545468) (lf 113260637044803) (lf 113260637044803)))))) (node (node (node (node (node (lf 155653) (lf 756694357259911184) (lf 9002902928456405270596) (lf 155653)) (node (lf 131403384971407) (lf 774711497837576220) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415315) (lf 1062924286098661384) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306077785) (lf 8707709956493916209164) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3154255887) (lf 864783491928686632) (lf 3154255887) (lf 3154255887)) (node (lf 32439015923739) (lf 8043564134837543878696) (lf 32439015923739) (lf 32439015923739)) (node (lf 9445746397716005191840) (lf 14966882372) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105595) (lf 909834881834975268) (lf 2105595) (lf 2105595))) (node (node (lf 10478164982626875817996) (lf 1080963977066709046) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 141300197728441) (lf 864785694508711980) (lf 141300197728441) (lf 141300197728441)) (node (lf 8121098345) (lf 1004418179181199434) (lf 8121098345) (lf 8121098345)) (node (lf 3326245) (lf 8560199070791429079082) (lf 3326245) (lf 3326245))) (node (node (lf 31338833174565) (lf 1080987068958376032) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613965) (lf 1080963974181027894) (lf 1613965) (lf 1613965)) (node (lf 16175194319) (lf 127552476479496) (lf 16175194319) (lf 16175194319)) (node (lf 3178845) (lf 7231970451485188653106) (lf 3178845) (lf 3178845)))) (node (node (node (lf 4630814725) (lf 981891930814890000) (lf 9003002008747719229510) (lf 4630814725)) (node (lf 7852204083) (lf 927836086473162780) (lf 7852204083) (lf 7852204083)) (node (lf 1843417) (lf 1062926485121916940) (lf 1843417) (lf 1843417)) (node (lf 16980599019) (lf 801731996492808228) (lf 16980599019) (lf 16980599019))) (node (node (lf 1224996691971768328) (lf 783720904101576748) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 9224227824150619963546) (lf 8855274917277769089064) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 15838576735) (lf 1925315) (lf 1925315)) (node (lf 2105473) (lf 1098997064119549988) (lf 2105473) (lf 2105473))) (node (node (lf 1564827) (lf 1080966176089964602) (lf 1564827) (lf 1564827)) (node (lf 1459221259480481796) (lf 9298167914032467279916) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742763) (lf 1062972122102333528) (lf 7315742763) (lf 7315742763)) (node (lf 3391797) (lf 107764488110136) (lf 3391797) (lf 3391797))) (node (node (lf 127555698237606) (lf 1008885487810871312) (lf 127555698237606) (lf 127555698237606)) (node (lf 13893165199) (lf 8855446067257749012544) (lf 13893165199) (lf 13893165199)) (node (lf 16175194349) (lf 7231970428395444469768) (lf 16175194349) (lf 16175194349)) (node (lf 3178861) (lf 7231970454783723536440) (lf 3178861) (lf 3178861)))) (node (node (node (lf 2751602697) (lf 107214061027356) (lf 2751602697) (lf 2751602697)) (node (lf 93696104730989123407757334) (lf 1135009369000722460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 120952655151140) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419772) (lf 12348489764) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282159239) (lf 1080971124496269356) (lf 12282159239) (lf 12282159239)) (node (lf 35738221912093) (lf 963862687287787560) (lf 35738221912093) (lf 35738221912093)) (node (lf 6778560549) (lf 1004418177973239864) (lf 6778560549) (lf 6778560549)) (node (lf 17248821441) (lf 6936804525309719674918) (lf 17248821441) (lf 17248821441))) (node (node (lf 1581217) (lf 1080971125838446656) (lf 1581217) (lf 1581217)) (node (lf 5973270537) (lf 7896071250339426730030) (lf 5973270537) (lf 5973270537)) (node (lf 68727060930661) (lf 747672307484622856) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522881) (lf 108864805060676) (lf 3522881) (lf 3522881))) (node (node (lf 129205167022219) (lf 6715389541134645952528) (lf 129205167022219) (lf 129205167022219)) (node (lf 12470512453668770955282) (lf 981902374564741206) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880275) (lf 9395535884) (lf 16577880275) (lf 16577880275)) (node (lf 3309943) (lf 9002902921859335503928) (lf 3309943) (lf 3309943)))) (node (node (node (lf 11476885643) (lf 131954482479132) (lf 11476885643) (lf 11476885643)) (node (lf 3825655849) (lf 1135039055815114780) (lf 3825655849) (lf 3825655849)) (node (lf 778331) (lf 1004411579963850794) (lf 778331) (lf 778331)) (node (lf 139104664395965) (lf 846777889042399268) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14563942537) (lf 1008901984982138926) (lf 14563942537) (lf 14563942537)) (node (lf 138551351550124) (lf 9297942734051098345516) (lf 138551351550124) (lf 138551351550124)) (node (lf 16040927463) (lf 990899676335603775) (lf 16040927463) (lf 16040927463)) (node (lf 3490065) (lf 129753781469226) (lf 3490065) (lf 3490065))) (node (node (lf 88858040197222780681601030) (lf 981902379597906006) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772278987) (lf 1008901982096457774) (lf 15772278987) (lf 15772278987)) (node (lf 16980517101) (lf 8707610875103090622472) (lf 16980517101) (lf 16980517101)) (node (lf 3293515) (lf 134153975529546) (lf 3293515) (lf 3293515))) (node (node (lf 59927477723149) (lf 7896026197850478526480) (lf 59927477723149) (lf 59927477723149)) (node (lf 2007257) (lf 122604673597448) (lf 2007257) (lf 2007257)) (node (lf 8121147479) (lf 107761535320076) (lf 8121147479) (lf 8121147479)) (node (lf 3359103) (lf 8560172059089269456956) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 77978150488493595035746308) (lf 783715955024183312) (lf 8560262135479863541828) (lf 77978150488493595035746308)) (node (lf 1071961176664260750) (lf 864783491727163420) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8191327264458147414166) (lf 860280996711710732) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445950943320) (lf 8707745985290935238668) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 9731956871) (lf 981877088682983464) (lf 9731956871) (lf 9731956871)) (node (lf 103916399648939) (lf 9297942731852075089960) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 14966931530) (lf 942187) (lf 942187)) (node (lf 2105535) (lf 1062957271447273508) (lf 2105535) (lf 2105535))) (node (node (lf 270359) (lf 1135007172595253302) (lf 270359) (lf 270359)) (node (lf 1153027620231151776) (lf 927836089292013612) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 132506789404841) (lf 1044946171204460618) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424553) (lf 101167015591986) (lf 3424553) (lf 3424553))) (node (node (lf 57728185999399) (lf 1135030264486920288) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906414733) (lf 7896134307331279798330) (lf 15906414733) (lf 15906414733)) (node (lf 16040911055) (lf 7305712368694143107080) (lf 16040911055) (lf 16040911055)) (node (lf 3375457) (lf 7305793456577180106802) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4765048839) (lf 1080971122617221136) (lf 8560262143176444936274) (lf 4765048839)) (node (lf 4094107685) (lf 94566053412892) (lf 4094107685) (lf 4094107685)) (node (lf 104576584825608357357961242) (lf 1564708) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 1044926379994693668) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731940489) (lf 878304193461829676) (lf 9731940489) (lf 9731940489)) (node (lf 35738222026797) (lf 8043645199630836695080) (lf 35738222026797) (lf 35738222026797)) (node (lf 1597603) (lf 16376389748) (lf 1597603) (lf 1597603)) (node (lf 8658067521) (lf 1099005860212703268) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826967) (lf 1135014320964337722) (lf 1826967) (lf 1826967)) (node (lf 98531217821735768159698950) (lf 7084369475098456277038) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960235) (lf 1099008066416705644) (lf 16040960235) (lf 16040960235)) (node (lf 3506487) (lf 118759604551736) (lf 3506487) (lf 3506487))) (node (node (lf 127555698237576) (lf 6420223621556246741008) (lf 127555698237576) (lf 127555698237576)) (node (lf 1843407) (lf 9298239982621621616704) (lf 1843407) (lf 1843407)) (node (lf 17248952557) (lf 7969876220142187741192) (lf 17248952557) (lf 17248952557)) (node (lf 3285391) (lf 8707709980683172020280) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11342520455) (lf 107214866432028) (lf 11342520455) (lf 11342520455)) (node (lf 101717107859607) (lf 105561169854492) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 12819152934) (lf 15101305051) (lf 15101305051)) (node (lf 139105067245805) (lf 13556596772) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1515671) (lf 1135014320024813612) (lf 1515671) (lf 1515671)) (node (lf 8389107757) (lf 981877085797302312) (lf 8389107757) (lf 8389107757)) (node (lf 16443613413) (lf 1099000916973879352) (lf 16443613413) (lf 16443613413)) (node (lf 3227907) (lf 8707691956389057855526) (lf 3227907) (lf 3227907))) (node (node (lf 1335331) (lf 1135012670153392192) (lf 1335331) (lf 1335331)) (node (lf 7046995977) (lf 864786794020339758) (lf 7046995977) (lf 7046995977)) (node (lf 13429788193594314407980) (lf 846751500763168776) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3260741) (lf 120959433146436) (lf 3260741) (lf 3260741))) (node (node (lf 8633913990596238000266) (lf 8855211853688846254096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133605361377491) (lf 1135024762164019286) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 891789696731217932) (lf 16309182643) (lf 16309182643)) (node (lf 3449251) (lf 9002920936257845018680) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155085) (lf 138551552344092) (lf 1155085) (lf 1155085)) (node (lf 66524279136297) (lf 6862963506918730334248) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827035) (lf 1062942977796333610) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345000124) (lf 945857082320945188) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269787) (lf 95668451344430) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 8855256905078282829868) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 1062972120760156228) (lf 16040911047) (lf 16040911047)) (node (lf 3473693) (lf 7453286339975785627690) (lf 3473693) (lf 3473693))) (node (node (lf 100616656707719) (lf 117658683899990) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772246155) (lf 1135002771931463726) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590573) (lf 7305676339897124077576) (lf 139104127590573) (lf 139104127590573)) (node (lf 3457359) (lf 129756868477016) (lf 3457359) (lf 3457359))) (node (node (lf 103365704237196) (lf 8043645186436697161744) (lf 103365704237196) (lf 103365704237196)) (node (lf 1098999269854691524) (lf 860288693024784392) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7986667575) (lf 127552744914956) (lf 7986667575) (lf 7986667575)) (node (lf 3473791) (lf 8707755018878469062716) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1335435) (lf 878304191582781456) (lf 8707908145663846449220) (lf 1335435)) (node (lf 3959873587) (lf 1008898681950502940) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 14966423564) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445145505848) (lf 8560199054298754662412) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13892706443) (lf 1080956280485314600) (lf 13892706443) (lf 13892706443)) (node (lf 138001394393259) (lf 8855256902879259574312) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990885) (lf 14967046232) (lf 1990885) (lf 1990885)) (node (lf 2056383) (lf 1044943972181000228) (lf 2056383) (lf 2056383))) (node (node (lf 86441664369572614215221262) (lf 927843788759089210) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 581699) (lf 963864886311043116) (lf 581699) (lf 581699)) (node (lf 1080992019110461608) (lf 1004421478253002834) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3309867) (lf 111062620389426) (lf 3309867) (lf 3309867))) (node (node (lf 57727112224777) (lf 1135039060579942512) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197556295) (lf 8855365002464456196160) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 9002812823478508863496) (lf 1974385) (lf 1974385)) (node (lf 3490145) (lf 7969885250431186681906) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355786375) (lf 1135014318145765392) (lf 9003056064037875679324) (lf 13355786375)) (node (lf 11363716799950966112292) (lf 1008901980485435420) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 138003407855771) (lf 122608700391460) (lf 138003407855771) (lf 138003407855771)) (node (lf 9298289549712696230074) (lf 846770192460890148) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570453523) (lf 927848737165393964) (lf 5570453523) (lf 5570453523)) (node (lf 4094124061) (lf 9298023796645367906344) (lf 4094124061) (lf 4094124061)) (node (lf 7852597349) (lf 1004421476105519154) (lf 7852597349) (lf 7852597349)) (node (lf 8657969249) (lf 101166210285606) (lf 8657969249) (lf 8657969249))) (node (node (lf 1318945) (lf 963877535526600768) (lf 1318945) (lf 1318945)) (node (lf 963883583311200390) (lf 9297978763947629002798) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943819) (lf 76974940848136) (lf 16040943819) (lf 16040943819)) (node (lf 3506491) (lf 134152767569976) (lf 3506491) (lf 3506491))) (node (node (lf 90068884532266470469812234) (lf 7600815242275805528080) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16174932113) (lf 8855401038958056620110) (lf 16174932113) (lf 16174932113)) (node (lf 7986913395) (lf 8117459179931387346952) (lf 7986913395) (lf 7986913395)) (node (lf 3457393) (lf 8117450199120411656248) (lf 3457393) (lf 3457393)))) (node (node (node (lf 5033271307) (lf 113262784528412) (lf 5033271307) (lf 5033271307)) (node (lf 135801968418967) (lf 1008923970718318620) (lf 135801968418967) (lf 135801968418967)) (node (lf 16980353243) (lf 1004410480183771174) (lf 16980353243) (lf 16980353243)) (node (lf 139105067049149) (lf 15570108452) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14564139159) (lf 878304193596047406) (lf 14564139159) (lf 14564139159)) (node (lf 139101174472891) (lf 9298167911833444024360) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892455) (lf 1099000917242314812) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 8707908129171172032550) (lf 3318163) (lf 3318163))) (node (node (lf 417827) (lf 981897981551394894) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 9298086850338686091310) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 1044909887320260616) (lf 16175177963) (lf 16175177963)) (node (lf 3211591) (lf 111063962566726) (lf 3211591) (lf 3211591))) (node (node (lf 24741897609229) (lf 7084333429808762830864) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777875) (lf 9298239996915272777818) (lf 1777875) (lf 1777875)) (node (lf 8389599349) (lf 8560036924712169029644) (lf 8389599349) (lf 8389599349)) (node (lf 3187075) (lf 9002983986652628320312) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9887652990688889487364) (lf 783718705078321192) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 66524816023593) (lf 8043555127638289121320) (lf 66524816023593) (lf 66524816023593)) (node (lf 70925010313305) (lf 14966734898) (lf 70925010313305) (lf 70925010313305)) (node (lf 1056891) (lf 1062950674377408548) (lf 1056891) (lf 1056891))) (node (node (lf 6107389979) (lf 878304194132918326) (lf 6107389979) (lf 6107389979)) (node (lf 1564847) (lf 8264979109117012951084) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 945864779774967878) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 8707709972986590625834) (lf 3473695) (lf 3473695))) (node (node (lf 127005875364007) (lf 1008926176385433690) (lf 127005875364007) (lf 127005875364007)) (node (lf 1810635) (lf 864791192066850870) (lf 1810635) (lf 1810635)) (node (lf 1957999) (lf 101164197019656) (lf 1957999) (lf 1957999)) (node (lf 3195219) (lf 134155183489116) (lf 3195219) (lf 3195219))) (node (node (lf 129754989961356) (lf 9298023783451228373008) (lf 129754989961356) (lf 129754989961356)) (node (lf 65426915254343) (lf 1004410478170505224) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577781975) (lf 6936804511016068513804) (lf 16577781975) (lf 16577781975)) (node (lf 107213926793251) (lf 8560262131081817030716) (lf 107213926793251) (lf 107213926793251))))) (node (node (node (node (lf 2483101701) (lf 927848735286345744) (lf 8117540278809540624454) (lf 2483101701)) (node (lf 133053122240674) (lf 783720896249823260) (lf 133053122240674) (lf 133053122240674)) (node (lf 8120967257) (lf 909804096918732812) (lf 8120967257) (lf 8120967257)) (node (lf 8389615707) (lf 9003001976861882023948) (lf 8389615707) (lf 8389615707))) (node (node (lf 7600842263877932630150) (lf 92367030345768) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138001260109979) (lf 7600896320263237877800) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 15570108479) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 1062964968028782628) (lf 1958111) (lf 1958111))) (node (node (lf 1564833) (lf 981886984287633466) (lf 1564833) (lf 1564833)) (node (lf 1630403) (lf 981879284820557868) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 1062972121699680338) (lf 1925227) (lf 1925227)) (node (lf 3457327) (lf 127555295051826) (lf 3457327) (lf 3457327))) (node (node (lf 128105521160359) (lf 774698303697944592) (lf 128105521160359) (lf 128105521160359)) (node (lf 13893198023) (lf 963875881427320896) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200723052) (lf 8117396129536604045320) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3228003) (lf 8560262125584258891826) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13355901063) (lf 94568939094044) (lf 13355901063) (lf 13355901063)) (node (lf 30239992635415) (lf 864791188308672540) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029609626) (lf 122609103093796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366109) (lf 945849385739436068) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838921751) (lf 981891932693938220) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860061) (lf 927833890268758056) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 860290895269298232) (lf 7315693637) (lf 7315693637)) (node (lf 17249050849) (lf 127554489745446) (lf 17249050849) (lf 17249050849))) (node (node (lf 4362346513) (lf 1008911880586788928) (lf 4362346513) (lf 4362346513)) (node (lf 5973270597) (lf 8855274920576303972398) (lf 5973270597) (lf 5973270597)) (node (lf 15772246187) (lf 7231754255613330292744) (lf 15772246187) (lf 15772246187)) (node (lf 3408193) (lf 120958896275516) (lf 3408193) (lf 3408193))) (node (node (lf 129205167038635) (lf 8855193839290336739344) (lf 129205167038635) (lf 129205167038635)) (node (lf 131956429406352) (lf 9298140911126400680014) (lf 131956429406352) (lf 131956429406352)) (node (lf 7718199347) (lf 8560280116893024223240) (lf 7718199347) (lf 7718199347)) (node (lf 3178869) (lf 7969885253729721565240) (lf 3178869) (lf 3178869)))) (node (node (node (lf 11476770955) (lf 119859854393372) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651826838) (lf 1080987063388209180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980386013) (lf 1099000915765919782) (lf 16980386013) (lf 16980386013)) (node (lf 141304224653501) (lf 846774590507466788) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1515657) (lf 963877534318641198) (lf 1515657) (lf 1515657)) (node (lf 1135012671898730668) (lf 7084333445201925619756) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7047274535) (lf 945863680263340100) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 108863060230186) (lf 3326221) (lf 3326221))) (node (node (lf 3020234789) (lf 1080977173353726030) (lf 3020234789) (lf 3020234789)) (node (lf 12175328513094792527882) (lf 8855419035764380090414) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726061) (lf 91268592222216) (lf 15906726061) (lf 15906726061)) (node (lf 3162443) (lf 129755660517446) (lf 3162443) (lf 3162443))) (node (node (lf 59926403964941) (lf 8855220860888101011472) (lf 59926403964941) (lf 59926403964941)) (node (lf 2007251) (lf 1135030259722158176) (lf 2007251) (lf 2007251)) (node (lf 16980549861) (lf 7305676342096147333132) (lf 16980549861) (lf 16980549861)) (node (lf 3416479) (lf 8707908139066776682552) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11611021453) (lf 837761900606865448) (lf 11611021453) (lf 11611021453)) (node (lf 12953526441) (lf 9297933724652820332584) (lf 12953526441) (lf 12953526441)) (node (lf 12987084341976450695200) (lf 12819333180) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007727) (lf 1044938474622779428) (lf 1007727) (lf 1007727))) (node (node (lf 119859250946186) (lf 981884785264377910) (lf 119859250946186) (lf 119859250946186)) (node (lf 96718788228421268288241696) (lf 7600923344060025405484) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129454243881) (lf 1062972120894373958) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195173) (lf 8560172049193664806954) (lf 3195173) (lf 3195173))) (node (node (lf 8486285992611741450374) (lf 119859854639194) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13624713357) (lf 8265123229802647207990) (lf 13624713357) (lf 13624713357)) (node (lf 7584210991) (lf 111059801817096) (lf 7584210991) (lf 7584210991)) (node (lf 3490135) (lf 6936804531906789441586) (lf 3490135) (lf 3490135))) (node (node (lf 11142328850567594852366) (lf 9298140877041540218896) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 65426781003799) (lf 945830694914506760) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440393817) (lf 8117396131735627300876) (lf 66528440393817) (lf 66528440393817)) (node (lf 131952334995523) (lf 9003002003250161090620) (lf 131952334995523) (lf 131952334995523)))))) (node (node (node (node (node (lf 155655) (lf 878294295977984016) (lf 8117477227315245695044) (lf 155655)) (node (lf 131403384938639) (lf 783718697226534940) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415303) (lf 1099000913752653832) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306077753) (lf 7305793435686459179020) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301739535) (lf 878307491728326696) (lf 5301739535) (lf 5301739535)) (node (lf 67623924949035) (lf 8264925063722461151272) (lf 67623924949035) (lf 67623924949035)) (node (lf 876645) (lf 13289119814) (lf 876645) (lf 876645)) (node (lf 2105591) (lf 972885277557686308) (lf 2105591) (lf 2105591))) (node (node (lf 10478164998020239958042) (lf 1080971125167358006) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 869299194305118368) (lf 9298023798844391161900) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66528037642281) (lf 972888576562495562) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162407) (lf 9002920928561263624234) (lf 3162407) (lf 3162407))) (node (node (lf 22542605918217) (lf 123156242038880) (lf 22542605918217) (lf 22542605918217)) (node (lf 1941725) (lf 1135007169977974838) (lf 1941725) (lf 1941725)) (node (lf 16175194287) (lf 129751499767816) (lf 16175194287) (lf 16175194287)) (node (lf 3244381) (lf 7969840214434912895026) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1105927) (lf 1008895936393117712) (lf 9003056051943247773766) (lf 1105927)) (node (lf 4094058533) (lf 981879282806915100) (lf 4094058533) (lf 4094058533)) (node (lf 1794139) (lf 1062972117002059788) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 828753594659684388) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731956877) (lf 819749701120606252) (lf 9731956877) (lf 9731956877)) (node (lf 9224227823600260169882) (lf 837761897721184296) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 15839518828) (lf 1925283) (lf 1925283)) (node (lf 8658067577) (lf 1044956066809085988) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826971) (lf 1080971125435793466) (lf 1826971) (lf 1826971)) (node (lf 1876165) (lf 1080958476622889004) (lf 1876165) (lf 1876165)) (node (lf 7449960523) (lf 1099000919121363032) (lf 7449960523) (lf 7449960523)) (node (lf 3359031) (lf 108863999754296) (lf 3359031) (lf 3359031))) (node (node (lf 127554691580040) (lf 79172890492944) (lf 127554691580040) (lf 127554691580040)) (node (lf 16040714383) (lf 1008911877701107776) (lf 16040714383) (lf 16040714383)) (node (lf 16175194345) (lf 7969840191345168711688) (lf 16175194345) (lf 16175194345)) (node (lf 3244397) (lf 7969840217733447778360) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9740061023700435124228) (lf 100066497314844) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101717107957927) (lf 981890277923356700) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 127550328922148) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 12616957988) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429642887) (lf 94568939716652) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311917) (lf 9298122875837170237480) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906709733) (lf 972882535221231672) (lf 15906709733) (lf 15906709733)) (node (lf 1157563658807279808) (lf 7453313359374526644262) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1843361) (lf 105561169854499) (lf 1843361) (lf 1843361)) (node (lf 7047012361) (lf 8043645202929371578414) (lf 7047012361) (lf 7047012361)) (node (lf 68727060930605) (lf 9127100424) (lf 68727060930605) (lf 68727060930605)) (node (lf 3547567) (lf 111063828348996) (lf 3547567) (lf 3547567))) (node (node (lf 6862972516324592599178) (lf 6862963493724590800912) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698602707) (lf 9298140915524447191126) (lf 14698602707) (lf 14698602707)) (node (lf 16577880243) (lf 828739301008506892) (lf 16577880243) (lf 16577880243)) (node (lf 3375481) (lf 7969903268128231079992) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13624369291) (lf 10939727900) (lf 13624369291) (lf 13624369291)) (node (lf 8120639543) (lf 138546787581980) (lf 8120639543) (lf 8120639543)) (node (lf 778327) (lf 909820589593149482) (lf 778327) (lf 778327)) (node (lf 139104127525053) (lf 882806686598234148) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14564139169) (lf 1008901980485607470) (lf 14564139169) (lf 14564139169)) (node (lf 532543) (lf 6863008545114027376684) (lf 532543) (lf 532543)) (node (lf 16577798375) (lf 990899676537126980) (lf 16577798375) (lf 16577798375)) (node (lf 3522833) (lf 134151828045866) (lf 3522833) (lf 3522833))) (node (node (lf 88859811120682653817520134) (lf 1008923975214694486) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893197963) (lf 9298167915131978907694) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091565) (lf 93467615510536) (lf 139104396091565) (lf 139104396091565)) (node (lf 3359055) (lf 127557442535506) (lf 3359055) (lf 3359055))) (node (node (lf 103915460059277) (lf 819734305072136208) (lf 103915460059277) (lf 103915460059277)) (node (lf 1810629) (lf 12818907144) (lf 1810629) (lf 1810629)) (node (lf 8121147447) (lf 108861046964236) (lf 8121147447) (lf 8121147447)) (node (lf 3383707) (lf 7969885255928744820796) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 819744752043212816) (lf 9002983993249698086980) (lf 1138823)) (node (lf 1071961176664227982) (lf 927833887449874460) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571222) (lf 1004396184787566604) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950943288) (lf 7969885229540465754124) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11745239183) (lf 981891932425502760) (lf 11745239183) (lf 11745239183)) (node (lf 103916399648923) (lf 7084369471799921393704) (lf 103916399648923) (lf 103916399648923)) (node (lf 106994141370981130044981282) (lf 14966997074) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056439) (lf 1098986069003108388) (lf 2056439) (lf 2056439))) (node (node (lf 221207) (lf 1135014320695902262) (lf 221207) (lf 221207)) (node (lf 1153027620231119008) (lf 9298086849239174463532) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 132506789388457) (lf 1062960569982378058) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457321) (lf 103366038880306) (lf 3457321) (lf 3457321))) (node (node (lf 57727112241161) (lf 131952335061104) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906611341) (lf 8265069188806141919290) (lf 15906611341) (lf 15906611341)) (node (lf 16040911023) (lf 7969795155348894924808) (lf 16040911023) (lf 16040911023)) (node (lf 3408225) (lf 7969876243231931924530) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9597689991) (lf 89619862323216) (lf 8560280160873489334360) (lf 9597689991)) (node (lf 7852236857) (lf 1135001672419213340) (lf 7852236857) (lf 7852236857)) (node (lf 104576584825608357357895706) (lf 778276) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 1062940778772611108) (lf 16846250203) (lf 16846250203))) (node (node (lf 10805715085) (lf 864785697394393132) (lf 10805715085) (lf 10805715085)) (node (lf 35738222026781) (lf 8265006128515753967656) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 1004410480989077554) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034801) (lf 6936741474914936373286) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564815) (lf 927847087293972544) (lf 1564815) (lf 1564815)) (node (lf 127008023109831) (lf 8264961095818015064110) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 630578717038575624) (lf 16846266603) (lf 16846266603)) (node (lf 3359035) (lf 120958627840056) (lf 3359035) (lf 3359035))) (node (node (lf 1400875) (lf 6715371526736136437776) (lf 1400875) (lf 1400875)) (node (lf 1974479) (lf 1135012667536113728) (lf 1974479) (lf 1974479)) (node (lf 17248952553) (lf 8560172030501967134728) (lf 17248952553) (lf 17248952553)) (node (lf 3375473) (lf 9002857885863061717048) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11342585993) (lf 105564055535644) (lf 11342585993) (lf 11342585993)) (node (lf 135802102669479) (lf 1135012667535654940) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305051) (lf 14966636582) (lf 15101305051) (lf 15101305051)) (node (lf 139105067245789) (lf 14093533220) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1777815) (lf 819750800632234030) (lf 1777815) (lf 1777815)) (node (lf 8389107741) (lf 9298140890235679752232) (lf 8389107741) (lf 8389107741)) (node (lf 15906676933) (lf 990895278490615868) (lf 15906676933) (lf 15906676933)) (node (lf 3260675) (lf 8560136018197622521894) (lf 3260675) (lf 3260675))) (node (node (lf 303139) (lf 1135014321366990912) (lf 303139) (lf 303139)) (node (lf 7047159817) (lf 9298023799943902789678) (lf 7047159817) (lf 7047159817)) (node (lf 13429788191944845590572) (lf 882780298319003656) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3293509) (lf 127556503011396) (lf 3293509) (lf 3293509))) (node (node (lf 8633913991695749628042) (lf 774698308798349328) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970954113218) (lf 8855446081551400173658) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9224480056519836713138) (lf 972854491231846412) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3473785) (lf 8707809059874974351416) (lf 3473785) (lf 3473785)))) (node (node (node (lf 15944059559947) (lf 774711505823563816) (lf 15944059559947) (lf 15944059559947)) (node (lf 4362543145) (lf 7084324435803647606824) (lf 4362543145) (lf 4362543145)) (node (lf 1827031) (lf 1062972119015325738) (lf 1827031) (lf 1827031)) (node (lf 9445872513899808129212) (lf 972878680487821348) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1946378259) (lf 107214061633582) (lf 1946378259) (lf 1946378259)) (node (lf 1581247) (lf 819749698234925100) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 1099000917779185732) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 7748434245155675324458) (lf 3490077) (lf 3490077))) (node (node (lf 127005875314855) (lf 117660831383638) (lf 127005875314855) (lf 127005875314855)) (node (lf 129206509461643) (lf 8043645207327418089526) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906676909) (lf 7453250292487068925960) (lf 15906676909) (lf 15906676909)) (node (lf 3490127) (lf 134154915053656) (lf 3490127) (lf 3490127))) (node (node (lf 129754989961386) (lf 8265006115321614434320) (lf 129754989961386) (lf 129754989961386)) (node (lf 1761367) (lf 1004403881100640264) (lf 1761367) (lf 1761367)) (node (lf 113038991888536552793096246) (lf 129751768203276) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (node (lf 3506559) (lf 9002902924058358759484) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597579) (lf 864780748316999696) (lf 9003056050843736145988) (lf 1597579)) (node (lf 133603213631667) (lf 1080956277062172700) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510288983) (lf 1004403881369075724) (lf 6510288983) (lf 6510288983)) (node (lf 113643749955257345633878072) (lf 8560262104693537964044) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 11745222791) (lf 1080971124227833896) (lf 11745222791) (lf 11745222791)) (node (lf 138001394393243) (lf 819747499211669544) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876163) (lf 14765514844) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 1062958370958917668) (lf 2023663) (lf 2023663))) (node (node (lf 1319067) (lf 927848738104918074) (lf 1319067) (lf 1319067)) (node (lf 614467) (lf 9298122878036193493036) (lf 614467) (lf 614467)) (node (lf 128108541542568) (lf 990907373118521426) (lf 128108541542568) (lf 128108541542568)) (node (lf 3326251) (lf 115460666966066) (lf 3326251) (lf 3326251))) (node (node (lf 57728185999369) (lf 138549404860536) (lf 57728185999369) (lf 57728185999369)) (node (lf 43435743043599) (lf 927847084408291392) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856946281) (lf 7231952413996934955016) (lf 62129856946281) (lf 62129856946281)) (node (lf 3514795) (lf 8117459203021131530290) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 92369915805724) (lf 9003074085033454960744) (lf 11208351879)) (node (lf 1387172460931514418) (lf 1080959575597105180) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 9224371956933029675210) (lf 108858027065380) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 882798990016725028) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 963864889196724268) (lf 1237015) (lf 1237015)) (node (lf 8389107771) (lf 7896134297435675148328) (lf 8389107771) (lf 8389107771)) (node (lf 7047258181) (lf 990889780932476978) (lf 7047258181) (lf 7047258181)) (node (lf 8657969217) (lf 103365233573926) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214830097) (lf 981890282822516800) (lf 2214830097) (lf 2214830097)) (node (lf 1035941177349128326) (lf 7084387489496965791790) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943787) (lf 6567671468958578475016) (lf 16040943787) (lf 16040943787)) (node (lf 3522875) (lf 107764756545596) (lf 3522875) (lf 3522875))) (node (node (lf 102816082665643) (lf 7895963147455695224848) (lf 102816082665643) (lf 102816082665643)) (node (lf 1974497) (lf 963883578008715342) (lf 1974497) (lf 1974497)) (node (lf 7852679251) (lf 9002902895471056437256) (lf 7852679251) (lf 7852679251)) (node (lf 3482023) (lf 8560172056890246201400) (lf 3482023) (lf 3482023)))) (node (node (node (lf 5033517067) (lf 117658683621404) (lf 5033517067) (lf 5033517067)) (node (lf 7010591510958326464662) (lf 1135024762163740700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353243) (lf 945847187588923430) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719085) (lf 15838576676) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1319049) (lf 864786796906020910) (lf 1319049) (lf 1319049)) (node (lf 139100906021037) (lf 1080956277599633448) (lf 139100906021037) (lf 139100906021037)) (node (lf 7449944167) (lf 1004411581708681284) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 101166478721066) (lf 3211529) (lf 3211529))) (node (node (lf 1368227) (lf 1008919577168183374) (lf 1368227) (lf 1368227)) (node (lf 50033081278475) (lf 8265105211006091182126) (lf 50033081278475) (lf 50033081278475)) (node (lf 132507057873069) (lf 1062924286098178056) (lf 132507057873069) (lf 132507057873069)) (node (lf 3227975) (lf 118760544075846) (lf 3227975) (lf 3227975))) (node (node (lf 59926403964965) (lf 7600842263873569800208) (lf 59926403964965) (lf 59926403964965)) (node (lf 1810643) (lf 1135026961187274842) (lf 1810643) (lf 1810643)) (node (lf 8121131109) (lf 93467883945996) (lf 8121131109) (lf 8121131109)) (node (lf 3219847) (lf 8560280143281303289912) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9887652997285959254020) (lf 783718698635870248) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 106115288719529) (lf 8264916056523206393896) (lf 106115288719529) (lf 106115288719529)) (node (lf 12987084341976450695256) (lf 12819300408) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1056887) (lf 1098979471933243428) (lf 1056887) (lf 1056887))) (node (node (lf 12550627467) (lf 864791194952532022) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 8855274919476792344620) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 1004418178912763974) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 9002857878166480322602) (lf 3490079) (lf 3490079))) (node (node (lf 127005338427527) (lf 1080983768276009050) (lf 127005338427527) (lf 127005338427527)) (node (lf 1941707) (lf 9298023804341949300790) (lf 1941707) (lf 1941707)) (node (lf 7584211051) (lf 103363220307976) (lf 7584211051) (lf 7584211051)) (node (lf 3227987) (lf 129757942218856) (lf 3227987) (lf 3227987))) (node (node (lf 1433647) (lf 8265105194513416765456) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 1004411577682149384) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 7231952416195958210572) (lf 16577781943) (lf 16577781943)) (node (lf 102265520676922) (lf 8707836083671761879100) (lf 102265520676922) (lf 102265520676922))))) (node (node (node (node (lf 4630585349) (lf 963859940119330832) (lf 8560262136579375169606) (lf 4630585349)) (node (lf 133053390676130) (lf 819749693805658140) (lf 133053390676130) (lf 133053390676130)) (node (lf 15101272279) (lf 1004413776973873164) (lf 15101272279) (lf 15101272279)) (node (lf 8389615675) (lf 8707908114877520871436) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187857) (lf 107213658980392) (lf 1187857) (lf 1187857)) (node (lf 7010609527555859234970) (lf 7896044225443127574568) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 15570821224) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 990910671452045348) (lf 1958079) (lf 1958079))) (node (node (lf 1826977) (lf 981891933633462330) (lf 1826977) (lf 1826977)) (node (lf 1663171) (lf 9298140892434703007788) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 1099000918718709842) (lf 7449976939) (lf 7449976939)) (node (lf 3506479) (lf 129754318340146) (lf 3506479) (lf 3506479))) (node (node (lf 128104447402121) (lf 783705503086903312) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040714443) (lf 8855419045659984740416) (lf 16040714443) (lf 16040714443)) (node (lf 1657395039200723048) (lf 8560117987306438590472) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3260771) (lf 9002983983354093436978) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13356032135) (lf 94562496643100) (lf 13356032135) (lf 13356032135)) (node (lf 65424633258007) (lf 1008906378532012060) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956382669815962) (lf 122609640030244) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366077) (lf 972870983906312228) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237127) (lf 1008900885470511148) (lf 1237127) (lf 1237127)) (node (lf 4362575917) (lf 9298086847040151207976) (lf 4362575917) (lf 4362575917)) (node (lf 7315693605) (lf 1004410481391730744) (lf 7315693605) (lf 7315693605)) (node (lf 17249050817) (lf 134151559610406) (lf 17249050817) (lf 17249050817))) (node (node (lf 6509830161) (lf 1008911876090257472) (lf 6509830161) (lf 6509830161)) (node (lf 7047012421) (lf 837765196256067630) (lf 7047012421) (lf 7047012421)) (node (lf 9224444023324234301610) (lf 7305541231908302716936) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440961) (lf 127555966140476) (lf 3440961) (lf 3440961))) (node (node (lf 129204227498123) (lf 756683910288834576) (lf 129204227498123) (lf 129204227498123)) (node (lf 1728595) (lf 1008919574282502222) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 8707908112678497615880) (lf 16577896691) (lf 16577896691)) (node (lf 3228021) (lf 8117459206319666413624) (lf 3228021) (lf 3228021)))) (node (node (node (lf 13624254603) (lf 123156241842204) (lf 13624254603) (lf 13624254603)) (node (lf 9076653868811560468630) (lf 123153356161052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2072797) (lf 12819185706) (lf 2072797) (lf 2072797)) (node (lf 141304224522429) (lf 972875381952888868) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1777801) (lf 981880387217866798) (lf 1777801) (lf 1777801)) (node (lf 138551351550138) (lf 7600842279266732589100) (lf 138551351550138) (lf 138551351550138)) (node (lf 7986798663) (lf 1004418178778546244) (lf 7986798663) (lf 7986798663)) (node (lf 3375377) (lf 118758665027626) (lf 3375377) (lf 3375377))) (node (node (lf 88255274378863047984037892) (lf 113262784872526) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175328519691862294538) (lf 981880384332185646) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104396091621) (lf 6789149491433807593480) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195211) (lf 134153707094086) (lf 3195211) (lf 3195211))) (node (node (lf 33538124849165) (lf 783705508053106704) (lf 33538124849165) (lf 33538124849165)) (node (lf 1810649) (lf 122610042732607) (lf 1810649) (lf 1810649)) (node (lf 138554908754148) (lf 97865930522636) (lf 138554908754148) (lf 138554908754148)) (node (lf 3441021) (lf 9003074058645175894072) (lf 3441021) (lf 3441021)))) (node (node (node (lf 94567664820362) (lf 878304193193394216) (lf 94567664820362) (lf 94567664820362)) (node (lf 105565532897448) (lf 6862972514117985091624) (lf 105565532897448) (lf 105565532897448)) (node (lf 12987084341976450662432) (lf 12617244732) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 974959) (lf 1062952873400696868) (lf 974959) (lf 974959))) (node (node (lf 33537319477261) (lf 981891933365026870) (lf 33537319477261) (lf 33537319477261)) (node (lf 11806492703664705601568) (lf 7896071249239915102252) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8121032807) (lf 1098987173548294214) (lf 8121032807) (lf 8121032807)) (node (lf 3227941) (lf 8707746001783609655338) (lf 3227941) (lf 3227941))) (node (node (lf 8486322021408760414342) (lf 1135026963804553306) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14832722061) (lf 981884782378696758) (lf 14832722061) (lf 14832722061)) (node (lf 7449731119) (lf 115457848393736) (lf 7449731119) (lf 7449731119)) (node (lf 3359067) (lf 8117396152626348228658) (lf 3359067) (lf 3359067))) (node (node (lf 11142328850567594819598) (lf 1008885489422041104) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 65426780905495) (lf 1004418174752014344) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393785) (lf 8560117989505461846028) (lf 66528440393785) (lf 66528440393785)) (node (lf 13087211555) (lf 9003056046445689634876) (lf 13087211555) (lf 13087211555)))))) (node (node (node (node (node (lf 155659) (lf 774708755769425936) (lf 8560199085085080240196) (lf 155659)) (node (lf 855780147877691534) (lf 819747494782369820) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804116164807) (lf 76972189581324) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528305946681) (lf 7969876222341210996748) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5301985295) (lf 927848736896958504) (lf 5301985295) (lf 5301985295)) (node (lf 94905178124558541550665754) (lf 8855220874082240544808) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 14966898758) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 990899676335603748) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280076) (lf 100066497855542) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231151800) (lf 8265069181109560524844) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584161833) (lf 1004421477716131914) (lf 7584161833) (lf 7584161833)) (node (lf 3211559) (lf 9002956957358282653738) (lf 3211559) (lf 3211559))) (node (node (lf 57727112241189) (lf 123158389522528) (lf 57727112241189) (lf 57727112241189)) (node (lf 1810573) (lf 864793391090106426) (lf 1810573) (lf 1810573)) (node (lf 16040943823) (lf 134149546344456) (lf 16040943823) (lf 16040943823)) (node (lf 3277149) (lf 8560136024794692288562) (lf 3277149) (lf 3277149)))) (node (node (node (lf 2617319431) (lf 1008913528579162128) (lf 8560262138778398425162) (lf 2617319431)) (node (lf 7852236851) (lf 1008900880973791260) (lf 7852236851) (lf 7852236851)) (node (lf 51133398278219) (lf 1099000914021089292) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 846767993437601828) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731956873) (lf 878301994438541356) (lf 9731956873) (lf 9731956873)) (node (lf 1548349) (lf 7600923341861002149928) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 16376127604) (lf 1990851) (lf 1990851)) (node (lf 8658067569) (lf 1098999263142838308) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237135) (lf 107214866939962) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 9298239971626505338924) (lf 1630279) (lf 1630279)) (node (lf 8255266891) (lf 1062970465587028060) (lf 8255266891) (lf 8255266891)) (node (lf 3424567) (lf 111063023042616) (lf 3424567) (lf 3424567))) (node (node (lf 1044936279962468488) (lf 1134986279256293392) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532717255) (lf 9298167925027583557696) (lf 131405532717255) (lf 131405532717255)) (node (lf 141303419347177) (lf 8560136001704948105224) (lf 141303419347177) (lf 141303419347177)) (node (lf 3260781) (lf 8117414170323392626744) (lf 3260781) (lf 3260781)))) (node (node (node (lf 9731907719) (lf 107214597963804) (lf 9731907719) (lf 9731907719)) (node (lf 101717107957911) (lf 1008911876090232860) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057693) (lf 129749620613156) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672121417788) (lf 13153894436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429905047) (lf 107213927415852) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311901) (lf 8265123222106065813544) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443580645) (lf 1004421476508172344) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 7969822193439333613606) (lf 3187075) (lf 3187075))) (node (node (lf 12953329809) (lf 105564055994432) (lf 12953329809) (lf 12953329809)) (node (lf 7047159877) (lf 8265006131814288850990) (lf 7047159877) (lf 7047159877)) (node (lf 110016824881924623630630956) (lf 801715503818375176) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3178821) (lf 115461874925636) (lf 3178821) (lf 3178821))) (node (node (lf 8633913991695816810658) (lf 7084324422609508073488) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16309215443) (lf 8855446079352376918102) (lf 16309215443) (lf 16309215443)) (node (lf 16846315731) (lf 846753699786424332) (lf 16846315731) (lf 16846315731)) (node (lf 3408249) (lf 8560199078488010473528) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13624500363) (lf 13087211548) (lf 13624500363) (lf 13624500363)) (node (lf 35737953558569) (lf 6420241649148895789096) (lf 35737953558569) (lf 35737953558569)) (node (lf 778319) (lf 1004421475568648234) (lf 778319) (lf 778319)) (node (lf 9445872513900345131228) (lf 891813885987192868) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14564139145) (lf 1008913530592428078) (lf 14564139145) (lf 14564139145)) (node (lf 516155) (lf 7084369473998944649260) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 1044942872669577284) (lf 15638257863) (lf 15638257863)) (node (lf 3375389) (lf 6789203553321033809962) (lf 3375389) (lf 3375389))) (node (node (lf 100617059377319) (lf 1008923977362178134) (lf 100617059377319) (lf 100617059377319)) (node (lf 15772377291) (lf 1080959576134516782) (lf 15772377291) (lf 15772377291)) (node (lf 16175177901) (lf 6936741458422261956616) (lf 16175177901) (lf 16175177901)) (node (lf 3408207) (lf 120960775323736) (lf 3408207) (lf 3408207))) (node (node (lf 130304812884139) (lf 7600923328666862616592) (lf 130304812884139) (lf 130304812884139)) (node (lf 2007261) (lf 9127583752) (lf 2007261) (lf 2007261)) (node (lf 7986896951) (lf 118756651761676) (lf 7986896951) (lf 7986896951)) (node (lf 3408255) (lf 8117459208518689669180) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335431) (lf 878301992559493136) (lf 8560280149878373056580) (lf 1335431)) (node (lf 8781505959233624260750) (lf 963862685005709340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061472918) (lf 12818939916) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950812216) (lf 8560181039900245147660) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892722831) (lf 1008898686447255592) (lf 13892722831) (lf 13892722831)) (node (lf 138001394393267) (lf 7896026211044618059816) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892581) (lf 14497079384) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 972886377069330468) (lf 2056431) (lf 2056431))) (node (node (lf 221199) (lf 864793393975787578) (lf 221199) (lf 221199)) (node (lf 1597507) (lf 8265105209906579554348) (lf 1597507) (lf 1597507)) (node (lf 131957033582820) (lf 1062972121162809418) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162411) (lf 107764085456946) (lf 3162411) (lf 3162411))) (node (node (lf 31338833158153) (lf 131954482544752) (lf 31338833158153) (lf 31338833158153)) (node (lf 1062970471896088716) (lf 8265105217603160948794) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040714415) (lf 8560090965708674318344) (lf 16040714415) (lf 16040714415)) (node (lf 3440993) (lf 8117450195821876772914) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10134560903) (lf 107212048367632) (lf 9003002018643323879512) (lf 10134560903)) (node (lf 7852204069) (lf 837765192095219740) (lf 7852204069) (lf 7852204069)) (node (lf 121510733373595) (lf 1826852) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250171) (lf 1098969576328445988) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805715081) (lf 878307491996762156) (lf 10805715081) (lf 10805715081)) (node (lf 68723839311931) (lf 8855301938875533361192) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 1004411580500721714) (lf 1876069) (lf 1876069)) (node (lf 8658034785) (lf 8560054953404329705510) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826959) (lf 927848738507571264) (lf 1826959) (lf 1826959)) (node (lf 118211393151111) (lf 8855256906177794457646) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726091) (lf 6124949611188743929864) (lf 15906726091) (lf 15906726091)) (node (lf 3391803) (lf 127555697705016) (lf 3391803) (lf 3391803))) (node (node (lf 32438747504683) (lf 6862945479326081286160) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695889) (lf 8043744299713359953998) (lf 1695889) (lf 1695889)) (node (lf 1153054011731837160) (lf 9002893888271801679880) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3408241) (lf 7305793459875714990136) (lf 3408241) (lf 3408241)))) (node (node (node (lf 92368641532038) (lf 107215269134364) (lf 92368641532038) (lf 92368641532038)) (node (lf 100617327796375) (lf 963883575726948380) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218715) (lf 1004400584578973734) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245757) (lf 14496235556) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12416376969) (lf 878301994572759086) (lf 12416376969) (lf 12416376969)) (node (lf 68723570745373) (lf 8855446054063609479208) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443547845) (lf 1062952873400983612) (lf 16443547845) (lf 16443547845)) (node (lf 3285391) (lf 9002857875967457067046) (lf 3285391) (lf 3285391))) (node (node (lf 319523) (lf 963883583041880142) (lf 319523) (lf 319523)) (node (lf 1477237857080344584) (lf 8855364992568851546158) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 13429788193594314358828) (lf 891787497707962376) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3342661) (lf 129755526299716) (lf 3342661) (lf 3342661))) (node (node (lf 1417261) (lf 9297933711458680799248) (lf 1417261) (lf 1417261)) (node (lf 14564352197) (lf 1008926171352268890) (lf 14564352197) (lf 14564352197)) (node (lf 2007157) (lf 990868890009763852) (lf 2007157) (lf 2007157)) (node (lf 3506553) (lf 8117540271112959230008) (lf 3506553) (lf 3506553)))) (node (node (node (lf 15944059559941) (lf 878296496611885096) (lf 15944059559941) (lf 15944059559941)) (node (lf 8120705081) (lf 7600833269868454576168) (lf 8120705081) (lf 8120705081)) (node (lf 1827023) (lf 1099000916034355242) (lf 1827023) (lf 1827023)) (node (lf 9335178535360133824700) (lf 990893079265738788) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3959660571) (lf 1135002774548742190) (lf 3959660571) (lf 3959660571)) (node (lf 1564859) (lf 9297978762848117375020) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 909835982755938374) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 8117369126630537445418) (lf 3522845) (lf 3522845))) (node (node (lf 127004935774343) (lf 1135024766928781398) (lf 127004935774343) (lf 127004935774343)) (node (lf 8634058124478159274122) (lf 8265006136212335362102) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484269) (lf 8560054936911655288840) (lf 16980484269) (lf 16980484269)) (node (lf 3539279) (lf 127558113624156) (lf 3539279) (lf 3539279))) (node (node (lf 129753983303820) (lf 8855301925681393827856) (lf 129753983303820) (lf 129753983303820)) (node (lf 48934106587207) (lf 860290892048072712) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 134149814779916) (lf 16577880279) (lf 16577880279)) (node (lf 3539327) (lf 7969903270327254335548) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 106663500660870) (lf 878307490117713936) (lf 9003074065242245660740) (lf 106663500660870)) (node (lf 102266796662946) (lf 92367030124572) (lf 102266796662946) (lf 102266796662946)) (node (lf 66526963769431) (lf 882782499154460684) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 8707836057283482812428) (lf 2056315) (lf 2056315))) (node (node (lf 13892706439) (lf 92367030124579) (lf 13892706439) (lf 13892706439)) (node (lf 102816351084699) (lf 9297978760649094119464) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 14764728412) (lf 1876131) (lf 1876131)) (node (lf 2023647) (lf 972888576092618788) (lf 2023647) (lf 2023647))) (node (node (lf 1319063) (lf 963872585778118714) (lf 1319063) (lf 1319063)) (node (lf 680003) (lf 8265123224305089069100) (lf 680003) (lf 680003)) (node (lf 131957033582760) (lf 1044950569250971730) (lf 131957033582760) (lf 131957033582760)) (node (lf 3359023) (lf 118759201898546) (lf 3359023) (lf 3359023))) (node (node (lf 10920940896786378440712) (lf 138551552344184) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12322920488879339945998) (lf 8265105220901695832128) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577380161132323242088) (lf 7305739390291907379208) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3539297) (lf 8560181060790966075442) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355835527) (lf 107213658325020) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 95665565057052) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 122608834625572) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084829) (lf 891806189405683748) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3691175955) (lf 963877534184423468) (lf 3691175955) (lf 3691175955)) (node (lf 33539064438813) (lf 8043708250025619996712) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047258149) (lf 1062972119552196658) (lf 7047258149) (lf 7047258149)) (node (lf 8657838145) (lf 107763280150566) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346525) (lf 981891934036115520) (lf 4362346525) (lf 4362346525)) (node (lf 1035945575395639430) (lf 7600896323561772761134) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250187) (lf 6789032397843495747592) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 108864268189756) (lf 3350935) (lf 3350935))) (node (node (lf 96218878664843) (lf 8043537100045640073232) (lf 96218878664843) (lf 96218878664843)) (node (lf 1843345) (lf 9298122896727891165262) (lf 1843345) (lf 1843345)) (node (lf 7852679219) (lf 8560262102494514708488) (lf 7852679219) (lf 7852679219)) (node (lf 3506545) (lf 8707746009480191049784) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9597722763) (lf 117660831105052) (lf 9597722763) (lf 9597722763)) (node (lf 9076653869361651925158) (lf 1080983764853276700) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843421) (lf 972868785353195558) (lf 1843421) (lf 1843421)) (node (lf 141304224719069) (lf 16375513124) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1515681) (lf 878307492130979886) (lf 1515681) (lf 1515681)) (node (lf 139101174472877) (lf 9298239969427482083368) (lf 139101174472877) (lf 139101174472877)) (node (lf 7986815079) (lf 909834883244310596) (lf 7986815079) (lf 7986815079)) (node (lf 3244301) (lf 103365502009386) (lf 3244301) (lf 3244301))) (node (node (lf 1400995) (lf 1008919579315667022) (lf 1400995) (lf 1400995)) (node (lf 12175328519692063694914) (lf 8855401021365870575662) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484331) (lf 1098953083654012936) (lf 16980484331) (lf 16980484331)) (node (lf 3424585) (lf 120959567364166) (lf 3424585) (lf 3424585))) (node (node (lf 33538124898317) (lf 7895990169053459496976) (lf 33538124898317) (lf 33538124898317)) (node (lf 16443400389) (lf 1080987063925211232) (lf 16443400389) (lf 16443400389)) (node (lf 13724936103172250681444) (lf 6936741460621285212172) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3375485) (lf 8707854095871248138296) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9731940491) (lf 819747502097350696) (lf 9731940491) (lf 9731940491)) (node (lf 12953526455) (lf 8855211866882985787432) (lf 12953526455) (lf 12953526455)) (node (lf 12986944728738600517664) (lf 12348809272) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1056879) (lf 972880879511109668) (lf 1056879) (lf 1056879))) (node (node (lf 14698111115) (lf 878307492667850806) (lf 14698111115) (lf 14698111115)) (node (lf 11806208975238779568160) (lf 837764096744439852) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66528037642343) (lf 972886383981690950) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522847) (lf 7305793452179133595690) (lf 3522847) (lf 3522847))) (node (node (lf 6715398561535624495238) (lf 1080983770423492698) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663117) (lf 8265069186607118663734) (lf 1663117) (lf 1663117)) (node (lf 7584211047) (lf 107761266884616) (lf 7584211047) (lf 7584211047)) (node (lf 3277139) (lf 134155988795496) (lf 3277139) (lf 3277139))) (node (node (lf 25841409253391) (lf 8265123208911926280208) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426781003847) (lf 909801897895477256) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577650871) (lf 7305739392490930634764) (lf 16577650871) (lf 16577650871)) (node (lf 105564055560256) (lf 9002983988851651575868) (lf 105564055560256) (lf 105564055560256))))) (node (node (node (node (lf 2483134469) (lf 963877532305375248) (lf 9002983994349209714758) (lf 2483134469)) (node (lf 4094107699) (lf 837764092583575580) (lf 4094107699) (lf 4094107699)) (node (lf 1777879) (lf 1004418175020449804) (lf 1777879) (lf 1777879)) (node (lf 8255135803) (lf 9003056020057410568204) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971784716) (lf 1134999476013858856) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9224227824150620029098) (lf 8043618178033072422952) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 15571083368) (lf 1892515) (lf 1892515)) (node (lf 1827007) (lf 1044953867785797668) (lf 1827007) (lf 1827007))) (node (node (lf 1269911) (lf 1008908582051905594) (lf 1269911) (lf 1269911)) (node (lf 1728707) (lf 8855446056262632734764) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 1044953867785855064) (lf 8255283307) (lf 8255283307)) (node (lf 3522863) (lf 134152364916786) (lf 3522863) (lf 3522863))) (node (node (lf 128105521160329) (lf 864770297587531792) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893197967) (lf 981890279936835648) (lf 13893197967) (lf 13893197967)) (node (lf 1657395039200706664) (lf 8707691939896383438856) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3309923) (lf 8560280139982768406578) (lf 3309923) (lf 3309923)))) (node (node (node (lf 7305658333200028598407) (lf 107213926793244) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 65424633159703) (lf 100063611633692) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810525) (lf 118753631862820) (lf 1810525) (lf 1810525)) (node (lf 68727329235005) (lf 990885382684229668) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1499287) (lf 1008913530458210348) (lf 1499287) (lf 1499287)) (node (lf 4362575901) (lf 8265105207707556298792) (lf 4362575901) (lf 4362575901)) (node (lf 7852564549) (lf 1004411580903374904) (lf 7852564549) (lf 7852564549)) (node (lf 17248952545) (lf 6936777503711955402790) (lf 17248952545) (lf 17248952545))) (node (node (lf 6510092321) (lf 1008913531800387648) (lf 6510092321) (lf 6510092321)) (node (lf 4765294601) (lf 9297996778346138517550) (lf 4765294601) (lf 4765294601)) (node (lf 1941613) (lf 8559919828922833928200) (lf 1941613) (lf 1941613)) (node (lf 3473729) (lf 129754989428796) (lf 3473729) (lf 3473729))) (node (node (lf 102816082649227) (lf 9297915697060171284496) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668972421186) (lf 9298167932724164952142) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846332147) (lf 9003056017858387312648) (lf 16846332147) (lf 16846332147)) (node (lf 3277173) (lf 8560181064089500958776) (lf 3277173) (lf 3277173)))) (node (node (node (lf 11476787339) (lf 123158389325852) (lf 11476787339) (lf 11476787339)) (node (lf 1515577) (lf 1135030259721961500) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 1004400584847409194) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 1044932977064558628) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1777849) (lf 981891932828155950) (lf 1777849) (lf 1777849)) (node (lf 1135012671898730668) (lf 8264925065921484406828) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7986798631) (lf 972885278027612228) (lf 7986798631) (lf 7986798631)) (node (lf 3408145) (lf 120957688315946) (lf 3408145) (lf 3408145))) (node (node (lf 1368103) (lf 1135020366734786638) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 9298140893534214635566) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177957) (lf 6936723444023752441864) (lf 16175177957) (lf 16175177957)) (node (lf 3244363) (lf 118760812511306) (lf 3244363) (lf 3244363))) (node (node (lf 59927477723173) (lf 9297942718657935556624) (lf 59927477723173) (lf 59927477723173)) (node (lf 16443449541) (lf 105012487553032) (lf 16443449541) (lf 16443449541)) (node (lf 2023543) (lf 101164465455116) (lf 2023543) (lf 2023543)) (node (lf 3506557) (lf 7305793462074738245692) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1140973579) (lf 864783491727163427) (lf 1140973579) (lf 1140973579)) (node (lf 1531963) (lf 7084333443002902364200) (lf 1531963) (lf 1531963)) (node (lf 15101305049) (lf 13154902084) (lf 15101305049) (lf 15101305049)) (node (lf 909407) (lf 1098981670956531748) (lf 909407) (lf 909407))) (node (node (lf 51131384569869) (lf 1008906383028650038) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705568800) (lf 8265006130714777223212) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584161893) (lf 1099000917913403462) (lf 7584161893) (lf 7584161893)) (node (lf 3260709) (lf 8560181056392919564330) (lf 3260709) (lf 3260709))) (node (node (lf 8486322024707295297670) (lf 1135026965952036954) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1810629) (lf 1008906380142968886) (lf 1810629) (lf 1810629)) (node (lf 16175194347) (lf 118756383326216) (lf 16175194347) (lf 16175194347)) (node (lf 3391835) (lf 8707691962986127622194) (lf 3391835) (lf 3391835))) (node (node (lf 96218744414351) (lf 9298167898639304491024) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215052822) (lf 972852292678778888) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 70926621122649) (lf 9002839847275296391180) (lf 70926621122649) (lf 70926621122649)) (node (lf 89619861569552) (lf 7969885260326791331908) (lf 89619861569552) (lf 89619861569552)))))))
set_option maxRecDepth 524288 in
private def p30203 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x448609f9120a22f0bbc88b507588d641d2879c2ed21e50c360a4830ca1f7055487d50e188da4382880c157220143d617790f4a02f132480b5135827a432a856c6b72159437629490dc879b172c1e6507d82b241f2854c2e7215141de179907684130bcc104420f85e6083a1d4c46f075107160ab81c48393055c0e441c782ae071a21ac46b08690dbe18e836e84af0bc412b425b85e2096a12ec2f104b90a9617782a4853f0bbc14f429d85de0a720bec15502f905e60aa817882ff05540bf41cb82ae072a825c05f2095085e0ac82168437056410d50ff863e0f320bbc15502ed0cde18d8336882311b4208440f88da103a206c46d08190956178825484b30bc412c421982b2086210ec159043907360ab81cc866b0c6c19a433186360cc2199c31b066510262368408881711b4205430785da0c1a184c2ed06110c161768304890711a4241443d88d610f221cc46b087110de2358436887711ac21d433986360ce2873c15721cd12ae25590fea0f711b483d50a182b24282843c2f1210d152e0aa854aa267131c2ee420b82ee05f4276820aa263395c31d8e50a25f126c2ee470b8f961c2a3bdc7950ef51c9e3e58726a25b16142d7512b82860c2a894c035224a05ea893c0f720e90816350820502610ce601e84f30671449604a8091002d448e24e801102f5448623086b708f1447e07b8089026144762628514a23704e488cc797020a1bbe3a286eea20704fc88151178c4e0a7a23ec46108f944562748514a22716042bf84aca2230bc405f8254a21f182c886c78f0f931f2c3e4510b89d21442884c6850d1a199a883c6b90aca19a2882c46d0e2243ec2f9840ea207118435b8479215e0bf2880c31d0a7612b287fc49d002205f2150c2ef054106c62918051091a06c43d087158e6e1c5287ed0f921f700c40be50f989e213b435050f783c6370a87ac6270541429635c90a4a1e71af418450f1828203a2877c0bf04b543b618d84e7066941a60aa84e902f11c5e8348716a1d7020c0fe42a385de0a8a874c2ef0c4e0a8a873c53b00ce072a872c6a50ba61912106c2f3041907666ea8de103b237b2871c2090b1b16342c484aca017054402881b29fff438c80583451ffd1c3e0ed870ea1c70d2c19f901c861b1b0c18650e181821032832c3150a52419486e50df8042436a86ec15100aa06ca86dc4bb06451c3e25d852306220544028802103661c3c191474d8f121d3286cc115023e03a286bc4cb0cc21772828c499093618ca388c4f320a11b8635e866c816f04f435984610af60bac041827f0f161e443f287b50de21c5c3f186e10f66434c0fe809f0142166c2ce81ad09b6009c02880190a4612c40d987130e221e243e086d10f361c24005848d02ca02dc2f381130d0203ac30b82a2a1ab1b0c0a4830aa1a715ec175808303f51ebe3ec87db0f5d434635e830aa19f15ec2a2859aa19b1aac17d50cb88c21acc23d50c9828e0c2a80bc4c51d153a3674684c1097a405a746ce8b09723a3275bce47030a3ada120c2e9048142b617290aca18f0c6c01b8099067143163f287168207118423d810321871e34860c7db0dd142fe0a190bd818203a285dc59d20d21d92310c6230c4212b285cc5330b2105ee0aa817aa0a3055482850b785da0c3285ac0f1085942ce2bd859ca16315ec0b081fca15f1d043c9c7950f2542b609f82fea15702fc0a1827701d142a630f80f3050d429e177862f214b15fc35050a388d60bbc31886a0a143172c10d509f811a051c05847a3891a1e8c2a647d580c6127c24e80168dab1bec3ea86d4a13b02ac027509b8c4e1a8284cc6b90ccd425e24290958f4a1bf2849c1931f11424631d854c8f471e8c3e98798a11f14842a4508d852204c2845c54d210b1d243d2c7c10f4902a6054807c8e1f42143875089870e37e2843c5f7018e0962840c05921011d6e3ad90858fa61d1a841c75b0fa61be20aec02102a2074c261815ca103015c83fc0d5019204c283ec5c90c62087283dc5f7018e103283cc119022e083434a825aa0ef161410650758c4a10e22a7c05b00f9152e274819b049600e40be44858a9e12142a5507381ae41c60658130a0df14842a6506d85e6082a338c46f0b1e0ea2337c66f0d0619c2822c1592089418e831870ea0d71a042ce87e320d31f943d647518fa61d6a363c6c70ea13be63e9870e8eef030409847538a46148477c46cf8d9e1dda364c6c90ea5419e3af87c10ee941961ad86d30e25418e3e987a28ec71a9c2ce47078faa1c1a103c2f3040d1b4e36987628e0b1f4c38250618f821c4282fc0a320bb1e4482dc7b50dc141660628016a0af030c00b5055817a005a185c2ed0615414e04180a0a0a300f40be4a958e5a1f943eb42fd85ca0bf2546ca8d04de09841368a94951b2a345b9826315612a3613282711519413e6ea81e11dc541366e18e5503b638c2825c15503fe0712824c1e11bdd41162e0821aa0833f641188e6e9b630cf41a583471b613e260a6815c9cc3055424d821502fd396e73090411cb639fc1108f889cc34114116821f04563982821d043045a08ac72b4e5b844608bc72d50479c8a08a47865041a0824116822822704623962822ce75044a3e02821ce4304623cca820ce631ef608a47d6503f8d161a2481ec035007204c281dc1e303b2375281cc1d903be38c281bc13f05f5) (ReplayFast.packedGroup 6 0x832920c31f063a10da91fc099041948a60d790d324520a2291ec5eb048148ee1b4923981ee10ea91ad235246f415407452358096005a877c6a7026a151403890eea38b47143b45233817617ac87b5231883e103a90fc275216e1a14343921ea45f1bbc083522d88a245f2915c6ed0e6548a63978718a44f11348a5522588ae452a85ac5450d5244d489d87910cf642d2374c4470dd1488e0db906ca44345f41dd521d82ce082410386952439487e0b3820d243b049c12d521b878a41ea90cc4f3007a0cda8ebc2d123ad485e0da914f8132453a90ac4710775484e0178016a42344e423c51838c4a460a1f8c73701e2186c08983f10855483e09f9168a33b07240e2853b233948363bf878ca4170bf408392098dda1d02903c085013d48162bc808521dd480e360912aa403046418551ff8d8243228e9c0ef0576474a8fec047002d43460a390d0a3f7093c10d51f9a0b61bca8fbc77f0ecd47d63d6859aa3e7141c02190eaa3cf15ec041878b0f22431482d87b321a6479c04f51f18d0a1a3433651ef8bde1a821cbc57d072d47b62e286a0a3d71b0418551e98afa07ea8f3c1db0b3547963a0879308f918be31782a2a3c70b1c35582fca3c31d5c1a851df8106027a8eec44723b71aa423d51d98d7a44aa8ebd12b036a1a0c34382a3024246828eac7910f66416c3c590c5010615ec85987c1031a02828cbc2c7232d474e30e8288a3a314c40e3477788da1dda8e7c6ab239b0bf432391cb8f7e1cea3acc7590f2147260d78288a38f1e7c8e2c77907fd470e21090bca2b7456c2cd513b8d6644ec89a51bf80e246fa2c4c207041a16240e5518d8c4a46328e0d05d08f946fe04181af013e434c8ded0c50db946ee0a28482a373021c1cc51b7888e46c28cbc137232d46d636087e0a36718c421e47e182861f828bcc4470a8a1aa409c917908f503b60768104a36304e4038913522da1e44087905b013d15862b084aca35f01348d6c141016146ae05f8258a2cb15e48b251a9810a0e641a2859ca34f1b0c0a487e0a34b020c8d1c2fd22ea027a8cfc57b233d46860da906ca33f45ec3dc859aa33b03e421d47e184f642da377c6ef0fc1466e08386eb013d46662ec8666a32f111c8b45195806205ea8c9d13b08f54646274817aa31f45d417e518d878a10d28c5c579072d462602180a0a30f03c422291858c3610b28c1c3610875460684a854ca2db04e48b6517f86ca01a28bec3610cef03e4318843a8b3f1a5420745998b3e19dc2cc517b826e45da8bcc78d0f221efc3d986470cf6166a8bbc6b505f945d63718740a2e7023483651718d6e0bf28b7c5690bb6199a8b6d13522d7430c08351698d6e0bf48b3d0af08f545960428396a2c7021488f5161898e14528afc7b30b3945762bc832907311ee63a187b8a2b7455423e5159805e013a8abc47b22ab1e4c3db51538eca1b728a8c58520d9453e2c7906ca29b05148a55145884605148a2514b8846120a8a4c57d03f9451e26484e70a29451622b8482a1d70284875859c8dd7416c37551438d9e1d2a8a0c2d1043944fe30d842a8f5f1ebc323513d824e03a289dc64722731efc3c65129a26a447e82e80a08e2b0634729430d85da0c3237bc7150ded00be016802f0261441600586f4a1fb050c85b505fa0be44d287bc1130f4143be04f859b21d71b943dc50e3810a028286dce47097e395a867c6a9088e11e2866cdeb1eea076c77050b58f66166a852c5850411424614487358e6a1e5a83cc5cb0439419632284b90c8d02de17780b6840b0bcc10241b182a206c2105c155041540de17890ee8fdf0bcc87147ed82aa43f2081c13902051fae0aa91288fd3055488247e78d4e433a3f2c4b921211f6e235911e8fb3188c85247d380aa41923e5c1df21ed1f0617590ea8f6b0b9486647958622436a3c4c46321691e0608d907885ff0b9417f41fb85d607ea0d9c15103650d7e18a835e8e8b04ec829447b88c211ea121c2e9048505960a7816482c7053c0b141fd85d607f21adc31506b50efe172903685f70b9417d42f985ca0be217bc2e505ed0c8e188832286570c4c1954317862e0efa1e0c317078110b6231842c872f119c1cb46f18e8a1bc23a1c7450e851cd63a287348e3f1d1438f46e58e8a1b92089c79502251bb63ca86ec8edb1e543b647378f2a1e02371c7950dc51c0e39b87028db71cdc36d400b8f12002a36cc7890db11ece3da87b28ed71ed43b547598f6a1d6238dc7b50e351c363da870c8ef31f2c3bc47578f961d5a3dfc7db0fb11dfe3ed877e8e5f1f6c39747238fb61c8a3cec7e50f391b463f286d08efb1f943be47658fca1d92396c7e50e591c963f287248f571eac3df47878f561e1a3c2c7c10f091d7e3e0875e8daf1f0436b47998fa61e623b8c7d30ee11a063f586808fc71fbc34047c38fce1a023d0c7ed0d011e7e3f486808f3b1f8c34045ed8f8617b2246c79d09191e6e3cd848c8f331e6424646f78f42123237ac79f0919044e37a81128de71bcc08946f18dee044a368c6f10225002e368800a8d9b1b3400546cb8d96002a374c13908c211ec3c687db0dd203bc082513787360dba143c2e7050d0a2617382888857118c21543ff88ca0ffa1ccc46707310d6618a835886bb0c541ae4357862a0d5a1e1c317078511e6230847888eb118423a447788c211da893c46b224d)) (q (ReplayFast.packedGroup 6 0x135c26c86370c7202e48e340b3862a16ec05986cc879b32649ad8c9f08da11bc9af8cd919da3384301936526ce0f342138cdd06824d8466a849b06610f36629812b08da1a5c235897b07d60f34656825d01b62df411c8cbca6cf3384236846f06720d0466a5365993e33841a68bf2a6bf4d6c9af8c9ea6c711b42378c59067233e29afd35f068e34929b0c46d08d643fa9afc3eb08da11ac18f83cd26be08a41a38cb2a6bf0d1c620535d8a6215c22ddc4270b754d6e64f83e907c6320c1a38c928d9b1b3c36646cb8d961d7c98d5359a21a184a9abc75b0f29000629087750d9e1d7c3a5835d00021e529aac521084e0d5a9a9c46d08de4cb23f2c1db0fc94d4625090fea69f09fc16e534d88d611bc9a5c0670a760dba87bc5c104390fde1fc83f7072a0e4c87b5349801a01f29a3c46d08d64cba9a2c46d08d611bc1988333093200341b7534385160b629a0c02319ed47a604391e8a67f158c1dd4b97a16e2e5a99ec139266611ea99dc5630b5d2946236846b0882111c52853398d6a15e409d9337a2be0bfa99ac6b3226a4cce8aa859ca533187c94c924ea663042c23e515fa2be1cfa8e5d1cb0c894cbe18f83cca65b00cc19946498d521922151c63101f20a8a8e6c6ab0c364732995c52125cf12ec973532982aa068a993d10d0c1d426e35c909aa64b09e412d532389d24c52990c28b21cd4c7e1228216a63b189421a40d381ca034c098531b80a64c66290835aa62f148c0ed900aa62b09140be53138c4e19a292ec4db24b94c46122821aa50317dc9404707837203d414e46fb8e0e1bea987c02309860c8a905c137241516ee05985bb07854c3697487a0a617148c2a6530985fe4c163a187d0a5ff1ac417f52f18a461522973c323210a152267bccf71f114b6e26292fea4ef0bbc17992f499ef4b6c3804c8583c23e223f2c5230fc9312e029842706b9302e84a8548871732141c1838b19ee30ac625818103264b9a1c5ccf707164c2461584b71f121be438086fd0ea21b643d28c0b071632149848c2b19ee12dc607837106fe322464a906f0a4249da605cca1070232121c5cc85064230ac62592f10716302a978cc4b039e4b8c61581d318b932166428c7ea5cf4b1c5f24c8599ee312c973833d1909302e62581cf25c630ac60581d526090e2e1c5837b25e24c12984cc2b003e008c607838318fd4c1e029835a99ef33dc64e53059896073c9718c7f194231741c581d3181d33de67b8c2b05e2312c1799069033608bc63a5303833a03a267ec129023603a267bc2f118960bcc834819b0252046c0ce92d118fe312c17882f320d206745f28c4b25ce0cfc1a48cf707c633f2980c3e301d14bfe2d4850ea5fb14a437b90dc83673be40d952e385de0bc417981c725c6071238bd2c30e2e1f0297dc4a10bb94be697b822918e14bde17782f1042d4bd602d81cca5e7014403952f18d260bbc34e82f105e6073c97884990a7a05fc00681c4a5e30bbc17981cf03aa071c62e52ef8a76019c0e652ed8a461e62975c52906b51b5636a8f88a5d3119c0438112a5cf0bc417992e589e600f40bf52e389324b86006817ea4ef014c93b8074a5bf482408252d980a64b6296ec033066d4b6e3a68322a5b31c0436c8074a5af0bbc17892d58b9608622a3c7a50a8d1bce38d86f2a5970bbc17992caa5a70bbc17991d0a5a30f8407452cf80a201d2966c6d70df94b2e02d81c4a593139c19b505da0ba4a7a963c2f105e64b160188176a58715ec2cd52c185821ed295fc2e70c3a1e7295ec6b5234704ec8d152bb82ae055410451ed8b9247b295cc61d0c8d488e00b912524454ade2ec85db0b194ad60a280c109061a1420752b38bc610643054397810e0e5a958c6850d2a16ba922c4410c361aa409c91dd059a4912957c14306094ab607c86310871491e3549246a55702240458016a2eb45d417f52a981de187414352a788b61aec2b792a585aa19b2951c5f504b94a86354844108f540fe343903f0419481e09e9206a53f04f423e529d8bd602ec121529b888e041a94cc72f0f854a5e7ac833f1e994a560c78e52a52744e432452919ae63cbc0c98e42a51f1e3c3c887c90f66184c33e8596a51b016c0ab8016a2d704e4078844322d611e28fac13923e940d6941903525121824945cdeb03c2394a944cddf03c2390a81acf750c123cc27eecfdd1fb6181c81a4fdd8c0618247ee4b1d8a062b3a512ca25163a110c5164a258882111c51252878a062b62942c41b082a2f0c2208bcaa507393c7b581e11bcd4a060638410a4ff0aec8c9527d8c36464a824ce5720923de293dc5e30c1d49e61e28408a4ef11141ae51fb9cc247ea93ac1d3185545fe049917ea4e739146f081d31dad48f605d923ca4e3143c0d3526f842e396a936c531039145c609f917093cb09844f2522b8276434c35a90c50e720bfa914c61f245147d6077861f08860a2491581068a331e748fa45178a2e123c28c526b810a04d4934d1dd24cf417404f52058d6604f49025265817617ac089872b0481498e04a8171041947e68fc809ea4c30f14206525f8996177292ec02702c948fe2c7923ea4b7049c12e52598c36191a92bc2291b0d4956346907d04b1494e3b58790a4a317c410e524f842642a2926c213050d492e063840ea4930304207524788f2491689c8644a3271aa48c95243a24a) (ReplayFast.packedGroup 6 0xb049d05413858e289aa08c28b038d503e357847ca81b031c12e52938d5e174c22391dd059a4a4a94cc2e92531446e88d847aa817059c0d150c3a18611e2a04c6af15a9501e8618cdc8c931efc3244d8f9aa608a46c75405822a10e28e2d1c50731500e0a29401870a120a890c447058e44829ffc11f04b9459e35b9167077d4ff63df87c6a7f71acc23e53f98846116424153f7857e4e827ffc111073136ae7ff8daa9d030d2c1a28e80a76f4edc09853f580460c8a2cbc6b30b2e11f29f9c2bf22414fc6270832aa7df031c12d45478a8e1bf2121c72504854fb609b92f3858e1ed2966c37106fe10ea92cc01f25e64b347c4522f81e248bc92c5083a1060d729f5c423275d4fa620e91c08213111c8ee90c302111ba635486e8a18f0ce48638206a7cf0cd404a8206a71b4f4c01e938ca7cb09944f053e3955e09a454953e1807205f29efc05900f94f7683c825ca7b703d417053d98d5e4e6a9ebc4550ccd4f5607c82a4a7a700f40bd53bf80724efa9e8c6870fc14f3e17d93050c254c9e2e9932708f936ae6db8db11b554ede09093b7040d4f366da8dbf067a36ba9e5c0f905c14f26146821ca78f11441e283eaa78b084c12053c38d4a174c30753b18a9604c2733d3b115da09845814e659cca399c6a453c184f6145a842d0850f294efe125817ca7734ee49df8d4d0676353a9dfc34306923a029d0c13f27414ef61d0803d06694eee2109248a3c347843b453b99aa23a1419f8e8e9ccf0cfc73353b3a76629ba3acc75908f94ede14880630b114ed614881caa7670ca453853b184ca09bc57353af88ae47029d6c13f27354eae09c939aa7530ca41ff53a785a608729d2c13f08364e829d1c1270161448689090af077d4e8635b91e5077d4e7e0a390b6a73b104c23e539b88364d669ac847c8daf1b5c38453998bca184a9cbc03321d94436886847ca0df1e54842906ea72b1f243d85393811a081a2cbc7910f66165a57cd39305820aa457c539395e20ad45825389a71229da9c8c115024202c29c7c03306694e362c7936ca7172acc1678a0aa713140c53c5387827249f20a9c00d039102ce0a980b2a5fb0c5497e5223a576488a932c46524c906c60ed81b080eb129c00b405180a201d24bcc4b912f149f6220927c8e2f15ec38b51fb807247ea9c2d28b1ee94a6e09c929aa33f1ad48cf51a582764692374c2b50dd11fb696387eca6b704e49ad52ed827a4bb282fc44320bd321600f8c84a1370bbc84d538380420c8a837c4bb20dd4ba617592e8a07f025481f516f88ba45ba8dbc2cf236d45a609e9168a1630bac858537b833a4dea9c0c6c1216d4da60619368a6ff0b0c8bd44d78036135a92ec18d24b94c9605f9324a56b108495a52a985764aa2953c627254d478e09b91e2a3bb04e48ee518388aa460a8e1c1452385437e18890de877f1adc1df537da6fa4dfc49482ad10d14dfe15782c710914df6487894b05762132925c5f724954dee2639114a6f3138c27286a0a277111c89d42418bca0902151c1b505454dde02d805720d94dd623d9253073140ae813902d084e40aa9b9c49d092a143a9b8c5090a06224a9b7c03b06654db62758334a6d700dc098536982d6096a94ad2911f17065494a46d5a00608a47c540458daa01125f2c38b030a2f929b3c12502464d968f6821ca6c711bc0478130a6bf055418d84f30c414d6e221847899b3105c66c53458f0a1dd211ac213046946a62bc80850e821cfc371876d0f6646a4050533585ae43422c3c58709594bb6041926722694a862a286a70b35471e0428579073147060a486c3090545ae343868f0ccd1f6e0a087db23f9424e2bc9334a0bf03c466e4d2982720412687c13d2541337609c810699b31abc93d4c6f9a224d346374c4d87d23132636c66105c531366368bfd1899334e2e085dc98db31b41ef8c8299970a2c87b4ca58d5e45aa636c33d1899314e2228a52989b11b42378c870672313260ec46d08de0ce46434c0d80b607225e1c3ef17852ff61a0833d19c12fe6606934d18392fa609e905e97bb054425892ec97a734ac694864119a5298e10d82a489b3343c2138d1a81ff1364531407583ae03fc03a49798c76175a004c009193e25e49a28c8692f30dc419e8c8289b32f4c2218bd889ab07840e98c6c801300246178385003e327c25b814d191632940f084d90a420f541f283e709a9136664284d703222fa406d8c7889ab0c5437c87010e9a0c8c66e8ced09aa16d43cc44d7896e424a1e6c531039502e62c983ba80134d6c64c83cd09ae00241f083d9193e02e41ec845f084e0d341a08bfd26a633d222fc46908da11ac5e78415178502e622f846b17ba3494689842712f2314c05c400999324d6c1e684d707b2327c1f08bf90966180c68985b5193e13649b184db0011136626c80098012314e29083811a452fe6234846d08d6349468e842716fb106c20c8bc08d9b1b343028603198d1b3669286091995135e64f84d707c2341a26bc34d06822fe49a98cf0879b4d6c1e68c83193e135c1a580dd1809135e1e68c8309ae03741178c9f01be0d2c5f64639810a04f431bd1c10141135e1e680dd1906327c1a58be28013109c18a8c4b0ec21b4c36786f500120f0a26ac46d08de136c26c8c530672335205cc4270b6a12cc18a8c4b0ec21b4c3d586cf0dea175c18b83c309aa))) (q (q (ReplayFast.packedGroup 6 0x53960ca81891da5538e82681d5209d53860ed81e31c6551ee9d190f08b2313ac1d085909b47368ca3d54df955a284c1618a74a2ef1ee48bb54dd974a09ac5b754db955a2a441348ad0a97704fca5d54d9955a04dc50954bb8272282a975cf2f1e460d2c6b94d3d9a7a0cf469f510586960cfc81247b98f7252ea764c05525d534c60e88d309c5700ac8824e2582ae07b26b6c01d265535862908d6c9abb09cc1358ae69ab7063c6ad4d439c4a35746a98d43031635226aecd5d0322060c6b04d5d9aba3672712ce25032a06240c78e2a9c4b3b24712818d1ce13b260c981851d9112d625d84b51d5112de25b84bd0986404aa6bc4ed02f535760c38d5ca1b7436c26084c31ea1535676e81d51ed5534638a8d8329a2351238ad4d50e2a3882a6ac193030a3aeaa69cd8303223512a68c193030e356a6a5d4d11b4e352c0c38d5ea9a3534473d818d1c4d53460c281931d99533e6c28d659a8a07546b254cd9afe3ae40c28e4ea8db3d547a4833f1afd4f8e7aa8d7f068a3da294bd2971b0635e419e8d76a52f4a5c1a2834b1e8542e69f18ad4957f51b420c841b157d0e9e1d390b8a99707848c04e8d89763a32a64cf231e4a0cfc6b954c79e9e3d6c19f8d84a2bf457ca638f5906763d32a63c341068e3d0a8afcf551e920cf47b44ee39dc6457a6d8cdab1b6253166c183491e99530ea618e529b630d346d88d76a9873b840ea8f74a0733b640ea8e469db739240ea8eda9dc740e477181d11ca945ee0eb903b1dc5457e76b8f3f03aa3912779c6b3266539f635a915f22f5380e7018ef303a639f2a60d3fb0a064ccaa5fc5030b3934a607884431a5149666f38f691c9e3b7425b9258a97b1ad417f54bb8d6a166a8aad1550b3152e68f290aca96f3cac7b486051ed9383e19f8e0ea2b71acc8ad54b5827e52ce35b847d215e45c2a58c6ed020152be3dc9176a4b3074c92c5449a22e512487a4735a3ba1cd48e954ad8996334aa1ac615083e50d2993c6af264d44363578417221a3362a55c11f024e01a482a47598d3a1a6c29a81cd0eb2017c098410d848204341435139a2724392a54d3052785529e2b39470a94b055c0f54a95952a474aa51c11709051ca615982b514991c6e38d8728a9430b34377549f822e0c2aa4ec5d30d4a04ec13792c129374c1493d4b7584ca2dd2522c4411489526609f847ca92b0b5ca4a456b8ad612b2a4bc1ab0346012c0bf54958ade1b829f2c2d70ade117437053598d5e178c20b93589f73113c3334da19b420cfc7dc4b3184c22cc24f2c9e527ca27c24f2c26f13c9524e2f28269275952462f28269279d4fc601593f0a6eb1aa49ba548f827a4f629d6c6b12759523619f901ea91304dca4453318b424cc24f1c5e313c5522e29087a2a9130afc9e751998d1e1a1c8cc54879f763f4419e8fb0a423111c9085485837201a23acc06328f10d463ac8350a907127c2528590a9031abc3588ba2a8ff110c5cf53cf8d624f3aa3ec08b007d3e3680682291f19368ea3e8347069a368aa3ecfe30692369aa3dcff31fc20d2c6d254798a6a0732a3bc4eb06614e8e08b93a2a43f1a3c34385d90cd12e865268443174101d69b480748ceb487c33a54759292174c4a6547385520afc1608a42a8e3055c0f75469a8d251c44c35469883651a2a38c41512d951a620c8966a8b32e9420a8b9a821304e40845331898a50ea904c5db22d5408609b82bf289e48240804a39857e0b0451c500f8d3a1a3c34d868728d11da62818dbb20420cfc807439986520e643b487650ef21e2c99893a8a76f016402b813084071a7434d820104064eda846c69d0d365164a0c908ca8df0a3410b4fff806e0cd21ffc5e306523ffc1ff523d842648f2a36cad1082a2b0aa35c063026151a687c817ea8cf087412e54658836183aa31c605205d51860ab8159126a4f54487545f88a210d254aca952571517605a825c8ddf186c22280f10ddd516e22892aca187111c861929aa8b314d40e3545785c60a82a2ad305077d4a760b0929ca77b13ac9de5453865211f492991b8a8a3003c19a544f826e0afc17d544d82aa06829f9c26f27e5512e24d84a10b211bbe08286ef21c9287e15f82a9143d030e12c8257018605eaa24c0f50391448689089ce878f0f1c2065447822a0c2aa22c0b50821510e2b186668c1f1a9409c860ea88314ac2b8543f82aa056412b460f859a111c2e9860f08f150f62718510a877138c28745878b16161a30ac41f0c2950c620e9430a87328a41638b26a86f116c3355435a43e12b2a19c2cd14414ebe20e93aea7ef09849fb5431878e50be2068409018a0cd290fc31f063610223c0c159063e172c256427584ea487c0b38780a85b231446384ac917f22f445f84aca857187c079842a962750ac5908415162550ae20d8419161d50a6749833f1d11509e04291c4a84b140c2848a76a847055c0aa93928ceb41642074615878e4382308c6150cea1842a0fc45d22d5506e2e986af28351f1e09c899e8e47115421d42338426179411987230e420434a0f472384661c84391872d0f8e0a1c339860ca84317949cc821327361f14085941f8e4a0902918c0c124615076060841f24c14eae35793aaa83711d4307c78f0f1a1f243df860f0cf24392a03d40708ed506602f81c8a82f021c8e2c0bb2389484690892b8a38b0ca42f591c4a82b) (ReplayFast.packedGroup 6 0x1ae489655a185d217943d0517b817e4f820ecc2a722f607623e5c7cb1caa07746f6540d8bee5032a10c5032841567e22c86bb090510be21780faab3b0e6c740559b8936124c287506982fa41a401a906c814704ec1618071014551462f1841928a1566613d92aea0c7418c86e522f81de0aec083520d888a48ba865c1390886432c906842aab2f51cc3948a40ab2b0b5c185545b84263dea8f7c46d23dd4ae628a912ca3a7126c24985148bdb0b5c8f545e9878a516a2f3c00b0bd906c639684470c3a03bc8e982bb257e4ae4832929b0bce17a40d8559385c20c2aac8ced51e160a04790542188361acca10520b8d5603c4222920a885b11ec906842c860f1b04183558f8c4e1b82ac6c2d72079562e360939e83f715cc0fd5589859642d28aad155226951ae15a810c838b071402f946aab0f060c0c28d729ab7356c75953338af61acc9999308a3cf1acc8f39308a37f04d48df41978a0a065aac2c69529ae096aac1c49f092e143a288c49d092a1442ac0c49f092e1442abfc4990922143a107c157041d55f692593d327dd3bf617986bf0b0a1a82705d1130b5d37266e48efd1d16074c705541787364e5a9cdc4bd181632129b3c0bf05e21a8412e829b26cd491e2be94168487106c357850904d605849cc939b0f8a042c1214e2ba16e1b0428b4721829e38aa1e1c46d08de55ea11ac5b50785043613282130c3a174c086872104691c9636085ae821b1c94396810ca15f111c09c92469a834c2485794bc9a6b34d46a082291a5955ee2738330aaf3115491d557781ee005aabac19d0a2d55ce0a38304aae3131c287556f87aa4382ab6c68521c155ae07c8631054155a627392dcaacf4c14306555b863a132caad43cb8c520f2c256836708690f2e1e585ef285d517e1b3945eaacb160ca1d5563824210f28d9c0f923655586229931c8c5318a431684aca8871ae4a21555f897e4e0aaaec4e50bde12b2aadc52f09590156233846300aa14a41af4c3f987e2f828b3c35722ce5552a14c46708c650a264bd555192d30fe06e8c3eaab3118c23285b5062d4d1623184650b6a55549a28316aaab118c23094fca287118c23285b522861e52a7ec63b0891450e8a1831686af119c231852106ad50a60298358a2cf1d443c1503d8d7a0c1a77dc04721e10d76290835c9def021ca7e4561827e459a2aac5550ac13a0601e95549c1b40f40bf4d699dee3bec1a28d689c0f381c706833d1c2935366a68e812851555e2259528aaab13cc19a4d4d9aa6353419e8d4eaaa717cc20755478b0a41dcaa38208aaa312642488514aa9f47b410c554d867635e2aa5cd8d1b160cec6c453b1a76241da5ddc3291775171e2e385c30d4155262f786a10b8e1042aa3c0910395551687684e71ffe00f483b45bf89d205f22dec5bf0b7a1a82aa1c19b2229526e09d86b129360bfaaa0c135059e01c4083553f8c4e0a928a4c13b2311331e0439148998b331c6628130aa7b15f40b087c0a9731314287456b827e52e22acc5590ad554ee2bc859aa2eb04ec8ba80a0a6131acc94f4cd98d5e09bc9848cd8aa731ab494f878f0f221f243d9860b0cfa1672a9bc57b010647caa62d04d1afe3da41a58f48a09b53141a683471aed3aee8268ebb0322062c710553581ce457aa99c33128ee54c627786a0aa5f4de4287548d8a1e4ca2806d5150a2d3f0e806948d1b7136866d08fc2aa5b0cfc7a8552b9e5a3cc431d8f32aa53470406f830caa4f1064a8b5525a43208342c79476aa474aec00b912500620832107c155041d5486007804eaa3f04ec8bb551d863a0c641c7551b82760bf2a8cc13b0d6a46a417e54bf8d5a52faa7ec57d072e53f40fe55178af21ab4281859d0f621edc3bc9516a4e3055424f849724e1545e3b683feaa2b0684274850ea8a3140c30953a9893e514299cc25f2671463e2f184192751028e8c780a2aa27021495e551189363ffaa87c48f093215c2826cf2f209a390aa86c579284d542e019804eaa133d2c1a58d80aa0f04d41678071245d541616b91d8aa071a3c34185aea983117433753e98d5a53029eec0c7249641ec9e993dca3cb11649f450ad8d6204fc856841b23c9540605f825ca9ff47a41cb94fd8eda1c72a7dc50b0a1a188299ecc4d193d40c62738512a03f066c28b4bd98d664cf25e6d031068a407a52dcbcd17b2111452d54f995a6111450954e19bd6074c77044b5898612d2746c53f1d190f1e2f783c6a9031ab4a4053f9828a4fe28dcc57d2371321625e8c848c2b17bc30a53ef8bee4fba9e9c4f327a50fde23383f687e3118c1f8538d9e5e3c8c19e8f249de73bcc9fd4ebb9d76060c72944ed89da4e32763cfd11cda061c763504d830e3aca768ced10322062c7144ed19d3e060c7684e03a96e181c3048f769b8f371c701503ba09a538c82781d31bd9376605581f29b9337240f081db1c6937266ec81d51b91375e0cb870b0e79371e81d94e11b8e07546eb54e183c25382a7bc063052e03ea9b6c03326d953d60678130a9e71adc55854f19c9e3da40c38eb8a9df141c2cb54d78062535aa76c11f087153ae22487498f0a1d2254fc0f101de2a7aa6ed4dd04ce09cc5bf54e9811a02c2a73c4ed02f1455e35991570b351ee63dc94bca9cb2afc6d54d599ade062c6ac4d2f9a7e062c6974dbd94da29e41348a689ac753946de818b1ac5)) (q (ReplayFast.packedGroup 6 0x208c2219203054e4e9c169881304264a647ca83931f311bbe69c86c1225620cc4178d39076a209c18e831f054e464c8d98823100204e43775193854e203c08688129a735784a9483ba952b2a544c386b3131d2a5635686af130525fe253849509460c6424e831b285a227443ec15b1a990ff6896819b2a8d0fce69c898a840b1cd41f9801500fa0ff443e82052bc20eec24a849d0d82159c95c420587e6005403e83fd10fa475c2538011092a128c18c849d063643541da81e505ae013c289924101f618cc10288952326228243ed1a723ae01ac43e897f152a54144954a95a3ba1e348608a952536417caff497f84ea04d437482b312fe110c82f86e721821cb43c6924f08f61abc484497f863a0c7ca82897f0fc248be3418434952b0a9cacc487d84ea04d48eb806b12422404a82898b2bca48bc373872d0b37084c95443fd802a0fcc03e83fd23ae09d4423884b10ce5414a35886a87fb57841f98495093a0e241fe86c125710ff641b8011092a127443e83ba87e7004424a84a306320c6cafb951d2c0e0ff443583f30ae216a4027929687e7578442984670a7e0c6c8eb85671096218c2bc86a70b361edc3d687930eda4afc8e385df152a217c09e8d0f22b6216c20983f324f2215a54ac567106e004424a849d10fb0c3413b804f0a2612aca6843fdac0e547429f95f70022125424e813507fa228454a91d70ace21f444a82bb0c3a44ec448804f0a260c6418d90d503ce49048c9c88d088a1da444e4a95914214fc24a84a3063a0c7c2b8886f076a0b3c448927d2326223430b843487fb5474afb8011093a0ff42d4804f29a2574c0be43fd826a581ca8e853f2bee57842538495002a128c2b891d7152a079c920863301f60814b07960907f908160088495093a11a418681490d86013c28994d102fa4efc1025241863a0c7c920843502421a3c83643fd826a0c6c18f89571316248423380850af21a9c17380ef0b361edc3d6876d02264afc8e380b50bbe0ff4aee4a95a1aa583454a5609ac1224544b08953057649f254ac13503d606b454a560f932624943748982ac1b0c7418f9241086a0454341830a952b583454a960913261ba449256098af2582254ac91512c20aec54a560d931657b41668f3aac13455c2238d39888625fa698c6e3014134b669c8d311a59581eafb951d0ade580425396070cc24e9cb04960d1176583cb08cf191ee608a4728560f894e1254251849d088654a445f560d80e2582e6f78ddd0452370ab04c31d063e20fc41b885b02b6394472584271c99581ea8e85632bc243541dd5605802a128c3478627039641b2b01c011002a128c24e9547039603ec0be9151023204bc09390b7040b09341025601863a0c7c98e55ff923a03ac92055fd80e2056c6e155f786320c741c795fd236a125425195f6abfb57f413a91d72bfe54742b38905124a264ca35898eabff15bca8e55fdabc2164c8d383baabef15c4af8c6bd0fc143d635e82d3288e43d2af2d1d72bc957b6af68445088e25caaf6c85f0882216aaf2c2752bca212c423946b10cd57962238921120251ac4c351f7a31647dc3c455078182102aa3ac31b063e17942f188f7250224ca39ad5e5102e57844978319063a0c7c1da893f027a1cd4a3a838f00d6213caf6894d2a0e111c3c690c1245e57daaf6d5fb063a0c7caf884432bd957ce0e7807cabe304f4af88476a8eb14fc2b38563115e2534427844728e9541e8ee884e8e6b205caf283b5127e10fc39a853f0ace158c457894d109e51d609e86a908f61e34860831d063e0b3caa09507232603ac49b861708791cd6af2843f2be6213c1da893f070e11744a68735035a07ba39ac4a7092a18d439a8911036a1774a3a8ee4abf7106c4a455f988ba2532afbc911236624dcafad475248957ce42795e1125e205caf283b5127e04f4457807112921abc23d95f18f22416c90355ef808634caaf6d31d126d57ae4a493e988364fa2af2d5e500820c6418d9373252d545e0a2831b0d76116c24192b5082624cca8b8948abcb205caf28942abd3457449955e5abc224bc2bc80852bca028437187b7297e2522af3d561126d579609a884eaac30c7418f9560abc3163caf055e39222186c8d98936abc30c6c18e80990751577e18d831d0b060ea2aeec41112cd576e0d79207237a47a2338c0990ce14d6e1188e5ca23303bc09c86af082e44649ad55d9a1820412aebca6d04de29e2aeac39b071d574e0a186c12ba309dc85b55cf875a3a02828d3cb052a4142ae6c41b04de4e82ae5c25b2b9313bc2fb92dca3c347848dc55c784ee4442121c5e50485571681d886ca90b03d4a4243518d66140c20d8350ab87282450c946b140d570609c8443223556fe20d850906a156f620f90e0a327111c09c9192a6db14e414981cca5e7160c9b64649888e4bcc16386490e7514b6295852d0d4156ee117822b1fed56e62b6855b095956de34290b68b1b1634256853120d94bee295853122e52a56354844715293a2e24892fa896f115483a44b5896e12d474584b11d1156d61668b88ab671a1c8b953138d7a4c4a73ace710c0639d2ad8c9b104d226b2ad7caad04d22a42ad6c1f300b607b2ad5c56503d90ce69e98711229e421c19c55a9a0f2421aad3c085082a4574929930887ef0bac1fb91b8ab4b04e4221847aa81f04f4a0755a38ac6) (ReplayFast.packedGroup 6 0x4341458304871b57b41f9886a861702340a3869b05e61a1c9cf830706160e341489070871b1a1c9cf808d05e6004424e820727a2082c98a810c860f051c00a84a305c2072cad9830a840b0414102956121a20b4c00a84a3266a072c8b9869b011a162435e939f028e0bcc24e80fb02621f849df4205abce213c27d893f0272081429f95e1125e041404683072bf6158c4a1857929de22141c691ae860f213c27d893f040a5784497810501e2110c09c853f08ce0c6418d831f2bf611dc3c587910f2e1ecc2888563128615e43598597060e166c8048ce3200210a41ca83290f3a1bc449985df2889166e221831b06960cf40268db28a23110c09c95fb08ee1e2c3be853f06320c6c18e900520321e2419e867b2052165c2d4894289f70edc0824205820a0edc10288af109e24fc09c845d2a3a58040358937088603c4afd82c9280d0c1e4a188850a0e1672102c10506320c7403d81b188ba0e3a082c735040a041418381b0882314843904307860e578411b8011093a10440be84fb061a0eea27dc8370a2212ae06d94d0882309ec2538237043610fc00a84a3082221ac87a903d2b1a19940e5883f087b01f481d4411861a217c18f8143216e0c143428867054e0994a0d8413082e438442b4307846e0c1c8da8836860f004424e818102fa41dc1da885f023247ac153938104be049c21f88670822506c4359505060d104618d831f0826105c205885687271ab41c941b1820a1cd40d88204872702142bc850521d506c60d88393094e0c6c18f884702864a0413a82772702215c41b841123ae0874086441190c621ac21f849509460c6c18f883f0ae20b2c0ad8545216a3a5474d885f07de11fc75043938d7a211c0a195d0820b1cd410284ab0726475c0d895e1020a02144b08915082251ac4ae41058726475c0d8843f020a104621f84a7043a0434484890d11e61a942e9861d057619143ef879308a2115c47e8d0f120104360a18277017e56dc12c4105abc204348eb8011093a0c7418f823705d2041407580f101de24744958915087a185c341868f124e1f8489582cd0d4a179487282650ba605f43ee87d704121f243ce81e70c1a15e427a912d1249043618d831f08c211942338957129e1084a834105846e475c09a8011093a10443cb87d1020a02d405d859b021a13ec0be881a821b203c15d810d23ba261a2cdc31b063e24ac493891904ca17949e184130815041617486d102261b9c39587330b3624ac16681048b37166c4cb826527891046174823723ae04d4008849d0de202d405d841102fa206c437891928d625b2437c31b063e20ae20f840a9037004424a849d1142013c28a94d0901f02ec05a90d5054e1fcc48c810d12d91fce18d831f0842102a208c4fb08220c6c18f91a70fc2203c4b344fb86360c7c4b7880f0fc1104618d831f0fc21a1420886e912310e4e0d881352bc2129c24a84a3093a0c6c18f83931166232c233808509f609d445382e9234e22fc8ee878b0fe61b4405a80bb0fc222dc407c68508211fce18e831f01e203bc45d91b3115513ee0d895e1072622cc04288cb026a129c24a84a3093a21bc27d886f2bc222cc042813523ba1e4482d918889f722fc1da88c30af21a9c8f94393802a01f40d895e107260ed427d87f32bfa22423f9c071002a01f4008804f0fe634cc038804324d622823f9d5ef110d13ee8da8393836201c400a807d026a10fcaf08495094615c427d83931bda15144b08085013e416c3c89135234e262a1c9c071063a0c7c4ad8993059e1fcc4bb91b3072649ac4c147f3826a03c408390c10f1a343c8d3898289f706c400a807d092a128c2b8807109f6370c6f6854502b6228227dd5fd112912ae39a8205101e06c422d83070d7a57843f086bd225618d421f82a705a612ac22a84fb118625dc4ad8071240e1406375905e89f7118409a830f0d6646c489a87f3116622ec455886f0f1602142bc909301e2187c173879d22ae140427d91f7219616e4a4544ab826a129c24a84a3093a22fc4ab892100e20214077919a87fb1af487e4307802a128c1fe9381060e046416981cb22a10ff635e84a7002a128c2558275043643d40e583fd22a2199490044ab8d7a0054251831d063e12ac18582d30ca6072cb01956322a112ae2c282f302320474b0290770d420934255480faa0a1cd2402c9012502259a1c9c6c30292564a0d8c1b108ae209a0d8c43f0022127418d831f100204e40d8882b0d8220148eb88130726203c89684f5103620ccac682d704be47ac08c9077033605f4940881f26b220ba40dd1d70dd2204a407c1390a7e159493f8832900b06c441586c1002a128c404807d100a072c8a88119061640ec33282e0900b06c441586c1100a1e34895880105a64774419480590022024164831f063a46cc41180f1027210fcaec46ef85a647620d8c1b1105d0e4e18e831f0c2e187430f883310461af416b9447087906c61c9881305ce1acc21f88010272578440d847b0f1a1efc86087930f1615e423381f5061e1bbc4028275101e06c42f288330f42115430f882287271acc21f88010272578440d847b0f2615e423383930dde201413a95a1101d1bbe2828bd887270c7c18e91b31046186c22e8832840b1cd41028d392ba6203c377882f0bca34e41da88270d5e578440d8467094e0c6c18e96011002)))) (q (q (q (ReplayFast.packedGroup 6 0x73c0008735084610ac44a810b020a239c30788428217174c35287890582042caf088db11ce515493d410b8f1222cc402896712ae4f0c3e787d10ef61d0c8c7810b258122ce1608789274122563c488ed130e5054082442b894e097c44a88ed020a09b4130889d0856242244ac25f094e09bc1328105040a233c1f9c10d22824aba1c6c38d059a0b2c41f438d894e12542ee83f3002a128c1c681050392037418c831f07d60e14423488d827a447a1f9c38d040a041425384950bba22543c48597106e22cc1ee83f303560c7418f912312fe40dc6a1868d112210d42e9888c87e71e24008849d02fe069c6a183f291671e2406f8596906f125424e8515236a143a1f9c83707e62242446c789111a20dc30d90ae915f08140a18015094604140e48789092a0f742cb884701b64e042b8438d85ea129c24a85dd112a0c7418f838d2366087416e8e5b08a222ae18c831f114f037c1f5438d871a1e24881898712e6201413785d30a524ff49e1489586320c7c211845707d5221e2bd93e8910b15f4a29487982724d6239ac41f0e69201618d831f0bc617944024511905e257404185108fbb021404187dc90df140c482484f8afa4c32423c7890e0a00023c4c4130e6a1e22415c2050286041447684a7113a448c4158909017e09dc12a93a721e520ae131929c8f1351a418f84130f120c641f584a7092a0514acf85dc903715e48bb478988ae1e24a344817811e0ea2172c2e505d60414473480f92e646cc49047f383e607bc16881cc8fc71ad42ce47df8af215ec3eec9572bc2239a3ebc27704351e7e96f951a8f13104c39a45298c361aac32241b380a6007c26181d30a520c8c0d987468e6b0c6c18f95068df31be47274705a9aa393a37ccedd03a6379a36dc1250d4105960f08e7680e73f9419e8ff2800300040b280730db642242cb83190636067c1c38e068db7165c008804f0db6165c18c831b0156381a36dc495093a1452039c1650f12165c0088495093a0c6c0398e6d0e6a067c3cf40738f121be419e81650b2e0c7403990271f8a067c3eb40738f12130c01085970022014c3828181009e027403986db0e9e4e0a382c789098600842c487010e9a4e0a37cc31b02ca3eec06d859682cb0c6418d915f0f12165c253831b1c9e3d5426180230fae06040ce8f891d721be401584e10e0a059411b823904363c5a3ebc5970022125424e879f809e0ee428947359d1e0cf474f40018f1200442cb8735009e060418f800101663a62000c0110b2e1cd40278181063a00040598e96800300442cb8735009e06047b380010167130c9a040018022165c0278181093a0c6c747833d1d3e067471480011b9a02cc25d92db1d410006213831f0632165c06d83eb094e125400a807d07123a8400085bb1cba087410d90370d0a1a3495285dc81670c6c74784e10056129c0108053270602cc3a38e5d0e0a086c11b81648e6b165c24a849d009a145439a478986323d2239ac3190636457a399d07d08691c8600d84bd18163e2234dc6a92185166e1f3838e8b2f0c6418d946c8b13130c7c44511abc223b227dc68d0cd111e6060882a8857059c90e9111036a0872214c44710010fe629f94e287ef01c48ef43f3914221e444e83f184ca183a102c10511ae0fcc497857d07e224fc4278139040a0ee4af5894287e70ebc10243f1876e0816102894d020a235c175881701060fc44a183f300d60fdcb00893708c60fe449f884f026a03c41d5809f23f224bc36e85110eca57a21fcc205129a0fdcb00893707e601ac08283f11286235c40b92ed0886213a1fbc3f300d60fc44a18817020a235c21f83f725da24fa1f9c3f3127e0fc44a18205129a0eaca8b892e87ef081422d894c87e70fcc40b813d020a235c1f889430af6547429f95fb22b50fce10295f887e308144a685630d72205c22e96012a3a0ed449b806b127e04f4afd884f01e2110ca0382a70cda189c1598910861704f4933847a840b213c1f9893f040a04d41db8816840b0fdc4a486a508520c2c08288d705d651d41f9893f08f21f0c39792a904221f8c0778205063a0c7c37880b50a2224cc05d88f707e224dc22684350d1a46ac12e827922450fc608288d705d62524a3a86a508520c2c1f9893f08f21f8c1fb80ef040a1bc428889330f421cdc18d844508560fc41fc84570846406a23cc46708f10fde1f9893f07ee24cc06087f287ef0fdc08584fb12921a94185810511ae0bac2149475063e0c7448891b3126e118c3cf8779231d0fde27d8429063e0c7448891b3126e111407889490d4a51d408288d705d60c2c23187a10e6e10ac8c2876d0fc60fcc49f82050de214441fb89328a2302d43f944fb87e624fc23cc3ab125d10a618e831f0c3a578a1f9c30b12921a94a3a810511ae0bac18e831f08c204e422395fb08f21e2c3c987a1257e578a185c10511ae15ec2be8943075a24ba102c10511ae020c0438817075e24ba0a3c07b03d504160828205028e213c18f831d061646cc49b894d09f657d449f430b820a0edc0828205028e24444a6884f0dd224fa183c84b10d651ac4234147894e051c8eb821d011a004424e810d060e05f49c9820d0d0e43249cf81e501b6427a183c08d0fc256648d7868703ca45ca0a3c147236a09ec02693730355051e1859173011a08341838147002212740be839584ee) (ReplayFast.packedGroup 6 0x46a4a5e442b868a3eba1fbc6b70ad50fce6cb833d1b390ece19f834b1f7d0c7e2b381ec863b0ea41dd430f80e206bc6ea4307ab0e356a172c745237a1f02102c68f0cd504161a58efe8207050c13b86bd05a60c2200ac62705aa441a008c467109d000600880012ac225ec3c484ff130e0054082820511da050c081882f266a231c2158867124e04e407884430592187c0d7909108ed040e0008015040a1af40a18011020a23b427f89870f12040c8da9595131e0c1c46341038022005408288ed0106000427f8987027a1cd44b6889d1056010c698872a802b00443c4800109fe261c35b94990f2e1d0c8b882bf10cd004639a8011020600543c4830f103e503c00082e5027a1e4482d831d2ac2258c1f98856863b041410288db04ee563445b83f710ad0c3e17280110206005439a80012ac2258c357878902820c3c13c8857027203c4221911b27e60a9c8798204861f2224187831b84e642b2187c141094e04141029335021a10ac10e42e58022040c00a8735000223e42f2830f06360c74172804d11121424121826b11b64eb408242e58002004408180150e6a23e4187831b05ca0c764a78789103e04f48b1940e861f004439a88f902060054000830f0637578446d824311120c64af88204863309a4856430f8082004439a8103002a1e24172881f0776010c44491b5040a4fdc42b42e58e6a0044000956112c6040c00a831906360ee44b4937308ba1da42218856825b1424135948e820713fc000401580221cd44b340118002040c35c8015025a13fc25384950946127400888bf0aca0c3c18e82052a3a01ac17282a7055219b43138920863b050c2f642e5904e1f7410286b123450046000845d000213fc00a8103025a209c3ee801106320c6c1728205106e46d4027887d11210b962f1878906320c6c358813b04de0af4a4d9175279e173c1a2834b11563eba081c00109fe00544c187df152a04b4172956112e6178c2328789063a0c7c281937307761174af0902b11ce42cc83587b10c2e187c3e4892128a20364137820527ca10aa00ac6af025a000427f95610f12005418c831d0206073c1d9813d253e1e4482d845d00fa0e3c2b183bb2bc2144403891df11be110c23a45118f12218c183884288eb04f43c4807127e60b248ef8105194a237a1d9c12d000255844118103039e1e24400844309f24fcc4098105040a050c21541038d5e04b4000956106320c741d98823101211742b7838f00d62004078844302050ece3c486af253e1e443d9800106320c7422e847507660e3a23ac53f0ade158c46185030b310ece000845d025a005403e856f002a01f409e87890d5e4a7c3cb87430766097cac6826f04090ece357910d0b9e19bc15382d705f60812096c3b3000213fc23a812c89ff1aec9fc447584de178c3c4885f2912140c1dc8982825b0ecc0a080012ac21e242538495002a128c18c849d0636041410286bd266a20dc9fc88bf039210ac4b988e7043a24840d78475025a165c06d9486825b0f8c1ee812c88eb097c9cf43b387661e2435794990f2e1d0c09f826f05fd0fce22193f2876705040009561020a081499a842b07661abc2f1846508ea216c41f884b108603cc30f82b1035e0a2439787c30ae615f41f9885288eb1abc3c4813908ea13e446f8885075e254a27cc2b30886446223ac1390f12234c44283af122910ae25384a305a651243eb90f2885304fc66c43f386360c7440b43b385ce0bac469438d8d7a4e7a187c45d000104b618e831f025a0e341d98427061d0ece78382291dd90e3678282291dd50c3e77782291e1104b63c4831d063e38f471d8e3907ba109c71f410b9daa390c0ea8f308003042c4cb84a7092a177400a84a3025a0bd4082800104be0994138890d114246d41d988cb039215c4187898b0846211a187c10b094e12542ee8997025a000413888a1236a264c12f82f5020a23c43c483071066013441b81aa860f04f48f3400185ea000439a896f0846262c183887910d50c1e2848503114246d44c940018f120c6418f800107d6073c457412d8f120814137812d0b2e000406d81cf057a0b8c7d2412d84de1e24211898b27420afc435410b894e12542ee8789071a073c000810b0e6a108c096830f060e25b42f5890909fe25ec22083f3040a0b0488143078e6a178c2f288f9060e1e5c3a18399040a0fce13b83b287330b0413783be861f0e3408587350f12073c0008423025a1aa425384950bba0c3c1f987cf0f260c1e3548789293211d48ee940f040a10fc21488ab2ae60ecc1688306861f0e3408587350f12073c0008423025a1aa44b6830f0afa021c1cc430f871a042c39a8789039e0004211812d08561e443d9905b0ffa182c3548461061e25741d7882f0a2204f427c83ad131d13fe18e831f2366249c374886689f34314175857b21a642cc961879d257e027c98b852309fe13e430c86f68c170e3408587350f12073c0008423025a1aa43c587c507e610ae8ee886687e71e242e993c30c16097c1378265040a050c9c0886f0767129c1f9412d85d61e244c38967100a1a942e98465025a10ac3e293c30c1609bc1388503040a22448da8982825b261c0fa87890fbe15f44c189570766577c237882702420464096949d040a20dc8da912311224564a68442b863a0c7c3ce92bf0c36203a085c789071a)) (q (ReplayFast.packedGroup 6 0x244a11ec23d063e252c2548497128e17742b5428382b23c3211ec31f12960b344264147863e17ac0a3894b115a243c15a94a5063e220403d8282828f1ed40a380a3047a17ac18f84a902b2125c2528155093e055c46488a910161aac75a8c7d1c8a3b5c0b081f90306229417c940d0e7222d495f85e328591ed611e85eb063e4df4141c00f02aa3ad47228185009e35d211ec5eb01460bac0ac815502ae227c436887b10121aac0a388031d6a31f476b8f0d010604ec3da81f905061d0439c8113257e02d411e85df04ba21da405c80b1159207e2ef945c9013227c157887a8fe31db41cb45eb8bd6227c425890b10d2028c0b0831f1296055415f8eb48bd70c7c2f587f1058221323f8c2cd0bd70c7c05187f10bd60584404886c8fe305640ab829f0c2e212c25388f5114a23ec4228137088a1fc22f5c1551c4e056475f8157053e185c42584a7063e17ac404826304fa3b0a404c4a71102222c41a86ab026e20223f8d20b108e473a2f5c8ad10da22e441d8267088a08a42f5431f82b2055c18f81472b32213c43687f1053e1a0c41947f1863e051c42780a30fe25664436816102b20554454881f04263afa3f8c497094a0c7c8ff81470ae221043f8484f892e129418f91ff028e15c4421484b82b205540ab829f053a1a349ff484382ae3b8a3f8c1571dc6229218fd599063d15ae2e98f40863f15ac42187f1063e0554ac094d0907f210442247f18ad60c7c0e790d5107e200c449889f0fe221ec41a861d02ae0aec22380ef227645b4423c53f00d607c23f8c7f10146052c05b91dd1069210e24b84a90bba056406d8e5a8ad7435441f80a3092e12940ab856b0ae23b8c43688c9100e2304354813d23aa477441d484182b20554ae34833814612a40ac849702aa23240a18309118a177413b85d3114a05847608ecf044a38ba2b5c843108e15ac021886c8ad715ac4218847008621044194847801e013c24b849f1006145421e4843a1aa20fc2b586a9001e013c0ac801302ae211c421807d1a5a212c14e811523d5212e42480711021211e05184a9092e129424f8807010604f4050905b0f224a7c20d942c9087028c0ab82b9035e359a2b5c00f009e15ac46488310026055c03e886900e234b2420c86d059e20d241fc989107e0b3442e483f911e055441988bd063e260441f89852b021414766483f911e028c0ac815502c2571c47f4837830a35d218fc157063d20ce0e7801300fa204a402c2131e31056e03588048147028c0aa81572726056a417ced11d8d20ae282859c904f209c45482c91091209e15882b31075207e40f82b5059622a240fc8c9056224a221ec15529a1083e0e7801302ae10f20adc0a3041e056c40f83ba904715c481d481f82aa055c852481baa7e0b62407cecb1fb6061c739480b855e22a223ac13b0d6a11d2400c5031cf91f7e3ef883b055a22a23efc2ab058621223e2c13b10351ed6157951a841f02642c7820e85f70bec45a415b81464aec0ab8155040e04640ad42fb91624714452415b8d0e4892051c0a31082203c3da88a302b623541dc83b5075a202c47188d900e21adc04291a281471ed4451815b11aa210447487df05f6028c40583b70f8a238a051d37f0e7e1ecc35a815701460d3481d853f0b311f7e420880f0f6a228c0ad88d50fbe238c1db880b00e220ac40087df904e203c0ad94b311a90bee3da801300fa209c407815b11aa0edc47186b7103e430439d87df05f5207e3da801300fa0edc471884100d6207c407815b104520ae47483ab2a262362413c15b11aa04dc4204823a0be237425382d8903f203c3da88a3102f055c40983891dc5204e0ab9272901f1ed4451815b057a2352404c15703da07ac29f806b2419201629f947090030ed447147b590821ed427f88e30fbe056c46a82bf274a23aa3fec15902ae0b5488b47b582b623544778841026e1ed43a086ed1002237425388d105ba1ff2400c15b11aa04dc3da873b0f7e0b1c222861b21ca23aa3fec15b11aa0b1c09b80ef020201aca5247df82b6235413788ea8faf12a424b85dc8a53111429447b582b62354160815902aa1ed412f8261222223323e8c06b28e11f3e16b81572b5517b60ab856f03d9056e0ac815502b6571c466415b8fae1f443e788d1095205640ab88eb02b6084ca3582651f023dec7738e5911de435c16b85ed1efd1f76ac08eba8bdb0754451415b91d6050c3e788d102b2097c13d8873042651ac47787dd11d217b4451815b1c811f763e788d111d651ac477821310e61f5c3e881590b261414ac082331f0e056c16b88a28fa31f443ebc7cf11a20acc420414782ae051a3e8c7d111de1af40a190b70fa223bc0a187cf11a2055413b827b119a21cc10987d702b6228c16b85ed2b02036c6a547d782b239023e7c15902ae1f3c88b829d053e0454341830911de1f4442082cd0952125c0aa80db04f617744398ecf1cfe06146d447cf8f9e4fac47147cf85a623bc3e787d18ba623aa3e7c2d311de210425388dd0c360a9c85787c5883623aa253c0f9094d1f0e35891748f131abc9cc47698802486239ac5a30b5616f237bd5c9206d182e2c295848bd71aac8e582f88b2f411c7a0456b913e010c4184511827204dc09a89ec894f05640ab86310549128e09b8135102912760008093012e005a24ac6b5266d11de0b4947c88eb) (ReplayFast.packedGroup 6 0x2044253882101e2110c0fc82d310620a7635495c083f3051c153920f1029044e15a8011028e0a9c05182eb053a07e43ff8819104a04e4077847b08ce021c40a94b522e2483c3a0843f088e110c3b68113106220841cb91b907ea18941a9830e83f30a7415a8147054e028c0418673027a07e42b3947100d6027c36e86df218a43042d980ef020116ce17a80a310a2187ca9e883e83f307e49a7814683f319cc09e80a301060a7413f82b5028e0a9c2b2871903f22134a38806b0b651c660518147054e1adc3e891a48dd7028c0418147054e098417b87410dc61f4404f467380220ad414e885d11ce191230fc84d236a20d223dc7cf0dd220c214ec29d0022051c15380a30ffe20644128807027203bc0d794ff23d20d4c38e87190f261db4974872f2372472433986170c3e11ec23e8821087e0fd4187c435078a207214ec01101460a744aa88bd10ba06bc09a807123d246f48ef429d802601f415a829d0146055c428830f11610a760a3827f05b20b84009807d01460a74375871d198e46d4436816110822292375c13d0dc6438c02191b510d9191e0a382a7014605640aa893b12aa23fc355940d2a362594208c7410eda0ca48dc42b590c2028c4148011130225640a382a7056a26442088941296a45c43a086e30eda1d14254c343237110460a380a305ae0b4c460892300e2576a15ac147054e49ac2238071241e23044a082d10dd2248a008c013014607d4007809b11c6520c4ac84ff132220a44308135014611a417584a90026129415a82ed02921b0c20889230c3a03bcaab80fb0c6604c435080b50bbe0044352898c8c8b03bc09a80a30106051c15385b3813e1b7c8608100882304d40a380a3094e0b444ba88c101e2111403895410dd6477a15ac9911052218409a80a30afa119c3fd8147054e0bac16e8941094e1aac15a8975234a1d0439c873b0c361114036806f0dda1cdc3b690c50f7e1e74322864701da41948c391b9198e137c2d9841091cf01aca5348e38d7e451201dc03b26d5237e137813b0929237603891a291b7019c29d81c891b3057c87c84e92679235e04b8016885b03c409c842c91ab04f489445ef8812492c2f7821a91a7127c27484e7007e005a468d47d002d233e14a82dc919b107c85e48cb88961074241811724c1231e27595308b1b09bca5492c0800300042c648c5800256e22acc0010ab1230e0009242879700041e54629800218a245fc0012ab922ee0008e0a916f0004abb48b38002548a457c00129f5155600085549157000491b48a3800252aa2c3c0010b0d1f6e00087da9143000495b489d800247f244ac0012445224600092aa9113000494648858002484a43ec00124691fae00087ea90f3000488947ef80021fba310c0010c4121ce000905690df000482a486b8002416200bc001002d12b600084ac90cf140c95948638c76121242fc15510b712ac75d48578ffa2122429d07505b92026404841b082a25aa404c98508322592061c0a303ea05640aa849f02ae0954061811f0d1a0a9236dc1230db51a6e09c88088a5304e434d4477858e14a2024c04908ed1f8e2bd87e2825b1794096439582860e52427c62527ad212e09f8d40908f02148a447b580824a52101c2030f6901d625480749087105492346438bde190a2c4c0230b1120ce35b9498904f2f94615481f817a3bea40bc4691df9204e00081f501464492405c13922352026354921087ff10641ff423384ca08ca3efc25f1c051ed629a908c8e5309bca4440758be201d2324c4151109190e24d943082a3054497e45ed85d249922f5c2a90e510c7e8a790c6860f0c1c7108e430312351214ec1570ac640ea142c3ad06dd03ce079922883ef37540e88dc2828f07dc27f814685071ac44c241f9921e03bc42641f783ee051c2b78e2503ef0a740ac8157028e445c0518155063e22a441d88bd01de04e42f682831d6a0a140fc81f7042622942f591d9115917b60ac8157028e445c41345eb88c2028c175815902aa1adc8b887410e72044c40f879c863f05640ab8147222e209c40b429d828e476414e815902ae051c88b85eb063e22b22f5c5ed028d0a760e7815902ae051c88b882705390c7e3ef8ed6853b055c76b423b853a111c11d429d90b2110442e423b888a25c20a3c23b0712210c0a3423b8476204c0a3423b8476051c18f82c5059e213211dc147063e252c11d82c310d108ee0a380a30952056424b8157047624a40d78ee91c6608a42ee8ef48477055c76b823b04be0c7c4a580a302b2055c434813705ee1ce4253897d08c6212c485829f0c2e0bac0aa89950d6217943ce81f91d6908ee0a380a3063e252c0ac81570bd606bc49484a7053a212c4be80eb121621a4231813704c208ec3a082f68bd705640aa81571d5a3ba477882392222242a2b5c6170c361874a30423d855208f211dc0a305d605640aa815704c23dec7618ef1047607dc08942b58d56546c8f187fe847b0984a2d4147847a051c46482b5058e20ea15ac4a9092e15aa0a3c23d028e0ad4994815703da125c24f85670a1d0ad62548497056a21a415f856b8ad617747a0456b82b2411a15ac25f058215ac0ab81ed294a056482393ed0e761efc09b86ab0a7e192415a86428ad70b0425484970bba15ac43242b580d605640ab86170c3a0a7c48f807b0ace0eac40889232a26))) (q (q (ReplayFast.packedGroup 6 0x554ac1806d81b60692015c029092e127ca4681550fba200a014c15902aa00ac0148907222209e40368898805305440a382a7014605640aa80292222097c13c958110be2204449813b05ee15ec39f87b3297d05860aa84aa805300a40a8c02b01462104481857b02a223fc09e93e882a321040aa91a72b0221dca9094d0805708ec0a880a3005605840fe81f904f62264ac0823f1cae394c30180df1c9d08fe0fe81f904f6056411f822926e23dda11fcf1f1e36180c06f8f1683fb00ac0ac81fc847708dc014420f84fa2a340fc402982a200ac014849f092e143c05181f502aa069406d949683fb08e478f822f1c8100a60518083028e0a9c107816111ea240c09d81fd0af600a491587b9257a076c452420f8146020c0a382a71102224c09d81fd0af600a491587b9257a076c436402b82b2055401541fd84da098443b41f982b2056e7998e4304523c2a0a8c00b075a051c15380a302ae05443eb866102b607e4449880311021ad48d2802900d657120fcc15100d9056e0a887d7028e198416b820f00da21b20a8c49702aa127c287814b834a036c0d1411384ca5082083c13d013d03ce04188d48173351405ad2571ae100ae7588e2104523af2008c13d01061acc2bd876f0eca1b943c587ad01424c241a6859c8017002c00884710171004e1e2840a801702d4005885101e60044015800b0146020c2bd814710d2004c1688849020e1d943d694bf10c9041e0ac815522ba2154a06884528d62192009c593092e004c252815700fa208c41d40f3814600ac0418011001607d42c99483028e0a9c05a82ed05ae0b4c35e885d10a220ec424846901e606bc42c94ff21a6189422783530e3a1a848e084350eda100c8ae8854816b002c428802b0022002c0a382a72a322132015c7ff0017028c008857b001600ac40c8825102213fc41886a7016a2104406946b105902d607780a3010e119c0a382a702b20554251881505fa1d0439c92e9218a4afc05a81fd0bbe08fc12e880c8057041c005802b05c2051a083c011001600ac08381130146020c2bd800f093e0cd40a588bd08b647042098841256a0bea0a5c1350146020c03891bf23be247c48986dd0eca45748f289168227028c45691bf121d041e0518083028e0a9c35a88dd2a3222c2015c14700560b5c008802909fe24ea014c0a3010615ec0a382a7005100ae008800b0056041c9f58954820f04d40838989234e227c2c981552b02265438a8392820f119c09a80a30af60bac0ac81550d4e041c08980ef0c3a469c322806b28e214fc38b953b0a321edc2ef92e9016a08fc12e88fe8227469c48f41078b2601b49f5888e80db560442f402b80160b740a34029aa3e056c95e400b8022051c153800b005200ac16887fd129654644af402b8022002c0148147054e00ac45888c905a65464456402b8022002c01481350146020c0a382a700e2477c95e86df218200ac4c493eb129500ae0a382a702b2055ca9f80eb020100a60a382a70146004c0ab883105aa0b4c03e8807102a0fe48cf400b802218d425380a30af6051c00582e30052020c87793eb117900a63538147054e028c41088070c3611142a287af0fcd002e00886a7094e09fc051857b028e0a9c17581cf05a2128c005881910422054233808701e2186c22291cd05fa47dc2a187410e721cdc3b690c50f3a44fc8dc91e909ba00aa005c4a7028e0a9c0058445126a54644a8400b8146020c35384a704fe15ec005893b0fee24b449a856b08ce47dc1aa84570052471c19392b5065224c2015c5b902a100a607880a30106051c15382eb02961d9c3b7876b21821dfc3df871f0de21a040768107227e43940fe802909be08fc03785b907f6179a005c0a301061a9c2bd8147054e052ca8f92bd2a361504036806f0e821ce437686e30eda4314076874521a607f4013900b0e26002c18991c70ff100460a382a700220ad408981f9050600ac48f885d094e0b443fe813512e224ec4c4861b0c8e08ec8e7853f0dd500ae0e780a30106051c153813d061e11ec14e87cf05a2244c494857d088e47749ba878b0f1a43143b290c1072e03b49358cc700da01bc3fa80a3029600ac005871321ba47a214ec147054e243c25387fd126a252c078829c88f7051c15380a30d6e483c8b891a5087e111c221874100d61db423d89131252246c1cb86b90aca18944278353071e0f5c21a447b894e1ff44be430f828e0a9c4248857094e0b44434884d0476483a141c0a303f2020c0898011028e0a9c23d8283027a0c3c428884d296a45c43a086e30eda12a4050430f827a051c15380a3061e140403891df20b61e4439f91dd22e2252c487862728c10c3e0a382a708860c3c90788ac8507028c0418147054e22f442e893b0506237223dc1f9022600440a380a308f622f448f885d00e2129c169813523be25c44c486df01e208ec2d9d0c12a8111ee009807d03f2044c15a8147054e055c09e847b1076212425382d310b221a41fc927c88f704f436080a308f6140403891df0dba1b7c82d876521821e448ee85b3122624a448d83970c4a0d4c30f843f086a158c42783d7071d187e3128147054e337407587228b67051c25382d312f9140645484a7117111ee0a382a701e20c3c45482d3053a2322187c13d028e0a9c05180710a02477a0fcc1130022051c15387ff104a) (ReplayFast.packedGroup 6 0x2c4a38cc0f5002d1c5e264871706e20ebc1d48097009d1c5e2c1943c8e2b0bc405f81308e27024c04483ba8de31abc09e80432b7d1bae0a0808d02611b3645f86748d43107c925469f878a517a34bc4c90a291a460ff81308d130a2c83c4681883e486a339c039006a04c2323c5cb2621191631382d30cd5187e3e58f208bcf018c09845c78c3a0aec85745bd810a15e48f9403b83ce5042004c009007516e600488c683f300240fc45b180121cd2296c0090a59034e00480d2838b00240e2457d8012553a2b5c00926cd151600495488a3300249b24501801254ba26fc0092761136600493b689ab00242e344c1801216f2255c0092a6512a60048e0c894700248ac447b801241fa237c00926f111b6004909a88d700248f6445f80122212017c009005d113e00487d887f3002487c43c380121fb21aac009214d0c4e004908085fb002483942fb801241c215ac0090d4104c6004813085073e2ca69423f801200ec19a412f8012055432586550aae43e4256412b806206748c8406d81e25702004c06d01be04bc0048c9907ca0ad4097800919320f9411f812b193e0f0c5fa834919a908fe0978c01001232641f28ce1047e33e41a583c3193d08fe0048c9907ca0ad2097c0db00d904ae1a3844e824b132c189411d83364c8a036cc79001232641ee812500da097c0928009193204bc1aa811d07ca30ca08ec12b023a11bc0749397067630da097c1250012326464f812f045e0f941a38cec825f327c0048c9907ca0d1c619412580120f9c64c406d9a4a08bc6204009898201b434b812b0506002499e815f04b6327c61783e907c6411422f8221068e32b2004c4c1001230bc17d843f08da11ac1178221180a32e499780dd07d500261fc9353185e0a0c03683e107b2002464f86cd024a08bc17e412580da04bc095811d024a32fc60a8cc3198a0dec11f8cc087f301b461782fb17da08bc60242fd8706309a17dc283193e01b417e83e105f60d2c65e42fb85060bf41f08c9f05f608bc1a58c3285f70a0c17e83e105f6327c1a58cec85fb01041fc42fb808201b4095811d26010a0e14183e119060a0c06e82fd17c60cfc17d42fd89820a0c1f182fb045e037419f8c0485f70f0c61b8283078601b465f822f07c633fa141c06d0d2e04ac141825b09820bec62084a3045e349217dc2fb0b520f0c64382fb0772002c34484c100da047409590b70d2e0a0c12d843f0d220bf423d866685fb01b408e812b0d2e096c097833b08f612a417e84ab151a0b8c16e838306e2521443e447b86760fa4822847b186513060368c7885f70fe428b804d05f5128e822845e88f70cec1108cac88bf0884659428380da04ac08e9303050644521fcc06d07f10ad623d8c01067e3382141c4c7050501b615a8c1d00d90ad606f80db056a117c64f447b86860cec5f94283887e124c14142b580da066c15a80df087e44548e9828389920a0a234c4c72a85117e1a0834518010bf621f82fd17a5116e9a8836e87df12648ca42b582be1a7c348868911b24cf40cd916080db30bc0368c9f07860fbc15a8c830676321a15ac2b507c6324a1f7c2b507be324c0368c9f07860ad41eb846908da11ac22d83ef19ea109c5be845e87df3234234846d08d60fbc213823f08362f0222dc3711915113e5fe846d08de338466a834d265a2fca036c2b509ea0f8c626818708d211b4649806d157d0d762208a10862714c433081e70ae10bee234846f07750ad621f82b501be0fac9a38cab185e08a463942b58702113c236846f056a0becabd8cfe85f70ad461786890d2210fc333844f09820bec18983c319f60f641f0863b19ea33e42da84a30bae1eec3de87510ee21e9422d8cf1084e08d61ae80070469116e9a6837b18c61f9460c431388da11bcabd8cd485f730bc19082b5089e10fc11488a708da11bc9a3957b195d0ad661782b505f6037c189843f07d60a0c1de93470b62116c2708229189d116e260845b27ea08a4656445b898205343a387990452116c290852308f64d3462f42fb985e0ad4189814d087e316c6958ced09c23a349fa874701be0a0c2d882fa895733b431d8cea85f71e64290852318dd0ad63448691087e199c15a83d907c2346c69183ef09560bec1b884d8856b053425e83e10d121a4421f8667056a34941ec84ab1a3a0fbc17d842706e2344217dc46908da11ac5288bc0856b0c4c235846f0c7612ac62c84e107b2344c2da84d517760ad49a6837b18ce0bec26ec5230f451356236846b178a0dc415a44ab88d211b423584ab178a2f242218a54895711a4237841506522efa254c4a308d211b45e5841517b5128e20d846908da10645e4447b88da11ac658932f1a05116e236846b196e4cbc68d444f9956113c21f846d08d630bc1148c73265e229a227c3830012304a201c9a7134211044d143fb8a06141c50b43f9825604740744355845e32aa187c13f082e178c2c642fd8c7618fc66842fb85fa0bec9a684d51892076c61442fb89b2078417d42fd984a302460f81d5084e2fe217dcc3b084e30f215acd07084e344a14ec00d009d0a0e9b083ea847f11b42358427178508ee56985d315a107f6a9a938c83f3018c07094f4805301c4934400b80520eb400541618f22416c829415182b2055413c91108057178c20c93ce805300a40158151100656040b041518056)) (q (ReplayFast.packedGroup 6 0x174c3064a439b0e0d247a84a07a8f2003480745eb8bd656d249dc4a10a7224ec15a486b90d6103248bc879122d269e03181cc9343283c1638ac4932f1d640f740af815e029c098486390c60ad2160c2c128662c1234dc2bb0d35265622e86b90cd920de72288371d6926064c08afe93271614a73499184e209b4581498f851e08624c6c67302f5262e1718f2093130aec578498781ea1dda2b5c7150be215aa4c2ca2b058e2ca24c1c68f0cd92606a098b2285830b0415f8a2c92ff25fc6d381891d9925fe0ca818b1abd25a64b48e631c4e062c73d496992d206440c18ecc920b1a3448247ed88261fb240dc81b05c525de1c589770312060c5ef497d8e2a019444e497b9aba2c0c1338aec92ef0e2c5f58185186125d620984172afa29c24b7d20912dd25ce0af817907f30e2c1fc496fa33221e24b5d36f12d525b65748b0f248e2c1a4b5d3d325460cc24b4cec3030e3ea245bc8b7086d259ea5d94d892cb047c034887292c70d346bc496185064a424afc413217a2afa4aecd81068a3d5a2a2c5452aa612b24adc0231b8925662c294d692af37bc72b81d31dc925567238f5104523c3a4a9ceb71aed254650b8a0704d2282a3a2cdcd0e8a380249bc065116e0dba15cc539038d0aae49b82ab14820ae452647399fea1ce4750494f9e6a0d246ba494d95a652d4559494b981e32840f08c2a92932a5c559826915b1251e79e8d7506963cd20ecc1d91b8d250e81c8f4e9283391479e81931ae924fe3e894c720720cfc6b2493b89ca17e2155c2ab058a290a49bc2c3059e0adc5c449358d7219a2499cd451c920cfc72341d198ba074461549319c86074476a41f7857a0b241658a4c83af49cc0fb81dd03ae38c2495c1cf25a624aa497cf211bbe077472147cb8f9639146f081e11e7d24b6aa9817e9257317493a8c0e9253136403e46d586920d0c36a49278be20962492c1432701248e2f891aa922b037448a4921824e152c106491f80c64ed248ed25b20ed246e357910f253d246684c82e2922f14f4256491581be0682489c0630395244643d889f111e1a6c41a490fa22a4a8a309c6ad0c252436263864f0a01242e26384c10bb9242652582651475241e26294b92a1e196c328850081ff03fc223844114ad2196273955286ab0bbc15a835510c9241629e88be8c5718ac15248fd8d1a23f2481cfb71b3e0cfc7e0483b90760712480c6b9267523fe2238a4491db14e447648fd8a7a17c247dc63127a923e635c85ae91ef132c745857091eb15a42ab85f091e7130492f48f1894a125c2b848efa10e4862476c293038d23aead4907a91d338543028e1891cf47ec15248d980120cda464c67302ed231e26c80fa917b1a34147825c90af194c42b48b9a5c6046445c40ad815a029409848b9a832126425448b38be20ad2456c68d051e0962454c00d116521a64348d3d0696383a453c0090665229619b8daa910b0e148e0488187f205f2434ce051c120d1469d45efa14217ba432c62b0959218e8f785f309591fd63fa8ba490c31794132932690bb45cc343939e90b34d2c0d848578cba0ad242acdf90c0637f22f8c5f50be212b2428c1f501460bcc0df829110de04c2426c8b70875212629b82b4908b14c4256483f85220b621e6c29100c60f3241dc291026120c60fa80a305e6196c2ab856909aa12b2416c6510cb60ad219ac3ad066920a669b8df5067e37da412c05f0135207640e88251ffa181c7f948258c0a18247fb482390463f8c1a08fde90470cec1a38fe8820b35a441181051ad5208e19e833f1add208606680d9026120767d68fa90c063e9240cc15f071611ac128852d095920569c582c3058a2862401c55d0d7216c432588029023195426045bba0ce16ea406c0e1019e13620fcc05f03f1201e07080cf0261200e1fc84ac8fff038c06881308ffb18ec3208f408ff7188433347f9894208623fbc1c3002d1fd61328b6e8fdb492458947e7aa1e143a3eed58b0a2d18a631484348fb303ec09847d784b6139428747d583de0a440f947d19db63d6a3e7ce511dbe07547b847bda5123cc23cec1cf20761e7487347bb8516085a3b3d09510c51386435840a807714c401d414f829a01340a742db86d6005a0a7c14f076a0b6a0a7d397029a06040cf837107020dfc1c1819d0776164c1f4814f0f7638841ec876709c239223ddc22f0f75053e1ec814e8f773d8c6f78f79046b0784290939a829f3c947598f31029e138479982351e590b6e0a6819f061a002c0ce84c90096108c8a2814509fe0e0c1c086850d061a2c43e850f264a126c2ee82da8f73148484142db8936032410d87b902621f5407a82da8f73048402f82a505b707bc16d926e8f5f0194030847a8f3b4ab49a5479b88d6086a3ccd03709ca1452391c7230f3238440e98f008f3307540f08dda8eff14dc1b7443388661b6a17fcdd705fd1dae58a8b0d15c62c8c4218aee8e6b189407d44d3876a145a0a6c3d90e6a0dc41c0837f0062132428a851709a613942d683e90ece036c06a814d206e42dc5468f2d1e663cc411acf27046a3ca23b3ce571c9639547108e511c9a053c11a47358e6a013a246d0790cee4cba11ac4b90a420c5421385b50f3612343af86cf04691d160ef873983ba385a39bc2ed0d8211ba39ac3b90a2d1cbe15a866705de0b72391cdcb1d2a076c71b471fa076) (ReplayFast.packedGroup 6 0x2bb439382e30bc60fa46d1472782861c9c35e90b68e4f2494099814301d202f485f85e309e2257c1c0950f114908f65368a69047a29aa214cc3d186d0fc603b88aa82670fc40998cad195d04ce1f88429054e178c27882e3026629d453c8a0314da26a43ef91690cc6110c16c8c5f14e504ce1f8800b08520a9c2f1897709e243643938a8d0e2a04cc47e8ad11562285c4de86b722e223740388741021e52c247ec8fd19564e14304928291fb1c1430494c28e4f1ef42a7810a87e310a41538c930bc625dc27890d9028642ac85f80e9216e02f435e83f1235a32b4035872714ea280c0848a7a8e4f2afc38243f1828642dc35e86830e4e29d453c8a77140629a453883f113511c9e00588fd0fbe41141708017054a016c81a43f1882e4c243c7872707e229ec1698a6b04ca48f247ecad1142e2b544de91b715b1214642882e08853178c27892af11fa3b8c2144caf89e243c405f80c1196123f695781470bc613c465587cb085329d453c88fd14da1f7c2e78caf085229c2657c3e707b647c48704cab9956153a649c3ad0bc64ac44928c9309e232cc7409249157e4a0c6574cb3a06e329418c4cafa7663d5264fc1431155166e1f4859a863329d453c8a6d063229a2649c5e318b70e0ca624bdf8182492caa9817c82a70cdca92815292eb139c1d448fd94ea29b4501919714f5178e28b85a90a2e178c4bb84f10b26454464988fd207629d453c89751dba3dac7278bdf1bcd23f62f1897722a2324cabe83b9001613c403e8c9f00ba40dc34a88fd098e2afc62d4c939926178c2c984f1196232bc81d8a7914da29a41348f311c86377c76a8bdf8a462f7a658ccb114ea29e45368a6914e209a420b8f2a99632a340854caf8bc613c406088650a2a132419a893f28da29d420d8a788bc7178c28b4cad82ae25dc8d68caba1e2016c43745e38b520ee42a78c9309ea13c46558cad157e4a0c53c8a6d14e2280c2f18728995b55f492583ad2a8932ae1dc854f192613d42788ca514ea29e4536949314d1324e0a18e2a98b7393c7b6822f1e5530ee53c826514d125de08c913c8b7f56c44de44f192c225dc28b8c5b060e13a488a917b223a131c07481190286327c2d285ad09e216fc58990870bee41ecabe82b520f20a648a845bf8f7a32648248c3b19263102278c5170b4a0c1c274917b01d2046464f8143222a131c88e8c5b23a6554486c87110b7e31f400681cb194a2c4c3f684f10d1a086ca2b4ca5951a1ef264fc3b92692153c8a8919099331f2c61382d89927063c0f08d84987734cc0c78dc295db410c5fc8c3b1e81098e138826315d9316e62d8f2a991b11bc2564c8b8be2096a643d3ef06624dbc277825a866b0ee49a48334990735441a28e8e98c7318c69781950312374a63ec4e920d131e615a85b90bf131ce00680fb0ce531be264910a98cf2f141a48d851a8a07846994c639bfa34dc0c68dd089e3492c27893e107aa4424207485590aa37fa62fc3db2559316e6bf818f1c9d27de22289f698b34864278d07b0e22102420584f127c1313e1a4833b1b2d0316abe817727a605e40629552989b15ec8ad4c4980e2417a620c2231c8130f6add8e77045a3a8a61dc22f1c8930de7368fa504623f4a5fcd0431e412c7695682dc8e8b12845fc4739963a2b420b2c73902ca1d12619cf8d1d0930c66188e8682cb078c0b24c31a02208a47c74c2f848e0a340984c298d2a23f2605c48f225d2a865508c0a9827304ca43452d899614b43258570983b07bc60e81f2811b02349c947d98cee41e2180c2ed06020b443ec4c27a0760a2c3e54c258ade07bc0f982d525dd212646d82d125dd14ce2998848983f4d2c0f74a9d839e2a7260ec1b505b93066a789258982b392c78982291ec5167e58a821c8a8b167c2a24c1398263ed419d8fbe98270d041a38fae954314245508ba898172a8455748b385e222ca604d14f21ce19c25f7c02317dd30162fa919498030dc421a4a9d91b640ea314c3c90c512a6e54e8a9b0c9229f25fec44715992fe6249857097eb2fd450143fb87f629842848a148fbf1f7ca5b8f2f0c063cca5faca7514f61a6c5354bf3942a2b5c567869b15452fbe0108dc297d7498c44a4aa18a0e140c558408da58e00c4962808d04150c7e9e984f3063d07767278de703ba3ce22aac555256103fe23880fe8fef055c3fb412f8ad204ba46ec2c311b910b6221842c943f02fca33400197d60002160c2bd143d07de0fb82c0917307fc45c48678d5a219a461d2bb11851fbe5f587ee931f2a8463a45c98b92263a5f6c139219d1a7e316869e8e2f1c5c0a746eb85e61baa322c6bd0c890f360f383cc97d7508c00543f982be0fe25f2c46524651e7e09a879e97c71ab494744df85e6137a5efc1e127352f4e2fb93dc82e7421c0b98780979726145814bc59c8e3d3c0f08de297874b540dd8780922f0ee400589169777017c031847a97133dac7a48edd0e1e379a5bec5a50b5a1b6a5b7c259287e21ca493c92702aa0952487c90f0a292cb60f781cd162b07bc14581f2961f0d0c7d74b079f663ef419f8d9a95df13542064ad385aa073252acc8f14aa31fa550c38b030630aa531c0f514c528ee525826b14752a5606092490d321512548c13729224f3c2f18a8e94af2a445698ad128d62a8252ac34917dd29465b28b2d16c651ac59c4a458d4a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f6eae18a16840f204c1034817902e2f6a631cad915a2111c50b4c3d8dae4f4a5d3d23f07752dd61ba8670836f05a40db8157002d297e90c907b25c928260d2827925c90aa61548a088be317c44f046d7a29e3a043f79511040d006692e80190dae4b3a4c8c81320d925fe870869912fd252644891ac8c27140c2cc93950c250a6e178833112d612ac9b78333093600dc14d482985da0bbc2f5422795b20b3450b418d9292264411388291c46063472f45ebab2e51cc2f54a3fa7a605dca738035075128ee2819538840b1a1c10249e1aa0209f24a4cd4b1322252214dc131053608724c8c2250462364c0c98fa093034a1c56b497f818210344a6c685129915160af87110716103c342854492a314142cc431d86ea0c724a6c68d0d2a218a4a4cd571d56063471748299aae089c6a345598bb2192c2dc8558902b2054414822726b520a67ce82251d4520567fb8f85045239da3b3c68d0d2a1a6443147359322575a2dfc17907f2189c2df4729891e126424d821d124516fe0af838b02f205dc46483f9001a1cd22a9d3cd220a400c1a290148a532dd45d6426784ce2542084c1090ac61d9a135c925151906269589036821304240d489250312159c3944189876a04240d480bd082624941dc800b25d606242af855318761c9c6a185bf102a14a44a441898212249497581a9017a104c41483b9256240dc393826b18c6358ca6e82670312078c0388447296a27ca133ca3b04e6099c51f43198632260240ac8150e4d16fe39385bf00e22542239c6070c12387a18cc319174e0b3c5234319858a0b0c52f4029827a00a2135c3b908e625442df83191292104c16780710a5106266b18c630312078c4bf82df05164444a6e9103147601c44f0826b13e120a61c48767821206a44928729a56240dc546810925d514a64a885bf29b61444014810f0a5104260d08729039e24942d4859308e6474c64c8307021218d416a821d22222a34649894d120639943b38828929b073c2c983771879042664c82a70b5211cc394892505ba324c1838413194a444458a806b084653242a3894d296a04245054ca5951a532264cc5a908e61ca42d285ad03e60e1c64c83e30cdd32660f9955103da49dc4858aec9927107c6494729924a16a41dc8729060e06842398a8d019a0364178911112523264aeb4c0d981a3b8a394c9250b5213d41dc8307034211cc20980cd01b232941789111206e24a464c85df14da29e43948a02994b0ee463a89290f7a0ed418c4c93875a55ea5bccb7904c22e6a5bfc009026208fc04980168feb1fd4130826f16fd30ee2f890369077421424245e780be179a131c263187510aea0c883a87e7033449443b388560ecc1f941db915e42620c4cd6318c6076c0c44c87960a0fdc59144f1853213c2636ca7507ee29b262fcf411e7e18ec79d4c4f9bd60d2c699469b937226644df869b135d30f67918d731e6235b479349c9938e0fdc4e4442b9f6a10ac6ca496580424b9a0cac12712c906266ac819503123aba61bca05035e28225e7c62705b12bbe53694b514e9205e2228bce8ccb00740118d4886bb111c1ae447388e619949588aef187a48646d544738cca540c9588aef02be0e2c86c84730cca4ac45778c3d186d11ce35f8145102e11ca61ed5cf249130de4b08abe95df19949588925206e2a343328aef1fa236641a58fb097f317642ed84ac95df2bbc7da834d1b292bbe1a383491b3919961da866491fb219425688bf15dd1d9e84b8c848ccb199449280bd14d623f4546895f27a61d9ca364b0f845e3f0a3b3c0bd124a23f4546895f0ecd29ae264911491fb1994274917b19fa23f424984c714d616942d6815b17f2094410e88ad056929ae47e84c70926086c0ad495f8b0a2faa47ed1150cc92296452822f0446351a452cd930442355a332c92511fa132433288a5151919963328f2a91fb19944928f2b151a23f4a364665860e0ee4005895f0cca13248a385a50b5a55444c6ca95157d25ee9248abe92bf25dc83b89250ecd24be6278b0f1b2923f61d683be91bb161446148a5a22a1e623b3ca8d2afa2afc138826d28b1157625e87671f11151e568826f155904ce2a38f88817b02f42ae896102660c345368a79238643644bb81450e2a29c4534841904d23caa3e2cfc70c063f2a393c97b1b791bb62838b248ccb35cc79183491e5518ce1bf91c0817b02f43198381298918ce05e85e38b52145a05ec133061a43644bb81450e2a3294099814501d202f44448705299e15741a694c28abb134c09944f18a7218ca239c3f913190efe7408c86826711cc278855d054e280c53c872714da29d409982e305b209bc33283bf0e821bb46948a73255a0f1453884172741157623984f114f21c9c5368a7514060afc137841b1f4911ce39384f108e643c405f80c1151a24c2239c133114a23f432d86510e4e0b6463682a70a7e178c27890d9001611cc2ae87df15a2285c55889bd15aa45a43e284431576460c565455d8aa215744978215124511ce09988a511fa19943938c6d0bc613c454687df1e563cb45688a17156226f423980712042043c46e48fd8e4e23f487880bf151a03042788931957e3caa47ecaed028e229439381330caa192c26585d911fa2a342ab84ad0be20fe481b492f8aa221e445948fd925e3c842a78930914b1c9c27882e3102a) (ReplayFast.packedGroup 6 0x44c43d497d811e25f251ecaf1056628824bec3b9272225240ab8159028e206c11d81ee8cd31a1434691f107ce19a222dcb1308b525b61b781b08e5f4bbc0d8452d8d1a1a0c296445b95ce2f544b683f715f6491c57e443180ca10c422d408f811e02ac51e4717843a1a4e38b9484811f023c1f28a3d008e0fa41c08dd903de51c45dd82ed0d321a2c34e86930e5d1c5e023893b02b225f4032821705de11ea1f7d11107de249a0b2d4f70e29023e51e80c9076e0ebc1bf8a3d014e0ee40268717011e0fa40a0809d07c20f645c0950702ca320c176838d0262306417041659a560592641c141013a0b641778131183334b41488155101230625c0d32d271e17ccade4a3d870628f25bdc15702b2206c0a34a3d8282023c9d192d090a74ab442948b18c12518a051c8b10145261624d84930a1e3362162cb81147a11145bd42c3930a0b141618a6491ff52d447f4b6d84ca2db2600d03b10be21b2463cd911aaa08a46e0408f81b6023c0a383831291023e1c083d907ca231c1c1808e97af360c1a18f58916b320c6a748b19a4a34c41a18d2e81472f340518bd71d3d028e57782291b1a0d147c9408f87b2036c06f8141077202c49c88949011e055c0519471275240ec40d9507116222d41db827704f64f0421e8809248e21da463c0db019605040ac92f7102a30044a48891118e0bea40ac2ef02b20a3444882fc8c5b4ab487381cb0c5a10d20b2c3810cde059440a8cc7162e300683e8c009a63363c6df4d2f9d2640941148f969a4b0d041a68aef1907362c1148db497af08a47cd4b2d9d4a40cc1148f9e95233e54748822920451fe658a87f9165925b64b68bd4942711f4a6f94bb07ee2aa45588aa126b11426284850717ad11f623e8a13290253ca23eca1329764e84550847d1561284e5688a13155a2b3c2818a908e730fdc39c4aef99060d341a08d4e930f29e453a841b15dd1c5e2648716913b4b5c4c392d487f7260469283fa81eb01340a0924b112222743bb80f500c632c45e94717a0621c5a58bca25162d34b607a889c9a570e046ec8c538f962c4a547c817250a10645e48c5317811e26a3f8a4a88fb11f49ac878f151e1f243c449e38bca278a692c445088e2b1a5d0c3550a3129ce85182492ad511065398a75088229ea47fc8ff1741348ea708e528bdf492c2f74d1d83a231ea68dc167247d344e10d8814996f180c65b4bf397e61e6a520cf6d1e2e08a472742cb94820b2c50c4d1180e22992687c2211e1d341e6dc8d8d045235425d8c46108ca119c5d84cfb88a248ea5feccfb187506ce6ef8e431daa3c9c0d98f22953f295c5ed8a9f00da2ff44054d03a32a1ca49624cff870233f62b3823a8fa73c9c76a95910fa532ee1788829151a32ea67dc81912452eee5dd8016904b07fc4124ce3870a0dd421b4cdd99ba338c116822b1d4d200e2a8880299831d9ca1a4af98d7650da155c2ab15f12f9601a8cc092970b4c989492b9256252a45cc121117124ee0ac8016908b055c42248c180160ee4460489380160ee444949058d2a241229ac535127525f60a0897c921b1964486480382aa200a40cc159103107f60fe929685d30ba45f2417382e64fba67cd4dd29b5246e20d891a99ef2b2c2218ad0962f2c8c58b8445144d296603a816d1189205e40b8a5d14ca110452c4cf58436396a0cac19519152f5656d83f715bd0006a8787450001290616682c914f50ac616482c10562290240bc817088e110c5ea4cf19442289c514884b133533b6298944923a12b9e57383f715d133ae13d903c97af2f5c1fb8ba899c739e41178ffa8ecf1a143b34ce192c2442c18347c7827a1f1a66ed0411f4d33660bf81a699ab1a14a5147c58f8a3f12668cfd91f9e180c7ea418d831a352a663cff1205e08c474e4cc58062013a51fc7110ce228fa661c5b50b6e3c52660c1ff02ed2f365e68db8997f05a444a4cb79ca632961148f1a98e722540bf45f18be209f2411c28d05b901ce41180731fc1120624086c4989f092414782b4987b39440598f4a97e70bbc10b429b85ba0bbc14d423b81b608ea2acc6550ab128267ae952d1b0d08ee657823b1411229e9b188a68d37313c6f1423b847607a49d184c50d36143c273947d2b0632948d64a09898a1a6c11d850f09ce0e249d1947d235a02240a38016919f32c497246d7a8da1b5c1a4954c847708ec262850f09ce126c28b8181196e07a40e790d704f2233c5f780df21b633dc9dc48cf8436255236bcd7706863d0a34dc19b221508ee11d92968b2331cc0bd423b8ada08ea14dc131119e0ad211dc6d70ade32dc0f3853f04be156c1c28591141230f4a68829b05da0b4418188f32a524134659869b17e6318c2818be31eee503c11d429b8b2209f4a6280e5197e0eac2408421053532fe00583bb0d8a0e8c2b5496ba81a25aa504c6d7141132f64d689af28d626fa36bccb703ce15b436b9296996f15bc6578cb721aa131428783850936139c2728c0b06ea4eec211946d129e17ac33b8cb9a1fe0faa65bccaf07760dd4262800b0a1e4cc4273849d075115ae2b5827c8c2717943094cb1a29e32c2199d525012a02641994cb3aa123dba658c6d71d02123c9f34caf81be5312656cdaf045236220c2ce571d7a06146c348bf917e492202fc05f195700dc04d4ca58112005a64cc64b0caa1402649c4231109)) (q (ReplayFast.packedGroup 6 0x3341ee83e301160ee428b82ed015a0e241c6896128de0b849e582910112074c2208b2c81170504023802505da033426c83e307ba0f4c2118049119a023c1dc9271071a0684448801705c24864410838902d24ab4a378291075e24fc3b5808b011a289440b82650589023654888a5067e30c2045c9031b4218ec58340258282012446682a7011e0b8c27f8025017a104c03b404584c209bc5c1402582820124023944d07e2012402381a1289a0b6417788911042016400b816f02820e2441f82e307ba0f8c8b5862706ee14f41e9946f221217342568169004a233490c818104fe18d4047809d292e24fc7338e6501660112044d4c307f61f3a03bc3b90a2e258423e826719f242e409c9297296a0ccc53f8887156101260248389008d0196aa593b9195a22d4114833b1f850126023807b009202940234049808e02ac0238077011e0ee406f804904fa4f04a62404981be09ec171804708ba0124032861505b2050405882fb107e205413f86350302023c1dc8377075e233c9d481a5002e55fc48684e7004a12b404e84af011601141a480b8808b12bc4a18045202e3a0c0448e34808b32b400d804481171c1461980b31d423a5c71e8089a0c64c2a032d2492a0e0f6c884404984f6050405882fb107e0edc065808f07720ebc02680492b06066c4684049809a06940aa801700920224a6189430696533a026d2192af60692023c047028e22440238147044e0504045881f00ca013438a801700c607aa026c227008e4abc03291ad009a089c045881f008e051c04783b9011a185400b871701ea029c1ed95bd2a0e1a642ac925e814f46b411380470116207c0328147014d03d60a380170e0e041406087e90a2e2a3407a4105828e0f6c0f895bd0d322eea07ac147015e32ec2f58fab1d863e8c6f98f7b1f523eb486f8bbb1de2136c18885b717ba1d1a057c6692ade19ba053c01724de1a4c72d4065a35a022c0238147014e019417880f480cb089c02392af0116089c0538615043646b40268065103e011c0a3808f015e0f6cade86990be62a345dd955b2b2206ca057c0a7044e18540238cf4814f022c03283b7235a01341138047028e050405380bf0e2a34b408284cb21ee02ba082c141028e1c5440f801700c6075c08240a7844e011c957808d81160edc8d6804d044e207c0238147077202349628517151a3aec4984065a35a022c0238147014e0bc407a8047028e029c045822702821c5440f801700ca166c0238147014e022c11381410e2a207c00b806303b20edc082cb130851029e1138047255e46b402682270116207c023814702820414053801707b64114ade95070d322e04546877717760e4430f80650fa5029e02391ad044e022c40f8147011a0edc053408d809a0bcc5dd808c814f011c11391ad009a0ee496287cb1626029a082c227008e46b402681410f96032408281310d161a74177898f17e608f2082c047044e051c696926e818733b49ae40af92464bec1f740a78a2e1f2c75d87271425022e06e91ac8113399c22d4047876e022c05380af008e022c061814101120bb423d408988f61a64345869d025215bc14d4047815e022c061814101121c54045804d008e02bc1138089020a030c0a082ed273e1a1c44a81770d461f743bb82d1266a0ebc75d820e8113011c0449471002d0416057808f0282041417986990d161a74094829b184a06c2082c08b018611ea057c08b0186089c08282cb015e0324176804702820ee40988089002e0e3447842cb828221044488714815f041404582270282029c1c680af10a22172057c0c3020a0bb4045804d015e089c0a080a70eee011c0bb87dd00820ee41d78ebb157e4a0c16540af820a0bb404580c301a202ba165c1d30595041604580a7020a0134061808f02820ee405883af0eee4cb428b915e820b022c06180d1015e02c617782d88117089c045842328f5022e0a08227077204141d984a70a7e02c4044808b002e145c0aa856f1a86227c447883525262262253c22728f604141d7814129d2030c04783dd07a60e3c253884903dd129e4298c1e820b129c3ed83b9044e02f428b841f0186023c0a080cd0dda1bac1768821114e0224448926d108204123edc3af0772129c11380bd0a2e030c04783dd07a60e3c37682ed104222444b0879d10d91bb65bd8948894f089c1d9c1410162513444840c3876e030a165ca6714de4ecc8f041d383a64e22107ca5717b604e454d86e9157a2a5c54588431589074ea1286ec8187030c9c882a7044e074c1e6838d041e0b449cf86850d460e3402687dd10ba14fc1d780dd059605549d48ebb2492202448842cb809a048c08f87db1a063aec81b8a9e841f0ee447882ca83a7030c9c8804d008e048c11387dd071a074ca388bbb03dd074e02682e11a5a0a4460040c3a72201341dc851727220134113808f03a60f341ba820f0ade0b7413f8d2d01862a340d9420f809a0b641718d2d0186198410741d3875e4e440268123023e0a9c04781d31a5a1f6c16c82dd10b207ba0e9c15710be51c481d8986820b0ecc1318d4d020a074c434443d876635341178552859734b417042439436280c5138a2b04862872113c0db076e25f421e814712910636689818d044e0b2c20d8a74887b09ec13b83b9054e2524ac0843d111e2264449883510ee1acc036888b094e) (ReplayFast.packedGroup 6 0x4114094868b02361a6417680df07b6048c647840d07ce120c03b4123a596048c176881a8c7b06040e783e918fe02cc61546379ca237a40f08f708c3f05b461d461b805a11ea208c4cb08223262308c4c50fcd1736007800b08be22aa2e1d0cd0e460cf46e441a7834e02f22dbc71921d11686342824917e5162e357841b008618da2afc4ff162515664a684088aa739241a18d448aa30f1c589453d8a1606aa295c19b18dd031e06388ce8a13145c88a810889f7198447b44f1801e542a277c19d09d700c484e44db8062013a1f9c0d9001e0fca054d3df053a02a425144cda7be01f402b847a8963035c0658928811b218c04644af8d0a13ea253c6570c9a130464644a58d621832099c4bd0265125e1d5934a88fb1d241914311803e4b64188446988d2036c26684c5298911a600783890abe132c2628569070a0dd424b84690a7e4abc3ef847c88d315a42658468892f15a4265830d08d111f615382e10cee205c23e8497003226945308a652b12297224bc49713fa28049c389f8892f04d40388b1b164249f4594447d9bf6386c1178dce88d30b8c576445b9cea18243038eaa888306ac05e44118d72131c32585510b42204464643f7a1424ab410b4399a47e551200cc411145600641cc8a2107ee28a4281826f1e5d1046515839914420fdc51486b5001e266c09d883d107213d413788df297a19f42ba85770e7a1cfc3e487b3148a183413a85988033097c515800f13360e6451083f71452006451384750756288a1fbc3b507ee28aa1ccc39914550fde00c8a26873300649f58a268033106c00c8a2907ee0e64ae98a2087ef28741fb8a03001e266c0968a2a87ef006451491b514420e661fb826f14550066515800f0b2611c400c8a2104de33c200cc3992be200621ccc0190c6a28ac007899b027a4fec3c887b3107a20e450189510a0a3bcca9c85750aee09d625c85d10f450066515800f133604f49fd87970e8628b42208a1d0ba60e64510801904ea280c28295388033003c4cd813d27f611043c8905b0f16431450d84110af6434c04193330f82006404f4441945a28ac007899b027a2182208d05314350ffe1ff86b328110ffe56786ad15a10feea5787e2861f07bcad681b905b9090679180b31c8507ee7a880b31cad06be3438982810f0ee44de83b9076a26e43578087136a4ac420f80c124c226dc0d781fb24060a9c036899883f726e485689b0835f0ee412f892504de26c2043c3b5077226f44dc86af010e26fc35c81af0b5e44b44d88583135604fc32489b2810f0ee44dc8635010e1c944d8830f1379021e1dc89bf1332021c1dc89bd136216144d58583136609bc1fd4087877216144d582eb0b0626cc0438573137e11941f689252ba6097c4de89ad197a278c35280bb07fe1c7439587a103f6090430d81ad042223ec4db43ff8772160c4d985730ef61db41ff41af8e4a249412f83b90b0a26ac2c189b3010e480ca8295d305a626a44d689af035e48f438d81fa87f710449f643f1801a013e007804e823b04741f7c0db2989047606d8f491c9e02cca6684691eda393c647823114823ce408e824528de00d417e43b7923e032c06b869108550ece02d81e5074f003c03e438d88960f1446584830d1a501219bc2b5049215f2196c04b21b10c4600f8f8880770e942c7858b0b0614ac34e868f0d2a055c0f383cd024a2114936803b001a173417e83d308f6248c4c280bc85f70ccc338409b805a026a165c333252d0b161968cc085870b0c1a0834d1b6906ce57781b31aa50b0e81283431b7d0b069e9896a85633d446c3834b1eed0956357825484cf14e40e442558d662c9211ec67d27b1089e1618bad059e292a107c8ed04060ad20f5c4eb074d06ce1a18e92831b2f5c1a0896282ef50e4580416f870e19ba0a8c2c1056228f20a0c63f0ffa3de2082cf710c7a3dca07ac46b09e20ad2074c4b909623dda058c1b1109e1dfc33340af880e13bc2e185f8815b095460291aa814f12f4a658c84814b3cdc79a833b1e71023e87686d6811b16e419b4065a7721b54032407b99ee285a026caa10a121ce2024c5030c21011e0aa803d002d00963338bcf0cdd003e024804d0772145c01280bf011e011c24f8155094a125c0078159124e503412f833703f9011e04780470282009405f82f1075e136400b807b007a4a5a03dc0bf28fa32bc1df404d804a02fc0a0804705e2136413c8151002e05ac0d04025804a01260558046804b011c03d8025028e011c0a0804907e20124052861504360134012808f07720edc04693c123b244ac342924921c21c441ed818d1b4502960268049004a023c1dc83b7075e02349e091d90dae368c38883310936302c10d818c811b013413e408b8dae4b24a62404d876e032c13d8049004a023c1dc804d0d320e2c647815f034a01dc870886507b652e4057882914a901de1778b13056231ea026c0cb04f6011c0248025028e023c0a083b909b2005c1d78389009a185403b957f10ca12b426380af03ee02264a78f3880ef069401e950707b64ee46d182310aa5013602686d680930f8c06f8423083e104c0128047011e0ee4ab9804900ee0e24a6081f680930f8c06f81ab2b3633d2012c0470156011c03d8049008e05040128089103e03a486c80bd11121f8442e838d03421a0c47382e08113009402480470846))) (q (q (ReplayFast.packedGroup 6 0x68a3fbc1a1017918867348e6b084e39ba143c0ef050d06466b98f2f068a3c920c5c019026e04d44e341838316060c0c88ed283173aa40c58e2c80a3014431047e980a22032393c0510e4d1f9e02888068c37014430d45cd80a21732105c0510415104602884108f5f01443d744cd80a213322f3c0510bcd129e02884a6811b0144046455980a21562054c05101510cde02883368fc7014461740f580a203d23eec051189d1f6e0288ba08fa701445dd459180a216423e7c05111f91f1e0288b7e8857014421547b980a231e2296c0510a5914ce02885328f430144416453580a214d23cdc05110ad1e5e028890c8eff014446c477b80a223ca3bbc05110411dae02887fe8eb30144483474d80a222023a4c05111911d0e02888028ce70144339423f80a208fa2dcc0510b7107e602881f88b6301442d840d380a2034a2bec0510af9146602885188a03014428044d980a2136226ac05109a9130602884c08957014425544a980a212a2251c05109451ce6028877688f7014423d446f80a211ba235c05108d5117e028845e805f0144017444f80a2113a17ec05105f90ad602882b482630144098472b80a21ae4312846e8e0349841e294ec8db301441dc800b2132113c5fc46cb80664272338c0510bce0732097c051025d18be3fb862e87170d8433841cb8922131460687ca812301440e581c71226024417e423da7d2140c11e42a5828a0a9218accbf11850c46028800f01c6128a179c377122d0bbe0c6827c841f014410742ed942a01c453b421f80961c620f1c31500a61b2a03bc371075101460288ca725f230aa028c3e900a201dc4958c2b18fe0e2c0c380b28237003c1dd405180a21cac63f82ef05e631ec62e92ef1912087c8e892cb038e3284607851b0976078c17782ed023630ac18880a7058e262210fc077043e33f40f9421f98f631d497b821f18e1014639c81ad0e5631fc03b811b1a3a31ec6158bef181e32842c487010db201441c28c948e7301dc08d853f0e5606b40ec8c7f1856130c60747378096005a395cc9d0e56328403b8c2b023624ac2d492f718e20bbc17682d9044208ec120472b98fe30ac08d8077181e24ac261c4c300423e24380874d21bd1ca600789e48e4f16b42d2890a8e4b0e3c1d6934a8de704dc97f42eb85d61bcc85847238d5a20aa2dbc1470b6d1a4e25e8692896301dc25845c989361722133c26723390c4e03b8312876f1aec1db45a18d2a168238dc2d32b1d0e3620e838c8e1f08045034633806a2092314c13f001e1f1a2fcc18119c115160aa85448b93124c314457f80ee24a224fc49f0e5115ce00789a889bf12b41b3891688670efc92543b78c4a3ee2180c145244d0a96211887c841f179c0e441c5aa060ee400586b90cce176445d418d924a036c49280df0011021e0c693e280130714ae991b50e36002490189250286032c39289930b0615cc360912d05da534404382d10eb207bc1da838328ee5392043d4d1010e4ac489683b9041e24a481d8a7914d229bc5388419284d071638d80090e4a15fc2c092b10772002c66095bd07b20f6c268403fa3a644ca004c5a52406002416995d3042e2494176950501be036c8da9551038a551c01f83db07b20a5652080b904870d244aa41c5876e31f201fd1b50b4a480c00482d32ba6085c1dc892505da541425880cb01be1c6c3608143038a40ec01f868d09ca145426484c721320dcc0d8403faa0a0bb415a8857081a193ca948b131481002690195d3236a002426485150e6e172427291152aa2451c1c182ed0d821694485871b124a050c1dc800b01be032c31988dd048600343f9936d007d090e00b85e703de00fe81d829480131b041d682ed124a574c2d2879b0196037c06d890b2406050c1dc800b007e24a403c82d1002e0a949e380fb0012090a152d57b04870194520403fa36a554439189250196037c17686c10b4a242c38d92032ba6050c1dc800b007e07bc2f380170fe60254461817509be0c049e384510bf210cc1f5403f8286574c90191b5124a097c38d82ed0d82169448580db01be1e6c1219551076a1c8c06583b905c20a9481d803f0e1e298a01fc00b007e005a152c9250196480c0a182ed076e2374215403f98fa40ec01f8121054a1c3e34682958fda2902121d551076a1b041d685a509ea0bb42c984e70e220e6411f90ed066200349e387f303920dbc07d903b04fe0a5412182b50bbe1c9c4a994cd0692231c69a870f1ac22592393ca75275629e2391d1b523a51c6e2d489250e2f0e0406f83ee8147037c0514707a5a64744313846f297101360268f2e8ddb54540d546eb9cc212b436ac16d043518862b4862110c5041e82e81068d3b07cc56981ee8d33003c4e0469380a632143dc852103c20c4422280a68d2307d452f468b9152013a32bc3730ce119261d6814e8c7b088478f453d83460fe4a4b44838df2348c301895687e7421c40c93ee85e301dc1f940ff81fe296a140c10514f5082e8a8820b0a7a05fa11cc44713ed0746a1d89750a1d05062b1816e82534b94496410598be05040824123985246aa03bcc2b00ee4be4653411b904e036c4c7407780ee048c08d8c74824701dc17882ed1519046e17890450716057c34c82ed13c101de03b863d25960bc4822838b05de048c63a8c5d18e231ec140823903a22b9203bc63d05e2) (ReplayFast.packedGroup 6 0x5642e0864f0cb2198c1798461071e41141b1802f10f21122017c66305e611841c78659208a056432788b306d60d7c12485c127920d8c232801708920424071802e88c3118487b43378b82118426786590c9e056443c835f043217d4128815910f20cdc2d785150c920682230c4870b82133c0ac84610b82086c14584cf02b2118a243c5c104360a2c267815910f2118e1af837118510bce87b828b08c6198c32c864f0b82176c0e2846f05e511f66bb80b31a89119e00d880288cb1964327815907f209442998bf888c7176c2e090f704360a2c0ac837718520d7c230c587089313fc1dd43638b0e0d8c459442184a215f2175ce5104563cb2001c00305d50f46001906a8783000c8fc43b180061b421afc6590c9e0ad21abc0df067f03740d5432b92762dba191c00f001623d215dc6270a3105f6339817c82bb3f6473782291ef902ae1ec83e121b210e2046c69f0ecd015626384c10959000e00184211921001e47788ce800711f402a83db05760d240ae808d000602ac5f340038006008c046837707122fdc3a78c028007002c046831300060234233846308ca0ddc98787470ea21dc41e0800706b2005c0198cee82bb02340018cf302ba2fea15dc2bb06922f8215dc003186a02340aec03301560c4c002c00b002d000e0ae833b02ba0014001833d1a3d0576002800302ba339c1a08cde800b000c0ae808d0576337c002875d0d922034628834309de2fc215dc08d06ee0ec400182bb0eaa1d7c19d8d2106ae341215dc4f500060cfc406833b0575000e02a83d102ba000c046805519b60cf419f8d1717f60ec49bd8d1918aa20343aa875f06ae0ddc6804005811a0e241bb844919d1000e0468383000a000c02a83e319bd001600180050ee61b24406815d18a202341a1834117e213bc67340058006023402a846708c611941e08317000e0014245848906561d543af835f07d21e0a001c33b00061d1c36384608007118c23284bf07820c5c0018487064512fe3b986c908c30cfc406833d057610861f1805487630e2404642bb811a2ffc62b84ef1a3d0abe26586550aae16e4256408d811a0ec4157847d0642015433f846508c20f9c1ed83e30cee4c7421a84370d1a1a0c08a811f24c22ec45298bc9171e0ebc1d6859b057627d45e3853f0a5a547c67e8b96811b0ec4157805508ce118c232846112e20f6c5e08bb90b36132cade84790c2a177434a832f01190ec602a846708c611941d583b107b62ebc21084be8763015415783e707b648bc18042af86e601541ed83e307620abc289839b08f1144e1b9805507b60f8c1d882af023612feab69144871b0e3434284be8797102466a840a855f0f2c8e0846708ca0eac5d98b91228a11942338463175e4ab45c5867f0d762edc5da8a4f055e20021e5c46308ca11845d8836117810ec61e583b1076a0d845d843cb876a0ee4005805507c60f6c1b9846708c611841d68bb90d3e144c26383cb09ce1562289c46108ce0eb402a83db06e6118c5dc92ad171a1a7c1f1907b16ee0ee400583750a261d9ca8187008a27015423384610bb62ef4a358bbe8763119c231846508c22f041d88bae897f1a0c380408d899619542ab864b011912e626385ad08de145223ecc8102bb0fa402ac0550972057423e8c2319520dfc1b88c2122ce306a23ec38300a911261ab8cd680ab144c3c28775003a1d6c00787a7195205741bb822f00aa349c3a78d0880ab32a425f83230e961e1c3a3875102ba118c230847d08923434664863f00aa333c63581e509611e9e0ae8ca9188611f462347858a2612e40ae878519511dd628984b902ba32a43ba8785982e33a467291670f070ddc66b47758f0a144c0ae87831a4e310c011874f0ee91e0e3c18c3f02ba32a4011847d18060374690478382ba32a43c18c03188e036c1178cc88f0732a4aaa847d068e1e0c011875106ae0cec6228be11872505c61a47858a2612e43ad8023180d1dd61bb8d0888fb12fc23e475b995212fc25c815d1846308423ec47d2aa91d3e9ab83568a2712e41c38c10897332a43a784b90a2600848a183230eb61d2c3c395550eea34041b98d148eeb144c654874f07aa008425c83230e961e1caaa87471df2310c1188229199a32d483c868904fe4c5c63445138a260f6428988150e9e32a43d38d012ab21dd43c2955506fe34223d3c3710a272054654874f19ae144c40a8cd70e9e0574654846708ca2044672863b2aaa1e1c3d387e518c2206c24b83b706c20f145db481b90360d841e28bb09037019c29d815d08c61194230913717822f44884923090232054408451399b64d14289481599521d3c640837f08ce4c6c3b08787192d20461b98cd6901b119c23293f08e9f0574651451386e633920aec3811902057465484bf0eb60e24608415d87020dd440683891952306c66b815d070a34220aec15d19de0cfc5fb80dd1021057640a8c392abe1d1c3b895591a021d3c381863507a611a468283471a1616a4273851326ba06040ae8c64902b118c23094eb2abd1d6ea14875b2705204625f802106461d1c3a894291a0a0cec677480d995230b467f822f18ed20260e8933e900f124425085310a6a22ea3a6c1452b3d1bce339874c8d631ac4ab386f2882319840a384108fdb139c3f64803897a46047c447ff9c9e3dac6f38f670d263d7a3fec14f0062)) (q (ReplayFast.packedGroup 6 0x14c4a0c88db001e1c1c35d8808847f49b4298941900c60bf2105c009034907ae0078ba683b7195c1dd41d5801e002c85e8033053a005a0aecaff07f62b7a099cb1f296a2c0208bc3eb09aa32e201cc6af020d006e01683a880130ed4004401385ba2c5417140098b520ee40058013022e07ac8da80091a8a0d2472383e907ca076c00d85eb05ba391200dc3d907ca39449568a8e8013004c08b81eb001246d42d481810772002c00d80b31e9e0f641f483e51ef2076c7b88231151e2c7479f400982ba00e446e81a104f2035c06585a90772073c2bf903b00121f2a00dc013022e057401c88dd034209e406b80cb0b520ee400d81cf03be07540f0857f209e3784004c5e70392002435c85348037045c28581810166082c1f48d77003604cc393420b822e06042c9820b1b0e07ec390852104730dc47b1420b8026045c0f5818101662c4c0ae8039034209e42d485930462082c1f28d7712aa02243908217162a0a2c1be87528417004c08b81eb030208c4114815d0072068413c85a90772002c2c981db041635c46c083f7151d082e390801b0a461574b088edf0f763cea0f5c15d007206842d481810772164c7b58e4f006e35fc08e801b07d20f947b6855d1ecd045e009815d0a1a067c08b85a90772002c064804b01aa1f4c00b84d903de1c7a08bce4f1e5608bc110822b1eda3c5c79c805b805e334a009c15d007214342d481810772002c2c980131ed6393c25e803700b61c842a48d7f0f52067c3818f2b0b1208bc7a483e91ed9016e28d85210a461d9c7af8edd00ce016c0d0811d07b221aa02dc6cd0066005a01bc2a92505004e02d8013001a07aa009c05b02ba00e4286850b0772002c08b8013080e07ac019803703420f1c1e288790b5a0d5407d82fc83d70eb4876401380b6142c2d4815d0026045c20683ad00724e5c7ff850d0772002c3b38905011a06840f5811505f907ae1dc800b0f8e03ec0dd82910a9e1f2c33491eb162e07dc04483e51e75045e08f8117075a08fa02dc0c10026057428685a90772002c207840b120a0f64105805b03d5082e1dc800b02ba102c1ec801700961b5a0f5c3d5071d004e1bb815d007214342d4850b0772002c0098399153a03040f581ef0aa23304105800d06da43b2105c50b0a1a0ee40058cc10a6e16a40ae803907322a740f581ef003246d40c5835309ea005c025832f006e068412f827904360bf4105942f0bbe0dc426f837301f60fac14f85cf054e08e44e38aff291e2c0a11cc2f70d621d0457087f11615082e2038b7c83d703040ae850d0a160f1c880401382ba14341dc800b002614ec45f401382ba16a40c083b9001640ec0f780c12a0e0f6c1ec801307aa30f40ed8b1682bb0f740ae891482670ee400585930c6a2fe428d81328387100c11c89fb088627fa0dec46b0b3d05761d68e81037a00e41f0850d2a8606742d48181071e0f8c1e9879d02b906f601c80d9019a0f842869543033a06041dc800b09b20bc40e783e3002e00f40aec24103f608bc49940ab8f7a090202ec6931e5900e602e819d0b520ee40058039039e4a0c3e58c6707d20f940ed800980120b8a032d07b0d12421a01cd5cf015601941dc800b0072005c02e819d00121434aa1897721b2142c2d281bd249605720dec5a50b5a1434aa1819d0b52142c1dc800b03d6070c1878c73037a22bc45941c38386399a0f5c1ef0416070e58981c1828a1c52055c19d0302573c055837105b502ae02e83b9001600e400b850d2a8606744bb90d900d2142c2d4800900ca06042d685a5015612b4235892302bb31cc73340ab8012164c28d81bd0a72070c16c82b50cd20aac7fa8e770e423692032c50d2a863cac1dc800b0072005c0ce80090a1a550c4bb90d900ba16a428580650e2a02fc0a280ab078e33042fb9087043a113c2cf82e30c5d02ae2869543033a16a428583b900164864589892f061e0fa41f288af22121b62032c3b9001605fc10581c10b0a0c540df8cc105b2157c2f58f2080730674004850d2a86436402e85a90772002c006816902d600e401e82a500ca3cac49783e907b20f940ed840b162607cc3fc8853151e0572032c3b900161434aa1800d054a00f40b58169033a002402e85a90302399c3fa81f303de1fe4153936d00ca16b40f588070d3a0b6c1bf80ab11fe3d9a16dd3b901663d220f5c47907b21b5a032c41b082a2de423c83d907b6019202ec05d243206741c186d680bb1434aa1819d0b52142c1dc800b05b6046417981eb00b6017410589052496421c1df85830b5a1f6a179c50d2a8616a428583b9001600340b5803d269219d42708377120a0f6c0f28bc31cb50b6e2869543033a42f2154c1cf0a9e1c12129d5cf0dad07ae1dc8004834f069c50582b31531069e15f82a882b3092412881a0805f41142ed8661005e003c230402f801e07ac1af866102b200bc87b828b18520f5c32c864f116609441248253034e140416d8108834f056445981a705b7012c16d42538cc20bcc01790f705a60a2c1eb81eb06be094412982490f3202f4ae5836b182507ae2ed8661001e11840f5802f0cb2193c2e0815910f214042c384ab22bd0f5e16a90f683d700bc83d86590c9e492c2dc85f706be0564330866311420f5c36c81eb001e0bcc1c7402f801e00ba1b5c5c30e6900be330802e86c710143dc402f8bb6) (ReplayFast.packedGroup 6 0xaf615f82bd0031007600e80231a890e36082866f05022c345918b29139e021409e858a865f35146c382311ae90c261dc818d1392010c63642cf882218420f8c2b303e10b0e32a84ee856f1a1421041cb839e072a156c279065d0a8e20e838c851f0554375425181b6340a028c55700a1060e0c1880e8367131c2534139882606ca056c0bf015902de1618bcc8153003c05440af97e60944147409d939a09944e1407b80f62b449f5807b15a213fc29b855900f7027453c847100f6318c56c8a17015e2b541dc89bd005300a48ee810f0b661e32057c07b15b2285c04e82cf14f1027603d8ad9142e02743748aa4813b11c403d8c6315b2285c04e82d1112e226c238807b18c6073c0578a89001e26f428a818d15a902be03d8ad908e2318c50b91d7013b1524558407b88e204e4558809d015e29e416a80b7054601ec50b82bf241d02de2a5809d015e29e4007847115aa26f416a889b112e2a2405b91350ade10fc03d92ad07b619ba09cc00f137a02740578a7905aa189c2a58ad51136225c8eb8a89016e44d421f9494815f0274238854b15aa285c057843f00f619dc8be8353157614d4038916522a6481a057c54b15aa285c00789bd059246c204eca17154a0ab453c82b7015e027455840af8d7a117450b8aa5055a29e42a58ad508e2154403d862522de003c4de91bf151204e455d918306c2163c04c83a9022a1b6c21a85b9015e226413b86bd061220c41ed87fa8273152c56a8a17055a29e48df8a8900e21af4238845d0aa201ec312916f01de0b9c09c8899010a481490383c10a7e1b7482d86e10cce1d943c888a1238e4c241af83f5011a2b0a2a8ca1714f20adc2a58ad5236214d2156c2ad2a0a2ac2156ca17055a027629a84710a9645a4a5a843f00f6189404e83610aba10d204ec09d2429152e50b847111320ee435c89bd0aa215940c68ab10d6e15fc55282ad08ba25bc8b8854b0e8201ec3c9862522de0ad40468abf253d15fe2a885650c4e0b544ca4551877226f450b8a7900e20eb455d92070dbe43042a88acb059231222a8c3b9137a285c53c8071075a2aec903905b0e7e158c35c862508aa19b415391710aa115761e28abe8ab3238c5684551831a2ac22a5c54b057e285a2a5d20f15a11526163920e8a6f2b6450b8537001e2b5455882c7137a54641d58aba8a6f285c5588ad9232e2b4229ac00f13790b3e16791788a670b4495745318012240228ac0b72269143e9289110808b011428745138a2609bc5984513965609945a5450f96e209945d44437886e10d408f925482b7056c2038c411cad143600481aa89c306349e0445f8d1a22b428c82588813048422f404f83ee0b8c0274077801601dc1dd439d98160bca175c2eb1e7507c6077924c83b3566c899404f81b60f841c083e507d219bc1ce814f103a0f640a3804f001a00cc01881f109c225a455d8ad915860ca47f68feb0c763f9a027c39d029e0fa440e83e507b20e040ec804e83e30e743fe41d98cde051c02584df002e1f4c18988b703e2076466e801916361114594439d87060dfc1ce837100360eac1c08f3b028e1f2c0f983e907b2530445b8b16873b0e040a383250b0e487c1ce837f0b920eac2c183a10d2a0f841ec9565081214347fc8a8f1fe514361f0850d01fe140c40b44df8096137a286cff106823f9a113c22708360c62285c1f318a5006e019801a86cb0eec1b283a880ef127403b450981820754207448b833a122a280c4e725b5054e27383f2812f0ccca0c8152800b17641ba83ab0ad2002c2c383a9012e1c4c00244ef898204ba26fc7af002d12fe2bd8ada897318a42888a46891f07dc4c5405d82aa00c4027819d07d2013c0c0837f07060f641b887bd116e377c02e87d303dd0176795848f0972017479344b99fba3f247eb8fcd084e2c6a247c45b0c422c6a245c03122160dcc8c8448980f245fa243c4e907e5031e063921888f313241f9438b87160eea225c44b001213a4ab884790a96056a23cc0bf09d2086c24983f2889713a48bd438d88960e32235c49909220fca232c46f07e5118e1bf8f1888c31f8c10e428f856a0a3c28c440b8a5a195426082ae880f08bc31e4405a65e55f48504227844e2f2a201c4c503550fee89089c687e71454004850e87af148423342818cde0a021ead099078f1894392437381b6093e2d680090b0a1a2c00483c712ee41dc8a885a914d6161405e91a1031a093c1ea81f307ae0dcc0d882dc87af002405e85a9049e0f1c0c6897722a216148d0907714d60f540f98725109e0b721eac009017a079472d43c7898e0fa4284424f849e16145f9424f8b0a002434580090b0a0ee40059551049e083408481270992322a127c009017a16a42c2824f04a20ad428c81b5115a07b21cccf39068e3cd21cbc0830142454c1cb437d89b6216a1b6c00f00150dae3fd86b90a1d0d5627382f2865f003c005848f0932187a17bc781124d0bceab8800922c10b6e00484b885532bac096800f13950a4e154871105263022154c5bf053d0a4e51f82d30526453c14fc1790e9241444b942938a76247c14986f2847f05e442d416da7de05b41f941c58ac623e490481c4838f1aec8dd41578a6249b403194190eee0a7c11f8531038e189c0ab429f8b520a7a0abd26d001a14c40e3815708d2110402781a30a7a1bac491429f898a)))) (q (q (q (ReplayFast.packedGroup 6 0x50c45186850d0e127407892190639062e1c0856d0ace566c0bb85012b0604b42ad838521fa22fc3418737247632e20bbc4030fc21b0437641638b521842096c00908220762080c377075100e60968acf00f6106c080803915ae04b45678a1500f6003c4dd814302c6097c2e985c715460c14168802900a1058e0968acf00722b5c50a860f00f504060968acf00f6106c50a803915ae2abc0968acf088e4fcc03d4029888e00a201cc00f025a01ec567841b08ba26ec1ff929f0f1a43043c5872d027a28540b08aaf02c605dc1768039021e04020bbc45d0ade4f94ac6871b0c2e09dc55181f11525058e15982c9154629dc2b7871a82c30afcae6412d89fe04b49f58aae825b003c4dd812d15ae0bd450a84450a8a1524a4e807a825b04b400793eb155e26ec543808308ae108c269807b1ece3dbc304834d0f8504b622b83ab157204b456083ab08ae453495a86871d02230a096c3ed06660ca4211807b0832406a088c6330ed5009e00482ef004e0584096402780120bbc088846b004e56b40f68249018204a40e685ad0b4a29cc07a416188d60ee40058009098a169c2a8890f293e17c2096c02703e60e0c060800923a644cc0f6812908d64bd4ad68377070e19dc0c680df04fa32e435085f70772002c00484e727a6063443780d713c20a5c3e34129831a009c004895f04f904462b380268183009c2b284f503e604440a0402784be0ee4005800901be16a40bb83b5004e1ae42d280c10612036c6bf40c188d62c4c06087cf098e5302013c3b501be16a40bb80270252002479c83ad025a35d40448343228e3cda096c14d272e0292094c00904be063400c83b903160c6411383b907f60c246438bd502c22fb204ac7e900f9009e0c6812d01be0dcc2d481f5012a35d479f8e451bc2075411b8129106e3ad464280270df6058a094c12d001213d453582450252165a0eac00904f90256004827d012a16b42c281d5044a092415a85390532551a112c1d520ee048409685a90b0a248400484f5123a4a8c3468697054204a449a82aa83ab037c1b9800914d6094a04ac0df06e61614004820920da453c5358095011d04b60ea812d229d07562d481770b0a075427485ad0772002c0049551076a0e1c02a838c83ab1614096820882ef1f2c77181cf025b0ee42a74111822204b435c866d23e2189c00491d3098e550c099c18d143e09f2096c6b9098e04b2094c4c702221c9c35c8129025b19342324129825a07cc3e591f101be0f6c08e82f30252139c1e5855e825b1ae4263864f08c904a63f682f2822304442b1925f0b6204461c0823b0a5a0b3c27d81470222170447b82af001e001422441119e7a3c6c1128e528207003c2a740ad815a4b12078c00f0016492409480071d02127438a828d11d5028627292da811b16ec9aa4051801e272c0288b11011a13fc2118019164e04d459286a501e22c040bb951b0e821b8c08181110176028457580410086070413c8a768207003c4e5808d09fe2c9c59286a501e205dc580951b0e7a1de40288b110756463c58440f1a7d6023658f800f13960064078808d054e0b341598b2715ea040c592408d963e095458f801900da2c64228800f13962c7c0288b11082a4a7c3c787c9003201b458c812d01e2050c09e88c102662c9c04685cf07b6449c592910d2566097c43e942482672c7c374922115e902360288b11082a1af4322884f011a41e4520408d811a0faa096c0f10286006458f805101be0f4c1f080dd07c60f7412a806d16324ab457a86e9164e189498e86bd21e60d844278759095610f2078cb1f16020af40288b11082a04ca046c379263901460288019083e18541ec83e507d256f483d821b0d0a453458f961100a223042218b19064a0234a0e4051801e272c0288b1f003213fc1518b27163203c4222812d160205dc355879e825b01449d78b1e8207040c6758aeb025a29da028c1d508ba006415481d506ce2c6407880512b7a0ef42ac82c50ad219bc1538d290dce43043be873b285645c457a82d316010b1620f80c100a2103c0ea8471001e272c46082c5118212642ab87fb0cde1a8c35e82a70f3e2c022acc3db2b790b1616283ba80a3075446086850d1a1a542fb85f300a245bc5758b2523e2199c02d82650ab22c0438d880515e90d9e20f88c1283a0f142f9931d07d60d9c5fc42a9883e0754460801908862c64a0e869f278e17cc5fc41d5964e0754223801883ab07545808177241d075600c8b270d52075413d92af059a0b8403685e916310756592841f02860aa4925827703a90aa61548a768ab30af42b04551898a44522a5d2c5015e02b22a4c00f087e104c27f91c1237601ec35f84190a8a10fc8dd86bf0d0a05148e0800f0a9211144cc8a0b142a283c28483ab04be11d45064549828a003c4df8ab313022b5c56283ab0a124ce455e45458a8a15242a58aab159226dc16383ab2a322ada2a5c2a3155226d456089a12a320eac55a4549941e0a8c5084545959a0a8c56241c1a1b225dc0e045378926128424d93e10a89138e39a8c6c86bf0bcc60584e509c60d7a258c00f096114d616c842105c514a642d85158fbe01ea287c18d077512a6287825a865b12a4196817e89df04fc09e89f084c314a4130826f1709129e005849d07751086884846c883b1dac8af43f588c2086a1e0c18d05c5) (ReplayFast.packedGroup 6 0x7bc0dc821682eb1c445ef8537249205d42aa423b870e19da113c1311046097210cc09714b10806a57859880d31c4c03441f5884a53e41ae84431431076e281850700f504e657781391d3d0766264848682430484409874883ab06ac03d41b3983a0b8a0cfc5fd0c0218141e84171a2ca494c89a407385ba17ac039416f8d261f120b3c21b02b5058e312957882ab3bcca5a84be812b131c04a800f00160fcc28b81d92876139c0cf84ff0196046c24e836511a5050635f91ba8183129498292fe816302142bc90bb231502561af8026811f13a41f984c5016200b4047819b09d2145c35c884f01ae1642047c02d0336023c04a84c503de145c0b881550b0a4ddc00b4095805a023c12680c1099213140f282010f360f5480f802c811f0304016819b05ae09f2016c08f030200b426481cf0481023e0478517018202c426484c503de16941ea879b056e056a047c5170d7200b422580c1098a07942d28c7d070e117c84c402d81621324262809503de00b40b181670e5d00b606082d7151a13a424884c5012a05040f780b10e1e030426484930012023c0164141a5c21a72047c41305ae003c0f782a7028205bc1db808e82df003c02287f507760e3c35994b506c224240368b6d173d050632e86530f3611fc1b181da805b131404a81ef01621c3c18a802c812b05042628493070e025488491aa82c7005428b41418162124c10c815a81831314a6040b1898a0b540b781f2812b02c410e402d802a407c095815509d200b404a86d72432421c47580b185aa05bc58a4095a5ca1b5a016c4c906fe0daa00fd07913c100561dc86b9001216a4235801507c2007c01683e3075a213c06f8109053a25b2047c497071d00b600f801507c60e1c1f085a90b4a0ee435c8009109e108401680df021100b614e80fb0621007e00a83e1001213a4179801f01be00b4275833500fb2824499822f299100b600a800909d20bcc1f085a90b4a1ae41d6884f08ba02c4392800d1322464200fc5a9003e07bc00a84e905e60f8435c81d4803f005427482f3001216941dc800b0d720e1c03c81412886079463e887301be117a00ac009003e0e0c00a84eb04a5005603e801f07060ee4016801526920eb4047401580fa005416d864f004d005600f85a902de00242d2801f03ca082400a807d05de2f4c0168383075a55ec36b402d88d616a42d283b900161ae4004829d213a0254070818d005a128c06082d50ad603ec263884e80fb007c1c185a5077200240b18109053a427403e872b09ca11b407d861a80fb0ee4004829d00fa427401685a90d720bcc00a884f01f611ea0b1c01f0706093c00484eb02674f4c36b401f88d616a40048163049e007c2749195232202f4006869c803f04cc0b1824f08d616a400483b90b2618d4084829d0d3a06340e4903b0e6a3cc46ef8f231c86007c41d416382c604cc2d486b9036607bc0eac45d078e199a0d9c1330b52164c31a81b31e924a0c7b58bef107506ce013813308d616a40d98c6720760dcc06780e1085506ce004802705de04cc2d485a50d72157c92585f708da0ad43cd8bd30c4a1c94658416385b6193c01382db0c9e1ae42d2846b0772002c02a84e709ca00242639115036616a481e81c7152a40dc546850b1e5504ce00481630d72132423286270d1a29ac8e9813282c71ae426484650d1a13fc0048a6b02a6192423585a90b4a0ee400580bd2b1a0c1c0de8257151a26347954157a42e0eea07bc7dd17e5025e0ab80db02c6003c1ba83bb0016025c26281d10e26235a04bc1f5012d03c631680f719c5025e0b1800f19fe0eec078839106ea0e041c4838503aa025c6c38d811af634cc11d80530e8e1d441ac84271afa06946a28647045235c204bc38107121a6c12a8751001e058c67f82272a1e0eec1c8837507020e141499297298a32cc1a58f6100a63b241ad83591dc2146c213809708023d92149c00f02c633fc113950f07760e441ba8381070a3d147a580531d920d6c1ac9297298a3b6428d8427012e10047a34255801e058c67f8227077603c41c083890e8e09541498f5105c63cd41188e4685270d2caaf8f7684ab37ac1a58de2844f0e0411392968477361caaf8d76844f07540d2800f0aae15a4005921909e63302078c00f001603c447b41638702108c27f823b02c60fba112c67705b107d613d81d58bc61c5a0e6c9991372111c4df41578ace036c0ab418b87323cf20bbd29701ba457a0a9c4c902a5055e2b1818d0b520b8c0fb8381128d006e0c6801a81e300141d0840a8037006c00780f10d7a15bc12f88850a7e09ec37791d904ee050c9e084fb07760a4c42d923f00f600e40ab821707020e2424181fb14d232dc30940f1803633fc00d816307020fba00dc3fd039a0eb40a190b70d0a0c140fa817703aa0734078818b288215c4297801b075e4d748a7874525b64ca4442822503e2005c96e93db0e710896049832b292d07d60ea8885044a02f4007818d0286002c14e90b70d0a1a1c28481f508120c72112c1d5039a22142b383af028642dc34286870a1207d418e8121094625da0fad2dd21b21dfa0b9d3d30e2248640b9907a83e3161c18e41d583aa126c2998c0b043a056a0eac18d2a1d073600788850a1d062e23480f18ace221408d92af03ce453c1d7837502ee062c0d18031265207a42b3888521fa)) (q (ReplayFast.packedGroup 6 0xfe42068379074a0dd41c4803b018604540348074818742dc16c821f0e2901ce04b8053034606ac2ab85692432109401e809701ba002c0634007812e06ac02940058ad2011414980970cc204bc16185c10236163c00280c3000d014e14980450aae15a408d80970a2e014c42d82b706460e040bb83a102e613cc9af82b50f42037420483790d7a08540a8894680a70a4c28b8045023600e403d838107120dd41c880970526076c0bb8f2f19363d347b08deb0742014c2058f772abe1d1c3a8835b0a4a149c0cf404580e60f8c022404d83ea30f2022c045012e0134576815b05a2085a026c2930ada156c08d8097008a01cc204838506ea0e2404b829315da03740f382d1032a1bb40fc80d9229e0b6a022c2930ade1b1408d804d012e01140ab914f0b1e346c2be81e70ef6396a022c2930ada0134039804528760d5a022c2930ade1b142b6855b009a1dec14b8293070201340c08073082614fc0f882610fea01142898483189909860e78097048107c61c0856f009a06040e7809703e2174c130824083e301cc2098293012e3ccc3fa8729147601120b6c097034605b4972404d80e603741498517012e046c2ad856d0ade1b141c0804d151a4a5c2088409074213cc40c404d8526145c0398413012e0132039c073052607c428b828f10b601ec1a8c293051e216c01c801b012e0e044b394c502ee140c02083271e5e0d44ad7428f85260adc08d41f18ada025c14781a30a020a4cacd811b052610040f8428f80e60a4c04b856f00361b1414784a516ea0fec347943b0a790fee149856f00361b14039828f08020c72147c55b1d02486401e84f308560a3c26a83fa851f163c8074219801a0a3a049c7df12c201ea039c4a700e615b404b855b070210440b9915e80e7129c14980970346502c156856d02360dd41c483810ab615bc00d82190812024ca4284a300e505b604b81a302da4862253c29325b60ab428b44a38946297a252c2930235128e2ad8780893b236c13341f98fb21cca0e8c293002a23e20a7c0cf01c207e4338809b05221f9a0a6c371029e053400484c9080207421b6c2710a0a1c8c33e8a44863315e4a5f400f82760c62005c00f001505d61b68174852f0db414b421986da086218ec00f0639125e0078caa89230db439b4157801e055a0f8c00f06da07c2243c36d193d073600781cc8907003c277447f801e129a04ec00f013911961b684de80ef003c03b445f801e12e2205c36d08150e2e007838a8387003c0e1444b801e133201bc00f006d01561b6805480bf003c02f42a586da0a9210fc36d043d11261b6871882470db4091409b801e026a0cac36d032909461b68250887b003c319442b86da25fa212c36d0ecd10861b68bf888230db461d440f86da24da206c36d116510261b689228807003c9ef440186da12721ffc00f0a210fee1b688c487e7003c25143d586da21f21e5c36d10dd0f1e00789d0802f0db400b43bd801e26aa1ddc00f13610ee600789ce876f003c4e643af801e270a1c6c00f13890de61b684ac86e7003c4ce436b801e277a1b3c00f13a50d9600789d886c7003c4ea435d801e279a1acc00f13dd0cf600789d6866f003c4ee4335801e2802195c00f133d0c6600789a2862b003c4ed4311801e27a2184c00f13d90c1600789f085ef003c4f942ed801e27aa0fac1f5159a0d7456342df9cae063c6c341cb9e9a394c7ba84c31bd5023678d8f61011a3d920a3c09705de4ac412e403389ce0bccab484e7272e00cc209800f0192036ca8592af033a48fc9f782df081a14041f984af0396051c17695ad002d0bb6733848e85bf003ca8580db2ad206749f7803301aa4e5c0a38017093a227472d42db893e1642167c26d04de01ea0e2c45d002a0712164c2930772004c19b9098858b44e48ed40e38526002447c85812562540c07142b985264ac215bc375147d0abe7ba8f770c763dba14ec0b31ce1099e33b8267057248e2135c009022304448af400b80161f4a101ce490682394a031c05900c607ba088c3ad1d020722085d32b1e4d038e14982ae81a30344071826b0215034606881110345062635c884e81c703440888293031102a60e780d10222068c05440d18222073c1dc80d101c6153c0e782930772530c4a193df068e0cf438287d10ed60e8c74040e38706034608880d105260ee495887cb2a06331401881cf11c6002c1d6837106fe3a04426863701c64a0c9248a8f12de14c2071d1b505260f7c48c40d18222073c149829d25624e145e283472506034482588b9184e46aa068c2930222073c06887cb01c6080c47c818d02620a4416f429d852640ea088c2c5056e11ac1dc8009053a073c1d68110858b0adc14987ca856f0ee4004829d2be50abe22e86d88217073c15783b90a9e0a4c08542af85261ef2155c44d2475072600481a28223063416c8293077240ec3de8c2705220724546837302224442154c24f02550a86267805a800b003c002429385420e0414985a922bd0a8606e8381012e16ac2d18109015e025c2d585a3021213043a1925e815f2bb4057815a8533126c36a4297812e0ab45fe41a9801206a2149c29301ba0eb404b83811d020422063d21909e6031c46782f708190a4e14b95cf05250a5e27880970ace02f2149c0970b52068a12bc1a30a51095604b815a80db0b3403642538ff2) (ReplayFast.packedGroup 6 0x18e41d68a6e8137030c02fc09b00be033e01380150781026e0c6805f00120bbc05f8027002a0b7445e8027002a11ac00482ef00160a4c1d685ad0b4a11bc15a80f10bee30740f7957b029e037c36b405f8012063402f802705b20a9c471800b05260ae442d89e1184e261a02fc009031a013c04d82ef019e0eb402f82c101c5017e067825f03fa0eb400482ef0492033c0c6804f0136009c005829303de004c58a94c500be113c4d380d2819f0634013800b019e04941bf82c8819f002417780bf028d026e00482ef004e0fc4067818d075a013c04d8147031a038414984610fc61f9c2e082dd031203ea013c111004e238c005800905261f2c0f9885b00f629d420d818d09c50446013800b00120a4c3e581f3075a3a0408884db07c2021a088c009031a1cd40fe40278012474c00a9133004e2bb2061c009017a0f8408440a986fe3942027c00b0526013a052c413157e01ec925841b2b5d015688482d5085d002e00580dd0706002400586cb038a0154393915e80ab002c06d800900160e0c1c3818d0d9601040e280a922be474c82180a5151a0b7492581991971002e00580df001601542d280c302520ecc4c840c3801601541c185ad0b4a002406183ad01ee0bbc16086d681870154013800a80ab002c06f8c5a80170e0c08483ad1d024a5c1c185a5021213a423585ad00aa02ba004c00b0012030c28681a50706573c071c0df1b61030e00583830012036c19f826a809f568c60e400b830e0a4c005804f1b0a030c1a28f5a809f038c0c3804f001606042c9811103220d147a982351c9106466bd82351a89044600580c281c7002c0c38d33068a030c6f2404f86e2002c00494c501be002c0d48009009e573c043404f801606a4ae7804f00160ed40048125030e4a5c0c883df06fe0f3ca21895d086a205c3028d87068a3d72027c00b03520024ace8371252d002e005804f01c646d40c3800904be039c0fe92f312020b8c0fb839881c7002402780dd0221013e00591b501c6013a025c3e90fbd002e0258293001607ba0cfc071013d06661bb823a832b13f42f093aa830f065400482931eea00242c98181030e06640cf8f3d046a12f4797822f038e423c3d487030b12072470f83e91c11072611080090392101c1f48f90839307140c391b505c6072403c893b006214320e3c593030200240c381991e5e08bc110819f1e7a08d414994c30766387c6658df0833f148425e81df211e1c843d4822b0e06162402e41998332067c00481810526530c1b883770395067e0c380090a7614340d183ad06e200c4ace843d081e10720ccc0091ec1061e0c38383052600242c98181032a06640cf82351ee9067e0c3800906e23d820ccc187001206641b88e128333065400480db1a7e0a4c70e81810b2614849c28720832b00247294187830e12c40c3800903020a4c2c981cf06ee065480990071d12148439080db1b5906560e7800903020a4c0ca8293001212d40c38377070e073c2c9819925e2423c24290291e0619040f28f3c8333073c00481810f521c0c2c4819f2b9e06646a6419f81b6082a0cac0b31d51061e0048293270a00240c08293039505f60308496804300844ad410b8526164c0858e73265639a2085c2930b2602cc0c1932b030d02a66b984f100460174190938c8047134c0008d7300ba05f472180230a2e164c054837702163cc20bece430a2e06342c980010f7a0174011817d1e6220ec31a848e82fb35cc28b85a508d600040f780c901aa1a2c33887d507e505be03c830e80bb00147914007830205341be40059ae603746b9817d00ba05340d1814d07d23cac1bf838306e2065403d845b000e05bc0024195829a017442d41879d8a39a40c38fc682fb0e047984177883e23aa0b9ca431ed9007e4f0801f21ee0faa0a0c1410a2e40b20b6c67d0929055e05f84a882a3025c81d41218232048207bc0f70a3100b6263802c825f0a4c3ac412d85264d72093c29322590496149950281eb0a4c09240f180121a5a02ec38100b9031e224862e8187573c105400f87fe18a4007845e8143025c72d40938996016a03ac205057619aa039c001084600ea022c29d1f6900ee022803b04a901a60d5809280a7324c0004045808a197c0e38000808b132c14985dd2b360e0400083ab0c86302c198915e807700ec10d849b208a025c96d8257000200ec10d849b012e4b6c10b8145008a06ac1968491037e26443439400808b43ec86c817c8077000401d86bb280500ee00094ad012e0e041ba8385075610cc24683ea80372234984400790aa11cc474400599a222c48198607205900060228293000a543c96d80070002011414980052a1e0e8c7ff4001800e011400282930076014c00d86c5012e068c14993bd08d200040b6405381ba025c0d5803b800e01140028293012e046c01d81eb229e0ccc2c78001056e17dc84380530ed20e1407880f50902050c0b24053808a11a201dc045000e025c9e9885b00f600ec05e86f706a100ee02280050526001c9e9885b07120dd41c280390702046c29f841301ba076c659869b03ea0734133917d1dc22fd40388c36800f0e040bb400580a601141498097000a1d64acd92db01421404998812d09d20c74093825b19e9001604b805303460014576809700a6068c0038293023601cc5ba85570ad20114328865b0a7a))) (q (q (ReplayFast.packedGroup 6 0x18ec6c0404b8b6a14842138c4b0ec21eac36787870bae0c5c20b94fc808f1f2c0f982bd00320b34576804f00b6011c025405b8012006407e825f059a014486a91d9164608f415e801916060acc1668af712962ca202ccb291a220cd2012c4ff00120094192804707c201641fe807102b6100416c828d08f61bb405e4059801200941ec845d000245ac258805912961af428c86670c4602440a8837102360e4400484e104f6002cb0881d30119016602384b1004a0f841ec845d0002442416c80d700e2032c870840102620a341488a412076157a012c45d004a0fac06f83fd008e0b64012845d07d6002406c80cd02b6046c200828d02610096004845d000245ac02382a7004a0f4c02d84b1074e040c1fe805700b24ddc0ad800f08f61014220818109ea00dc028824108fa07ec0ae822f02aa0d247234037806e533c1a4894280b700040d8845d004a016c030932f02b50186000806080b7019c012804707a61174000916b0362016c65c81170d7a0b6403a8431269618aa03ac39b01b61b5a033c45d012e06c4030d10900e20e6c918405ba65e1a2432385cb0bde08241cd80d702fa0fd2023c0472981013e6f78de10462370a023c00101421aec22c8074804b114c312802515f200043374025809e00941e9803a804b013c1e2884f0d7a0b640308025008e016c47d4061909e1af416c80f908a60894884804f0792009403083d311f6046410d847b017a4da41b4801680c3213c35e82d901f2114c112804f079200941e988fb04361c5403085cc80b70b6413f83d309622e24613855e809f189422992ad08720b6408a86bd216e025c427404788a60f641f092ad0076011c16c402588a6009457680970cdd00963128453004a10ec11283cd008f1af4427402588a61274990853b00ce439c0ad891f05a6025c01280d7207e005a016c0091cae0534295838306fe0dc40c2802d1bdd007e027801f07d20f8c06d809a803f028c027845d00f213fc16a82d703d245ac884801f002e09f4004807907960974023805a803f1174884931f01be0e0c00f404f89fe028c16a81e903ca0294057821d042e127c30a8157063e1faca0f8009009d02be0ad80a58146079405682d703d218d40e785db0cb2193c01780b7015e02942758960814b02bc19c81cf014a048c1bd83e322bd029654690fb014a35ca057c1cf10b6444405740b789320fe4204885b015f2a3472180a501660172056c0090a2d02960058ed51c86148c23340a3801213fc000845d035e028c365847f009d028e27f800129820fa41f1809b8012145ca6240718012046a02fc4bb21161e5202dc035009f040408d404b85ee2c140388a4c80470f84011804b045e037c97540238012012c011822f01be013c1f082408097008c1f183e105620024025804f8302145a025c3e103f500b67b180278d263dca011c00b03c2009c82480df0046377c1108ddc804f002c0f080df045e377a005c00b1b0a037472a800b1b0a00b40138f78805b3dac01683e91e9d00b60258f31005a3de402784c71caa088478e822b00b63cfa027c3471ee9012e00580db1b0900b672a800b1b0a009e06d822f1e61008e61390f68043073c258401582063b8a005c0151e9e0f847b5834d0686002a00ac3491ed639541f18f79045e037c798400b9eea054c7ad40098016008400a8095031a0024177824d004e008c2c2804b08da023c16c40238042002400a9191006a04ac9e981d900160634177824d0496009c2d285ad03a21b5c072829a802b002c010800905de09141d68e8109b6021c1f180a28017063400a80230042002c1f185a5015d00560118015001200b401093d307c24a5a016c5850016009c011802100120a4c093911507c6012c016845d0a69002e35c802705ba0b8c00480210d0a008c0058293002607bc3ea91ab17ca1dda00ac021004e002c00482930062063400a86b905c60b7402580ad1cc2167a025c00b052606ca00ac027004200240c6800b12b20a4c2a58127002a06ca011c18d0042009c4718009004602f44ac80d105c60b6439a86b90c4e11b479583c30bee2c4a011c02100160024149802300620aa4027817b015a126c2cf402380962584011404b804200240ec824f0265008e010804b00463cac02f80a5013613a40ec82f3161e4ee2052c00927a613b401e8894813736c41f48139045e02da02fc00909b60082025c009017a010406880c2804700244718abf018a093c15c8175075a0efc01140218136017c010810900960f7c1bf8027001604940c682c902b5012e025805f004204241b8837f0136350c00582930ffd012e02f80210212002404d8d4300f6104c025409b8012017c010810911c6002c149847902a613941f0837106fe0c1c3ff8023882625ea010c05f0012010404d8023004200240c6805f00160a4c067409b8012026c03d88e3031a010402f8027054e034c54685470dee029435783ad2b9a0eec31c8aa681a7026c0208021039e017c02e832101ba3cac1a380448137216c0108009031a017c00582930136033e54680bf206e444430586850379026e004804100be008a010c05f004e238c00580090526164c067809b00820fc406880d30186060c4178b1327de098c02e802102164b9c41d851b0c6a0b842f4828481870024471807b0ae629d420d80c281a7037404d40c38d5e) (ReplayFast.packedGroup 6 0x2b406783ab01ca034c02480430546023420c83291b6e4cb480e4079822e02b406784ff00f20344222842301a601240218457028236ec20c808d09e2033202bc85b009301ec1dd8009015a045c05d8ab309fe0004556841b2666503c53f878f0f1600543e4872d14da03645548a0b01d6246c024867904be2a34843821100ae3cf414382d5153103ae00483bb00f6045c05d8ab309fe2ab420d933314fe0054536800101d6015e1538057034d03ae05d8ab309fe2ab41dd807b022e03aca4786790012106ca078be3015a282c0ca85d10baa0054536878b0e5a21fc4418f3d05aa2a6407784dd051103ae03d83bb01762acc27f8aad14160364554841b281e1e348608a8d045a1a046948aaa81b3282c004807b022e02ec55984ff155a106c1dd933314fe569c553858f0132503c3c787c910ce04f49ac83ed0f1a43041168d29041a2aac90c8120817702ec06c8aa9001201ec1d59527154d036600480bb077601ec1d58aa7019a0c9c8e387650f5a0c62066c457256902ee556800900f6045c20d83bb0163174ca9c4071abaa01c204fc0b700ea02a4a358090810b09bc42540838836140ca5a9539054e173ca60407f8af61c743db87c1020a167200dc54100361acc37a86d3010649ac185807f2631020e89a879120b61e2c3b2813d260e424c8e3834521c5015e0da81ec80ab0b44acc401b89ee15dc5ec4011a22240dc01791088007000c5d68057174a292c22880110dd22e1a008c003175a015c5d28a4b088e0c14067917d0cee2e541a981708007033404280eb01f22e1c08f811500aa18940018b9b283a1a7c342916f0849000e1828b4b01060b9c0b180cf00ae2e94359848300222dcc10980bb000617b41d8807b04be1e2c9ce83d48023015c5d28305019e2d2c0088083003645745ca401b860a2d2c04180cf0af6115402b8ba50d66120c0008361082a041c8f9801b00d601ec020838f04f24b4202ac08502c6115431280570002027c5cd83c5283a107c34f8435085647c42ed8054813f015c5d28305019e0fb404f95a705f62e5204fc057174a0c1406783612b4e2e52042c0cf00ae2e9418284b723062e541e295a71735015e06783ab172a15e41828a4b026a13fc5d686a7010a47cc03d8057170e03bc30e82a306022e6c34182e905562dcc13c82a480af0c14067863101f20eac2268b95087602141a991650ede1b9402b92a714962c0c09a819e80af033c1d58b95060a03e4318844d08760d4c8b287650f5a15e413f8bad01624a845818057149623ec04f823707ed033600a8b0281630d4c18280cf07562e545d69165149604d43b786e50d4e02c48718041054613d407c8631259a0b2a04fc305026a033c3538b4b01060eac5ca916501620e5c77b94ff0ede1d9492e86e50f5a1c2404f953b20c24c5a02bc305019e06b40da8b4b21a61c743b6916507562e5201bc051002b00dc03981cf002a1f2a01bc1cf019a12c41d982f108060e9c02b847b088204bc3fb81d9006d033603980f501b203340e7903b024602b4235811d1229048e07a80dd01be1ef4005928b06ae0a0c01c411d923e048c3bb40f580e6049c09280f50016412409487bd0446047461381cf05c104a609484e102562f14941800b068e4a2a095c0f5209240ec941800b024e04940e78129028604ac94580050c0609ec13b830300f6216c5f28851053d04ae094814d215603d481d812509c21eec0ad4129824e04940e782e2824f03d40e78024824b00ec3e540f5839e03d43e581d70002132c3a6812c81eb019c07a412383fe083a07ac3e9039e03d401d903b024620fc171866307b60e3c3ce839f021211ec2204123a076073c1fe8143061a42dc17083e70d0a1a0c14883db0c6e56f421c8a8e81eb077494180f50df1047672081e11bb900b68e083ab06b9008622b80db01be09e40c08097073a0464235821b001600841c1837102a600b43ff8553045202e41a18f108043025c36b83eb2af643b41e2800d06de0e3c010847d04860472082c4f502be068a053c0970962036c03380df0016009417181f7015a391476b8de10302148c04483e5020a029a02dc2af00b500e60ed8009801200e2028c00900a101de0048076824300241c5411b8012403207fc00901fd0466004959a822f002455041118012074a085c0090bf104260048796820700243eb4101801255d207ec009290103ee004944a81e30024a1d40e980122d22072c0091725038e0048b4e81c300245ab40d380120d62068c0091491033e0048ba8818b00245d140c380122e7205bc00916cd02be00483148153002459d40a580122d82050c009146902460048b2e811b00245cc407980122eaa03ac00916d101a60048b5a80cf037c04a83e907dd016e1c18deb1eee012c04b800b01d2394c945805b1ed208c411483d91e7a3c6c7b283e50b6a3dbc0338c850302216c98f8245051a048417e40679936025c00586ff0dfa1eac3d289790a9a12142ff85fb0a3e14741e8405b80b6394a025c383000b0dfc0258069008200141178069000e0e04005804b1bde3dcc349823880b7019c02d40698702002c025806900cf0e0c29f8022809702a47298e431cae18141f0806107b239340258e4e80c325840ea404b9c8618141c0800b0c7612cc003838300f60d040d18dc31c9256740258e4a80b70e04005404f9b0e)) (q (ReplayFast.packedGroup 6 0x3c01f8b4d001e010c000801b001201240068b2a8093003c01b807101d20d9c2f282650a06523a006c1ed0376003413c82ad017e1084257825926d224ea01fc03700fa012201bc03f003600240078b4700aa01da007c037001e13fc51c805304de01a41b583ab08ea2d4a034c00f09fe28e402980370d6a09bc17c873f0f660eac034831906c501a6034803680a713fc01b833716d6014c1d58b5080a71ad4a8d873f0f661d043b686e30276471c871834500dd003e007804996c601c4040400f84de0bd400780370d6a00542818075057e513c3a0879300a60d9447288e111be080402485750aee17542e880690f4501d68568a3280d304ec0414037814202dc01b807509fe058405240378c6a006c0048069012209e404080a5006e00740e040378036002403480910c6a02040528145017e09e401b82a50626179c03981ee80d318d4057813b010202dc05282690bca02849f6873b0f7e174c2c68477083201a415180e08107140c2e9826f009101de03b808d01030204041408d8036002404287e10d0a469c03b8b65014a2d8c5198a510ba604341089079255256f43988b550f92219a042ca2f078e02a40428b3f011a2cd41638b3d01022ce41d59519166d023659e808501022ce400d91a7001102160548b3d078e13fc59c813d00fa2cd4137823c810700a45b5400d801a06e42db4071946e01dc5a582bf00ee2d2c03880b7296a483ca8c8415087e110c5a88b5916ba0d848c6408180fa01c40148b4d00ea106c042407d883600a403b807d0036002402a8b3f00e209ec95782a70fc21a0c342807526121e2c3968113166604349b4821121522d7c67d801680fb01dc014801515c501de35e801b0fc20022038c029003600241b58071002a1a6416b8cea80e30cdc05786ad06ce09bc1b9944f0e821e4c029c41b106500a60148053002a1a62029c029066e014c1b3826f28ca0dca029c01b00120dcc02a86e9078d010e00a8ada805300a451b80a10836140c05840298052010c8cb80e8808700a48cb8053169500a600d8009005246dc374804300a704f422382cd058a19ec9f440298036002405b85d30836171c01480a900aa0142021cae100aa2cf200dc181003500fe00a8ade805700748554023803a10a200dc0090046006c05687b4803700ac00d800904ee00fc021814300a61fcc0f780cb0bcd010e01180410706037c04d403f8932554411f40238056006c03882d105ae010c0048023007e09c46b98277013e141406c403f946e2cf43748b6a8047006c16882d70012036c12880c90046216c01f815a80e3006c00492af23b209dc03880db065d01c604a8c0b047d010e021801b05ae0b4403893eb003501c600d8009014a2d8c528850504e209dc0568f2e8087006c86a80a500122d8c28290d5255e47645198b65059a174c79e80951e8100ae00a800900e200ac00a80430d3101c634c8135003100ae00a8ae10d320144004839315ba00ac1d58ade805700540288ae1001209c411e401b8006002400d807100ee0d9428384ff06d60dcc0568337026e0b1c42d827300564f4c066833c80ef01c400485070086000c056826d1b06036c79740718036000c00480af014a13fc03a80a123c61d0437188470756038a00dc0030012006c18d80b68037000c004826d0006006c004813f0d6e010c28382ff02be02ea00dc00306e6058419b4009940a006c542800900061b0c0a48071087e452a038c01b150a02b401c80e480130ef409a800900362a1427f8a8b0d4e478c1d591a91501006e00d80711516000c1de800900f611c4000808280e3006c038800280370ef409e800910e221d4502807b00ee2a2c2e984470dd24a4c166924514fa150c1628a830c3248b400d8171150101dea82807680f300747954077802a299a038d197140901be2bc8762809b005402640218992054c078806f00ee02b427f83ab004101be264814d0235013e1468022805b4ab41fb92ef086d008e2548216803b037400e80df12c206ac01c80dd003a005472980df12c2008c1ef80b31e99008e797822f1eed00761ee807307c201bc06e804f003a00b40118932809f0f841f180df009d007606e837707c2002c1f18015003a037c0388f331b0e0b7c1eb8f6280e30f8400580dd06ee007406f8015045e3c8c793866520dd007600a8e471c960074837406f81ba037c03783e307c201f2027c00b002a54ac0279131031e07ec31d8c3c80df037c06e83ab015a3a040d0405f9fde3fd43498e0080af35d41a68f3c809305b4060402d800201c2001c117015a00b4024801500f2000c07e827100de031449c893d0086015c0af81970e1a1c2c3e687b100be1662037c00300f2012408b813d04e24d64a4786f1047a177c19392310119017e138859d06da19f42ba857704ea1832001c015022e01e40168ba5009204f406786b30b7a010ca9b8b4b172a163c04c8b9500062e7c06786b3027a251452587892b4a23545f48bd922aa1e3c3c6808100de19ec2ba8757218210b41a981e3075203b419382cd00be0d3a03cc305009209c4069802d0612003c11e402d81d610fc21180d100f213fc024804301860c1415183112a4e00b2075c0ad022e039622b8f6e81a30344056837d009103660568d8281a302b408b8d8281870bdc1768445065502ee056885a80f3108c03c80c3022e) (q (ReplayFast.packedGroup 6 0x1c0294009802a0074013801f00820144000800b034600b40af86090b2a014c01e804505ca0022002c00505c501a600282e080b3001402c4025800a0092032c0050579018e00284b080a300140284061800a027200cc0050031017e002811080bb0014131405b800a1cd202bc0050179015600281f680a70014733404f800a15ca026c00514f5012e00283b8809300145914047800a2ca2022c005160500fe0028b1a807b00141db4039800a0eba01ac005071900ce0028a74805300145744023800a2bca009c0051641001e010802700520cec1a48013004655a40ce93ee800b001c0338005015a00b400f8039000a02b442d84db0505001e0038005015a0074a62808707b2316442d80390059001e01980e7000a02b4016802700720d1c003802880670014056801d0fbe01ec1be8060800b001400e8027006a008401483490676008c0198012806b001403981f3005a00740138347070600a2002c005003a009c01a803f0042040401bc0290692008a01ac00500260074013814b00420cec0144005800a0074033835f03460f6c3488035006d0016002801d004e00f406d819b0087008c1a6802c807b007403984f31d02486401e815b1276018c9de8c7300ca1222002c043000a00a2021c01d004e0d1c1a4802d0046046406d80c92b96059a002c0210706069406d8004801b0034898403f801a080a004d40b001100ee4c88008806f32c40044035836e0022018c00d046500be0df8008805b00347294029801a391a013c00d1c9d008e0068d44803f0034721401b801a395a00bc00d1b85004e0068e48802341b4004400f9c8a00360098011003a005c007800d02b60d5436b4017801a00b4009c01100420fa402540118022019c00b800f001a02e40c980ad0025005e00b80670022008401c80128023003400881ab002a06040598021001e3c3c1108f228023004400bc067003a003c00682948023004401080670027003c00d4011801a003c00e801100ce004c65683471a0d004e033800f06962552008c383002208a403380970302003c005960b06e20dfc0138c1480230f64033801d012e0044007800d0169004600a84d70dfe1eac0078f1f09ea002c6618f17196e25e4231400f8026003c0108011255e0a840254011801e0e0c00783e9012e007c00a800f0042003400b83e50022044402d4013801e0e0c00f800f00260fa400bc073002a003c010800d03e6011c4a083e50501004e00b802f0126004a00bc00f0042001404b80170023025c00681ef162a167c10b84a1048e035c0088670803f007c1c1800e803f003c1f4800f004200340d5809700460604023801d07ca015c00f4023801e008400681ab034a0914a3780350061007e7f8837100bd003e01b8029001e003400f803b004602f40f681b521ee2bb2014c029006f003c01b8095003a0034044823102e500de006802d803a5312014c009001e00340118aed255e000c00e90f7208a02f401d8b15038207b41f380a307b606b401682eb009a070c07f826d2455008e007800d0356068427480230b82131c10d837902b24da406390f68047003c576401f88260f8c011400f8052007c007946f006b204c17e4029801e085c145801f0436124c822801d001a00a4103911502161452014c01f001e086c2e290a1003a00340d0816921c2022a00fc00f003e086ca37904500520bf4258801d00760094200801301f60c0c07b40318436126ca37817f006a0bf2014c00f2142411400e803b04a60e1c1f5401f801e086c822801d003e126c0bc91d30a51007e007821b092612848508217208a007401d800d0342086424383eb070e094c00bc0250025003e0078017048a019c00e803b001a004485582d92686085405384d10fdd004612282470b42019c00e803b17d6081c40980d721561a1c0b2884f044d003e00b801d001a42ac0079343014e5312007c00d003a42ac00b80d7048e16840338011007600a416a801f132e003a014c00d003a42ac00b80d7048a091c2d0803b0026089c26c8401092e1b5a00bc011003a00348558003059e35cc03c83491e45004613c800d02b24da40d5801d2156004417181090049004600b800d03420a640d5801d00760bcc047816e801f41e416e879b07d50036007802900ce00c400a800d07d202cc008403180520f6c1f390f7255a007401d8067001e00c4225831301aa07b4a7b85cc806300a400e8067208a032401b83e9001e005400680311e7a08ac0224037898e122c081403189ea00a41f4801d0076019c007800d015608ac0c54029801e036c576401b994a3dda007c00f07d2008406d804a801f036c0078015001a02cc6878240801f01cc00a800d0192006c1f88313015608bc00781fa8037035400e80170b9a00c402740118082017411582211f05003e03984650b3500360c080ad06f9002600d8009001a469c006800f09fe2d341b38a31169604d400894a11689004600780e9001a0d9c00d800906020a8c3418b4308320eac67d8b41054a543413c8b2a801b00dc01f800f16960034021808114620b5404280e908ba000400d800902262cac13c801102d605dc5a184f9168a058c00b400d806e00a4007800d00ee000402181f3001e003403b804300d600dc5a680e906ce021400081ed035a4bbc51882b301de47d48b68b45087e4c741ed94c0801b) (ReplayFast.packedGroup 4 0x49f580028003000400a8003001200f4002804f0a0a002c13b80390022012c37791d9000e00d2005c01500020014027803d04e2007a002c003002a000401e827b003a0084030801e800300140338025002a002400c800500ce018c00b800f027a097c000800b001a08f402c400d8012005400d86b3001a174c0368451007d003e00a80050026003c02480118ba6019c00d400f8012000c00a80110066004c282800504ee00a437791d90046001e153800f0061001600a8003001200740088143255e0ff485b80570d0e010400f801900d20014003805d088e0e54079803a8023005400187e10d7a007401580270022106c02340118012000c00a95990fc21af400e802b00d2006434386a3054e09ec0a1844723ba202c3c9810f00fe23540208977002200bc1ea402b8006005400e827b002600840148265003d0086001827b004e1f84342802b206e007c08086090059003e2e78024801300540284007808e09c40264005802609c40194003800e005402d801f001202540018065001e00940024009800e005402f802c800f001c27f8008800f007400380db0042007400380db0086009a004c00500aa003a003c01d000e0024010c021006e009a004c1ab000f007400a801f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30203 : (runProg 6 (evenMask 217) (s30203,get4 s30203 0) p30203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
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
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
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
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h74 h76 h82 h88 h90 h100 h102 h104 h106 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30203 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3980 u78 78),Z7737,(R u1 Z4 1)⟩,⟨Z1168,(R Z4903 u124 124),Z1168,Z1168⟩,⟨Z2217,Z6012,Z2217,Z2217⟩,⟨Z3084,Z6987,Z3084,Z3084⟩⟩,⟨⟨(R u15 Z305 15),Z4210,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1452,Z5214,Z1452,Z1452⟩,⟨(R u104 Z2497 104),(R (R Z6363 u24 24) u88 88),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3247 63),(R Z7248 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z692 u10 10),Z4456,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1644,Z5370,Z1644,Z1644⟩,⟨Z2660,Z6607,Z2660,Z2660⟩,⟨Z3495,Z7459,Z3495,Z3495⟩⟩,⟨⟨Z970,Z4710,Z970,Z970⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5649,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2837 127),(R (R Z6802 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3739,Z7577,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4030,Z7791,(R u1 Z42 1)⟩,⟨(R u26 Z1290 26),(R Z5077 u78 78),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u76 Z2275 76),Z6087,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3151 127),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4252,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1496,Z5254,Z1496,Z1496⟩,⟨(R u113 Z2534 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3263 127),(R Z7285 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4500,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1712,(R Z5413 u124 124),Z1712,Z1712⟩,⟨(R u49 Z2706 49),Z6683,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3563,(R (R Z7501 u24 24) u88 88),Z3563,Z3563⟩⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R Z4763 u78 78),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u104 Z2009 104),Z5746,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2886,Z6828,Z2886,Z2886⟩,⟨Z3774,Z7631,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z141,(R Z4130 u78 78),Z141,Z141⟩,⟨Z1364,(R Z5127 u78 78),Z1364,Z1364⟩,⟨Z2351,(R Z6216 u82 82),Z2351,Z2351⟩,⟨Z3197,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4302,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u26 Z1513 26),Z5300,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2550 49),Z6464,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3299 127),Z7331,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4542,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u36 Z1826 36),Z5456,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2755,Z6730,Z2755,Z2755⟩,⟨Z3618,(R (R Z7521 u24 24) u88 88),Z3618,Z3618⟩⟩,⟨⟨Z1065,Z4784,Z1065,Z1065⟩,⟨(R Z2105 u42 42),Z5853,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2947 113),Z6883,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3854,Z7658,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4178 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1395 26),(R (R Z5190 u78 78) u124 124),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6311,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3221,(R Z7226 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u76 Z608 76),Z4353,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5325 u124 124),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u49 Z2610 49),Z6552,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,(R (R Z7408 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z922,Z4648,Z922,Z922⟩,⟨(R u102 Z1899 102),Z5503,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2792,Z6776,Z2792,Z2792⟩,⟨Z3666,(R (R Z7543 u24 24) u88 88),Z3666,Z3666⟩⟩,⟨⟨Z1095,Z4827,Z1095,Z1095⟩,⟨(R u106 (R u74 Z2177 74) 106),(R Z5963 u82 82),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u63 Z3023 63),(R (R Z6948 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3879,Z7692,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3988,Z7755,(R u1 Z15 1)⟩,⟨(R Z1177 u88 88),(R Z5061 u78 78),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2236,(R Z6036 u82 82),Z2236,Z2236⟩,⟨Z3091,Z6998,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z328 79),Z4232,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1471,(R Z5220 u124 124),Z1471,Z1471⟩,⟨(R u49 Z2515 49),(R (R Z6370 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3251 127),(R Z7254 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z697 u10 10),(R Z4464 u124 124),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1655,Z5394,Z1655,Z1655⟩,⟨(R u36 Z2667 36),Z6615,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3501,Z7485,Z3501,Z3501⟩⟩,⟨⟨Z978,Z4718,Z978,Z978⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5662,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z2847 127),Z6808,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3756,Z7587,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4038,Z7812,(R u1 Z102 1)⟩,⟨(R u26 Z1297 26),(R Z5085 u78 78),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2312,(R Z6176 u82 82),Z2312,Z2312⟩,⟨(R u127 Z3162 127),(R Z7183 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z390,Z4266,Z390,Z390⟩,⟨(R u26 Z1501 26),Z5262,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2538 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3267 63),(R Z7290 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4510,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1770 36),(R Z5417 u124 124),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2719 49),Z6700,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3577,(R (R Z7506 u24 24) u88 88),Z3577,Z3577⟩⟩,⟨⟨(R Z1021 u88 88),Z4768,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2029,(R Z5750 u124 124),Z2029,Z2029⟩,⟨(R u104 Z2897 104),Z6838,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3817,Z7640,Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z173,(R Z4142 u78 78),Z173,Z173⟩,⟨Z1371,(R Z5145 u78 78),Z1371,Z1371⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6228 u82 82),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3203,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4310,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R u26 Z1517 26),Z5304,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2570 113),Z6487,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3320,Z7340,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z794 79),(R Z4548 u124 124),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u36 Z1833 36),Z5461,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2776 u38 38),(R Z6752 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3635,(R (R Z7526 u24 24) u88 88),Z3635,Z3635⟩⟩,⟨⟨Z1072,Z4795,Z1072,Z1072⟩,⟨(R u106 Z2115 106),Z5859,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2956 113),(R Z6907 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3860,Z7665,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z244,(R Z4186 u78 78),Z244,Z244⟩,⟨Z1401,Z5195,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6335,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3225,(R Z7230 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u76 Z616 76),Z4358,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5348,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),Z6563,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3452,Z7412,Z3452,Z3452⟩⟩,⟨⟨Z949,Z4684,Z949,Z949⟩,⟨(R u102 Z1906 102),Z5507,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2796 102),Z6783,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3683,(R (R Z7558 u24 24) u88 88),Z3683,Z3683⟩⟩,⟨⟨Z1122,Z4853,Z1122,Z1122⟩,⟨(R u106 (R u74 Z2182 74) 106),(R (R Z5976 u24 24) u88 88),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u63 Z3036 63),(R (R Z6955 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3883,Z7702,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4002,Z7765,(R u65 Z27 65)⟩,⟨Z1235,(R Z5068 u78 78),Z1235,Z1235⟩,⟨Z2241,(R (R Z6047 u24 24) u88 88),Z2241,Z2241⟩,⟨Z3095,Z7007,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z340 79),Z4240,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1481,Z5243,Z1481,Z1481⟩,⟨(R u113 Z2526 113),(R (R Z6383 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3255 127),(R Z7261 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4472,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5405,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2695 u124 124),Z6628,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3521,(R (R Z7492 u24 24) u88 88),Z3521,Z3521⟩⟩,⟨⟨Z985,Z4726,Z985,Z985⟩,⟨Z1977,Z5726,Z1977,Z1977⟩,⟨Z2855,Z6816,Z2855,Z2855⟩,⟨Z3761,Z7594,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4046,Z7847,(R u65 Z117 65)⟩,⟨(R u26 Z1306 26),(R Z5091 u78 78),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2339,(R Z6186 u82 82),Z2339,Z2339⟩,⟨(R u127 Z3166 127),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4282,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1505 26),(R Z5266 u124 124),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2542 49),Z6420,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3271 63),(R (R Z7307 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4530,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1812 u100 100),(R Z5441 u124 124),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2733 113),Z6716,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3593,(R (R Z7510 u24 24) u88 88),Z3593,Z3593⟩⟩,⟨⟨Z1046,Z4773,Z1046,Z1046⟩,⟨(R u104 Z2064 104),Z5824,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2912,Z6851,Z2912,Z2912⟩,⟨Z3828,Z7647,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4158 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1382,(R Z5178 u78 78),Z1382,Z1382⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6255,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3212,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u76 Z600 76),Z4322,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1528,(R Z5308 u124 124),Z1528,Z1528⟩,⟨(R Z2593 u82 82),Z6528,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3325,Z7389,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4630,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u36 Z1843 36) u40 40),(R Z5486 u124 124),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨Z2781,(R Z6759 u82 82),Z2781,Z2781⟩,⟨Z3642,(R (R Z7530 u24 24) u88 88),Z3642,Z3642⟩⟩,⟨⟨Z1081,Z4801,Z1081,Z1081⟩,⟨(R u106 Z2165 106),Z5865,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u26 Z2969 26),Z6920,(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3864,Z7679,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z261,Z4193,Z261,Z261⟩,⟨(R u26 Z1409 26),Z5202,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2454,(R (R Z6350 u24 24) u88 88),Z2454,Z2454⟩,⟨Z3229,(R Z7235 u82 82),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z622 15),Z4368,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5352,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),Z6572,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3460,Z7423,Z3460,Z3460⟩⟩,⟨⟨Z960,Z4694,Z960,Z960⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5605,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2801,(R (R Z6793 u24 24) u88 88),Z2801,Z2801⟩,⟨Z3697,(R (R Z7562 u24 24) u88 88),Z3697,Z3697⟩⟩,⟨⟨(R Z1127 u82 82),(R Z4857 u124 124),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2193,Z5991,Z2193,Z2193⟩,⟨(R u127 Z3057 127),Z6968,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3907,Z7723,Z3907,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4018,Z7772,(R u1 Z36 1)⟩,⟨(R Z1283 u90 90),(R Z5072 u78 78),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u36 Z2250 36),Z6068,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3125 63),Z7030,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4246 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1491,Z5247,Z1491,Z1491⟩,⟨(R u113 Z2530 113),(R (R Z6388 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),(R Z7278 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4492,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5409,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2699 u100 100) u124 124),Z6667,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3538,(R (R Z7497 u24 24) u88 88),Z3538,Z3538⟩⟩,⟨⟨Z1004,(R Z4751 u78 78),Z1004,Z1004⟩,⟨(R Z2002 u40 40),Z5740,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6824,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3765,Z7608,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4125 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1343,(R Z5101 u78 78),Z1343,Z1343⟩,⟨Z2344,(R Z6203 u82 82),Z2344,Z2344⟩,⟨Z3189,(R Z7194 u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z525 15),Z4294,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1509,Z5289,Z1509,Z1509⟩,⟨(R u49 Z2546 49),Z6448,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3292 127),(R (R Z7315 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4537,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1817,Z5450,Z1817,Z1817⟩,⟨(R u113 Z2744 113),Z6720,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3614,(R (R Z7517 u24 24) u88 88),Z3614,Z3614⟩⟩,⟨⟨Z1057,Z4780,Z1057,Z1057⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5828,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u49 Z2926 49),Z6877,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3832,Z7651,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4170 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1390,(R (R Z5185 u78 78) u124 124),Z1390,Z1390⟩,⟨(R u106 Z2386 106),Z6276,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3216,(R Z7215 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u76 (R u74 Z604 74) 76),Z4338,(R u76 (R u74 Z604 74) 76),(R u76 (R u74 Z604 74) 76)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5312 u124 124),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u49 Z2597 49),Z6540,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,(R (R Z7401 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4638,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1893 u38 38),(R Z5497 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2788,Z6764,Z2788,Z2788⟩,⟨Z3656,(R (R Z7536 u24 24) u88 88),Z3656,Z3656⟩⟩,⟨⟨Z1085,Z4809,Z1085,Z1085⟩,⟨(R u106 (R u74 Z2171 74) 106),Z5870,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u106 Z2997 106),Z6936,(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3874,Z7684,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u102 Z283 102),Z4204,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u76 Z1428 76),(R Z5206 u124 124),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2477,(R (R Z6356 u24 24) u88 88),Z2477,Z2477⟩,⟨(R u63 Z3237 63),(R Z7244 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4448,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1628 u24 24),Z5362,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u36 Z2653 36),Z6584,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3488,Z7445,Z3488,Z3488⟩⟩,⟨⟨Z965,(R Z4701 u124 124),Z965,Z965⟩,⟨(R u102 Z1956 102),(R Z5641 u124 124),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2814 63),(R (R Z6797 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3719,(R (R Z7566 u24 24) u88 88),Z3719,Z3719⟩⟩,⟨⟨Z1142,(R Z4896 u124 124),Z1142,Z1142⟩,⟨Z2204,Z6000,Z2204,Z2204⟩,⟨(R Z3068 u124 124),Z6977,(R Z3068 u124 124),(R Z3068 u124 124)⟩,⟨Z3943,Z7727,Z3943,Z3943⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3982,Z7740,(R u1 Z5 1)⟩,⟨Z1171,(R Z5057 u78 78),Z1171,Z1171⟩,⟨Z2218,Z6023,Z2218,Z2218⟩,⟨Z3085,Z6990,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z308 15),Z4211,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1464,Z5217,Z1464,Z1464⟩,⟨Z2503,(R (R Z6364 u24 24) u88 88),Z2503,Z2503⟩,⟨(R u127 Z3248 127),(R Z7249 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z693 u10 10),Z4458,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1645,(R Z5371 u124 124),Z1645,Z1645⟩,⟨(R u36 Z2664 36),Z6608,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3496,Z7465,Z3496,Z3496⟩⟩,⟨⟨Z972,Z4712,Z972,Z972⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5650 u124 124),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2840 127),(R (R Z6803 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3742,Z7578,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4032,Z7793,(R u1 Z45 1)⟩,⟨(R u26 Z1292 26),(R Z5080 u78 78),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6095,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨(R u127 Z3152 127),(R Z7175 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4254,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1497,Z5255,Z1497,Z1497⟩,⟨(R u113 Z2535 113),(R (R Z6395 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3264,(R Z7286 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z749 79),Z4502,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5414,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2707 49),Z6684,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3564,(R (R Z7502 u24 24) u88 88),Z3564,Z3564⟩⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R Z4764 u78 78),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u104 Z2010 104),Z5747,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2888 104),Z6829,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3810,Z7633,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4132 u78 78),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1366,(R Z5137 u78 78),Z1366,Z1366⟩,⟨Z2352,(R Z6219 u82 82),Z2352,Z2352⟩,⟨Z3199,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z555 79),Z4304,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1514,(R Z5301 u124 124),Z1514,Z1514⟩,⟨(R u49 Z2551 49),Z6472,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3300 127),Z7332,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4544,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u36 Z1827 36),Z5458,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2764,(R Z6748 u82 82),Z2764,Z2764⟩,⟨Z3619,(R (R Z7522 u24 24) u88 88),Z3619,Z3619⟩⟩,⟨⟨Z1069,Z4786,Z1069,Z1069⟩,⟨(R Z2108 u42 42),(R Z5855 u124 124),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2952 113),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3856,Z7659,Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4180 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1396 26),(R Z5191 u78 78),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6316,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3222,(R Z7227 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u76 Z609 76),Z4354,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R (R Z1552 u78 78) u90 90),Z5326,(R (R Z1552 u78 78) u90 90),(R (R Z1552 u78 78) u90 90)⟩,⟨(R u113 Z2621 113),Z6553,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3397,(R (R Z7409 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨Z938,Z4676,Z938,Z938⟩,⟨(R u102 Z1900 102),(R Z5504 u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2793 102),Z6777,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3668,(R (R Z7545 u24 24) u88 88),Z3668,Z3668⟩⟩,⟨⟨Z1096,Z4832,Z1096,Z1096⟩,⟨(R u106 (R u74 Z2178 74) 106),(R Z5964 u82 82),(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u63 Z3024 63),(R (R Z6949 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3880,Z7694,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3990,Z7760,(R u1 Z18 1)⟩,⟨(R Z1179 u88 88),(R Z5062 u78 78),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2237,Z6042,Z2237,Z2237⟩,⟨Z3092,Z6999,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z331 79),Z4234,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1478,Z5221,Z1478,Z1478⟩,⟨(R u49 Z2518 49),(R (R Z6372 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3252 127),(R Z7255 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4466,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1656 u88 88),(R Z5395 u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2680,Z6619,Z2680,Z2680⟩,⟨Z3510,(R (R Z7489 u24 24) u88 88),Z3510,Z3510⟩⟩,⟨⟨Z979,Z4720,Z979,Z979⟩,⟨(R u102 Z1969 102),Z5681,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2849 127),Z6809,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3758,Z7588,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4040,Z7834,(R u1 Z104 1)⟩,⟨(R u26 Z1299 26),(R (R Z5086 u78 78) u124 124),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2318,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2318,Z2318⟩,⟨(R u127 Z3163 127),(R Z7185 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4268,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1502,Z5263,Z1502,Z1502⟩,⟨(R u113 Z2539 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3268 63),(R Z7291 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4512,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1791,Z5432,Z1791,Z1791⟩,⟨(R u113 Z2727 113),Z6712,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3578,(R (R Z7507 u24 24) u88 88),Z3578,Z3578⟩⟩,⟨⟨(R (R Z1022 u82 82) u88 88),Z4769,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5751,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u104 Z2899 104),Z6843,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3823,Z7641,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4144 u78 78),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1375,(R (R Z5146 u78 78) u124 124),Z1375,Z1375⟩,⟨(R u106 Z2375 106),(R (R Z6238 u24 24) u88 88),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3208,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4312,(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨(R u26 Z1518 26),(R Z5305 u124 124),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2572 113),Z6492,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3321,Z7341,Z3321,Z3321⟩⟩,⟨⟨Z811,Z4550,Z811,Z811⟩,⟨(R u36 Z1834 36),(R Z5462 u124 124),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2777 u38 38),(R Z6753 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3637,(R (R Z7527 u24 24) u88 88),Z3637,Z3637⟩⟩,⟨⟨Z1074,Z4796,Z1074,Z1074⟩,⟨Z2121,(R Z5862 u124 124),Z2121,Z2121⟩,⟨(R u113 Z2958 113),(R Z6908 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3861,Z7666,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z247,(R Z4188 u78 78),Z247,Z247⟩,⟨Z1403,Z5196,Z1403,Z1403⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6343,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3226,(R Z7232 u82 82),Z3226,Z3226⟩⟩,⟨⟨Z618,(R Z4362 u124 124),Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5349,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),Z6564,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3455,Z7415,Z3455,Z3455⟩⟩,⟨⟨Z951,(R Z4686 u124 124),Z951,Z951⟩,⟨(R u102 Z1907 102),(R Z5508 u124 124),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2797,Z6784,Z2797,Z2797⟩,⟨Z3684,(R (R Z7559 u24 24) u88 88),Z3684,Z3684⟩⟩,⟨⟨(R (R Z1123 u82 82) u88 88),Z4854,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u106 Z2183 106),Z5982,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u63 Z3037 63),(R (R Z6956 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3884,Z7703,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4004,Z7766,(R u65 Z29 65)⟩,⟨(R u26 Z1236 26),(R Z5069 u78 78),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2242,(R (R Z6048 u24 24) u88 88),Z2242,Z2242⟩,⟨Z3096,Z7013,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z341 79),Z4242,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1482,Z5244,Z1482,Z1482⟩,⟨(R u113 Z2527 113),(R (R Z6384 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3256 127),(R Z7262 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4482,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5406 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2696 u100 100),Z6656,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3524,(R (R Z7493 u24 24) u88 88),Z3524,Z3524⟩⟩,⟨⟨Z986,Z4728,Z986,Z986⟩,⟨Z1989,Z5729,Z1989,Z1989⟩,⟨Z2859,Z6817,Z2859,Z2859⟩,⟨Z3762,Z7600,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4048,Z7850,(R u65 Z118 65)⟩,⟨(R u26 Z1310 26),(R Z5098 u78 78),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2340,(R Z6196 u82 82),Z2340,Z2340⟩,⟨Z3175,(R Z7191 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z426 1),Z4284,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1506 26),Z5267,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2543 49),Z6432,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3272 63),(R (R Z7308 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z758,Z4532,Z758,Z758⟩,⟨(R Z1813 u100 100),Z5442,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2738 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3595,(R (R Z7511 u24 24) u88 88),Z3595,Z3595⟩⟩,⟨⟨Z1048,Z4776,Z1048,Z1048⟩,⟨(R u104 Z2066 104),Z5825,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2914 49),Z6852,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3829,Z7648,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4160 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1383,(R Z5179 u78 78),Z1383,Z1383⟩,⟨(R u106 Z2380 106),Z6256,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3213,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u76 Z601 76),Z4324,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1530,Z5309,Z1530,Z1530⟩,⟨Z2594,Z6532,Z2594,Z2594⟩,⟨Z3326,Z7395,Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4632,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,Z5487,Z1871,Z1871⟩,⟨(R u102 Z2782 102),(R Z6761 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3644,(R (R Z7531 u24 24) u88 88),Z3644,Z3644⟩⟩,⟨⟨Z1082,Z4802,Z1082,Z1082⟩,⟨(R u106 (R u74 Z2166 74) 106),Z5867,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u26 Z2978 26),Z6929,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3866,Z7681,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4194,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1412,Z5203,Z1412,Z1412⟩,⟨Z2466,(R (R Z6352 u24 24) u88 88),Z2466,Z2466⟩,⟨(R u63 Z3232 63),(R Z7236 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4424,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5359,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),Z6579,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3464,Z7442,Z3464,Z3464⟩⟩,⟨⟨Z961,Z4696,Z961,Z961⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5606 u124 124),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2806,(R (R Z6794 u24 24) u88 88),Z2806,Z2806⟩,⟨Z3699,(R (R Z7563 u24 24) u88 88),Z3699,Z3699⟩⟩,⟨⟨(R (R Z1128 u82 82) u88 88),Z4858,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2197,Z5992,Z2197,Z2197⟩,⟨(R u127 Z3061 127),Z6971,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3910,Z7724,Z3910,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4020,Z7787,(R u1 Z38 1)⟩,⟨(R (R Z1285 u73 73) u90 90),(R Z5073 u78 78),(R (R Z1285 u73 73) u90 90),(R (R Z1285 u73 73) u90 90)⟩,⟨(R u36 Z2259 36),Z6071,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u63 Z3127 63),Z7033,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z349,(R Z4247 u124 124),Z349,Z349⟩,⟨Z1492,Z5250,Z1492,Z1492⟩,⟨(R u113 Z2531 113),(R (R Z6389 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),(R Z7281 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4494,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5410 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,Z6668,Z2700,Z2700⟩,⟨Z3540,(R (R Z7498 u24 24) u88 88),Z3540,Z3540⟩⟩,⟨⟨Z1005,(R Z4752 u78 78),Z1005,Z1005⟩,⟨(R u104 Z2004 104),(R Z5741 u124 124),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6825,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3769,Z7624,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4126 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1355,(R Z5116 u78 78),Z1355,Z1355⟩,⟨Z2345,(R Z6204 u82 82),Z2345,Z2345⟩,⟨Z3194,(R Z7196 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z531 15),Z4296,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1510,(R Z5290 u124 124),Z1510,Z1510⟩,⟨(R u49 Z2547 49),Z6450,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3293 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4538,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1820 36),Z5451,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2745 113),Z6721,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3615,(R (R Z7518 u24 24) u88 88),Z3615,Z3615⟩⟩,⟨⟨Z1058,Z4781,Z1058,Z1058⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5831,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u49 Z2932 49),Z6878,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3842,Z7655,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4172 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1392,(R Z5187 u78 78),Z1392,Z1392⟩,⟨(R u102 Z2388 102),Z6292,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3218,(R Z7216 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z4348,(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨(R Z1548 u90 90),Z5316,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2598 49),Z6547,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,(R (R Z7402 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u26 Z875 26),Z4640,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1894 u38 38),Z5500,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2789 102),(R (R Z6765 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3661,(R (R Z7537 u24 24) u88 88),Z3661,Z3661⟩⟩,⟨⟨Z1086,Z4810,Z1086,Z1086⟩,⟨(R u106 (R u74 Z2172 74) 106),(R Z5871 u124 124),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R u106 Z3008 106),Z6937,(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3875,Z7685,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4206,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u76 Z1437 76),Z5207,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R Z2478 u40 40),(R (R Z6358 u24 24) u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3238 63),(R Z7245 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),Z4450,(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨Z1629,Z5365,Z1629,Z1629⟩,⟨Z2654,Z6596,Z2654,Z2654⟩,⟨Z3489,Z7450,Z3489,Z3489⟩⟩,⟨⟨Z966,(R Z4704 u124 124),Z966,Z966⟩,⟨(R u102 Z1957 102),Z5643,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2815 63),(R (R Z6798 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3722,Z7567,Z3722,Z3722⟩⟩,⟨⟨(R Z1153 u24 24),Z4897,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2205,Z6007,Z2205,Z2205⟩,⟨Z3074,Z6978,Z3074,Z3074⟩,⟨Z3963,Z7729,Z3963,Z3963⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3984,Z7744,(R u1 Z9 1)⟩,⟨Z1174,(R Z5058 u78 78),Z1174,Z1174⟩,⟨Z2223,Z6028,Z2223,Z2223⟩,⟨Z3086,Z6992,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z309 15),Z4212,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1465,Z5218,Z1465,Z1465⟩,⟨(R u49 Z2510 49),(R (R Z6366 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3249 127),(R Z7252 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z694 u10 10),Z4460,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1653 u88 88),Z5372,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2665,Z6611,Z2665,Z2665⟩,⟨Z3498,Z7467,Z3498,Z3498⟩⟩,⟨⟨Z973,(R Z4714 u124 124),Z973,Z973⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5652 u124 124),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z2841 127),(R (R Z6804 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3745,Z7583,Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z88,Z4034,Z7795,Z88⟩,⟨(R u26 Z1293 26),(R Z5083 u78 78),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2295,Z6096,Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R Z7176 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u104 Z383 104),Z4262,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1499,(R Z5256 u124 124),Z1499,Z1499⟩,⟨(R u113 Z2536 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3265 63),(R Z7287 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4504,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5415 u124 124),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u49 Z2712 49),Z6688,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3572,(R (R Z7503 u24 24) u88 88),Z3572,Z3572⟩⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R (R Z4766 u78 78) u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u104 Z2013 104),(R Z5748 u124 124),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 Z2891 104),Z6834,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3813,Z7638,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4138 u78 78),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1369,(R Z5143 u78 78),Z1369,Z1369⟩,⟨Z2358,(R Z6223 u82 82),Z2358,Z2358⟩,⟨Z3200,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z556 79),(R Z4306 u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1515,Z5302,Z1515,Z1515⟩,⟨(R u113 Z2568 113),Z6474,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R Z3316 u124 124),Z7335,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4545 u124 124),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u36 Z1828 36),Z5459,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2768,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2768,Z2768⟩,⟨Z3620,(R (R Z7523 u24 24) u88 88),Z3620,Z3620⟩⟩,⟨⟨Z1070,Z4787,Z1070,Z1070⟩,⟨(R u106 Z2110 106),Z5856,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2953 113),(R Z6905 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3858,Z7662,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4182 u78 78) u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1398 26),(R (R Z5192 u78 78) u124 124),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6319,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3223,(R Z7228 u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u76 Z610 76),Z4355,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5340,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2622 113),Z6555,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3399,(R (R Z7410 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨Z941,Z4678,Z941,Z941⟩,⟨(R u102 Z1901 102),Z5505,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2794,(R (R Z6779 u24 24) u88 88),Z2794,Z2794⟩,⟨Z3680,(R (R Z7554 u24 24) u88 88),Z3680,Z3680⟩⟩,⟨⟨Z1110,(R Z4836 u124 124),Z1110,Z1110⟩,⟨(R u106 (R u74 Z2180 74) 106),(R (R Z5974 u24 24) u88 88),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u63 Z3025 63),(R (R Z6950 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3881,Z7700,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3998,Z7762,(R u65 Z24 65)⟩,⟨(R Z1180 u88 88),(R Z5065 u78 78),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2238,Z6044,Z2238,Z2238⟩,⟨Z3093,Z7004,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z334 79),Z4236,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1479,Z5236,Z1479,Z1479⟩,⟨(R u49 Z2524 49),(R (R Z6380 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3253 127),(R Z7256 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4468,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1657 u88 88),Z5396,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2686,Z6623,Z2686,Z2686⟩,⟨Z3512,(R (R Z7490 u24 24) u88 88),Z3512,Z3512⟩⟩,⟨⟨Z980,(R Z4722 u124 124),Z980,Z980⟩,⟨(R u102 Z1970 102),Z5683,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2850 127),Z6813,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3759,Z7592,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4042 u124 124),Z7843,(R u65 Z115 65)⟩,⟨(R u26 Z1301 26),(R Z5087 u78 78),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2319,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2319,Z2319⟩,⟨(R u127 Z3164 127),(R Z7186 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u104 Z394 104),Z4270,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1503,Z5264,Z1503,Z1503⟩,⟨(R u113 Z2540 113),Z6412,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3269 63),Z7296,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4522,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1808,Z5439,Z1808,Z1808⟩,⟨(R u113 Z2731 113),(R Z6714 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3589,(R (R Z7508 u24 24) u88 88),Z3589,Z3589⟩⟩,⟨⟨Z1023,Z4771,Z1023,Z1023⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5752 u124 124),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u104 Z2902 104),Z6845,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3826,Z7642,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4146 u78 78),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1376,(R Z5147 u78 78),Z1376,Z1376⟩,⟨(R u102 Z2376 102),(R (R Z6240 u24 24) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3209,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z4318,(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,⟨(R u26 Z1519 26),Z5306,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2573 113),Z6519,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3323,Z7350,Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4552,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1838 36),Z5463,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2778 u38 38),(R Z6754 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3639,(R (R Z7528 u24 24) u88 88),Z3639,Z3639⟩⟩,⟨⟨Z1075,(R Z4797 u124 124),Z1075,Z1075⟩,⟨(R Z2135 u73 73),Z5863,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2961,(R Z6912 u82 82),Z2961,Z2961⟩,⟨Z3862,Z7676,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z249,Z4190,Z249,Z249⟩,⟨(R u26 Z1405 26),Z5197,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6344,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3227,(R Z7233 u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z619 15),(R Z4364 u124 124),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5350 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2633 113),Z6568,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3456,Z7417,Z3456,Z3456⟩⟩,⟨⟨Z952,(R Z4688 u124 124),Z952,Z952⟩,⟨Z1913,Z5603,Z1913,Z1913⟩,⟨(R u102 Z2798 102),Z6785,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3686,(R (R Z7560 u24 24) u88 88),Z3686,Z3686⟩⟩,⟨⟨(R (R Z1124 u82 82) u88 88),Z4855,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2189,Z5984,Z2189,Z2189⟩,⟨Z3042,(R (R Z6957 u24 24) u88 88),Z3042,Z3042⟩,⟨Z3885,Z7704,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4006,Z7767,(R u65 Z30 65)⟩,⟨Z1274,(R Z5070 u78 78),Z1274,Z1274⟩,⟨(R u36 Z2247 36),Z6056,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3097,Z7028,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z343 79),Z4244,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1483,(R Z5245 u124 124),Z1483,Z1483⟩,⟨(R u113 Z2528 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),(R Z7263 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4484,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5407,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6659,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3525,(R (R Z7495 u24 24) u88 88),Z3525,Z3525⟩⟩,⟨⟨Z990,(R Z4730 u124 124),Z990,Z990⟩,⟨Z1990,(R Z5730 u124 124),Z1990,Z1990⟩,⟨Z2860,Z6819,Z2860,Z2860⟩,⟨Z3763,Z7601,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4122 u78 78),Z7852,(R u65 Z126 65)⟩,⟨(R u26 (R Z1311 u10 10) 26),(R Z5099 u78 78),(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨Z2342,(R Z6199 u82 82),Z2342,Z2342⟩,⟨Z3177,(R Z7192 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z512,Z4290,Z512,Z512⟩,⟨(R u26 Z1507 26),Z5286,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2544 49),Z6435,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3273 63),(R (R Z7309 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4534,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1814 u100 100),Z5443,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2739 113),Z6718,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3596,(R (R Z7512 u24 24) u88 88),Z3596,Z3596⟩⟩,⟨⟨Z1051,Z4778,Z1051,Z1051⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5826 u124 124),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u49 Z2920 49),Z6855,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3830,Z7649,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4166 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1388,(R Z5182 u78 78),Z1388,Z1388⟩,⟨(R u102 Z2382 102),Z6271,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3214,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4326,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1535,(R Z5310 u124 124),Z1535,Z1535⟩,⟨(R u49 Z2595 49),Z6536,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3352,(R (R Z7399 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4634,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1886,Z5495,Z1886,Z1886⟩,⟨Z2783,(R Z6762 u82 82),Z2783,Z2783⟩,⟨Z3645,(R (R Z7534 u24 24) u88 88),Z3645,Z3645⟩⟩,⟨⟨Z1083,Z4805,Z1083,Z1083⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z5868 u124 124),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u26 Z2980 26),(R (R Z6932 u24 24) u88 88),(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3868,Z7682,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4195,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1425,Z5204,Z1425,Z1425⟩,⟨(R Z2475 u40 40),(R (R Z6354 u24 24) u88 88),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3233 63),(R Z7237 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4426,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1606,Z5360,Z1606,Z1606⟩,⟨Z2647,Z6580,Z2647,Z2647⟩,⟨Z3465,Z7443,Z3465,Z3465⟩⟩,⟨⟨Z962,Z4698,Z962,Z962⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5607,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z2808 63),(R (R Z6795 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3701,(R (R Z7564 u24 24) u88 88),Z3701,Z3701⟩⟩,⟨⟨Z1129,Z4890,Z1129,Z1129⟩,⟨Z2198,Z5996,Z2198,Z2198⟩,⟨(R u127 Z3062 127),Z6972,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3927,Z7725,Z3927,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4026,Z7788,(R u1 Z39 1)⟩,⟨(R (R Z1286 u73 73) u90 90),(R Z5075 u78 78),(R (R Z1286 u73 73) u90 90),(R (R Z1286 u73 73) u90 90)⟩,⟨(R u106 Z2269 106),Z6072,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u63 Z3128 63),Z7034,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z353,(R Z4248 u124 124),Z353,Z353⟩,⟨Z1494,Z5252,Z1494,Z1494⟩,⟨(R u113 Z2532 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),(R Z7283 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4496,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5411,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2701 49),Z6672,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3542,(R (R Z7499 u24 24) u88 88),Z3542,Z3542⟩⟩,⟨⟨Z1006,(R Z4753 u78 78),Z1006,Z1006⟩,⟨(R u104 Z2006 104),Z5744,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6826,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3771,Z7626,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4127 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1357,(R Z5123 u78 78),Z1357,Z1357⟩,⟨Z2347,(R Z6212 u82 82),Z2347,Z2347⟩,⟨Z3195,(R Z7197 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4298,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u26 Z1511 26),Z5291,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2548 49),Z6456,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3294 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4539,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1821 36),(R Z5452 u124 124),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2750,Z6722,Z2750,Z2750⟩,⟨Z3616,(R (R Z7519 u24 24) u88 88),Z3616,Z3616⟩⟩,⟨⟨Z1059,(R Z4782 u124 124),Z1059,Z1059⟩,⟨Z2083,(R Z5833 u124 124),Z2083,Z2083⟩,⟨(R u113 Z2940 113),Z6881,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3845,Z7656,Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4174 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1393,(R (R Z5188 u78 78) u124 124),Z1393,Z1393⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R Z6294 u24 24) u88 88),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3219,(R Z7222 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u76 (R u74 Z606 74) 76),Z4350,(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨(R (R Z1549 u78 78) u90 90),Z5319,(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u49 Z2608 49),Z6548,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3392,(R (R Z7406 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨Z887,(R Z4644 u124 124),Z887,Z887⟩,⟨(R Z1896 u38 38),(R Z5501 u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2790,Z6767,Z2790,Z2790⟩,⟨Z3663,(R (R Z7538 u24 24) u88 88),Z3663,Z3663⟩⟩,⟨⟨Z1093,(R Z4811 u124 124),Z1093,Z1093⟩,⟨(R u106 (R u74 Z2175 74) 106),Z5934,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z6946 u24 24) u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,⟨Z3876,Z7687,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),Z4208,(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5210,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R Z2479 u40 40),(R (R Z6359 u24 24) u88 88),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3241 63),(R Z7246 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z685,Z4452,Z685,Z685⟩,⟨(R Z1630 u24 24),Z5367,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u36 Z2655 36),Z6598,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3491,Z7451,Z3491,Z3491⟩⟩,⟨⟨Z967,Z4706,Z967,Z967⟩,⟨(R u102 Z1959 102),(R Z5645 u124 124),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2826 63),(R (R Z6800 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3733,Z7574,Z3733,Z3733⟩⟩,⟨⟨(R Z1154 u24 24),(R Z4899 u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2209,Z6008,Z2209,Z2209⟩,⟨Z3075,Z6979,Z3075,Z3075⟩,⟨(R Z3966 u124 124),Z7731,(R Z3966 u124 124),(R Z3966 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3986,Z7745,(R u1 Z12 1)⟩,⟨(R Z1176 u88 88),(R Z5060 u78 78),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2229,(R Z6035 u82 82),Z2229,Z2229⟩,⟨Z3087,Z6996,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z320 15),Z4224,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1470,Z5219,Z1470,Z1470⟩,⟨(R u49 Z2511 49),(R (R Z6368 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),(R Z7253 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z695,(R Z4462 u124 124),Z695,Z695⟩,⟨(R Z1654 u88 88),Z5393,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u36 Z2666 36),Z6612,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3500,Z7478,Z3500,Z3500⟩⟩,⟨⟨Z974,(R Z4716 u124 124),Z974,Z974⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5661 u124 124),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z2846 127),(R (R Z6805 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3746,Z7585,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4036,Z7809,(R u1 Z91 1)⟩,⟨(R u26 Z1295 26),(R Z5084 u78 78),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2300,Z6100,Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R Z7177 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u104 Z386 104),Z4264,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1500,Z5260,Z1500,Z1500⟩,⟨(R u113 Z2537 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3266 63),(R Z7289 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4508 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,Z5416,Z1765,Z1765⟩,⟨(R u49 Z2717 49),Z6695,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3575,(R (R Z7504 u24 24) u88 88),Z3575,Z3575⟩⟩,⟨⟨(R Z1020 u82 82),(R Z4767 u78 78),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2015,Z5749,Z2015,Z2015⟩,⟨Z2896,Z6836,Z2896,Z2896⟩,⟨Z3814,Z7639,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4140 u78 78),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1370,(R Z5144 u78 78),Z1370,Z1370⟩,⟨Z2364,(R Z6227 u82 82),Z2364,Z2364⟩,⟨Z3201,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z557 79),(R Z4308 u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1516,Z5303,Z1516,Z1516⟩,⟨(R u113 Z2569 113),Z6476,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3318,Z7338,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z792 79),(R Z4546 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1832 36),Z5460,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2775,(R Z6751 u82 82),Z2775,Z2775⟩,⟨Z3632,(R (R Z7525 u24 24) u88 88),Z3632,Z3632⟩⟩,⟨⟨Z1071,Z4788,Z1071,Z1071⟩,⟨(R u106 Z2112 106),Z5857,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2955 113),(R Z6906 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3859,Z7664,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4184 u78 78) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1399,Z5193,Z1399,Z1399⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6332,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3224,(R Z7229 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u76 Z611 76),Z4356,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5341,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),Z6559,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3451,Z7411,Z3451,Z3451⟩⟩,⟨⟨Z948,Z4680,Z948,Z948⟩,⟨(R u102 Z1905 102),(R Z5506 u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2795 102),Z6782,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3682,(R (R Z7557 u24 24) u88 88),Z3682,Z3682⟩⟩,⟨⟨Z1111,Z4851,Z1111,Z1111⟩,⟨(R u106 (R u74 Z2181 74) 106),(R (R Z5975 u24 24) u88 88),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u63 Z3031 63),(R (R Z6954 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3882,Z7701,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4000,Z7763,(R u65 Z26 65)⟩,⟨Z1181,(R Z5067 u78 78),Z1181,Z1181⟩,⟨Z2240,(R (R Z6046 u24 24) u88 88),Z2240,Z2240⟩,⟨Z3094,Z7006,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z335 79),Z4238,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1480,Z5241,Z1480,Z1480⟩,⟨(R u113 Z2525 113),(R (R Z6382 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),(R Z7260 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4470,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1659,Z5404,Z1659,Z1659⟩,⟨(R (R Z2694 u100 100) u124 124),Z6624,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3517,(R (R Z7491 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨Z984,(R Z4724 u124 124),Z984,Z984⟩,⟨(R u102 Z1975 102),Z5694,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2852 127),Z6815,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3760,Z7593,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4044 u124 124),Z7845,(R u65 Z116 65)⟩,⟨(R u26 Z1303 26),(R Z5090 u78 78),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2330,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2330,Z2330⟩,⟨(R u127 Z3165 127),(R Z7187 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u104 Z397 104),Z4272,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1504,Z5265,Z1504,Z1504⟩,⟨Z2541,Z6416,Z2541,Z2541⟩,⟨(R u63 Z3270 63),Z7304,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4524,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1809,Z5440,Z1809,Z1809⟩,⟨(R u113 Z2732 113),Z6715,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3591,(R (R Z7509 u24 24) u88 88),Z3591,Z3591⟩⟩,⟨⟨Z1025,Z4772,Z1025,Z1025⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5823,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z2907 u88 88),Z6847,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3827,Z7643,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4148 u78 78),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z1381,(R Z5166 u78 78),Z1381,Z1381⟩,⟨Z2377,Z6244,Z2377,Z2377⟩,⟨Z3210,(R (R (R Z7210 u24 24) u82 82) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u76 Z599 76),Z4320,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1520,Z5307,Z1520,Z1520⟩,⟨(R u113 Z2575 113),Z6527,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3324,Z7352,Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4628,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u36 Z1841 36) u40 40),Z5485,(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨(R Z2779 u38 38),(R Z6755 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3641,(R (R Z7529 u24 24) u88 88),Z3641,Z3641⟩⟩,⟨⟨Z1076,Z4798,Z1076,Z1076⟩,⟨(R u106 Z2164 106),(R Z5864 u124 124),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2965,(R Z6913 u82 82),Z2965,Z2965⟩,⟨Z3863,Z7678,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z258,Z4192,Z258,Z258⟩,⟨(R u26 Z1407 26),Z5200,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6348,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3228,(R Z7234 u82 82),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z621 15),Z4366,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5351,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),Z6571,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3458,Z7419,Z3458,Z3458⟩⟩,⟨⟨Z953,Z4692,Z953,Z953⟩,⟨Z1923,Z5604,Z1923,Z1923⟩,⟨(R u102 Z2799 102),Z6790,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3688,(R (R Z7561 u24 24) u88 88),Z3688,Z3688⟩⟩,⟨⟨(R (R Z1125 u82 82) u88 88),Z4856,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2191,Z5986,Z2191,Z2191⟩,⟨(R u127 Z3056 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3886,Z7707,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4008,Z7768,(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R (R Z1282 u73 73) u90 90),(R (R Z5071 u78 78) u124 124),(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨Z2248,Z6063,Z2248,Z2248⟩,⟨Z3124,Z7029,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z344 79),(R Z4245 u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1490,Z5246,Z1490,Z1490⟩,⟨(R u113 Z2529 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3258 127),(R Z7267 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4490,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5408,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2698 u100 100) u124 124),Z6663,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3536,(R (R Z7496 u24 24) u88 88),Z3536,Z3536⟩⟩,⟨⟨(R Z995 u24 24),(R Z4732 u124 124),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2001 u40 40),Z5739,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2880 u40 40),Z6820,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3764,Z7602,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4124 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1341,(R (R Z5100 u78 78) u124 124),Z1341,Z1341⟩,⟨Z2343,(R Z6200 u82 82),Z2343,Z2343⟩,⟨Z3183,(R Z7193 u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z524 15),Z4292,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1508,Z5287,Z1508,Z1508⟩,⟨(R u49 Z2545 49),Z6444,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3274 63),(R (R Z7310 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4536,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1815 u100 100),Z5446,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2743 113),Z6719,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,(R (R Z7513 u24 24) u88 88),Z3613,Z3613⟩⟩,⟨⟨Z1052,Z4779,Z1052,Z1052⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5827,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u49 Z2921 49),Z6875,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3831,Z7650,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4168 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1389,(R Z5184 u78 78),Z1389,Z1389⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6275,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3215,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z4328,(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨Z1541,Z5311,Z1541,Z1541⟩,⟨(R u49 Z2596 49),Z6539,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3375,(R (R Z7400 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4636,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1892 u38 38),Z5496,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2787 102),(R Z6763 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3654,(R (R Z7535 u24 24) u88 88),Z3654,Z3654⟩⟩,⟨⟨Z1084,Z4807,Z1084,Z1084⟩,⟨(R u106 Z2170 106),(R Z5869 u124 124),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2986 u42 42),Z6935,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3873,Z7683,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u102 Z277 102),Z4202,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u76 Z1426 76),Z5205,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2476 u40 40),(R (R Z6355 u24 24) u88 88),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3234 63),(R Z7243 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4428,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1627 u24 24),(R Z5361 u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2652,Z6582,Z2652,Z2652⟩,⟨Z3467,Z7444,Z3467,Z3467⟩⟩,⟨⟨Z964,Z4700,Z964,Z964⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5628,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z2811 63),(R (R Z6796 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3703,(R (R Z7565 u24 24) u88 88),Z3703,Z3703⟩⟩,⟨⟨Z1141,Z4894,Z1141,Z1141⟩,⟨Z2203,Z5999,Z2203,Z2203⟩,⟨(R u127 Z3063 127),Z6973,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3931,Z7726,Z3931,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4028,Z7790,(R u1 Z41 1)⟩,⟨(R u26 Z1289 26),(R Z5076 u78 78),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u106 (R u76 Z2272 76) 106),Z6080,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨(R u63 Z3140 63),Z7035,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4250,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1495,Z5253,Z1495,Z1495⟩,⟨(R u113 Z2533 113),(R (R Z6392 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3262 127),(R Z7284 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4498,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5412,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2705 49),Z6679,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3543,(R (R Z7500 u24 24) u88 88),Z3543,Z3543⟩⟩,⟨⟨Z1016,(R Z4757 u78 78),Z1016,Z1016⟩,⟨(R u104 Z2007 104),(R Z5745 u124 124),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6827,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3773,Z7627,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z139,(R Z4128 u78 78),Z139,Z139⟩,⟨Z1361,(R (R Z5125 u78 78) u124 124),Z1361,Z1361⟩,⟨Z2348,(R Z6215 u82 82),Z2348,Z2348⟩,⟨Z3196,(R Z7198 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4300,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u26 Z1512 26),Z5299,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2549 49),Z6460,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3298 127),Z7321,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4540,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1822 36),Z5453,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2753,Z6728,Z2753,Z2753⟩,⟨Z3617,(R (R Z7520 u24 24) u88 88),Z3617,Z3617⟩⟩,⟨⟨Z1063,Z4783,Z1063,Z1063⟩,⟨(R Z2104 u42 42),Z5834,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2943 113),Z6882,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3847,Z7657,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4176 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1394,(R Z5189 u78 78),Z1394,Z1394⟩,⟨Z2401,Z6300,Z2401,Z2401⟩,⟨Z3220,(R Z7224 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u76 (R u74 Z607 74) 76),Z4352,(R u76 (R u74 Z607 74) 76),(R u76 (R u74 Z607 74) 76)⟩,⟨(R Z1550 u78 78),Z5323,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u49 Z2609 49),Z6551,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3393,(R (R Z7407 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨Z917,Z4646,Z917,Z917⟩,⟨Z1897,Z5502,Z1897,Z1897⟩,⟨(R u102 Z2791 102),Z6768,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3665,(R (R Z7541 u24 24) u88 88),Z3665,Z3665⟩⟩,⟨⟨Z1094,Z4812,Z1094,Z1094⟩,⟨(R u106 Z2176 106),(R Z5962 u82 82),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3018,(R (R Z6947 u24 24) u88 88),Z3018,Z3018⟩,⟨Z3878,Z7688,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4209,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1447,Z5211,Z1447,Z1447⟩,⟨(R u104 Z2491 104),(R (R Z6362 u24 24) u88 88),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u63 Z3244 63),(R Z7247 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z691,Z4454,Z691,Z691⟩,⟨(R Z1631 u24 24),Z5369,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u36 Z2659 36),Z6600,(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3493,Z7458,Z3493,Z3493⟩⟩,⟨⟨Z969,Z4708,Z969,Z969⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5648 u124 124),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2834 127),(R (R Z6801 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3735,Z7576,Z3735,Z3735⟩⟩,⟨⟨Z1167,Z4900,Z1167,Z1167⟩,⟨Z2214,Z6011,Z2214,Z2214⟩,⟨Z3083,Z6981,Z3083,Z3083⟩,⟨(R Z3978 u78 78),Z7736,(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30203 ok30203)
