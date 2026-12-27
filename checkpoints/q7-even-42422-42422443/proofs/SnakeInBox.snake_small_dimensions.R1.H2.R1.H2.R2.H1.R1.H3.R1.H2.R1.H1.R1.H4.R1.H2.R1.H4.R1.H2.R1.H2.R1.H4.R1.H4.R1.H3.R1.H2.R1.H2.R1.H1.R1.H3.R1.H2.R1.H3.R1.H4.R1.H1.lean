import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s25230 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359063) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 963865983540953134) (lf 10805813393) (lf 10805813393)) (node (lf 1062963874826322060) (lf 114358336749576) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 141303419347153) (lf 7969939303522319876164) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1155085) (lf 131948911951907) (lf 1155085) (lf 1155085)) (node (lf 30240126951443) (lf 9298276008120105762874) (lf 30240126951443) (lf 30240126951443)) (node (lf 64327672045637) (lf 9002758786880050085908) (lf 64327672045637) (lf 64327672045637)) (lf 113643749955258445950812216)) (node (node (lf 12013707411) (lf 864770298930003984) (lf 12013707411) (lf 12013707411)) (node (lf 67624059232299) (lf 1004406080929234964) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827023) (lf 101166478721066) (lf 1827023) (lf 1827023)) (lf 9445872513899808129212)) (node (node (lf 12550643867) (lf 9298275991627431346204) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 1004421476508172344) (lf 1663171) (lf 1663171)) (node (lf 131957033582820) (lf 127558113624156) (lf 131957033582820) (lf 131957033582820)) (lf 3326231))) (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (node (lf 126456052433063) (lf 102260219002932) (lf 126456052433063) (lf 126456052433063)) (node (lf 663631) (lf 7305757404690416893960) (lf 663631) (lf 663631)) (node (lf 16443662515) (lf 8707908146763358076998) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537279629) (lf 131948912214051) (lf 10537279629) (lf 10537279629)) (node (lf 33538661834773) (lf 9150566950839874437184) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798002144061472918) (lf 7674647256766074994708) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141303956185305)) (node (node (lf 10182981059645553156100) (lf 9298239956233342550032) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 35738222026805) (lf 1099000915765919782) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990887) (lf 103366441533496) (lf 1990887) (lf 1990887)) (lf 2056431)) (node (node (lf 85837127663781805736280084) (lf 100061195714600) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7047012421) (lf 1004418178912763974) (lf 7047012421) (lf 7047012421)) (node (lf 16846250155) (lf 9003001997752602951730) (lf 16846250155) (lf 16846250155)) (lf 3309867))) (node (node (node (lf 4764803079) (lf 3277173) (lf 4764803079) (lf 4764803079)) (node (lf 10994736874783047434250) (lf 119852807913524) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 47834460741651) (lf 8560181037701221892104) (lf 47834460741651) (lf 47834460741651)) (lf 112434676543674628493180980)) (node (node (lf 11745222795) (lf 819734300642836496) (lf 11745222795) (lf 11745222795)) (node (lf 93694038668630720082395158) (lf 1135026961187029076) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12765696388745191374922) (lf 7969876226739257507860) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 16980599003)) (node (node (lf 14429642887) (lf 837755296490618908) (lf 14429642887) (lf 14429642887)) (node (lf 12953559197) (lf 13154902084) (lf 12953559197) (lf 12953559197)) (node (lf 16443547845) (lf 134153036005436) (lf 16443547845) (lf 16443547845)) (lf 8658034753)) (node (node (lf 8117414157133615939732) (lf 1117005965339246632) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7047094281) (lf 1099000918718709842) (lf 7047094281) (lf 7047094281)) (node (lf 16980517101) (lf 9002902921859335503928) (lf 16980517101) (lf 16980517101)) (lf 3506491))) (node (node (node (lf 2751602697) (lf 3473791) (lf 2751602697) (lf 2751602697)) (node (lf 1941645) (lf 927841584434233398) (lf 1941645) (lf 1941645)) (node (lf 51133264076883) (lf 101164465455116) (lf 51133264076883) (lf 51133264076883)) (lf 16712130791)) (node (node (lf 114908697043081) (lf 864770297587728400) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737953558569) (lf 1004410478170505224) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389369947) (lf 103365233573926) (lf 8389369947) (lf 8389369947)) (lf 114852675792889672658419772)) (node (node (lf 14564139145) (lf 7600923335263932383260) (lf 14564139145) (lf 14564139145)) (node (lf 96718788228421268288241696) (lf 15839256684) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 114362765934666) (lf 16577781927) (lf 16577781927)) (lf 3318163)) (node (node (lf 1564827) (lf 1080959575597154350) (lf 1564827) (lf 1564827)) (node (lf 15906513099) (lf 7305577260705321746440) (lf 15906513099) (lf 15906513099)) (node (lf 16040943791) (lf 8560181066288524214332) (lf 16040943791) (lf 16040943791)) (lf 3424585)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 1135002771931168814) (lf 12953329809) (lf 12953329809)) (node (lf 44535523139655) (lf 127552476479496) (lf 44535523139655) (lf 44535523139655)) (node (lf 1085498367919587536) (lf 8117540277710028996676) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1206973497100812292) (lf 136352529055796) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 92487031301390908245950482) (lf 9150512907644345892928) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400632852) (lf 107762072190996) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905775554793)) (node (node (lf 12013756563) (lf 9150449830861283524624) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 1004417076045676564) (lf 103916399648939) (lf 103916399648939)) (node (lf 1585337443753328672) (lf 127554758180906) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 1056887)) (node (node (lf 12550627467) (lf 1116988373152940072) (lf 12550627467) (lf 12550627467)) (node (lf 125357547602052) (lf 1004421476776607804) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449976939) (lf 134155988795496) (lf 7449976939) (lf 7449976939)) (lf 3522845))) (node (node (node (lf 9463472261) (lf 3342691) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174537) (lf 1135009369000722484) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436465169) (lf 8560136001704948105224) (lf 5436465169) (lf 5436465169)) (node (lf 16846315699) (lf 8560280157574954451026) (lf 16846315699) (lf 16846315699))) (node (node (lf 1155205) (lf 702640709391581200) (lf 1155205) (lf 1155205)) (node (lf 64325524332597) (lf 9298276011418640646208) (lf 64325524332597) (lf 64325524332597)) (node (lf 66526426882133) (lf 7231952420594004721684) (lf 66526426882133) (lf 66526426882133)) (lf 9445854497302812360920)) (node (node (lf 1237015) (lf 837755296490520604) (lf 1237015) (lf 1237015)) (node (lf 68723570860085) (lf 1004410480452206634) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315726437) (lf 118759604551736) (lf 7315726437) (lf 7315726437)) (lf 2023647)) (node (node (lf 121506572230805) (lf 102260219002920) (lf 121506572230805) (lf 121506572230805)) (node (lf 5436399625) (lf 1062972120894373958) (lf 5436399625) (lf 5436399625)) (node (lf 68727060930661) (lf 8560136028093227171896) (lf 68727060930661) (lf 68727060930661)) (lf 3506479))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 15772016811) (lf 1080981565829988404) (lf 15772016811) (lf 15772016811)) (node (lf 63228026183699) (lf 8560226073697495678984) (lf 63228026183699) (lf 63228026183699)) (lf 1135043461982863588)) (node (node (lf 13892968591) (lf 79170474672144) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957911) (lf 9150666044325327929434) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139091) (lf 8560181044298291658772) (lf 138003542139091) (lf 138003542139091)) (lf 16846250203)) (node (node (lf 14563860629) (lf 981870486713958428) (lf 14563860629) (lf 14563860629)) (node (lf 1135012671898730652) (lf 14966931530) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7449944167) (lf 115461874925636) (lf 7449944167) (lf 7449944167)) (lf 17249050873)) (node (node (lf 270351) (lf 136347495596072) (lf 270351) (lf 270351)) (node (lf 12101532530699875680264) (lf 1099000919389798492) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 1957999) (lf 8560280143281303289912) (lf 1957999) (lf 1957999)) (lf 3408193))) (node (node (node (lf 1006739467) (lf 864770297789153296) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810471) (lf 9150548930943806783542) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995625029) (lf 120955675049996) (lf 51132995625029) (lf 51132995625029)) (lf 16577880247)) (node (node (lf 936828446616682632) (lf 1080943082922737680) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524816023605) (lf 1004418174752014344) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389369941) (lf 118758396592166) (lf 8389369941) (lf 8389369941)) (lf 139105067245805)) (node (node (lf 972878684649324680) (lf 8855301932278463594524) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 141300197728441) (lf 1004406082942500914) (lf 141300197728441) (lf 141300197728441)) (node (lf 7584161895) (lf 120960238452816) (lf 7584161895) (lf 7584161895)) (lf 3260685)) (node (node (lf 1826967) (lf 819750795330633774) (lf 1826967) (lf 1826967)) (node (lf 14832722061) (lf 91268592222216) (lf 14832722061) (lf 14832722061)) (node (lf 8855513644349823500462) (lf 8560280145480326545468) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3260747)))) (node (node (node (node (lf 1597573) (lf 3277149) (lf 1597573) (lf 1597573)) (node (lf 1867908) (lf 927841584031383604) (lf 1867908) (lf 1867908)) (node (lf 131405666967751) (lf 6936804508817045258248) (lf 131405666967751) (lf 131405666967751)) (node (lf 1990771) (lf 8707908145663846449220) (lf 1990771) (lf 1990771))) (node (node (lf 9731940491) (lf 105558753935395) (lf 9731940491) (lf 9731940491)) (node (lf 102266796662930) (lf 1080969471202066496) (lf 102266796662930) (lf 102266796662930)) (node (lf 12618104419557713690646) (lf 118757188632596) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 136905775456441)) (node (node (lf 1220629) (lf 8855364976076177129488) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 1099000914557960212) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 8560181056392919564330) (lf 876647) (lf 876647)) (lf 974959)) (node (node (lf 1286173) (lf 113254932578344) (lf 1286173) (lf 1286173)) (node (lf 118211393151111) (lf 1004417079266902084) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255266891) (lf 9002839868166017318962) (lf 8255266891) (lf 8255266891)) (lf 3227943))) (node (node (node (lf 10000375941) (lf 3342701) (lf 10000375941) (lf 10000375941)) (node (lf 1333096278779019272) (lf 981890277923356724) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 7583965201) (lf 7969876220142187741192) (lf 7583965201) (lf 7583965201)) (node (lf 68727329415221) (lf 8707908156658962727000) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1140973575) (lf 6862891436130552741904) (lf 1140973575) (lf 1140973575)) (node (lf 11363716799950764785684) (lf 1135020364117213262) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 729173) (lf 9002839851673342902292) (lf 729173) (lf 729173)) (lf 9445854497302006923448)) (node (node (lf 10256777044238822162438) (lf 981870486713860124) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 68723839311901) (lf 1004423674591936554) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 134152767569976) (lf 7315693637) (lf 7315693637)) (lf 9445859000902036996286)) (node (node (lf 121506840682645) (lf 105558753935400) (lf 121506840682645) (lf 121506840682645)) (node (lf 5973352517) (lf 1004423676739420234) (lf 5973352517) (lf 5973352517)) (node (lf 1639378441600868452) (lf 7969876246530466807864) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3375413))) (node (node (node (lf 13355901063) (lf 3375485) (lf 13355901063) (lf 13355901063)) (node (lf 1053944579064422538) (lf 1117024657037197364) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 120410953375891) (lf 8560262102494514708488) (lf 120410953375891) (lf 120410953375891)) (lf 138555110105316)) (node (node (lf 44531361882121) (lf 1116971880478474256) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 122610042732607) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855771) (lf 8560235087493820203028) (lf 138003407855771) (lf 138003407855771)) (lf 2072701)) (node (node (lf 10805747849) (lf 7084369465202851627036) (lf 10805747849) (lf 10805747849)) (node (lf 516143) (lf 14966997074) (lf 516143) (lf 516143)) (node (lf 7986798631) (lf 129755526299716) (lf 7986798631) (lf 7986798631)) (lf 17249018049)) (node (node (lf 10551816850932691550222) (lf 1080983764853276712) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 58829979639883) (lf 6567671468958578475016) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 7305793462074738245692) (lf 7584210991) (lf 7584210991)) (lf 3522881))) (node (node (node (lf 5033517067) (lf 4496719912) (lf 5033517067) (lf 5033517067)) (node (lf 131403384938639) (lf 9150449853951027707962) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 7305793435686459179020) (lf 46734814781461) (lf 46734814781461)) (lf 2039929)) (node (node (lf 1204243) (lf 7084369458605781860368) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 12818939916) (lf 12953526455) (lf 12953526455)) (node (lf 12839492372788973043740) (lf 7231970444888118886438) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224719037)) (node (node (lf 1946378259) (lf 8043708243428550230044) (lf 1946378259) (lf 1946378259)) (node (lf 1153027620231151776) (lf 1004418177570586674) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047258153) (lf 120960372670546) (lf 7047258153) (lf 7047258153)) (lf 3408145)) (node (node (lf 1318945) (lf 864786791604420654) (lf 1318945) (lf 1318945)) (node (lf 15906611409) (lf 7305676339897124077576) (lf 15906611409) (lf 15906611409)) (node (lf 13577312605488510992464) (lf 7748524331441874059332) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3440975)))) (node (node (node (node (lf 873778601320824964) (lf 3440993) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 88859811120682653817520134) (lf 1116992771199516724) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092566125297806) (lf 8560117987306438590472) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7718199347) (lf 8560226107782356140102) (lf 7718199347) (lf 7718199347))) (node (node (lf 1155211) (lf 1080969471201902627) (lf 1155211) (lf 1155211)) (node (lf 1089973376620322962) (lf 8855401031261475225664) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 119311441649815) (lf 134150351650836) (lf 119311441649815) (lf 119311441649815)) (lf 141303956283577)) (node (node (lf 10182981046450943836164) (lf 1080943082922999824) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150620029082) (lf 1004413778718703654) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 120958225186866) (lf 1925349) (lf 1925349)) (lf 2105583)) (node (node (lf 33537050976269) (lf 136347495333928) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035945575395639430) (lf 1062972120760156228) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 9002857882564526833714) (lf 15906726091) (lf 15906726091)) (lf 3506473))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 10920940896786378440712) (lf 113255335444532) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16174948497) (lf 9002893888271801679880) (lf 16174948497) (lf 16174948497)) (lf 66528305913909)) (node (node (lf 9731956875) (lf 9150287701274697891856) (lf 9731956875) (lf 9731956875)) (node (lf 31339772698647) (lf 1080981565829988436) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711885015) (lf 8560136008302017871892) (lf 16711885015) (lf 16711885015)) (lf 8389615675)) (node (node (lf 1761431) (lf 783712100559470620) (lf 1761431) (lf 1761431)) (node (lf 139101174472891) (lf 12819300408) (lf 139101174472891) (lf 139101174472891)) (node (lf 15638241477) (lf 118759872987196) (lf 15638241477) (lf 15638241477)) (lf 1056893)) (node (node (lf 121508719730837) (lf 1116998268757737512) (lf 121508719730837) (lf 121508719730837)) (node (lf 5973254153) (lf 1004421478118785104) (lf 5973254153) (lf 5973254153)) (node (lf 1941739) (lf 9002893914660080746552) (lf 1941739) (lf 1941739)) (lf 3506487))) (node (node (node (lf 22541129293831) (lf 3506557) (lf 22541129293831) (lf 22541129293831)) (node (lf 15906349227) (lf 864791189650931766) (lf 15906349227) (lf 15906349227)) (node (lf 981902380672499858) (lf 8707908112678497615880) (lf 981902380672499858) (lf 981902380672499858)) (lf 7986896951)) (node (node (lf 10035389081661512712200) (lf 7084333429808762830864) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1515577) (lf 12818907144) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 9003001981259928535060) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 68727329366077)) (node (node (lf 14564139157) (lf 837755298235498524) (lf 14564139157) (lf 14564139157)) (node (lf 1564847) (lf 14967079004) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 120959567364166) (lf 15638257831) (lf 15638257831)) (lf 3187075)) (node (node (lf 1564833) (lf 1135043453861691432) (lf 1564833) (lf 1564833)) (node (lf 15772377291) (lf 9002641686692668473352) (lf 15772377291) (lf 15772377291)) (node (lf 16175194343) (lf 8560172059089269456956) (lf 16175194343) (lf 16175194343)) (lf 3260741))) (node (node (node (lf 11476885643) (lf 105557411659811) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664227982) (lf 1135009369000935482) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133264076821) (lf 91269397528596) (lf 51133264076821) (lf 51133264076821)) (lf 66528305946681)) (node (node (lf 5570256915) (lf 7084387473004291375120) (lf 5570256915) (lf 5570256915)) (node (lf 136352328261814) (lf 1099000914021089292) (lf 136352328261814) (lf 136352328261814)) (node (lf 16980353181) (lf 9002893904764476096550) (lf 16980353181) (lf 16980353181)) (lf 139104664395965)) (node (node (lf 3959644179) (lf 1134992876326518812) (lf 3959644179) (lf 3959644179)) (node (lf 614467) (lf 1004410481391730744) (lf 614467) (lf 614467)) (node (lf 8121032745) (lf 120960775323736) (lf 8121032745) (lf 8121032745)) (lf 3178773)) (node (node (lf 4362346513) (lf 9298023799943902789678) (lf 4362346513) (lf 4362346513)) (node (lf 14832672909) (lf 103363220307976) (lf 14832672909) (lf 14832672909)) (node (lf 132507192107241) (lf 8707755023276515573828) (lf 132507192107241) (lf 132507192107241)) (lf 3162451))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 155653) (lf 155653)) (node (lf 12953329821) (lf 981880382318870574) (lf 12953329821) (lf 12953329821)) (node (lf 1062970471896088716) (lf 115457848393736) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 141303419314385) (lf 8117513256112264724548) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 15944059559947) (lf 131948912074804) (lf 15944059559947) (lf 15944059559947)) (node (lf 32439150206995) (lf 927847081992372288) (lf 32439150206995) (lf 32439150206995)) (node (lf 51132995510293) (lf 97866467393556) (lf 51132995510293) (lf 51132995510293)) (lf 113643491687329514818043960)) (node (node (lf 14161191059) (lf 7896071233846752313360) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 1004410478975811604) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241853521) (lf 107763548586026) (lf 6241853521) (lf 6241853521)) (lf 9335178535360133824700)) (node (node (lf 14698127515) (lf 95661001654312) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 1062972119954849848) (lf 1728707) (lf 1728707)) (node (lf 136355080093924) (lf 129757136912476) (lf 136355080093924) (lf 136355080093924)) (lf 3391773))) (node (node (node (lf 1409392645) (lf 3162467) (lf 1409392645) (lf 1409392645)) (node (lf 126455515504774) (lf 981886979388424244) (lf 126455515504774) (lf 126455515504774)) (node (lf 7583965263) (lf 7674692286165279014920) (lf 7583965263) (lf 7583965263)) (node (lf 16577880275) (lf 9003056051943247773766) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187981) (lf 131948912214083) (lf 1187981) (lf 1187981)) (node (lf 64325524299827) (lf 9298140903429819285568) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798001593970114710) (lf 7969795161945964691476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141303956185273)) (node (node (lf 10537312403) (lf 9298275985030361579536) (lf 10537312403) (lf 10537312403)) (node (lf 35738222026781) (lf 12819185706) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 107764488110136) (lf 1990891) (lf 1990891)) (lf 2056415)) (node (node (lf 85837127663781805736280076) (lf 1080963973643681832) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4765294601) (lf 1004421477447696454) (lf 4765294601) (lf 4765294601)) (node (lf 15772246187) (lf 7231970454783723536440) (lf 15772246187) (lf 15772246187)) (lf 3326251))) (node (node (node (lf 9597689991) (lf 3309941) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 131948912214068) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 63228026200147) (lf 8707754990291166740488) (lf 63228026200147) (lf 63228026200147)) (lf 139104933028083)) (node (node (lf 13892706443) (lf 837748699420753936) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 1117024657037197396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696388745191374874) (lf 8117450179329202356244) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 16980598971)) (node (node (lf 14429905047) (lf 864776894657495068) (lf 14429905047) (lf 14429905047)) (node (lf 16980123837) (lf 14966882372) (lf 16980123837) (lf 16980123837)) (node (lf 2007269) (lf 108864805060676) (lf 2007269) (lf 2007269)) (lf 1056881)) (node (node (lf 8117414157133615939724) (lf 117653516222504) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7047159817) (lf 1004423677678944344) (lf 7047159817) (lf 7047159817)) (node (lf 1974509) (lf 8117513249515194957880) (lf 1974509) (lf 1974509)) (lf 3522875))) (node (node (node (lf 9731907719) (lf 3506559) (lf 9731907719) (lf 9731907719)) (node (lf 15906349197) (lf 981884780365381686) (lf 15906349197) (lf 15906349197)) (node (lf 48933972369477) (lf 103363488743436) (lf 48933972369477) (lf 48933972369477)) (lf 16712130775)) (node (node (lf 114909770817673) (lf 927820693310439440) (lf 114909770817673) (lf 114909770817673)) (node (lf 66524816023607) (lf 1004411577682149384) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241869853) (lf 107763280150566) (lf 6241869853) (lf 6241869853)) (lf 114852675792889672658288700)) (node (node (lf 828750302433935496) (lf 864776895999770652) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11806492703664705601568) (lf 15839518828) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15503777959) (lf 127556905664586) (lf 15503777959) (lf 15503777959)) (lf 3350935)) (node (node (lf 1826971) (lf 1116988373152989230) (lf 1826971) (lf 1826971)) (node (lf 14027415693) (lf 7748299118475156291592) (lf 14027415693) (lf 14027415693)) (node (lf 16040911055) (lf 9002947960054632546364) (lf 16040911055) (lf 16040911055)) (lf 3457353)))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 9298276001523035996206) (lf 319523) (lf 319523)) (node (lf 12322920481182758551566) (lf 129751499767816) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1153054011731837136) (lf 8560262135479863541828) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1206980094371930122) (lf 138546787024931) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 92487031319405306755432466) (lf 9298086860234290741312) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1761367) (lf 108861583835156) (lf 1761367) (lf 1761367)) (lf 136905775554777)) (node (node (lf 14161240211) (lf 9298023783451228373008) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648923) (lf 1004418175557320724) (lf 103916399648923) (lf 103916399648923)) (node (lf 1585337443753263136) (lf 8560118005998136262698) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 1056879)) (node (node (lf 14698111115) (lf 100059182432296) (lf 14698111115) (lf 14698111115)) (node (lf 1630279) (lf 1099000917242314812) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 134156257230956) (lf 8255283307) (lf 8255283307)) (lf 3359007))) (node (node (node (lf 10000343173) (lf 3178861) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999399) (lf 927847081589604404) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843434513) (lf 7305793433487435923464) (lf 62127843434513) (lf 62127843434513)) (node (lf 16309182643) (lf 9003002015344788996178) (lf 16309182643) (lf 16309182643))) (node (node (lf 1286285) (lf 6420169578360718196752) (lf 1286285) (lf 1286285)) (node (lf 64325255864341) (lf 963883575726997582) (lf 64325255864341) (lf 64325255864341)) (node (lf 729175) (lf 7748461254658811691028) (lf 729175) (lf 729175)) (lf 9445854497302812360888)) (node (node (lf 3691175955) (lf 864776894657396764) (lf 3691175955) (lf 3691175955)) (node (lf 68723570860061) (lf 1004411579963850794) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 120958627840056) (lf 7852597349) (lf 7852597349)) (lf 2023615)) (node (node (lf 103914386186381) (lf 1080966172666970152) (lf 103914386186381) (lf 103914386186381)) (node (lf 7047159879) (lf 1099000917913403462) (lf 7047159879) (lf 7047159879)) (node (lf 1639371844329750628) (lf 9002857885863061717048) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3522863))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (node (lf 12550758539) (lf 1117010363385823284) (lf 12550758539) (lf 12550758539)) (node (lf 102158438020456222141603906) (lf 7969939270536971042824) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 138555110105330)) (node (node (lf 7600842263877932630150) (lf 963849490866176016) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107859607) (lf 9298239996915272777818) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 9002947938064399990804) (lf 121510733439131) (lf 121510733439131)) (lf 16846250171)) (node (node (lf 12416376969) (lf 1080949679992504348) (lf 12416376969) (lf 12416376969)) (node (lf 532543) (lf 13960208464) (lf 532543) (lf 532543)) (node (lf 7986815079) (lf 118760409858116) (lf 7986815079) (lf 7986815079)) (lf 17249050865)) (node (node (lf 221207) (lf 138546787287080) (lf 221207) (lf 221207)) (node (lf 12101532535098593296392) (lf 1099005865245966440) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 7584211051) (lf 9003002001051137835064) (lf 7584211051) (lf 7584211051)) (lf 3440961))) (node (node (node (lf 2885787659) (lf 85767544397852) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567594852366) (lf 864793388674187322) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672045651) (lf 127552744914956) (lf 64327672045651) (lf 64327672045651)) (lf 16577781975)) (node (node (lf 936836693155233932) (lf 1116971880478572560) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 66524279119913) (lf 1004423672310235144) (lf 66524279119913) (lf 66524279119913)) (node (lf 6241820701) (lf 127554489745446) (lf 6241820701) (lf 6241820701)) (lf 139105067245789)) (node (node (lf 972878685320429704) (lf 9150449837458353291292) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 869299194305118368) (lf 1004410480989077554) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047274537) (lf 127557308317776) (lf 7047274537) (lf 7047274537)) (lf 3293453)) (node (node (lf 1564815) (lf 7600896323561772761134) (lf 1564815) (lf 1564815)) (node (lf 14832771269) (lf 93467615510536) (lf 14832771269) (lf 14832771269)) (node (lf 1974385) (lf 8707854098070271393852) (lf 1974385) (lf 1974385)) (lf 3293515)))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 100061195714612) (lf 1368103) (lf 1368103)) (node (lf 114912858267791) (lf 7231952413996934955016) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852679251) (lf 9003056050843736145988) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731940491) (lf 105558753960000) (lf 9731940491) (lf 9731940491)) (node (lf 133053390700723) (lf 1116998268757901376) (lf 133053390700723) (lf 133053390700723)) (node (lf 119311441748167) (lf 120956211920916) (lf 119311441748167) (lf 119311441748167)) (lf 136905775325369)) (node (node (lf 29139004465171) (lf 9150512881256066826256) (lf 29139004465171) (lf 29139004465171)) (node (lf 138001260109979) (lf 12819152934) (lf 138001260109979) (lf 138001260109979)) (node (lf 942187) (lf 101167015591986) (lf 942187) (lf 942187)) (lf 14093889000144529899582)) (node (node (lf 33537051025421) (lf 5637570600) (lf 33537051025421) (lf 33537051025421)) (node (lf 1035945575865442498) (lf 1004418178778546244) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7181262891) (lf 7231970451485188653106) (lf 7181262891) (lf 7181262891)) (lf 3326247))) (node (node (node (lf 1155205) (lf 3285391) (lf 1155205) (lf 1155205)) (node (lf 1333122668064743462) (lf 1080969471201902644) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 7583965201) (lf 8117450172732132589576) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867093) (lf 9003056061838852423768) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3154255887) (lf 7084252365015470014480) (lf 3154255887) (lf 3154255887)) (node (lf 11363716799950966136852) (lf 9150566958536455831630) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8120901717) (lf 7231970434992514236436) (lf 8120901717) (lf 8120901717)) (lf 9445854496202495295672)) (node (node (lf 1237139) (lf 1080949679992406044) (lf 1237139) (lf 1237139)) (node (lf 68723570810909) (lf 1099000916034355242) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852564549) (lf 107764756545596) (lf 7852564549) (lf 7852564549)) (lf 2105473)) (node (node (lf 103914654638221) (lf 963875879145439272) (lf 103914654638221) (lf 103914654638221)) (node (lf 7047094341) (lf 1062972121162809418) (lf 7047094341) (lf 7047094341)) (node (lf 139104396091627) (lf 8117450199120411656248) (lf 139104396091627) (lf 139104396091627)) (lf 3424565))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (node (lf 1548459) (lf 1135039055815114804) (lf 1548459) (lf 1548459)) (node (lf 133605092909203) (lf 9002983960264349253640) (lf 133605092909203) (lf 133605092909203)) (lf 2023543)) (node (node (lf 10035389073414974177288) (lf 1134986279256391696) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653869361651925142) (lf 1004379691844468744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 9002956945263654748180) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 68727732084829)) (node (node (lf 14563942549) (lf 819740899725983772) (lf 14563942549) (lf 14563942549)) (node (lf 1581247) (lf 14497079384) (lf 1581247) (lf 1581247)) (node (lf 16040927463) (lf 134153572876356) (lf 16040927463) (lf 16040927463)) (lf 17248952513)) (node (node (lf 1319067) (lf 1117012562409111592) (lf 1319067) (lf 1319067)) (node (lf 12175328513094792527882) (lf 7231754255613330292744) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449927727) (lf 7674728343549600366652) (lf 7449927727) (lf 7449927727)) (lf 3547567))) (node (node (node (lf 9597722763) (lf 136347495235619) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 9298023806540972556346) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158293) (lf 8560172032700990390284) (lf 64327135158293) (lf 64327135158293)) (lf 66528440295481)) (node (node (lf 3422724115) (lf 819734302656217104) (lf 3422724115) (lf 3422724115)) (node (lf 136902151184567) (lf 14966423564) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353243) (lf 9002857875967457067046) (lf 16980353243) (lf 16980353243)) (lf 141304224522429)) (node (node (lf 1946378251) (lf 981870486714220572) (lf 1946378251) (lf 1946378251)) (node (lf 1153027620231119008) (lf 1004423675128807474) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8121098345) (lf 127557442535506) (lf 8121098345) (lf 8121098345)) (lf 3457297)) (node (node (lf 2214830097) (lf 8043645202929371578414) (lf 2214830097) (lf 2214830097)) (node (lf 14832771213) (lf 8560054936911655288840) (lf 14832771213) (lf 14832771213)) (node (lf 13577380161132323242064) (lf 7969885260326791331908) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3457359)))) (node (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 1135007169977434164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8781650092566125265038) (lf 8707691939896383438856) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577896691) (lf 8117540278809540624454) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940485) (lf 1116998268757737507) (lf 9731940485) (lf 9731940485)) (node (lf 33538930286643) (lf 9150548936441364922432) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798002144061571270) (lf 6789203541226405904404) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905641238745)) (node (node (lf 10182981059645553156114) (lf 1116971880478834704) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 9224227824150619963546) (lf 1004417077253636134) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 127555295051826) (lf 1990885) (lf 1990885)) (lf 2105567)) (node (node (lf 51129237020685) (lf 138546787024936) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486466157489704943750) (lf 1099000917779185732) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 9002947954557074407474) (lf 16040943819) (lf 16040943819)) (lf 3522857))) (node (node (node (lf 1613957) (lf 3506545) (lf 1613957) (lf 1613957)) (node (lf 1333122668064743432) (lf 1080977167783411764) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 131955422773392) (lf 7674737322161552801800) (lf 131955422773392) (lf 131955422773392)) (lf 68727329169461)) (node (node (lf 9731956871) (lf 9297861653864642740240) (lf 9731956871) (lf 9731956871)) (node (lf 65424767508519) (lf 1117010363385823316) (lf 65424767508519) (lf 65424767508519)) (node (lf 16644776150) (lf 9002857866071852417044) (lf 16644776150) (lf 16644776150)) (lf 8255135803)) (node (node (lf 12282159251) (lf 7084333436405832597532) (lf 12282159251) (lf 12282159251)) (node (lf 12685107357) (lf 14966784056) (lf 12685107357) (lf 12685107357)) (node (lf 1908965) (lf 120958896275516) (lf 1908965) (lf 1908965)) (lf 8658067521)) (node (node (lf 121508719730829) (lf 1135012667535654952) (lf 121508719730829) (lf 121508719730829)) (node (lf 7046995977) (lf 1099000918584492112) (lf 7046995977) (lf 7046995977)) (node (lf 139104396091621) (lf 7969885253729721565240) (lf 139104396091621) (lf 139104396091621)) (lf 3178809))) (node (node (node (lf 1140924423) (lf 3359103) (lf 1140924423) (lf 1140924423)) (node (lf 15906201741) (lf 8043645207327418089526) (lf 15906201741) (lf 15906201741)) (node (lf 1089988771729391762) (lf 9003056017858387312648) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 7986798647)) (node (node (lf 79724190736521) (lf 783705505637187600) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953558581) (lf 14966390792) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956382669815962) (lf 9003056024455457079316) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 68727329235005)) (node (node (lf 12416458889) (lf 8855274910680699322396) (lf 12416458889) (lf 12416458889)) (node (lf 1581121) (lf 15570108479) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 127556637229126) (lf 16040911047) (lf 16040911047)) (lf 3227907)) (node (node (lf 1826977) (lf 819750793317351470) (lf 1826977) (lf 1826977)) (node (lf 8634058124478159274122) (lf 81372987424776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 9002893916859104002108) (lf 16175194319) (lf 16175194319)) (lf 3293509))) (node (node (node (lf 13624369291) (lf 105557613084724) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 9150566947541339553850) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 7231871355800711905300) (lf 64327403610181) (lf 64327403610181)) (lf 66527500640313)) (node (node (lf 5570453523) (lf 837748701165731856) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 1004393986301149204) (lf 1531963) (lf 1531963)) (node (lf 138553297944732) (lf 9002956955159259398182) (lf 138553297944732) (lf 138553297944732)) (lf 9445872513900345131228)) (node (node (lf 6107389979) (lf 9298140883638609985564) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 1004411580903374904) (lf 680003) (lf 680003)) (node (lf 136905372803303) (lf 127557845188696) (lf 136905372803303) (lf 136905372803303)) (lf 3277077)) (node (node (lf 270353) (lf 927837186387722286) (lf 270353) (lf 270353)) (node (lf 15906414733) (lf 107761266884616) (lf 15906414733) (lf 15906414733)) (node (lf 132507192107217) (lf 9002902928456405270596) (lf 132507192107217) (lf 132507192107217)) (lf 3277139))))) (node (node (node (node (node (lf 155659) (lf 3424599) (lf 155659) (lf 155659)) (node (lf 1319057) (lf 1080959575597416494) (lf 1319057) (lf 1319057)) (node (lf 1062970472298741900) (lf 118756383326216) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 9445818464107210014928) (lf 8560235113882099269700) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 15944059559941) (lf 136347495333923) (lf 15944059559941) (lf 15944059559941)) (node (lf 63225878454323) (lf 8043708263219759530048) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327672045589) (lf 101165002326036) (lf 64327672045589) (lf 64327672045589)) (lf 113643749955258445145505848)) (node (node (lf 12013723795) (lf 8043645186436697161744) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 1004411578487455764) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585337443753328720) (lf 111062083518506) (lf 1585337443753328720) (lf 1585337443753328720)) (lf 9445872510601273245884)) (node (node (lf 12550627475) (lf 864786790262095912) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 1099000916973879352) (lf 1613893) (lf 1613893)) (node (lf 136355549880550) (lf 134155183489116) (lf 136355549880550) (lf 136355549880550)) (lf 3473693))) (node (node (node (lf 4630618117) (lf 3228003) (lf 4630618117) (lf 4630618117)) (node (lf 126456052375686) (lf 1080966172666970164) (lf 126456052375686) (lf 126456052375686)) (node (lf 5436465169) (lf 7969840191345168711688) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 8560262138778398425162) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246853) (lf 1117012562409111587) (lf 10537246853) (lf 10537246853)) (node (lf 64324987412501) (lf 9150666030031676768320) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777753) (lf 8560090972305744085012) (lf 1777753) (lf 1777753)) (lf 141303956054201)) (node (node (lf 10537312389) (lf 85765396955164) (lf 10537312389) (lf 10537312389)) (node (lf 68723839311931) (lf 14966669354) (lf 68723839311931) (lf 68723839311931)) (node (lf 1089999768121016514) (lf 108863999754296) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 2056383)) (node (node (lf 86322065875085) (lf 1116992771199516712) (lf 86322065875085) (lf 86322065875085)) (node (lf 5973352519) (lf 1004423676470984774) (lf 5973352519) (lf 5973352519)) (node (lf 1941613) (lf 7305757431078695960632) (lf 1941613) (lf 1941613)) (lf 3359023))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 12550791339) (lf 136347495596084) (lf 12550791339) (lf 12550791339)) (node (lf 50033483997203) (lf 9002902895471056437256) (lf 50033483997203) (lf 50033483997203)) (lf 139104933028069)) (node (node (lf 11745222791) (lf 864770297587630096) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 1135039055815114836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696388745191309338) (lf 8560172037099036901396) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 16846315739)) (node (node (lf 10134659209) (lf 927827290380206108) (lf 10134659209) (lf 10134659209)) (node (lf 139101174472861) (lf 14966898758) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876165) (lf 111063828348996) (lf 1876165) (lf 1876165)) (lf 8657969217)) (node (node (lf 8117414155484147122316) (lf 119852807913512) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12101532535098593296452) (lf 1062972122102333528) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 1941733) (lf 9002956965054864048184) (lf 1941733) (lf 1941733)) (lf 3350935))) (node (node (node (lf 9731907717) (lf 3539327) (lf 9731907717) (lf 9731907717)) (node (lf 129754989936780) (lf 1080963973643927606) (lf 129754989936780) (lf 129754989936780)) (node (lf 64327403610195) (lf 107761535320076) (lf 64327403610195) (lf 64327403610195)) (lf 16712130743)) (node (node (lf 720655664502898824) (lf 79170474770448) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279136297) (lf 1004413776705437704) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398294557) (lf 114360350015526) (lf 51133398294557) (lf 51133398294557)) (lf 114852675792889672121417788)) (node (node (lf 972865490509791368) (lf 7896071240443822080028) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11806492703664705568800) (lf 16376127604) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1908841) (lf 115462680232016) (lf 1908841) (lf 1908841)) (lf 3178765)) (node (node (lf 1237135) (lf 1135002771930906670) (lf 1237135) (lf 1237135)) (node (lf 15906463941) (lf 8559955857719852957704) (lf 15906463941) (lf 15906463941)) (node (lf 16040911023) (lf 8560262131081817030716) (lf 16040911023) (lf 16040911023)) (lf 3162443)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 837769590141796404) (lf 352291) (lf 352291)) (node (lf 12322920481182758518798) (lf 134149546344456) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1153054011731804368) (lf 8560280149878373056580) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1206980094170578948) (lf 138546787147828) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 133603213631667) (lf 963875879145603136) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106587207) (lf 114359142055956) (lf 48934106587207) (lf 48934106587207)) (lf 136905775554745)) (node (node (lf 14161436819) (lf 927820693713305616) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393267) (lf 1004423673115541524) (lf 138001394393267) (lf 138001394393267)) (node (lf 1585337443484827680) (lf 7305793452179133595690) (lf 1585337443484827680) (lf 1585337443484827680)) (lf 1007735)) (node (node (lf 14698373275) (lf 102258474123304) (lf 14698373275) (lf 14698373275)) (node (lf 5839118407) (lf 1004411581708681284) (lf 5839118407) (lf 5839118407)) (node (lf 7315742795) (lf 6936804531906789441586) (lf 7315742795) (lf 7315742795)) (lf 3490079))) (node (node (node (lf 1122437) (lf 3244397) (lf 1122437) (lf 1122437)) (node (lf 57727112241161) (lf 105558753935412) (lf 57727112241161) (lf 57727112241161)) (node (lf 925777) (lf 7674728314962298044424) (lf 925777) (lf 925777)) (node (lf 2007157) (lf 9003056058540317540434) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 702640710196887568) (lf 1171471) (lf 1171471)) (node (lf 64325524299797) (lf 981897974504915022) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120901719) (lf 8117396136133673811988) (lf 8120901719) (lf 8120901719)) (lf 9445854497302812229816)) (node (node (lf 5838659603) (lf 85767544438812) (lf 5838659603) (lf 5838659603)) (node (lf 35738221977629) (lf 1004413778987139114) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047258181) (lf 127555697705016) (lf 7047258181) (lf 7047258181)) (lf 1958111)) (node (node (lf 121506572230797) (lf 1116994970222805032) (lf 121506572230797) (lf 121506572230797)) (node (lf 5973270537) (lf 1004418179181199434) (lf 5973270537) (lf 5973270537)) (node (lf 1639378441600868458) (lf 7305793459875714990136) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3162419))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (node (lf 15772115115) (lf 1117012562409111604) (lf 15772115115) (lf 15772115115)) (node (lf 102158438020455122562727954) (lf 8117513223126915891208) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 136355885498596)) (node (node (lf 1187857) (lf 981863889644093456) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 9298276037806919712880) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 7969939277134040809492) (lf 138003542139083) (lf 138003542139083)) (lf 16846119099)) (node (node (lf 14563860617) (lf 1116978477548339228) (lf 14563860617) (lf 14563860617)) (node (lf 516155) (lf 14966980688) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 120959433146436) (lf 7047274567) (lf 7047274567)) (lf 17249050817)) (node (node (lf 221199) (lf 1080981565829988392) (lf 221199) (lf 221199)) (node (lf 12101532535098593280008) (lf 5460866824533992112136) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 7584211047) (lf 8707908139066776682552) (lf 7584211047) (lf 7584211047)) (lf 3473729))) (node (node (node (lf 5033271307) (lf 85767544659996) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567594819598) (lf 8043645209526441345082) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995624981) (lf 129751768203276) (lf 51132995624981) (lf 51132995624981)) (lf 16577781943)) (node (node (lf 936836693155233928) (lf 1134986279256490000) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 66524816023593) (lf 1062972116733624328) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389369885) (lf 129753513033766) (lf 8389369885) (lf 8389369885)) (lf 139105067245757)) (node (node (lf 972878685320413320) (lf 9298023790048298139676) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1153027620231151800) (lf 1004411580500721714) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66528037642341) (lf 129756331606096) (lf 66528037642341) (lf 66528037642341)) (lf 3326221)) (node (node (lf 1826959) (lf 837765193840148526) (lf 1826959) (lf 1826959)) (node (lf 15906513093) (lf 6567806576947399835656) (lf 15906513093) (lf 15906513093)) (node (lf 62129722695761) (lf 9003056046445689634876) (lf 62129722695761) (lf 62129722695761)) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 981884780365135924) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405666967695) (lf 7305739390291907379208) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852679219) (lf 9003074065242245660740) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537246859) (lf 981890277923356707) (lf 10537246859) (lf 10537246859)) (node (lf 133053122240658) (lf 1135012667535818816) (lf 133053122240658) (lf 133053122240658)) (node (lf 135804250415315) (lf 127553281785876) (lf 135804250415315) (lf 135804250415315)) (lf 141303956283625)) (node (node (lf 29139004465157) (lf 9298086833846011674640) (lf 29139004465157) (lf 29139004465157)) (node (lf 7010609527555859234970) (lf 14966636582) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106994141370981130044981282) (lf 103366038880306) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2105595)) (node (node (lf 18143888187405) (lf 117653515960360) (lf 18143888187405) (lf 18143888187405)) (node (lf 963883583311200390) (lf 1004421477313478724) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040960235) (lf 7674692309255023198258) (lf 16040960235) (lf 16040960235)) (lf 3424553))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (node (lf 1333122667058085896) (lf 1116998268757737524) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 16174948559) (lf 8560172030501967134728) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867061) (lf 9003056064037875679324) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301739535) (lf 702640712344371216) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 9298239990318203011150) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 7674692292762348781588) (lf 8120901717) (lf 8120901717)) (lf 2056315)) (node (node (lf 1237127) (lf 1116978477548240924) (lf 1237127) (lf 1237127)) (node (lf 12953559227) (lf 12819251250) (lf 12953559227) (lf 12953559227)) (node (lf 15906709733) (lf 108864268189756) (lf 15906709733) (lf 15906709733)) (lf 8658067577)) (node (node (lf 121508719763613) (lf 981890277923356712) (lf 121508719763613) (lf 121508719763613)) (node (lf 5436383241) (lf 1099000918181838922) (lf 5436383241) (lf 5436383241)) (node (lf 16175177963) (lf 8560172056890246201400) (lf 16175177963) (lf 16175177963)) (lf 3359031))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400973) (lf 1135043453861691444) (lf 1400973) (lf 1400973)) (node (lf 133605361344659) (lf 8560280116893024223240) (lf 133605361344659) (lf 133605361344659)) (lf 8121147479)) (node (node (lf 10035389081661512728588) (lf 783705503489703952) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653869361651826838) (lf 1004384089891045384) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 8560262109091584475156) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 70926889558109)) (node (node (lf 12416360585) (lf 9150404801462079504412) (lf 12416360585) (lf 12416360585)) (node (lf 1564859) (lf 14967046232) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 114362497499206) (lf 16577798375) (lf 16577798375)) (lf 1157563659344281792)) (node (node (lf 1319063) (lf 1117024657037197352) (lf 1319063) (lf 1319063)) (node (lf 12175328519691862294538) (lf 7305541231908302716936) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449731119) (lf 7969876248729490063420) (lf 7449731119) (lf 7449731119)) (lf 3178821))) (node (node (node (lf 10403029131) (lf 136347495456808) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260774) (lf 981886979388637242) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133264076869) (lf 8560181039900245147660) (lf 51133264076869) (lf 51133264076869)) (lf 66528306077785)) (node (node (lf 5570207763) (lf 7896026197850478526480) (lf 5570207763) (lf 5570207763)) (node (lf 16711622839) (lf 1004403881369075724) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 7748515307749944885286) (lf 14832853149) (lf 14832853149)) (lf 139104664527069)) (node (node (lf 3959660571) (lf 1080949679992766492) (lf 3959660571) (lf 3959660571)) (node (lf 565315) (lf 1099000916571226162) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 129756465823826) (lf 66528037642281) (lf 66528037642281)) (lf 3490065)) (node (node (lf 4362346525) (lf 8855301942174068244526) (lf 4362346525) (lf 4362346525)) (node (lf 15906513037) (lf 97865662087176) (lf 15906513037) (lf 15906513037)) (node (lf 13577380161132323209296) (lf 8117459212916736180292) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3490127)))) (node (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 100617059360903) (lf 864793387331960884) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 9002839845076273135624) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 8560262136579375169606) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731940485) (lf 1116998268757762112) (lf 9731940485) (lf 9731940485)) (node (lf 31339638579221) (lf 9298122889031309770816) (lf 31339638579221) (lf 31339638579221)) (node (lf 8191327264458147414166) (lf 6936777493816350752788) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905641238713)) (node (node (lf 10182981059645083369476) (lf 1134986279256752144) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9224227823600260169882) (lf 1004421475300212774) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 129754318340146) (lf 1876163) (lf 1876163)) (lf 2105535)) (node (node (lf 51131384569877) (lf 837769590141796392) (lf 51131384569877) (lf 51131384569877)) (node (lf 5436399685) (lf 1004413780866187334) (lf 5436399685) (lf 5436399685)) (node (lf 16040943787) (lf 9002983983354093436978) (lf 16040943787) (lf 16040943787)) (lf 3162411))) (node (node (node (lf 1105927) (lf 3539313) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 1117005965339246644) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 7969885227341442498568) (lf 1728595) (lf 1728595)) (lf 112434676557187077582389332)) (node (node (lf 11745239183) (lf 783705503087001616) (lf 11745239183) (lf 11745239183)) (node (lf 65424767508503) (lf 1080983764853276756) (lf 65424767508503) (lf 65424767508503)) (node (lf 1794139) (lf 7305793440084505690132) (lf 1794139) (lf 1794139)) (lf 16980599027)) (node (node (lf 14429642899) (lf 783712102706954268) (lf 14429642899) (lf 14429642899)) (node (lf 16980091067) (lf 12819333180) (lf 16980091067) (lf 16980091067)) (node (lf 16443613413) (lf 127555966140476) (lf 16443613413) (lf 16443613413)) (lf 8658034801)) (node (node (lf 6936696433977169445004) (lf 113255335444520) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7047159889) (lf 1004421478253002834) (lf 7047159889) (lf 7047159889)) (node (lf 16175177957) (lf 8560181064089500958776) (lf 16175177957) (lf 16175177957)) (lf 3359035))) (node (node (node (lf 2751537159) (lf 3383707) (lf 2751537159) (lf 2751537159)) (node (lf 1548429) (lf 8855301946572114755638) (lf 1548429) (lf 1548429)) (node (lf 1089990970752647314) (lf 81373255860236) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 7986667575)) (node (node (lf 114908697059469) (lf 819734300642934800) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772813353) (lf 1004403881100640264) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810525) (lf 97867675353126) (lf 1810525) (lf 1810525)) (lf 68726792364093)) (node (node (lf 14563942537) (lf 9150422815860589019164) (lf 14563942537) (lf 14563942537)) (node (lf 11806208975238779568160) (lf 15570821224) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911015) (lf 129755660517446) (lf 16040911015) (lf 16040911015)) (lf 3285391)) (node (node (lf 1269911) (lf 864786790262145070) (lf 1269911) (lf 1269911)) (node (lf 14027415749) (lf 6567707497755597504520) (lf 14027415749) (lf 14027415749)) (node (lf 16175194287) (lf 7674737350748855124028) (lf 16175194287) (lf 16175194287)) (lf 3342661))) (node (node (node (lf 13624500363) (lf 5637570595) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 9150666026733141884986) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 7748380189865518874644) (lf 48933972254741) (lf 48933972254741)) (lf 113643749955258445950943320)) (node (node (lf 10134659219) (lf 9297996761853464100880) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 12819005460) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 8560280133385698639910) (lf 1827035) (lf 1827035)) (lf 9445872513900345131196)) (node (node (lf 10537361555) (lf 9150666010240467468316) (lf 10537361555) (lf 10537361555)) (node (lf 1614019) (lf 1004418177973239864) (lf 1614019) (lf 1614019)) (node (lf 136905372803301) (lf 129756868477016) (lf 136905372803301) (lf 136905372803301)) (lf 3293461)) (node (node (lf 532513) (lf 7896134300734210031662) (lf 532513) (lf 532513)) (node (lf 15906611341) (lf 108860778528776) (lf 15906611341) (lf 15906611341)) (node (lf 132507192074449) (lf 7969930296323065118788) (lf 132507192074449) (lf 132507192074449)) (lf 3391829))))) (node (node (node (node (node (lf 286739) (lf 3473751) (lf 286739) (lf 286739)) (node (lf 1581217) (lf 1116988373153251374) (lf 1581217) (lf 1581217)) (node (lf 1695823) (lf 120955406614536) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837160) (lf 9002956971651933814852) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9887580933094851559428) (lf 136347495456820) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 63225878470707) (lf 8855365002464456196160) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135043605) (lf 103364025614356) (lf 64327135043605) (lf 64327135043605)) (lf 113643749955257345633878072)) (node (node (lf 14161207443) (lf 8855301925681393827856) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124557991190806554) (lf 1004413777510744084) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585317652275527712) (lf 114360618450986) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 1056891)) (node (node (lf 14698111123) (lf 95663149137960) (lf 14698111123) (lf 14698111123)) (node (lf 11953940565910645915652) (lf 1004410481660166204) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136355549880548) (lf 129757942218856) (lf 136355549880548) (lf 136355549880548)) (lf 3490077))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652230) (lf 1116994970222805044) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7583965263) (lf 8117414143935113560072) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 8560262142076933308496) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537246853) (lf 1117012562409111619) (lf 10537246853) (lf 10537246853)) (node (lf 33538930286613) (lf 9298239982621621616704) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973401685) (lf 6936804515414115024916) (lf 5973401685) (lf 5973401685)) (lf 136904835801273)) (node (node (lf 85771907383428) (lf 819740897712603164) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064504349) (lf 1004403883382341674) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 114361557975096) (lf 1876069) (lf 1876069)) (lf 2023663)) (node (node (lf 103914386186389) (lf 864793387331960872) (lf 103914386186389) (lf 103914386186389)) (node (lf 7047094343) (lf 1044943978019749958) (lf 7047094343) (lf 7047094343)) (node (lf 68727060930667) (lf 7969840217733447778360) (lf 68727060930667) (lf 68727060930667)) (lf 3457327))) (node (node (node (lf 11208302727) (lf 3424633) (lf 11208302727) (lf 11208302727)) (node (lf 11745452171) (lf 138546787287092) (lf 11745452171) (lf 11745452171)) (node (lf 50033618214931) (lf 7969930263337716285448) (lf 50033618214931) (lf 50033618214931)) (lf 1135043461982863588)) (node (node (lf 13892706439) (lf 927820693310341136) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 1135043453861691476) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 9002893894868871446548) (lf 121510733439179) (lf 121510733439179)) (lf 16846315707)) (node (node (lf 12416376981) (lf 85767544537116) (lf 12416376981) (lf 12416376981)) (node (lf 16980091037) (lf 13557555274) (lf 16980091037) (lf 16980091037)) (node (lf 1892455) (lf 114362363281476) (lf 1892455) (lf 1892455)) (lf 1056833)) (node (node (lf 8117414157133615890572) (lf 131948912214056) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12101460473105837752328) (lf 1099000919121363032) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 2072813) (lf 8560262128882793775160) (lf 2072813) (lf 2072813)) (lf 3375425))) (node (node (node (lf 79174032212100) (lf 864770297587589136) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433647) (lf 1116992771199762486) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 114358605185036) (lf 48933972369429) (lf 48933972369429)) (lf 16577880279)) (node (node (lf 7674566190327676371080) (lf 981863889644191760) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 35737953542185) (lf 1004417075240370184) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718605853) (lf 115459861659686) (lf 68725718605853) (lf 68725718605853)) (lf 114852675792886373586534460)) (node (node (lf 972878685320429716) (lf 8043645193033766928412) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115557171361) (lf 16376389748) (lf 106115557171361) (lf 106115557171361)) (node (lf 66528037642343) (lf 118761215164496) (lf 66528037642343) (lf 66528037642343)) (lf 3244301)) (node (node (lf 1564823) (lf 7600878309163263246382) (lf 1564823) (lf 1564823)) (node (lf 13624713357) (lf 9002677715489687502856) (lf 13624713357) (lf 13624713357)) (node (lf 16040714415) (lf 9002983988851651575868) (lf 16040714415) (lf 16040714415)) (lf 3244363)))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 864791188308672564) (lf 417827) (lf 417827)) (node (lf 114912858300615) (lf 8707664918298619166728) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153054011597586640) (lf 9003002007648207601732) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1206980094371930116) (lf 864791188510081078) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 133603213598867) (lf 981890277923520576) (lf 133603213598867) (lf 133603213598867)) (node (lf 12618104419557713788950) (lf 115458653700116) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 136905775456473)) (node (node (lf 7748434236364146507923) (lf 8043708236831480463376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 1062972117538930708) (lf 102816351084699) (lf 102816351084699)) (node (lf 876645) (lf 8560172049193664806954) (lf 876645) (lf 876645)) (lf 1007727)) (node (node (lf 8043618171440365453450) (lf 105557411659816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768159698950) (lf 1004413780731969604) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742763) (lf 8560118010396182773810) (lf 7315742763) (lf 7315742763)) (lf 3162407))) (node (node (node (lf 13221568645) (lf 3309933) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999369) (lf 963875879145439284) (lf 57728185999369) (lf 57728185999369)) (node (lf 663569) (lf 7748515291257270468616) (lf 663569) (lf 663569)) (node (lf 66528306159701) (lf 8560280160873489334360) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1140973579) (lf 6715317483540607893520) (lf 1140973579) (lf 1140973579)) (node (lf 11363716799950966136882) (lf 1080977167783460942) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120901719) (lf 8560117993903508357140) (lf 8120901719) (lf 8120901719)) (lf 9187586568371679461560)) (node (node (lf 5838921751) (lf 963856087935942684) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311925) (lf 1004421475568648234) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852630117) (lf 129754720993336) (lf 7852630117) (lf 7852630117)) (lf 1958079)) (node (node (lf 121508719730843) (lf 927847081589604392) (lf 121508719730843) (lf 121508719730843)) (node (lf 7047012361) (lf 1004421477716131914) (lf 7047012361) (lf 7047012361)) (node (lf 1639378441399517284) (lf 7748515317645549535288) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3309875))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 102816082649227) (lf 1135026961187029044) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222074355730) (lf 9002956938666584981512) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 138554908754148)) (node (node (lf 18143082815497) (lf 1080943082922639376) (lf 18143082815497) (lf 18143082815497)) (node (lf 7010591510958326464662) (lf 122607492390962) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855819) (lf 8117513229723985657876) (lf 138003407855819) (lf 138003407855819)) (lf 9298289549712696230074)) (node (node (lf 14564139159) (lf 1134992876326256668) (lf 14564139159) (lf 14564139159)) (node (lf 516151) (lf 14094426194) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 127556503011396) (lf 7047274535) (lf 7047274535)) (lf 17249018097)) (node (node (lf 188431) (lf 1117010363385823272) (lf 188431) (lf 188431)) (node (lf 1663051) (lf 76974940848136) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 9003056044246666379320) (lf 7584211023) (lf 7584211023)) (lf 3506497))) (node (node (node (lf 2885902347) (lf 3489988643) (lf 2885902347) (lf 2885902347)) (node (lf 96218744414351) (lf 8855301948771138011194) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158341) (lf 134149814779916) (lf 64327135158341) (lf 64327135158341)) (lf 16577650871)) (node (node (lf 936836693155217544) (lf 6863008529720864587792) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11511308765289750364200) (lf 1099000913752653832) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 68725718556701) (lf 134151559610406) (lf 68725718556701) (lf 68725718556701)) (lf 139105067049149)) (node (node (lf 1269787) (lf 927827290783072284) (lf 1269787) (lf 1269787)) (node (lf 9445602264933595545760) (lf 1004413779524010034) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 62129454227497) (lf 134154378182736) (lf 62129454227497) (lf 62129454227497)) (lf 3375377)) (node (node (lf 8191210140627507527822) (lf 9297996778346138517550) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14027366541) (lf 7231889363602151653384) (lf 14027366541) (lf 14027366541)) (node (lf 111225898279995991999184976) (lf 7674737355146901635140) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3359055)))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 56628003282983) (lf 1080963973643681844) (lf 56628003282983) (lf 56628003282983)) (node (lf 131405532717255) (lf 7969822176946659196936) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896947) (lf 7969930297422576746566) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537246859) (lf 981890277923381312) (lf 10537246859) (lf 10537246859)) (node (lf 133053390676114) (lf 8043744292016778559552) (lf 133053390676114) (lf 133053390676114)) (node (lf 119311441748119) (lf 129752305074196) (lf 119311441748119) (lf 119311441748119)) (lf 141303956283609)) (node (node (lf 46732801187861) (lf 981863889644453904) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150620029098) (lf 1004410480183771174) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 107764085456946) (lf 1892581) (lf 1892581)) (lf 2105591)) (node (node (lf 33537319477261) (lf 131948911951912) (lf 33537319477261) (lf 33537319477261)) (node (lf 1035941177349128326) (lf 1004423676336767044) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846266603) (lf 7969840214434912895026) (lf 16846266603) (lf 16846266603)) (lf 3457321))) (node (node (node (lf 1220741) (lf 3457393) (lf 1220741) (lf 1220741)) (node (lf 10920940896786378440712) (lf 1135012667535654964) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14027448465) (lf 8707745983091911983112) (lf 14027448465) (lf 14027448465)) (node (lf 66528306045013) (lf 9003074085033454960744) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5301985295) (lf 8855139796094808195088) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 981902372551442516) (lf 31339772796967) (lf 31339772796967)) (node (lf 991321) (lf 7969840197942238478356) (lf 991321) (lf 991321)) (lf 8389615707)) (node (node (lf 1499287) (lf 1134992876326158364) (lf 1499287) (lf 1499287)) (node (lf 106115557187741) (lf 14966734898) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443580645) (lf 114361826410556) (lf 16443580645) (lf 16443580645)) (lf 8658067569)) (node (node (lf 121506572181645) (lf 1080969471201902632) (lf 121506572181645) (lf 121506572181645)) (node (lf 7047159877) (lf 1004418179583852624) (lf 7047159877) (lf 7047159877)) (node (lf 16980484331) (lf 8707746009480191049784) (lf 16980484331) (lf 16980484331)) (lf 3424567))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (node (lf 1941675) (lf 7084387493895012302902) (lf 1941675) (lf 1941675)) (node (lf 1089990970954113218) (lf 9003001974662858768392) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 8121147447)) (node (node (lf 10035389081661512728584) (lf 6715398548333900709904) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653868811560468630) (lf 1004396184519131144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 9002983966861419020308) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68727329366109)) (node (node (lf 14563844233) (lf 7084387479601361141788) (lf 14563844233) (lf 14563844233)) (node (lf 1564855) (lf 14765514844) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 118760544075846) (lf 15638257863) (lf 15638257863)) (lf 3162371)) (node (node (lf 1319055) (lf 1135039055815114792) (lf 1319055) (lf 1319055)) (node (lf 14698537163) (lf 8559919828922833928200) (lf 14698537163) (lf 14698537163)) (node (lf 16175194347) (lf 8117450201319434911804) (lf 16175194347) (lf 16175194347)) (lf 3227973))) (node (node (node (lf 11476787339) (lf 100059182432291) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 1080966172667183162) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672078421) (lf 8560262104693537964044) (lf 64327672078421) (lf 64327672078421)) (lf 66528306077753)) (node (node (lf 5570224147) (lf 9297978747454954586128) (lf 5570224147) (lf 5570224147)) (node (lf 16711688377) (lf 1004411577950584844) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766813) (lf 7969876236634862157862) (lf 139103053766813) (lf 139103053766813)) (lf 139104664527037)) (node (node (lf 6107144219) (lf 1116978477548601372) (lf 6107144219) (lf 6107144219)) (node (lf 581699) (lf 1004406083345154104) (lf 581699) (lf 581699)) (node (lf 7584161833) (lf 134154512400466) (lf 7584161833) (lf 7584161833)) (lf 3522833)) (node (node (lf 270365) (lf 9150449847353957941294) (lf 270365) (lf 270365)) (node (lf 15906611397) (lf 101164197019656) (lf 15906611397) (lf 15906611397)) (node (lf 13577380161132188991568) (lf 8560181070686570725444) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3539279)))) (node (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 100067236438150) (lf 927843783054671924) (lf 100067236438150) (lf 100067236438150)) (node (lf 1712209) (lf 7231970428395444469768) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 8560280150977884684358) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537279629) (lf 117660831105108) (lf 10537279629) (lf 10537279629)) (node (lf 64325255864371) (lf 8855419045659984740416) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002144061571222) (lf 7231925398996240449556) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905641107641)) (node (node (lf 83418980840616371454885892) (lf 9150566924451595370512) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1548349) (lf 1004423674323501094) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 134152364916786) (lf 1925351) (lf 1925351)) (lf 2056439)) (node (node (lf 51131384569869) (lf 864791188308672552) (lf 51131384569869) (lf 51131384569869)) (node (lf 5973270597) (lf 1004417079401119814) (lf 5973270597) (lf 5973270597)) (node (lf 16846250187) (lf 8560280139982768406578) (lf 16846250187) (lf 16846250187)) (lf 3244331))) (node (node (node (lf 2617319431) (lf 3178869) (lf 2617319431) (lf 2617319431)) (node (lf 58827831894059) (lf 1135020364117164084) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033618231379) (lf 8117459179931387346952) (lf 50033618231379) (lf 50033618231379)) (lf 112434528969722038816768052)) (node (node (lf 13892722831) (lf 79168327188496) (lf 13892722831) (lf 13892722831)) (node (lf 65424633258023) (lf 1117012562409111636) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 7748515297854340235284) (lf 51133398278219) (lf 51133398278219)) (lf 16980599019)) (node (node (lf 12282159239) (lf 819740897712701468) (lf 12282159239) (lf 12282159239)) (node (lf 139100906021021) (lf 14966816828) (lf 139100906021021) (lf 139100906021021)) (node (lf 1941733) (lf 129754989428796) (lf 1941733) (lf 1941733)) (lf 1056889)) (node (node (lf 8117288054694580748428) (lf 1080977167783411752) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5973352457) (lf 1004423677276291154) (lf 5973352457) (lf 5973352457)) (node (lf 16980517101) (lf 8707755016679445807160) (lf 16980517101) (lf 16980517101)) (lf 3440955))) (node (node (node (lf 2751537157) (lf 3441023) (lf 2751537157) (lf 2751537157)) (node (lf 1941693) (lf 9150449851752004452406) (lf 1941693) (lf 1941693)) (node (lf 8929206034056095482002) (lf 91268860657676) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16712130803)) (node (node (lf 114908697059465) (lf 837748699420852240) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524279136309) (lf 1004406080123928584) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241869909) (lf 101166210285606) (lf 6241869909) (lf 6241869909)) (lf 114852675792889672658419804)) (node (node (lf 14564139169) (lf 9297996768450533867548) (lf 14564139169) (lf 14564139169)) (node (lf 11806492703664705601592) (lf 15571083368) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781959) (lf 134153707094086) (lf 16577781959) (lf 16577781959)) (lf 3293443)) (node (node (lf 1269903) (lf 95663149187118) (lf 1269903) (lf 1269903)) (node (lf 14832771275) (lf 7231790284410349322248) (lf 14832771275) (lf 14832771275)) (node (lf 16040943823) (lf 7969885255928744820796) (lf 16040943823) (lf 16040943823)) (lf 3162439))) (node (node (node (lf 7453250302387237781643) (lf 5637693492) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32439284441139) (lf 9298239979323086733370) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327403610133) (lf 7969741118750436147220) (lf 64327403610133) (lf 64327403610133)) (lf 113643749955258445950943288)) (node (node (lf 10403094675) (lf 7600923328666862616592) (lf 10403094675) (lf 10403094675)) (node (lf 33539064422427) (lf 14966489108) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827031) (lf 9003001991155533185062) (lf 1827031) (lf 1827031)) (lf 9445872513900345000124)) (node (node (lf 10537361547) (lf 9298239962830412316700) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 972882535221231672) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465828) (lf 134154915053656) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3326229)) (node (node (lf 1319069) (lf 8043708253324154880046) (lf 1319069) (lf 1319069)) (node (lf 990906280788394124) (lf 111059801817096) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 132507057856721) (lf 8560226106682844512324) (lf 132507057856721) (lf 132507057856721)) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p25230 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdfc1ca445d8706117224dc4ff0935127627f849c86db0d4c1b6436f86a60dba1b5c35306d5136e27e84da89af13f426b44d589fa135226cc4fd09b13d0e1bf8f4299ef0bd467b4f1987063c627adc5431d8d3b5e1018ed69d0b13fc7424e8d86ae3a32076c0ed0096088a094c129026e04e47ad8a1884ef087c112855d04ed3d6e525865d05893d660d381ee8efb204c3be811c9eaf1484324479590921e52404c81f10111ede42487b69eab17743034f53848a0c527a8c20501d93d3e0c081bc9e9b087c1108c818016145c10848438fb6210a63ecc7d19013d2e10383709e933b744214f47809638041114f458ac2156435542718e6209c40f74f4380a6158c1cd4e01818a030400c4cf786ae199409b82d299eb1d1c2844ccd992634ec0cc8c6898ff31fc232847f08f632fa660c3231e8131fe63f847308de330263fcccd090e380263dcc7b19ee121c63f4c7b88fe11ec63d4c7d9e8631f42438cf49e8711cc2378c7a9e8313ac7914f3f83ea0c8c79ec1750341380e2398e029e77121c2398e049e73062c05c81ee8f1307dc41081a10fa61e22791c1fd1e453cde0bd86bb1e6b10fc2614389805e0e22799c4ff09753cc62ac85829e5f17642eb85249e5b0d5c09b82ce9e5719f4794c819108f21244234e2b813e071254cca91153210fc54f4e0f99b2383c2388e2a9e4f1c5c38f86fa99f705fc04a81bc99f31d2c2e086fc9903320467d847119f13c966a98c9908e235da791c7470a123aac1b1431986aa0c62790c1d303ba058a3d1c58f00d6145412088290f8a1e8a78fc1db03d2058a78ecf171e37011c1124f1989fa13fc22b4f178ac215743984f15848a0c5a144c20f05113c4e0ff816288b70e0c081845a9e231b0c18c4f0f8b1e083474a4f0d8706116a785c20502d53c2609b82d49e0f0dfc2ab83969e0b15641104e6f81660d3c2e8874308663ac43d2c5f50ec739bc3d24551816609b215fc5510c2e0afc28a82190ec620a218dc35506353c0e1aa86c306353c060c081c29dff1cd431a86e29dfb080404f80ea84f30d6413c4efb86a6080c1b54ef59dea3bda77cc2750bcb17942f085249def083403582429c3b387470583af1be538761dd83a31c393bd673687649de71c7c38a86b09de31cdc3714eef99c608b46a74eed8272127a775c0251dc93ba60e981dd02c93b9e106807104853b9629883868f3b14c42c78375041a01ac01282430f3a0e1a3edc8130fb53b8e0e981dd02d53b862a2803b04213b7e2a186489dbb204c3be4c578df2192a3bfc7c50efd31366268c5708de30ca724c51f0a421b3a3cfc5631c911e4608b81a08f1712cc28447738e9a1c02095c43303f61d0c2e8835101660bec40a881b10ba20e43c587a510b61dcc41b8edb04da035406b85f30bea08f42a7803f00d600742c7852904861e843cf8813108a1d7c41287910012145410c812b0cb20744389816f0d6a0c6a76dc5d106a202cc1354ed9817a03aa76bc3451dab1d341b84ed38e760d82768c7430866142a767c20906e13a6e0358e9a9cd714bc735477981de1de2766ceb90e921cc2765c37f0a0213fc1cd4ec98d221a8c39847ad80e20902077c84f0f5903a607781d701d13b1e01b821082db081405f80e682d305a40ea816c9d8b043422f42c3869e0b0a754c34b1d513b0e42e87a49d83205c75fc8550f053af609c816a9d771d0c2e7840d0bea39bc3f74eb98d7e1af42924eb78b3617a21b9c35306e53ad60bb84c49d6717442fa4eb18ba2085413644198a02032420c4eaf83fa3aa4756c50b1d571f3c40ec81f10393aa60fe83649d4f1aec0bd83029d4b13f41aa86cd0e613a8e315810d05293a8605e820901c9071e30d85250cc219320e2c1c503a6071a74ac5151d2a16ba74fc2a5090e03cc08f46b38bba182a357c6b30e2e1aba74ec6d70b5d3a6e00e80d101113a6628e8517072d3a5e28a8e959056213c4114e938b1a16aa748c58f0b551dee0ff81668ebb1f643ae877b02313a3e2d78e8b8fae20b6422882c8f3b3a2c3ce4e8d8cde050c16947e58fca3a2e42787d49d1305440a281ee9d0f14cc0138487070d3a163378143093d1dc606b885310aa1dc2741c8330ef53a063f2884f0ec939fe34486950e6139f621a8e7b8bb6182a73cc5dd04f139de36084d68c1f15fc2d8c68f0d421cc2165c559059616b602782248a1f16c428785ac8c13182438c860e9ceb16342d740fd81fe03f40f744198bce1062739c35904ed1c1628085e708391c0e38187150e091e4e28084188ec71d8c3c94e718e2617d442d8e6f90ba20d23efc84f0fc91d663ac87de9cdb213c3ce4e6b8db216ba734c13903dd399e2a2837d00360e223fdc75d0ff539961be85450711398e3b087a09cc316bc3f5c7e5109e20aa139c35904e51d863b087ea8f1f213c3c747bb8f1e213c3dd4e5f86fa0e2272ec8450f3d396e08181269cb3036472bc81b1cab20e43b94e53827a050400c4e51827e04ec00c4e4f826a04cc00c437186a60dc2726c6c10306135a725c0b301ad392602982249c8f0cdc101837086c70d2c1b1465182020a52325c6510a36192a52fca5f05d20b6c17389a494bf391c52f82dd1371391e16f82eb133d391608086210529390e0ea81dd038539060ff813702d538fe0eb81df038538f61d083bb076e30f271dcd3f0bda34f271cc031024d) (q (ReplayFast.packedGroup 6 0x26647be87cb0f2a107c7c785c301461824074856500ae017438b8234943302b405f826b0baa28f211ac2350476084c16c82e110ba28623e2c4dd0f89214602382228f8b1ae439c84f5149a29140bd83050f821ef440e87c510a2142426184650dc53e6e21788ea9f333e3c3a9805c9f2f15641114f8f80ba3e3c7cb83470ea93e5e1a08f8f94a20c7c4a681f71f2e3e3c51a4f97929a07dc02e87190e6629444cc874d14aa13b42bb842d0a16206c72a88371d66278c1298e73015a02f44758f9580c2035a7c9c17709ce3e4635b84c49f1f10b47bc8eac9f1b0f5c26c4f8b82523ab27c4c3d708313e1e1eb8f85831a1b3426c45f7814603aa2f8c5f70e1617c27c1c1f70a153e060fa8f758e8a0d8a02ec05d068e3dd21b3c41f086e0d9a7bfc7750f9d3df63a383629ef700b41084f759eea25347bcc4eb14893dde0cd8c949eeb01744a681f7063e3dd4756834314693dd6216842114a228f42df8e7c9ee7142c7b8c81d0f513ab63a38ead06c53d860b4813705f13c2605a840a9d4314dc2c14e9f906e17d263dc5c701461012431c5cf071a103241ecf6101a91e063e8883c8cb300b47a945278582143202ec05d14aa04a62748a4480bb295402e8a350e760c7c0fe812880bb0d0402e405f808a019a02eca55129a017c4a68a5500ba28d439d81f50a4d15ae0bb86b71e69149e18f812982520d8a1b3ca3d0aee0d862e785f480bb0174784434f8a160b0640e883a850f1fbc3b742378bba39ca118c5e71ce501764a68a5500ba28d402f831f03ea0b6452a873b06c204a63e7881d0a16107c160405d929a295402e805f89de291202ec2f114320d9c16c894d14aa266439c81f704ba017425281610a12206440a881b0f2a3b0c72a805f11d610bc03080d7180208ec05a8577147a10d4528405f9d4203944f180ad017e085451e85d504d9017612e8ee103ee1ce41788a1906ce0b644cc831f00ba017c0aa802d0422145c293853f0a760cd41298f1b144e04a43048a51085a15dc6b5412993321ce40fb805f083e08dc28580671032010c3ca82731d3e08c202fcbfb180a0ec41db850b10c608ea02ec1f700ae018402e805f11d63a8407489e3083e0854094850a846f1ae40ba81f70e72221c442841f01be142c1398819102a205c4f187950f7a3afc4208215046e0c0c18281a103461b8c372856b01e60a1c2c7802318f604743bf8780858310b42108a51147a05ce2e18e7a82530d3c44388851032205c3db8ebf0252059408881a1039605d40b8817305820b1400486590f5e0a2a63fcc7f1e493dbe06b8ed30be91e160d180d91caa1e127b6c6b709853dae0f2816a9ed3210440b4f679da23d9672b80d69ec702840df4f61816a28f27afc7db0ebd3d7601b8f538a76084279cc18314990116021804503dd3c56004875e9e13081c1b94e59886639647684ef983a2209a772c0d50be63b4e3bb883c9d77176c3024eaf816a035a74fc21513c53a7639c84ed0a11392e2378c8899eb177413a47c38f862082432c10d0c560a5a431c81d0f3121860058015024d217e371852f0dc904ae1aa812a84e30d6413847a3841a1e8a42ec3571e110afe10582be90b70d6477c478b8e7e1e2a42ac52f1d390d2e1a58eae90a7109c75d484f86aa3d4a424c4fd1e7115461a88550908b0d6478a483986963b4a40fc3751dc91eb62c987ac90271d4c305480f804e3a7a1b2c34b06c909ae1a8826a848708341214241841a09023e9c1f91c950b161a782c48433082c10c421b8416086a136c35104d90f4e1bc83d285830d3c160428b841e0a2a1b0c34b06c10d7e1a5835e86bb0d2c1ae438786ea0e1a1c7c377071d112e1bd844a889f0dec22747d18fa61f423e1c7d30f851eae3e987aa8f371f4c3cd47778fa61dda0e8c81f03a11e1e40f87868feb207c3fa47c5903e203a3bac81f0ee904c63e281308edb1f143b64009902600223b5c8130ed520de41c88368fe720e43f947e390721f8a3d3c8390f4d1e5e41c87968fff21243ff47b390921eca402c84910091f8642487e090832154429480d90aa20323fec8550ff9208e42e882290172174405480190ba20023f7c85d0fdd1ef642e87bc8f6b21743da483390662102408c83310211f9e42287e68ecf21143b3478d909e1e323abc84f0ead1fe642787f88e272184389482990ca1c4a413c8630e25209642f87129047216c3894515904a14523c6c8230a291e0641485148ebf209c28a41d18f1a0742098c781026100263af80088eb71d6c00447578eae00223c1c1f70a16205c42a878302ea068442986b90dc6205442e87bd054a0c0a183c34d060d0c0e1a68302860b0d3418243d586f20f52226c37b08990e260fe8cf486fb0df41c44e7789fa39da776c4ff1dd93c461aa8f109da307ec7684ea98e8e3aa2773c5931dcd3b161048ed89d4f18ac7624e8786ea3a1a74cc0491d3139e61a68ea69c9b0d6473c44f78a72397a269c4f71c9909d61ac827484f70d6413d441d8a0210721edc4fd09a50e061c083da8837140420d42d186ae0b4216ac35705a90b5e1ab82d688af0e0c22b431d86aa0c7218bc355062d0c561aa831488bf0e0c22f4459870611621ccc37f0731128e27f84a2894313fc250449f89fe127a167c357059d0b4e1ab82d29c8f0d54723439b86fe0e6a1cbc37f072d0e4e1bf8392872b) (ReplayFast.packedGroup 6 0x22144f18a4b110a278c1f484ed14aa171c4cc43e9810207ec0948ed11ad2206c1f48e55083220f2525c05d025234dc3a1894d03f6319c0cf8ed1102a206c3f7880b1caa20dc5258a3d0b9e02d420685f5075e035a525c4190bce03241e783d71f32293451386bb1d69221602e874303f604a40598885010203547f08e550b4a206c7688f9f14aa26663a68fd6910b34dc3a18c671fc6067c76841f18402019400c817d024606f2094c129087207c2429c53b0b051f160ba88848ec7174475887630be50d9e0be817f003107c652887c5039207c40fb81fd129a28d409480a1086e28f43a1805d1dae0dc452a871713323ce42bb836710a620ec1c5838d103a292c2828139094a1282442c32b1f9d1f160948437147a294444280b713c61f144a68ed5146a04a4050805d1f16295427c85c70e063d6c71547c594a222140948437147a02dc4f18c69146a01743e28ffb14aa171c7ea8703144e150c1918587133215dc69e47c58252028c02e84dd07e23ab413283230f8931a67f98128910b294463487431daa28d409480a10402017444488851c5638fc0e180e502fa05fc0158ff580c60062442c129014210dc51e805d09ba13e41f8850b14aa099440a8885047a3b0c63689e29dab04a405082010e863b5c52a8f391fe932e61048ed498d329447fb894d025201740518ff9146a3fec52a85c70e0632e47bc8c689973017409480a30b8e150c132823d146a10dc51e8a510e863ff463689e31faa289c1918ead13323d6c2c3819b0aee32e27fec7a91d8620743e3850b033e3df27fdc4ed066234ea7fcc129129a3fce3a1805d1d9e1d3452a8ff31f3d3fde094874309ba3fd62858ff3903620dc1b389989fe3060c0e14f6f8aee01847b74fef83023c0a7f5c5af10631db441848879fb23b4211ac88703ae06044278887037a040401b8e00825308d405581289fa71754205476f8c4a1cc2094c05d046a04a47f68a3511d607ec2e18feb038a1dbc4f18f8b1fa629527f6c20318dd1dbe02e85c304ca08f44758435147a02d40fd8c6d0f521dd43b74feb80ba04a42e18265047a23ac21a8a3d016a07ec11a84dd09f2295439c850b102a3b0c0ff8c6d13c6221451a8c6f8ea60dc2636c5d504d504a60948a55046a0174183c0ab1fd504a618388eb03f604a411a86d100ba02ac6318f8b146a080c79c8c6907e231b432586d918dd0c1e04088eb03f604a411a805d060e28d47c58a551fd713e42e381c51fa73d6c3814f8b80ba221471f8887144e0c947c54fa58f9e2074286488783023f4a442c05d09ba0fc47568265064a1f161228a26860f0204528874311d607ec094823500ba221c44282031dae0dc452a87191fb63ce45138ed10d72205440b881b0f7a202c42088370f8a070c0e28e3f02de060c7398a4d047a130c26283070c3201b47d285f30dbe17c42e585cf0b9a14ac1e987610ebd3e9669d86d91eb636123e2c80b0f7a295435c834d01021d0c0c8805d110e22141f884f507d609945268a450c9608f40bd84c3098a1f141838445088601b47d286df08de35427d2c5a70b521b647d28d530eca3fa6012808c825304a44f14fe78b420942094ca5111d608d405581289c870204094cfe5146a1d0c059805d1fc63b4428684dd1c8604a452a8fe71db608f42e382649fcf12943d48ec30eea1f1c06b8ea900ae0b640ff816a9fcb02ac76b8a5504061d0c02e8f391fc63b4279cc05d09ba138479c81c29fc7174440a881b1d8620dc76d85f3047a16941324fe1816617447724fd186621cec1b145d38656174a7e0c0b301a93ede2f38f98846b253447581f300ba08d43b78e5510363e7c52a874b0b7e3f5c28587471fbe28d27cfc4ed0e72142a3b7cf9f133108d64a6899911d607cc02e8a510e863f4452a8fdf146a3edc1918a271faa1b0c4f180b30ba23f6476884dd033e138c06a8a4d0ede063411a84d90fde3f0451e4fdf8e9a3d2a7e8c743133207cc02e84ed1f6a142c51a88151d861ef47e88d3b0656289c7ec89e31fbb3d2c7edc2450e2a1c6418d81df1f313f6640d88371caa205476180b30ba23acc2a8822d01ad3ed61988fb49faf017426e84e30e021b045264fd58d86171c1228f0304ca077c1f98f990e321c027dbc8eb1f6e29427e9c2451f321c8418d4fd180ba0fcc1f88fd10656289c1328245047a3b6c4f14fd180ba099411e8edb13c6091451381751f9f1ae41824fcd8a82397a734c4ff1cd13f2e42087c88fc71f8c40d4fc9824a048c00c4825904a3f1e40284909f8b060c7c645278a4e17ca7e1c5a508053f061e7840a9f7f395c2864fbd83ca058a7ddce5105a93ee605b840c9f6f07d47bc8fa89f6b07d42768fa89f671b3426d4fb182e206827d7c09b012200627d6c4ab071a217e32e812f0921196e2e186088ba71ae40ba834d09da1ce40fb8815102e1ef475f8841060a0c0c0d081a30dca1b8c42f806b0b1e185407985ab105639b4077878d04820a2432d85d310453eae10280e49f5310cc7564fa7826e0b4a7d2c0ef0f1a0a2432d85cd10453c262e78f089f4702cc7d0c3631efe03527c7c5d11f1d3e661228e729f1f3e043c085f2846b0f5c0c684d880bb3e3c11a874b00b908d611a8f99146a07f452a831f1f153e7e21a8a3d00c23aba7cdc17b098908d67cc82351f353e760eb81e502c908d618f8a3503fa))) (q (ReplayFast.packedGroup 6 0x41662989058a107081c17b8372a10313a4319878b20733ca434047798e9e1ac2145c0f30c2a0a9408e877905153a0e35385828ed33a0c3b44e979d2e40e283fc06d011141f60af814f03dd41ee036858d07a53bde2c78ef6a0f30b1c11242198a9e086283bc2c705293f1e3378fc69cc301b42c68e6107a541d61258189062941ce3a3850a98af1a7c62b507181f61864226506f800a0a2a836c58f0b5d41ae34f864ca0d31a7c32550678fa22132832c74106c9418e152905ea0c3047c74187d9070d417e299802720be1f741c3505f81e641763bf811c9c73040c71c47db8fb620bc2d7505b84ba2bc282cc3871d1616aa82bc46f070d1f6e3ed8e86a0ab0d541ab902aa0a712441c5841aa0a30d541ab8eb0a09f11c41c348558b1e2152826c06d097e0f52823c06d07a52e9e5a083fb16c1089e1138b139dc22d023d0c7a10ed6409a113cb13200a2b648238b13044e0eec1d18ba6a097187c786504981ea0472823c35716260d647824a6785c2299a822c67700b9410e2918648a0330d5c1a99018a08301ac044503f86aa0d6481ec5a300fa094281dc58f0f19089e1ab83590ac6014c11350398bda16aa81bc049073140d6038859307a940ce036808c85330d541ab810d0c560a62818c03909ed40be30683f50c0d1df630a80f30efa0b9431fc11d1e9218fa816c1e703b2058a815c621052540a61918a28a04f01ac046502580723f32811c94312820c944a750218926116a80fc55707311ebe368819106911df6144877d0f5d40761aa835705260a4428d901b801e084280cd00d05f1405e01c8e5ea02b15041be501393260b8451650118a720df2807ce571fad403638e872b20171aac0ac86a8a01300b4803c543042140161ab83592007011c10f50018ba217ca411c32f10710d361a686b910453b560eb81df1da93ffe3a28fa183f23e82229c521072e114c251476f8c521dba372c6b90dc9292e00c8e0114953ff632a84af0cf93f4e05b8fd2900f04e40b248018e2e1c9c30347f389c21adc39c81f71f3e0ccc6b4440b83f602d4205850c8e1702d440388010fe62054206870b1fad3fee103836a9ff3063436684d69adb1ce46b64ff7817202ec00c417d82fe05f47fac0651fe93fce7bf83649fdf05d435c83029fdb19b416b4fe58e7213842854fe38e8e3f5a7eec34106e13f5e0fd842f0a190b1632e812f05893f566ad83a31a9d3da627689ca8dcf3da437345ef9032206c42388370d0a1c442f74fcf8ae627621b0c57506c13f1e0a184a29f83195434041078216041c0f74fb18aee0f2a7cdc355030207ba7c6c18106353e2e2f380c9083531a60978c689efb0cfc7f74f7983fa3df27b9c6bb1f35244e217842112253c460c08f108b0f05dc27287908b0b161428b8586910f07cc219874309d6221a79cc38108053c5672b80d49e07031410e8278843300fc10c4d078bce341a780c1e505ad3bf61188a889c8713a4721440b88163b963f9881a9dbb02ac19d8f009daf0b3c33482969dab02ac0de4ec584fe39e275ac27f06053ac608082909d5b050c2504e439de23da47684e2b827212826b6c5091ad33da43714d619c0209e2683c0c904f131a632e82c298cf0a7c73c47f19f8e1fc252ac18703dd0a1e14380d694a31ae435b8a7a8f0f1e1c3e04a4d807e153c78a478389da1e0a525c2471ce5291613e82d2947b0f7c26d4a359dba1e82513c56300a60e6250cc3351fb9278e1228231819208c24ccc76d0fb92536121803f001300243d048eb82263ec2409c7e70eb508d62e18812808b00ac022801880bb0174051823480bb23ac528823500ba107c4cc80e891d710b402e48898a6e1932269c6c11f1908d6475842f00b907c60fe8eac825302e4075405d80ba134c11a809f02523bf444480bb017207c407445f78a32148c32644d389a6171c11a80a3129a07dc094805d19722d345a58d3701d2319c1328a350646066411e802d0e8e289c6468ffd048a278c0938a19040a03f2269ca5509a6077c0e981290bee08d24ccc5c30cb21822269c94d03ee134c051823489a725347cf8235025220544108ec30fa23f4451a8ec513c608d4104812900ba17dc7678d3714321c54195823d09a5178640288188a8b07fc0e143e9901a205a11ac3e911d608d42f044d38636289a11ac0ab0252017469b8a35111226644f18235144e0c9452a8129169a01742e384f91ad210143818545148a193426f861f09a629324ccca350e8e04a463381fb00ba02cc7218a5113321d2c2e0860b04ca1724390823d0e0209ac26e8f72933304a463381fb1c86294402e8d3714aa170c6b686d90c9635ba41dc74b0b821aca2f0c94d07d228d447581fb0252017469b83310646295451389990102292c4f182451a0e3c0c0ef818d031239cc52685c90bba17842f38a51070228f43a28d61016a0f4477380d51dca39b43ba882b107616bc29485f4949723ac4a683e9146a01740948d37066229541918a27133202040fd8fc11caa206c3a38f790a15266602e81291a6e25346338199191a00dc093818502023c421f4c8eb07d201741018fed14a23b5c7f289e31fba289c0558a551e723b4440a880b025235a452a86b900ba34dc27a8a4d148a192c0bd84c31ade11bc36c8d4707ee35b21f4c3e900ba2944442c7531e950fa61f488ea907b1c847cc43e9929a) (q (ReplayFast.packedGroup 6 0x112c18d90b8891b424c29490ab091a140e59484f1172608342c7837b1d2e0f7c5c8448da15612342d78b2e891b0dd48498529215608342c785af177a10245e3846f1dd61f543c6854f0a9a1232204c0810a05021e23090ab010e2ca48558b5f0742428c595408788c22d0c5af84612126021c20485290b5614543088f5b178211a430c879d16ea0bec78c440996be153c2a68f5b0811145601283750b1e083428a878d1d2a1d9c3ea902709de3baa2d5cf5b1791021e2c7820d0a5216dc1ba85ab010e2efc23786131ebe3baa2dbc58f041a14a45c984f1172e0dec36b86131d2916be1d083bb2146055c57145ab86ea120442a8e8b1dd5164631c8ac48a07112c132444d89c62b2a003c0071cce00945a140e7870e2664046400781ce001c5af8b6307ee2d0c1f8844881cf2bfc0038b5f0e5a1c6c2d2860701ce424c5a48b51089a17b45a683eb16860edc5aa83bb02ae2b6a226c58d00da14a438d84ff03b613f45b3844b06e22cfc54c85ab105620bc3ef876b07aa02341968a43087e2922073c00715fe2d245af852921261134073846180723992073c62d16be14a40738b42889b163403684fd0fba1f5c3b6882d011a16bc0c886d109f5112e0dc84fd215111261dd83a107662e7c8588ae681cf2d7c38d872920160edc79980e687a307f43a383651d560e22073cb95178e415c5de403d819a17ac21d400796be00f40738b0d160e001c58183d1160a42c41dd8ad487a30e84581400796222d7c29580f71616184c23583d108922c142a68006889313fc28083930a8e001e00383ed0b1a2c3a1e8cb09074e2c1485883c115a903de27f84fd1cbd039e01e8b5907a2113407380f721262d7c38d872909fa1aa4224844b097e118455f444b8e461c6c27e8bc108ee2afc2708503158e2edc1f686fa889313f42808ad1178e2ef425f8ab3114a112c2c68421178a0fb45dc40e796b200f41e8844d2126164427f84fd01ce2f1c5e084610891039e0408b5f0e461c6c27e8675177a11ac25f80e707da1bec85a8bc48b2319c4799444d96be113407b8bae889b0f0c1d58ae521622e721e8cb59007a02045af909316860dd4296802507a211345d68bb508d2184c1c387d50b221e341068b2d04ae100a2c8c4ff0a02153c2a68b191e862e72226cb5f0a5a424c5a8802508d241343f2838687a32d0c5af844d1f86055c1e8454b885202d40fd85499f7e035a226c3d102ae2d0c5af85930b1a0eec56b825715d9001e25f8379209a1fa43b087fb0ebe001c22644f189fe14042a7854d162e3d0c5c6444b88d612fc309852b06f241343f4876110661fec3af863d089611342a4854b0a9a1b4c36a812d10490f465ac803d16be1c6c39486a907a22e3c5cd8b9508ee19d427884fd157d13c625f845fa1262e4a1e8c729007a1c6c3548b5916be117c1e8867516a9123627f8501163a3d0c5d1445f96be0edc5e34449897e12b455b440989fe14045908f4317550f461e88bb5178e11d484984fd178212fc55f43d1804a14b4391871b09fa12041c387d910660f4455f84e109c618f456389770c22185430986ff067e3c645b843d1890214b427f84fd0206117c308863d0dae1b6c1db8b8904be2f1207bc71b0e5242ba043c4ff0a02153c2a68b1f1e862e9201ecb5f21222bfc8128087177e2e5c01e84631786055c1dd8aea807b02045af8aff204a10240438b9708060094296806d070e1f543ef803d07aa164c07b403d89e214f45af852d21222efc1bc84ff0a02123444f8aab07a200f407d844916e61e3431085470c9e16dc292403d96be1d5c01e83a1174912362238757007a2e9424680411786055c575403d807a13fc280839489e3083407bc2571661021e04380f701f311a45a140f7a1222d42043c4092122021c25f8b50810f42445a880810806076c0f184fd010e097c0e18b87033e25ca043c50109fa2ab404084030a7a1694204806d0c5a076c0f1852d004a0e1c3ea87dd0fb21f7c3fc876d1022413485d85130b22113407b80f9163625cc278808703861b4439c80b503f60c7c370864f10b2188456781d09637020485e8402881342445d68bb1171e14b40128469070e1f543fc8409176614f458d907116de18842e3864e96372ec48488bad08d22c6c5d94fc387762b9258dcbb10102076c0f184e109c6171c4bc825f038510260408fc281cf12fc0f681db09fa14045568b1b0a0610242148ba301ce245a58dc4fd09fe2adc5af8501177212345cf8f4321622c6c573822d138942f627e84eb09da171c56050bb897e41c285cc6211e33040414b4ecba04e266440f47e788b23c6400a85211d951d6e3ad87e720f542de794868481cf42c407350b58dae2b0272fc4591e32003c28d8e5e86fb0df48128f1f21671a7c79950b189fe140484550af82b21aac799505da0ba1f72856c4fd12f2138c56050ab89fa14042d1c07d0b460e02854c6f909f5429e31082968ebb008c07a837b08e21d7477550a589fe13f475350a389fe13f42808393072a147c00983809e933d243204c6d816e31b2850c1f7213f4264285509d9d3e0d9284dc74308663b4484cc2c10be9425e3b3875a9d3f3a7c3e64fcb9f961b8a84ac53f1d8d424e27f84fd211d424630f8f18a11f040c22c4ea787063a9a846c53f1ef5422e0248394a11325e4843c4e112e54216366818d0635) (ReplayFast.packedGroup 6 0x156c1c94b9983aa2e626c8c517216136361508d90994f36ac65382a51b191a1e4b684e315450dfe1bf868692bf0c84196832f12bd42de05180e8a16b12ac54d50b18a3217a25e1cbc3127d42be196832f1301256e4ad894b064628924adc32d0642256a18ec31d0691387e70f83a31c1942a63108ede80eb01d403981eea147002c00680caa12f1084463508382120c2c1485081809a0e5a70ec655071a3874248507184fe31a2835c4ab139d2ebe5b58bae9cbf0b0472f5057852e0b5a827c4b70bbd413631a8633128d402e0ea900a858b0854162503b88420e3481d850ca08b154c2c0503b9dca3ee2206c0b70842103277fceff02d140e64238682961313a45844e2185d23882809c5210a4617a2168c2d305a204fc111500b83ca03aa7f7c5bf0df5177e39a85de9dff04e425d45df83ee177a384cb71037d178e0ba83270f21177e19984ed0c6a3bfc28443838bc6177a0a0c49f093605041cb437f87060dfc24d46879ca61282341c6870e121a0a7eec18308b93f4617388229f8b060c0df4fc38c661b8a7dfc10116093e3e31a873f1f1d3ea60fb88b289b313cc26c4fa38c76045c2444f9f8c7218d44e54f8f8a0a3bfe40c8817108e2104340870d1dfd1b8637085069ebf02dc206c12f08193d0e31d805c9e3b18d43198992881b0e3432e840c96130cbc58440ed90a203b2787d09701193bae39f850c9dcf005c00a80ca9d5b050c16b4e978e7e18d43734e8b825e123a373c4ed162a0ccc37347898f12142a73ac73f13a91b8676086e08fe31ce42748508881b1fc42064e6789da0cc458443db89b20f6c0c38f0c9ccb1d0c2864e5f8e86141270ec1cf08192efe70e8bbe9cb304240f74e21865a2c2270cc18d030a11726fcc14305a912d625a86330d0d316662c8e11074638825dac109176920e60fa8331107137ce35385848f071ce43c14def872e03141394b459876014c5a24cb9919e109c4634c5b8e7e2e3a622c4f30df530f60c6831c9877014c1114bc988422a1a5e3cb9514652f1631a90390a19164631a85909787195c56b4bbf98a238f46184bb9988a316c1d08c388933014424c8398976b0c2c14b4bb38e6a18d43404bb185ee16125d7c161029612825cac1fd17291f8e3f1850c975b07dc5c74ba58cae1a025ccc1e501c92e5e1d783bb1bf12c261c48eab16112e563a38fa516112e461048372971f12dc5c6d0b70a19023e0cc875c8117195c3424001811e00040454b8980923c1a5c3c3f301c92dce05e827296e3074c0ef80e496df08040de4b6b80920e5a5a2c5e715592cc62088aac965f08040724409858e102483c477d85561df23f2c4df0fc92cb6013904e95af1cd456b470b884a1c2a205c42908152cae3a28f8e965307e47d1478386521e0a58fd0051e3929260848a48913f07ec44f4863804a0e1a211c42310c52c760fd8fa88ad713942b54b1b8ea60dca10cc22d04312c661958fee962f07d47e84b1583ee3e7a269c4f309a52c3e27a8fc4961b0dd477547ad841a1eb2584c74706bd0f9608883e4960f074c0ef80ea848301ac2c78240960b00dc0dc812695db03f40934aeb8cde3ab2573c5530aaa1cc2572c2031fb92b5e25990808587195c1614ad1848a4212567c50b1dca1032565c18309ad243e2178421121d2afe0288394956f2adc1da83a91be52ade61e839d1861114e0ee81d5037d04f600a813d08a52ace2cd8380922310bc216842112212ab62ad8396955701340f74a559566295455683af155529565598a55185a0e9c61a4ab3956e2ab45598aaa956f29546154ab3955a0f046f74aab955637fa556c3b507760e8c70c4aab87820ea46fb4a5594aa31241d08c3a94ab0ecc1ce8c409493078c0f089998ede0a5a4bfc501017e07ba452c3431971177e2ef8524913f02cc2198f151da10d2e3a3834a90b302d421585cf081920be38c87210df520963a486a8902308144248ff509fa29523fcc75121051f9e2e7909a88cf119c23f847d173642445c947e5894e3cdc1f485068ed707dc0d046e183ee068a36ac8210fa23aa22a3c565000e40242a346d385e2059a2a3c11108c2151c5a1837d8a820df22dbd01715fd16be1298e728b572abc21489188a9b150c32645478742123228ad0131425140e28d821089e3150c835447988f211b45de44bf89fe13f43f3448d89fe14045a28f43162911860f481db02c91136080812688930aac8224409802a0a52038c54d0a8e2d1427f85010725001e1f28b5f000e01c41fc83f308922c0a1f2c00700e20ff45af8071000e0fcc22483f916be0f945cc84f107f2424c5c9837b036e13f412a84fb165214543688f0e87cb14a429683f91731001e0038af287ab07ec72c4087841a14a481d4071800e1c8c38d808700e21c0412e8af280e3021c003807115e609745b18b3f0dba2d62038c087000e2d7c396871b0c0e13f45798b6316b2097412a8529167e2c940388b4907c602ac1f28b4c80e3163c73a8071105639b43ef8ee707aa0bf425f8b37214a2d421f2c5ed089a25fa043c00704c22bca003c007010e0f941f08b5f08922d0a043caff16be2d8c2948007215611840439093091a140c5af8b63000e118404383b70811123620490ab076e1452204d0932156123428a84090b5e2ef2204d0ab0c2610242d78bc68a2b424c39181e31726184c30c8b9b16d6)))) (q (q (ReplayFast.packedGroup 6 0x9e2687c74509ed19ae029866a9a1b15f42bd852497df343468783af17dd19ae2b18396894319ac250518d8ede0a4a8c5c39f17f93d0e3198f428c47189c3118730a3133c1c2ab908100a639327cac55904491e1e13f87868c37187430d87309ad3150c327442583f210947ca4b818e7213a431d86b91ad214125bfcb8116fe07ba87ec74503fa10b487e51878cc2197c2924ff383f23fca8c2c2f510b941fe83f8e8120f53fce7f980d6a2ff1d0c8bf51838e921bea33ec73d086645fc40c881b108e20dc33e91818e2217d28bfc1fb086614327a4c6630941203e299880f0c2a3d2227bc5d101663dba01ac03509ed45f628f852308ba00541cb517ba21230146bd83bb1a9545e66bf8d8508ea354a884d10907860edc5fd517782c2442a2ccc599070145d61c990b122d3157c3984f9f9f3e45a279ccf391ef5370677481be983b30746e051738746354a695cd2b1a5e1b5c6985171944e09e42f390b09c5b11a42408e2ca2df049409183591c0207bc0bf8fc8a2db3b84201516b803238040238278a2d301744e4863b13b1459e2b989969e73146479c516586520cbc535516383f20d8a89ec13702c544a6290864c99b7336c7094c91a27a324489451618a42420289cd1391a9a36142438c92a2bf120c6a4515d80ce010c024841aa2b710ac7ff51598092019a8abcd4d0776301a8aac9c90ae6271a8a9cd4d1ae211c46494fdf86863f7a8a8c7210e2a181a881c73d085a440a8a7c0ab03893e963a081fd1d5212dc7d2514d8afa15ec75c514b826e0b5a2a3c54716bd04863a7860c82370484001811aa293155c2c050a18e8642820cfc19b033e321a7bbcf7718d5451e49589bb0656269a8a2c7430e722a9a8a1c4eb09be259a896c4eb225934d66998d3d074234d27dcc5770be13c462ea8fb8827b199c09e4df98cde37e261dc56318750cfe19f8f108ec70d443b14f6f88623dba883cd2d1a460e846924b45a20e39922aec55d168944662fc9118a2831cfc284513fa1f619e433d8d88a27b44a423d847d193144ee11c87950f95449e0248aac9e4b258c2718a8e9b8b011c6e24cdb9c5a11c466d4e4ba24e392c7925139a27232642408c88a27312142418d52a26f0b8c4d05135817a03922f9c55d04410d3e3a1834f0be5337e5fb8d2d045a337a2a9c5530a76160285ecb991e1517a62ad84110bd137f685e8dfca2672e640b250ffa1fe3dd2898c1fd03ee24aa5ebcd2d1a460eec5fb4bd597aa0e845eb4e2387760e8c711512f8af215dc56150ff8f0243fa627c48108d2313a896c4df126132ae6548cb108de32aa895c3f90df537162ae822297cf2f9c24384711b892f9e6dc84731b5d2f8e8958bdf17c611bc5f3512ba256121c2388c4ea25730e42398c2e992335fc2438c90a253354c6a5847f1911449e7928473090e3522892c6130c8144468888d47224a2fea888d111224a0e745fe5111a2223002892c3a9076a350a55bd121156d448e6ab8d4b07463012890d121077e0ec45fd51219802447e1dc8d469d6f3adc6b3511d8aee3a7a88dcd57180a0ebc6bd4ce9980a35ec1168ce88dc307dc37051198aa614d42c05117a22e30046b583bb1a8d445e88b83b307822fea88bcc09076a353a7eacfd518122ff41d08bfa9fab3f541d783bb1a85445625d81390945427e3a1909ea0d712dc8354eb7980a0ed46a54417882e3ada889ce4f02d54336231847b189d18ae31590cc82db10dc0b64feb8b1e01ac7f58088a2230e8c6aa510f9a4634941d18bf6a21b35446ae83a31815442e885910d1ab60e7c6a7510d87560edc6a1510b9aae352c1d08d7a9c7b2efc71e910998120ee46a74e3d878638f45fd43a7a2120e9c6a7839d1ab544266a38d55074235aa883c74321313a7e3a28e9f1f013bfe77f8162a20b041c22c51039cca15cc84c4ccf8e4e156c0a090b09987333c2378cc28ed705dc271876a979310b45e451018e8a0d9287fc7450be5392e7258c8e874f0e9c1d98d4285830b042f850fd9f4a3aa287dcd291af619dc6bf4c75874631d2293c7430a4d43e60fe87470a1a43de7558f78a1eb1e047ba50f3848a060419d831a8f8b1adc0bb84e709851f0e58a87c30f8943c61908a80a1df43bc192833112b943be4c08323150143b620f86088f0f0c9c73c87870b0d2f1639f8bc480ff07740f2807f1c9d311e397872d0b3a0944623807703dd072e16181cb060543ae31984b309d235b2477c32511dd43a621088e2a1cf419c5d950e592160ccc47050e390ca3f1a86ac32f21a9434e1a387210e3213e486950e1864e0ca44b650df865a0c8445850dd865e0ca453850db8d6e29b286cc4e112cd435e0fe850ca1a30d0c86850d5865229ba36fc8410dbd434e2e38700a1a3171c3b94b8d8e7e19542568b8ca19f211c31a8682a19b043422e4c1d983a0e8c6dc50cba102128a81cc63920712e3e0fd873f085e2e3a5d6c73f08422eb2864d0c9065e0cc445650c991760cb447648f58caa23d2863c421122936ee6dd8dc7074236c2862c10d1f8d430e1938a70988f01e462347e38fc60f2a860ca2f143a28c479b8a2c92b7256c5198a6f064e25a285fc4e3154142f685e83b70786307a85ecdd9077230a270bc333155137f66f28dd507763092623c59d04a12ade55b8c471bfa0e8c70b50bb988e37f41dd8e26a173080404f80e4a163) (q (ReplayFast.packedGroup 6 0x20360fe880c9a1f07e46874425816a1092206c4ab0819435e3a390d69957189c65544d98d821362923c7530d6544f6178913c9e1704d4785514583f2440270ec747228938060088e008f1307dc3c444af895e387289fc2d9227d40ee255903a8dcf1ce437344b58e6a12d2870c32121c13fc620284f507013e462708f909fc31d0c7f0423f860608fc18242bf804a409a101c2031fe108fe11f82be9fc715d42fa45e1827217827d7c4ed03e13cde19291629007200c79b4f51885e3e92273c4e7246904a600882051ea2018c7fa8faf02513d4600880e91ea202ec7d74773a48e3f8a1a2c3450ee5498e2498a268efb009c299877c8c031a2c34b87308bf717ec300861a9b87120c2388dc29b8b17746e252618866239292fc7270e321aa292ec42f11c93f2e017806686bf1cec7e5835e82e710d40b9525b845a31f2365c0110d8e1b2c68641738e9e05ca666c5c30c1506760ce8ccca4b30cac51b52578e9e181a92ad255065e0cb44bc5255948e0cc44a35253925a26c473389caa13b1d1484e4c299852307c1d78dd898530e8c1d08c28a4a315dc8df4fe183f610cc7f0524f875e36b22eac74f1ea910362ea840c8dab1d1c36a4c15982a0e8460c524d87460eec6de4e8b8cba3a2a925c41d0875492627585e2a1ef43dc7f14d1187763442923ce570fa5491633282d4a487081c178874d06720dba920c73f0a094856361833d19f128d635c81fd2429047651a811ca47f1c9c2514e8b887e3a2a91ec1ff037930fe197805c986730cc61f83a118a92e3e2bc82e5171d1b5636a90d6a477080404f91349ecb07ec7b2503b8baa40ea91cc577085a3aca79ec32b1e791b7e36f8816858b0b741624f1183ba059a1c6c38d1e2148de3a285f4a46b1adc39d86e2a467078c398523183020c52814cddf074237924afd02912bd1d4609584331fb10db63a8836ca45f1c7c38a86aca45b0d048d4522b8e3e1bf278ac5cf088115ae0fd8f150a150fa627681f70e72129c2b583e90a1147f610382f1026e47f416952298e2e128a28ec3392351004628e80110421440e38a83709f5b2c543c185d2891f08f43e14441896e440a096c12d0882123a372c32b0dc91c2e1c68fad09561c2a913c3af1be91c1606487048a8b02ac2a25225a14e21940848e76a447145c290857b237148863cf8d06a43f07fc7cd521da36639ca814c3312045257e811895f2051486e103875305e20dca7e2c1ff1f89486621a866aa42f12dc25889c8a42b0c9487552139a0e2ab413c52118c461172907c33b1e9d483616a855f0cde40da905c929126e072c493520983ee138c3c45207896e15e43f1520580f60e02901c55f0cc640da900c4b92115165e2ed91268b2b16542cb8730a3cf479c1b851ff8b8a16e4292459989f616628fec71706e547ee3a486b0a087146482151f9885226fa8fbc61f08b947d639387190d6147ce32186450a493bee1a08efaa3e310cc3c151ef83fe45bc0b351ed866629ca8f5c6f91ad147a6331849ea3cf075c13c51e58e961832837c7170e4e1832121c2fd20de090a8f1c0bd04f1478609c86630972127a8eac17723a9108e05a84ab08463b948bf51df8b7e182a8eec1f709c6142a8edc2e5141d3ec62168e6510321f842168fb09dd707ec77545ad826e16b2756c66f1d591e863d08ef6a27b081c89e51d9844a3c140258e72a30b19948c24f7f9efe034a3d2c7a51db5475e1918f80834705d419581a2a3531d448d450e3a1c63a328eac1f709c646541f484c2a3a71464291864ea047408c4af90e112ad4746013905ca39f148428d8582a39b0cb402e51b18bc601728c0c203236118fe30980f50c7d3d6607e812702923d620bccd011a260bf469040d9805605e2069c0d303920362342c73d0f961f34423883723021a123fec7fd102d456e05a915a850f02d41438858a397142c1f484c4a393176c21a860c87b30f641ed51c78ea60db28ccc343233147162e4826aa387145c290864e858310cc1608ed083970ca40e551c185da3aa28dfc5d121331d0c8bf8433213132ae264845697cf2f9c6554f1d9e3a266a8dec62b1f8d0a2607d82889b8b1c9c6e282d48b330ffc2cc84049c6f14c429685331c6d39665758c3b1bf104ee1ab813b1cb246ee33282d2a3733cbc30351b7853628328dac023033202327afc69b1d41318e0158aed03523a22524c13706ae1cc416b83131491067e2ea8f5e833b067c62e819d18c5218e41890269087083403587568f6313fc28091a6855f11bc43188432249072e16f827f0d7218d40e587b1055d1ed63a9860683971ed43de81caa36730ec064866a9d5713b40fb8d6c901b45fc75591009007203440151a78aae0e4a0c5c18b234d46c61a08c6ea35f04e41b5c1ff02c90826104836aa35b0f5c7d951ab831a1b3418c51a985ee0db28d3c1870031126e24e849b03ca1c9c20d4fb3831a3eca8d2c6c50d9214928d1c5db0f253fbe3a58feea34315543338524a33f1d2c305519d8e9e18128cdc74f0cc61aa20bcc103003101be736806f048605e43ab42898c320a228ccc74d06d9465e265845d08b2199c7154f0b80c63c2a7a4c5cf09d6109c85045e189723d22248ce650bc212428cac7430a1521367bd851710a11e6e016804700cd022e10a808b04661e6c42651938c8619141c1519186ae1994398518f8426) (ReplayFast.packedGroup 6 0x11e20f1c613010d076e1f2825f04c203dc5ac81db03c606f427e85c709f501c61f280711e661182038c1db03d2015635381648083015402083e515fe0afc3d884ff09fa2d9c5aa8b3708fe3a9c5a8837b0c2607b456d865904a63b8412f8b5f00e22d8a0f6c05507ca07a40ed805702c901c60f68071010e2c920f6c7d50b6e2d0a02ac05503da0e6c5af41ed8082097c225804104ba1cb438d85650c0a07b40ed80eb0a81112e246856500aa1cb438d860702c2112a246c0f707e22d62225c0f716b207b40ed8501170e10ea1cdc4ff0d4e12ea15fc04101ee2d64225805518ae2b72020c7b115ea010484890a516e901063d88b3715ea0f9439181e3167e123418d87570cb214ec770821115aa002c00780330736429c5d58b1117822be45998aef17360ddc02080f50332210c3b282be8eaf2bd4590872303c6123418d8af501ee2d643ab83f907ee09923abcb5f0eae2bbc1dd8b9a8eaf150c580448d967e2bd412a87f716ce2bcc804848d15b5151e2968b2c891b151c00390ab091a2d2403683790046082c5a880f50eae1d948da47f795ea2d9c02a86210fed2c0680d90a695eb2bec1568b3e80ab015459d47b183d2076c3d882a305422c0457a80070cb205ac3d882a105462c04943800696030f945884af5800e1a74799800703d2076c7ae900902c91ec602a81e903b62bec08882a50f622ddc5c590092166059256ed00908c11ec657d82a500aa07b40f481db03c62c045c28af516be4a1c5bf80550cb22b743d883ad16f52bd602a82a5170a015412e8af5004603dc5ac909116fa1be427e84fb03222d3480a825f16f2094c5c184711d962c9a5a6c05515ba0eec7708b7896032bec1528b01164340245b34b0195f6044407b8b5903d2076c58082a516cd2c0662b816495f70f9457f405581ee2d6402a8afb166e18847ad8aff054e47ac59f4afb80aa03dc5ac829d05362bfc2258b3e80ab2e4c57d821316022d9c14f82a900aa2cdc07b8fbf16b1015616c80370e5207a416a86590e46078c5b481011d620c6c12580190f620152580c2d903d22d345c94afb97262c8415582a91eba14ec39681ed15f62c042ac8253042239cc005822296432e4c29d872d03da2c847ae855916220844153800b171616bc1114b93800e0aac5c9854716cd2e4e00382ab16ce001c14e821305b22cdc2a1872903d20b54310901b05292b8651884e1146d2b56570802700422b52570cb03003e2b825a6c1db161719640b14289856e0a221cdc4ff0a02155c1cd4a678ab216024e2c37105f1150628085408c8319042898e6a901f0a944074541887615024b8c5730aee24d22dbc52d004e0e1a1bed1d11d0d03e64a984e314c503de07b900901f203dc2a38b5f06fa08b456d454192222d3207cc0f906f911d61768a6681f303dc29b847501f24a0c38d81db09fa4a241b98f2505ce2cea23ac69d0c9a03dc34e91ce86fb03e494184fd125a138c4e240f981ee03e42a0837d08da16da07cc0f906fb03dc848837d1726120c23a8b0b177a055c574928508f30eec5af437d81ee42442a0837d202e2c2a1bec0f721220df423c40f78e361c8c26e897101ee1bea4b8d28312e2421c856497189be13f427584e912f503de941928b01ee10845db84e509fa14042758970976f13f428084df12e103de9478bb721262eec24280f697772c445dd848325194a3e235846917764a361f68b9a976f2f045db848107da2e4a945d283210e171c8565087a50613f42769086a5134a0c27e8a4109c6251a07bcb1108d6120458580f716054a1e34d8f32a50b424c799869b20622f042408b92a1cf07f4256865521cd4a0e26e81db03c602ac0df83e59eba0f928bbc01300cd123601f804109191b8e31d84ef0dc520fe8bb91068487185429786d90b1e190441f8e6d01de090a31fc2ab0c7d49d63e688370e6e174421992750be94a063fc805ca3bf1d2c8ef527f8d82311293ec6630d5949ee0fd80d4a4f31d0c2fa483581663d9a3fbc69d11111dde0fd80b30e8617443fb87ef0eee205441a80d722fe0f0c2fa5277a0da1fac81a527583f602cc3e7881d0eea45fc1e180d680ab07a40f68054a4e7393c0b24f6389ea060c7b14aab8a6e193a028c05115553e0e3a18f82a4e301140df4f6384023d8a937c1ff1e4206f2063c0c7003143ae0fd90ea883330ec20c866aa4db05dc0fb91ca9ecf10cc0fd8f66a4d71b0437e5269a3de181a933d0e30cd637e28f7c7270e321aaa8b4c55b22d1200e4018e8aa1cf0ba48738822802300448f751f3802247ca8ffc01123fd488e00892229ac300446b040d9802203628d2c0112349468600891a0a37300448dc418b8022062a8b5c01122d50d9e0088366a29b00448a651878022461a8b7c01122dd3eee0088fbaa32700448c94d0d80223432889c011222501fe008807e870700441c14811802220427fac0111fe905f6008817c949700445254ff780223fda7e4c0111f91179600885e4808b00440224f4780223d1a797c0111e5d216e008885a9d9b004476641c78022071a75cc0111d7139460088e509c9f00447274e538022394a00cc0110031149600885249ffb15cc7fe52658c7613a43714bad8af22eb27f8cff108011836390860ca46707849194f378e763cda273c33109cd49260fb9248a46f174491b4b8f8cae2e3a4afc35b12bd))) (q (q (ReplayFast.packedGroup 6 0xf0c5fe4da989d613a449b4a9b980e0ebc6ac4a69896e12ac53482e11535115622a8e769aab35546a3839f1acd297e1aa81ec80a3297c02843a587620e946a14da7a3e61bf26d2c4b92161368e01884fc9af724d449382e3125525ee26f897a9abb145c7ab418b80f6062c1c0463f803e18fa07ece4f003203f40b34cd39a660ee45fc49958e9e1aa43958cd2932326544c58983081a2642688d0f91375334e3a786a923361c7c280405180a2017417691da999313740f84cc78776302a661cd3d17f20eec6994cbf9a7a2fe41168ce0997b2d0456c83bb16b931d66bd83b31a9531ce29685291aa131c61de8d4e98c7318c14f82ab1941318e665829d1b352c6e1038b1a98b319a47d342cb83ca0b2c13c4c579cfa428a621c2f91e0239321bec48706f930f639f8f2b1fad30de7988fec8c9314dc2a0864898531c9c38c86ac8943155c2504c1b9b6e306c1d18dbe984b461c3544c2389da4362608c6cd187917ee3a586068a7b14f42fd864e97e7151c7864bf18e9e49a25f7c1d903d60392306c7150c192f96003839897c3013c10f4bdf840206fa5eac71f061a0b5a379c6ef0de52f06025822496cf004c5b34bab97562f541dd8c74977b001c1ca4bbb892642c25dbc5dd06b21d3c8c381ee975731c463983af17a52ea62418aba97472aec2438e0e96cf002c5b34ba1916a2404733891c973f0eec1d78df11bf611ac6fa4ad783f643ac3868ad691f72474472891b11e6072c47d4b9d89be13a45514b9ba3e647ba5cbc42712192e4e3a4927e9717041c78646f38de607ba5c3cb87090612146dc4b879b66121c6e54ac7890232b24bbcac709da25da5c2c4e913012e0e3d883968cdb19b46628be507463322336c66d07760e845f0466d97be0ebc65e46698cda19a4292459f8b3e07ba5bfc68d0d3207ba5bec3ed01d12d3631486ce87532d341d48c21073a307a1d4c3a9076a37425b7cc111b460e8c6d2467b80ee032a33ccb6f0cf637b433c8de48cf719dc33d8de696f72dec6ec83ab1ba12dee1cf83b71bc12de662c8b97186e0e846214b7797de2ddc6888bf096ef0e841d18bf296eb05240a981ec96ab30a45aa8dd096df36ac6d486751b4d2db61f586088b2b2dc45b742cd8426089c23f82cd0b2a14925b4c7490df92d9e00a916a8843108447f4b638e3e1c543554b5fa4c2290a5acc0490cd6484a5aacde1077630825a8c1ff1cd10a3e1478524969b377461183a31ba52d263a6864a9687056c59fc14b03d92cee0078b10966f05740a681ec96670d9c0f64b2d8202006236ec6d70dba3502593cef520811dee727877a964b062c26b4b2183b207ac075457fa48a0b542aa857e8283198c0a04b1f896e0172588c47f05292c0e42e91850aaa160a51dc421085a28ea580c59f07011346268923295ff44ec1b24afb885e431a3b4c9951322262c38588be823701b40cd8023011a1da408d46cb86aa1b2c0f74af9a4fe063a087c0eb160e043c7fb4af783122bd60c2801895e712ac5174aef885e425a576cc250746377a06dc1ff00c605f40f680b901b63f240df4ae9885e1b52573c1d71f792b8e1ab813703d92b7e39f81fb00c2481a56ec205017a07b256dc53522910c26184886495ab07bc0038b3083d313bc0f44289853e0a22027c04f009607b2569c55d243a30ea0d2c4fd034a07b255dcabb15a6334c2408cbe95a711a42358cc69577330c66c4a4980f207b24ccc0b50b9e3dba3fbcd871aa20eec1d08c0b224e3572028ca5f13160174171898e800f001c02847b1800e45a23b7c00724e117ee00385fa8c03001c3004757800e46322cac0070b291cc600392108e5b001c90f4011800e0042394c0071eb116c600385b08e47001c83e471b800e2922311c00718c504ee003813a8c37001c882460f800e26622dbc00722dd01d600380748a8f001c3114541800e186a280c00722e9017e003805e89ff001c8c844fd800e2bb225fc0071d1112360038ae688ff001c3b74479800e3e6a083c007020d0116003804484e3001c1384467800e3c5a231c007163d11860038ec888bf001c76643e5800e39fa1cdc0070c1d03f600380fc83df001c39841ed800e07ba0f4c7351f85047e0ff845302cd03de17684b307a101c68c386ac8083001c0288396800700140018088800f001c57d403d8bda3a42003c071004e00f4003804109fe13f4280839d07660ec48458ba316be4a1c5d584871d0e417c3ee8b6d0efe3a9c8248ba0807b03dc08f803d0a0213fc003908b00e2010438d872915fe2d7c01383a11e6605843559091174211c407a905d0a8d047e1cd803c81ef1964003403d96aa0f9401e8b5f076e01c201ec071000e03dc5ac850117122e7c08f81e915ee0f7c1f88b9d175201b401e8b0c823f01c41c2811f08c607b201ec0710a62009428087dd0fae1db44168089007a3a4a225c0471f2d0f961cf80708737055c00342bf8a42146c2c042af89562aea0f6d091174107a607b83f316b1076e0bb9208823f119c08f8b9b1622118c8498bc0823f119c23d846508be2c0a003c3e51e3e001c038cee11685001e0ed800704ba00cc803871b0e461bf407b8b5909fa02ac27d400780e2001c5af81e915a614b4013804101ee2d6427e81ed01ea11c42a387dd0efe047c0c8819909f62b7c36886f9055e2bba0f6cae9097e0e8457141e980e2) (ReplayFast.packedGroup 6 0x10bc5c34f59814a025472cce4f1e25292603b8a48814f029c04b8e4e982b04043074c139826493460a4dc7885e23821e0c66107812e6e2eb85d9173536c636a89ba9a470c4485d4c619a4609747638253190a121c6304cdd933626344378871214a24923bed0d919ba08a43be4d3f9a8234fc36b8d3a8efb30345fa877d17b5340663583bb179d32a66918d0117ed2e565ca88c4970f432487288b2958f2e1c6548ac7196134061da8d2698c3348c6978c6119363402609cdb5249e304a64dc0251833163c82c4c1785460ab464d4bbf87a226c2534ca6921f620043048c171b62289c5df4a6996363dac0b48c1921f620043bc8609182e39642ee8f991b6241ac7038fa714d1306687d8c189b6348647154c17a1f620043bc8b1b10ba014487d8c191b8e305c1dd8db0983330646da83c3182530661db83b918311286250852523423d622a3c54708ad43ee7ae8168a1df093429250d997f608a467150c7886a106a576caed1ba9430e0198f52a16b17746b04e5980a2396458f906b05d60b9c85a4ba9a1de2ea27b6c0151ed942ee2d086ce85cb0b9473b42d58cd60b52859c9a113620b6c4c94c2b878630aa856c4ab0962270a855d06b00a234a27b5c1d71ed52f962ab8be4a14b174c74e4e0b89a207b216acdf907262afc2af82d498a3179c85243c18cc60e621d9d0bb078231441d98c3087830f041da8e0aa14b032413d50578ab247627b6c013031e013a168c2d11e0918c6318878c8d2b13847f28f67102a07344058f6c8d131a54344845f0a822aaa7e1c42d2141149e2e885269ed3041414b4a81864e0ccc5404e2f886623424bdc4eb09d225ea5d4cba914e20cac5544b01a4aa3da451644cd880a10042668b00956b2ad47178a95065629aa799caa709c22a7a55ace2f06620c8c53c4915956a109c21989149e37145c78d42c985920c2c0f64ba9a1de25aa302c605080106d60da81af03d91cae2f68c9683671cac38e86a8835706cc0d581ec956b24842148ab497470064082c1051e651ac6395871d0d612aee5d18abb090a2ea2355c72b0e3a1aaa6ddcfc320ad36b66d68dbaa12f1b544c74b738dd61b0458084028e6332242348c8e84ef09dc5b944d189a21cc2849cc951b120a9468d5091976a0a5c187826494bf04240828a5f0525421e02e857922cd31d66428d31054a344a638cc7118e941f60168f531ef6150c357459fa02615022cdc59b0b3d080e1a08202a0c722fc2198996a0bf0ab46c4505d8a323dea263c4c7227131765808ab309fd131e2638e4a89931324013802518b92c9e2c78b26840308049074c71a0ba31c46a3505d876236f61db8d6a9b5b36b46da839f1b7936b61d583b71b593f0e2bc8fc31549415e7e189b6a09348847c55017a02e353c6c48c950efa346a81acafd166a406e2439062a02f08ac66eccdd19c631e43be8cee9ffb147c28c8580901f31ac64a8d891a36353c0cc86d9101d35e638f87150d51352e6a08c87090e34ca23bd17908ee352c2408d789aab1d246aa447788f611dc6a64e2f92b225e419289629c370f444804e0983b206f21d0ce2f1c120e8470d497d92e225f42bc89328ceb44fc87d8d2d0cea34c265cccb923f210cc65c4fed8706106a267c5e504f11326632802319110ffe26784c907fd292e7818a4a9f8715dc2b989b89cc739241724277a00a011c80180bd04ed1eb63d68e6320693416813808d00da3412365c74f0d9500f6294803c8c7f11cc31f4fbf89c649b27d1c4ef1f453ef609b905684870a8c12146e386661b8a7cdc73924c916de0ff85b695bf10bc56f477788661dda3bec4870ef93cae39e8ffc901f121c4074ecb804a3b2a703c0371c0d3c267958b38874b18a41d24e9d83ee3a7256ec35915b9119e2158f0885cb084c233408b85ca022a2f7c73d0bdd01be106806e86c31cf41b04eb78216465a5c0c329170137060ff8dc0851f448475b4185830a0a3a23ac47514b20b945494f6f801e017a3b9c42f0ee534966928d269e3300348bb4c37986e160a70bce1712d5381e2818f18975311b45d48e069ed32a5419989629eb3151c24f4f5784a60c7218dc9c9226e26c2147c28f06353cce08481ec9e57089c1148ad89e4b270c4de89a1081a261a59dcb3b04213c7e4b582e512a13c5e0288b951372267c4d389bb0396263a670cce1045634f209ec291027a0a4a780d0c300b90a3e126828f06313bd692c8a1c9d9b43848f64ec9a29a1a7467c4e0f8e96488c30385d723e6497a03cc07904a1380e4d989af133e10344c24ba39c1e2e8c7018aba855f12c425b82ae88733b2421c90b69d93196421c865a9d77257c8a34731820e1cc236fc7390dbe142a071c0e301be07b2753d14d08c13a263a792229cff1d2c3804d578bba17ca6aad187184a1ba40f743a5861a0a4a1cecd55074a355c1ce8d4a9cef013c1114e67861a183a60ecb6f0db23072692cd23073a34926fac2e705da01726f8c7210e0137b6083845c9bc306147fa4ddf95c62ed4796407b95c601ec7fa4af786aa2bda6eecc3b24193766109822108cf089c2334dbf957e36fa6e9c6350d6e0d7a6dfcc3b1fda0e4a302c6051d762aca678cdd9183e08b46784db99a060eec5f54af795ee2cda1b3c1c3038a00ac1b34db7a2863c926d5cf6912592c4618d818516220c5a087d00b021d2a6e54d8d8097fb)) (q (ReplayFast.packedGroup 6 0xc40d24c79907e3f52638cce11a41314e3908e66989f1d246d34c3d896e30f24bdc97b211131362e585cd0f192e5e27189d28b5716ac2198b9698972f9c539822b18f931262f380c91c590876781821d0e4e3eea616c6d515492f7e0fd88e096f707ec7d44a8196f62a025e2cc4f18992dbe5b78ca6977b00dc27e4bb59a4234c41518d1296f72dec64c82a71a812dee15482ab190d2a066908d31055a32124ffc105052127f670b805c87ef0fdc06749eb845a31e24f3c0471f95249e3cf87051c31248677080ce91772ed40df44739ae2324c2398d848ccf199c77648b9a1063dbc14848b19b360be20d9c35703660be2455cb7b2052375224bc00f20ee148483c4495892e12547054803885a10bc47440cfa11a033a1f0cc7107c1120e5a08b53076e2d721f0cd671b7a351a131c6230379096e6af91731819033e067825b1be619a212dcadb019f033c7ea917b07c21a7c65e820505ee053c0ac84b90b8e191c0ef8b712172096c13183fd0905191e4bf8bbc87eb340463243e1a2f605640a780cf222e0fd4102911722f63f545f78b7101ca001c4bf85c70b8a0fc41f09081072a22bc5ef85210926191c4bb8e4b09aa42247bb84e30ae62af21b4c3690ea91c6e8968daa8cd3448c33483b9231519a65fd83ad1a8517a67b68222819f097c06745df9d5a36fa1b8c8c11186072c46940cf819e0dc4711858486e3033c1f8843b0b8e0fd41f0858515b64464353869d0d4610740eb8e3f06e211dc8918b0119a5120e6248cc2839308c4401411ba2e203140648394819f445c1f880cf229e05648bd40cfa22e095c1f885c7019e4254661917b0d3e1fe462440cf87ea171c12b8c2d07c216e42e283f1083e169416c90950bd20bc47a58733221222bc0ce81c912fa353c6048c6b1ac6325403080cf0906046c2ef89348bd310ec455875522f63f5417c85e9082632dc334871b0e4522be8ab8d80915708c421d8a551007332c33585171bdd177e2ef89368ec7279c4f589ff100627f2026c04d01951b9e629846f189519760058f528bdf482c49a45df8bbe2f1432b89268393197445d85ef039207dc45c88a9115e22dc0e587631162286445545ef8a1a1b9c2f788b68dcf3a5c3738f43123517be45c85ef115122ee540805c8cbb234c49188bb124217bc6cb44918cba1242494c929125a2e0449b4a81917e23a42f78a80994736a46d54ca19946379c66b82a11b392a066cb88ac84e738041394981994232d46f182a51b2925765408981065225726cbc1f70a192e164ec84ed126925de4bb84eb170932de6658c3a9947328c15682a51b2d328e65182a3196d1a0639f86809a9b35246a9846b1a9902968a9846d22bd025604a80a503fe3f249394e3593be0c844f64e29864224a26ffca2d14d60c9c4b14d9b8cd20ec2665c2310cd6216c8b082729943332c65082ad1b35332e15082a3199531265808e0d0c4e2aea616ce2916790f0e0ef81d703790ece7fb8faa83630ecc0d88c49076e0f0c6164c49836237fc1dc8c489c5b0c4c91981ec9c530d4c1aa8e0c9c2f42bc70b4e238d4e2b6c55b4e0d9c1a408c4af8ecc9c3330ec10f85f300961072706c95f1dea408a702c42f085a233a1dfc5d1104d0ef639f87390e862b32063c0c3018d0ec68a582f883630efc1d883bd186906a60d881a903d937ee7568bb91d0937a675886510c523e32189c1ed06263da22a3c4930a8d375e729818f0032128c02681ec882b398c111429385221d5c1498105082a404a613cc271bae0eec6f44d999f9e275a6bdce2d1c0a11ac7094cdb9c6a38342378e28989f313c617846b1871334652384e1148133168b28a95064229e265dc4df09d2293a3c0c781220132a68f08e8505f1189e842862b062e0c543138e1898c715d42f84c618aea3aca60ec3e1249517be2ba85ee97ef1b544d841338ca20a540998164977318ac8428864926307ec7ec492f924e24bc498880312511e063c085f094bf297c14a45b7843a04dc2db8f1296073f247894aef931a2494191898e8efb2c0c3be8aef23ea176c6d28fd495df170c5774ba19eb249ba577c77d24ae2c0a539ccdb1e7633442378cc494d32ee47118dfb075e384a3bec5c316362c0c2be8a730e9e461421c8a6909721a6c3be8ec71ea642cc573902d001e39347258ea317e6176c2fe8aef18c626423becb0314d21a6c2be8a730e9e46147848ba10bfa3b1c59d877c97432c0c534874f0c1639ec6d2911094e72f5c53985ff195129ce5eb8f5d160629a42bd8f5f0afa2fdc2f58a7318c249ba539cb0314d215ec7af857d0bd6318458d8b0314d212e4252857b1ebe15f43a7918508723ae47a9800b001e407c5d08be71d4611648d58a7297ef430c60e4ba1a4a62e840308bf6983b2c0c534874f0c0e176c6d28c1296072c0c58d8c1c92ab3e7c78e805c88eb25546bd431b88ea0c6a60ec5c31839255678f82ed05c2255264ec90b09da22ca60ec80110ba01445818bd685370a6c1548d1e83b71d1c0ed4c1b897634a25b7cb6f05560a7c64e4b6f9b3232ea539cb6f12be306c60e8a7321c228da6ccc29d1b3131866308d309607439429d8b02a1cb2c6c028910f1ab3155c4294c079a9a301c1d18d589e433c848168ae716a212ec0b44eb99d721bf286cc00703da01dc00c50c98cd2217285dc85f136542960078296a0b3) (ReplayFast.packedGroup 6 0x39406f806500c602f41028af70636081405e84b901ca037c0a688110c36091c21b908b02ae1fe404590031dc2402462582dd220d091e07280df040a019405e808b0872096412384a309b704ec2a98a4a89470394031846388723e542a991e284b3039405e80df00ca018c045820515ee091c12c82771ce604ec67b83bda14e47ba12cc0e501be0534408806500c62bdc21b80e1017a1fe404585a31dc209641f883b389f640241298b6316d1096620185c704b23aec38d8d3a848f081405e84b901ca037c0a688110c3601940318af703da05bc0ab87f9048e0c6e67b918510a214847b44247886e107c2528f2522623b8412384dd125e141c40b89911d7e1e44924832d134d091e79290091575043601b844c81cb0814051808b017a2e6425c8d7b02c63b847ae8fd4817b022c0518437097604e410280bd06ae0b547468fc71b7a04344248ff51dfe00dc1d940bd8116028c21b84bb017a0ef409c80e500c6019406f8ee1048e0d4c4528f7b01c62044846851909f6062c20142478872161404580a3086e12ec05e83bd01ca3b8428a41078b0a106418d8d2c81cb022c25d80bd027210e42c2820516e203945f78eff006e2f8466f8e5b1d8e014428b8b91210248a205ec139040a0d6489a80bd10222d646de8277048e3fd408384a30e2e1c7c393846323c50ef625d813901160ef406f84db06ae37744088dbc89b70ef406f815700ca018c25d81390116136c2cf8353114a204427d459f811612ec09c83bd00c601940ab84db07d610dc21c85850a2b01447bd8e99220d136e80184390b0a107c26d8353114a0824071864b066a420c651859f18a23e7c66c829d1b41136e06f84a515ee107c21c80a309b63aec78b44db9dc2161436885c7080640f4132831f201201446168d0b1b6a37346e78d8f195d0ef625d80a3011608140728eff017202ec1de8e8d006e2cb21dec0a3040a022c77f8b710a2a0f7c1de88a51722082427d871509b61a0e0818b04877b028c10280e507d63bfc21b84390b0a0ef228ac0a3040a039405d821f01163bfc08884bb086e107c25284390a2a22945c882090e66192c18f8335027a328c2cf89291f3e1e246e58cff1b4205d415b899c8b3f1614843898b1b9233f415b8d9e8a2b028c10280e51dfe10dc21c85851dc20ef60288ec71826145c84042dd8a2a0b9c16e8a5886d31d8c4fd408b81161a9c25c814f02c208140518d7b05273b847ea416d8d862da2067cc9513d62f6a066c39519020e4a045c08b02c2081421c80a302da44d45f7859f1692401c27885431b52002c2918621044622c2047c6d51b75022e0b084390116033c1fd8b7c811710e42c280a309763b844be808b02b20b64047849318f1022e341897d1dc2058405180e909762fbc0a78d7115ba10e42c2815905b208141298369019a0bc419a829318f212ec2c284a5092629cc407805d1326284c4ef83bd0115203e2c29092819b03a45f7820501ca10e42c280cd05f20d2433782fb164e46cc5ea8ad48d0725f47708161014605b421c858502b21a0c38184f3011e18ac40746839fbe1b4477084bb02c2081407284390b0a05640668253067a0be43378683210246cc28b85210422003c7de497d9dc2058405180e9083e35c40ac82d9094a10e420c8dd51bb634dc1788ecf210e25f438a83191d462aec51e84fa9a6f0b6469b4ddb85b23f7c69bcd371859375618f82d9094a10e461688a5066a25f48434daf8db2363a69bcd37210d363e2c781b0985b10646168daf21fa36ea6b8c1df02c2081405180e496e7171c5b946838cda2eac0118d708ac315cc3414419a25e455203dc065040a01ec05e8ff72366400c8628d8e80f74014031881100f608943cf85210ac236fc251407ba00a08147468dbd020a01ec20c4dbf840a20446f64dbda37a3a32496c9bd139224b44e381f71e29167e2cf84f09b673c8c4c74daf936e3d044994d919b224112656cdb31b8632b26d5cdf9230a12ea6d4c517225128f63668a3c87b71b041ed4da789d61e2251eca3d1ff12eb632b8bac9b3b014459c4d9b9c6e366c709852f1c21366e294852b1c2934e65fc83bb1a791f6e64a83bb17b506c629787da813b06c480f8ab68127024c04e8e4e99a7334c69c4b3196623f526cac13902cd364e82e8250811f32546a78c6b1b0e35cc0478d3c9b1f0b3c169856101d931464be8dcf195e0a946c74a7da11a09924bec97d18a215dc2bc8acd0f0629f2628cd990f06413c4d6427b944e09ec62890b09af72fbc5b88646964f2eac3368023164d35c65bc8a690a5e35c2593cb7717562c9c5bc4d7196f22eac7f58b769ab730241d68d5a9abf0d2c5794d379b760cb44be4d138daa380a616c5790aee30b20c4c1891bc1340685f896a91eb195c47a480f9b0e203c69e4cb39bb6364c1528cb299cf00cc108422d845a3622611c90509c2242a343cc230d0d33860ef823699b70d2c5164469890211a46bb4cd789d2234a668c237178209d25f1cbe324b629ca665c22d19cd317e5e7822d18bd32ee2368dae996f0fb465ac5c3019d329e15b91b6830b005c0c2825095eb0c5483a8af4956b2ad469b4c939ae211bc6c2426f84de19ea63ecd7b19b5314e65d8cd088ab1c5462942018e8648e20c3c18708a9027e04f8200847f1c3411f47518e861d4259dd01d167501ee102807a834b))))) (q (q (q (ReplayFast.packedGroup 6 0x5f21ccc1e11c110c1e1a38306871f1d0433f438d8eb20e3a1bdc64323710dc68a6915086cf22ec0e2427b84f61c121a2cd4d08d2324a18dc0c716e90bce16a8fc68587409c418906c84ef34346bc42598a36145c2044247805a45620f1c37b03c508260bb8f34840b084c68341b38e8639d20c5d0f5246d04be38c8df0816f10e440080b7119604bc46888c9096212e4707877905b206ca097c439119210e40c582d9163604bc462418b887222fc21c84b30e7e182420f91510c72062c90d88c10cae1a04425881d1b2e490445484dd068a335a0c5c4390c12107c0c58b94836722fc46988c916121fe446240b7887206cc468873f016e234c3a58fdf0c0e3d5446285db117a07f481d88c6816f10e40d986d1016e1ed4462820911a106ce21c874f0c0e3d5445e820511a61ce421c85db118e103481d88c103fa06cc46242058e9e181c2eb8e890c12107c8a8843917363f7c6278e0f05b20c7c2528b9483670bcc58d40b78872177445e83510e3217244698609040a091c45480b70365081621c88d10bb6231c2e48204848f234432a8735104e1ae44618e47118a082687388be836710e446888c50bba22f42ed88c7036604be17488be816f10e42ee88bd06a2176c46380b70b92234c2458b1b0ff2486c45f82d911a223041b888f50e6a04bc10487a90f72209c8e282c30d6e08f413e8c111199082621c85db118e17243048205883e20243fa84ae8367182420f88390f9e1fd41c6418b863e221421c88c50316234c19788be831710e43a588bf0c0e0cb486988a88313004c006806780c6019a0bec4f9038905ae007801500cd032e02180ca82770ee41cf8c40820f2f145cf8c7c81fb42ec4cf40eb8aee2b32074cc3b0bbd038e6a98c0d07763622070ccc71aa1037e3888c5a81bb0fec1fc870281b70fec89540bf8ab6105a05ecd5b07562ff205dc663104902e636d86dd1b1502866c186d91b09024623f8d2303dd01963ed8c8880c702447ad8065012204947a9809100c60d5c1a99019201a3672048c0912012018c770901d03162d02048c06501422fbc031c0650142018a03fcfc902cd018e031865900ca01fc5978065017202ec7e48f9c80ff10e403185850d4e01945978b99017202ec581406380ca0284770807f00c6081407580bf017201947bd908d0a323fc2031c07f00c6019410280df012212fc31181a706cd024603f809100ca0fac22980da812301fc1028065012210e477d80bd02ce04dc80486af1922041a05ec06500fe037c0be8b3681233b8403f8091013f05841f0409180fe052c032817d01c501fe03280a101d201fc0328091024604947fb8b2e8123081489980650b2a0194048809f09720194102814f0e12019410281af0c8e0fac7ea409f840a44cc1028eff00ca027c2ca40a38e321c8437e409f80ca10e404f923b06820d1c17c875500ca08145978b71017602fc7b184bb082a3ab433788651f8e01047248ad481232b9c597407f81420196032865900fd01e690b8d2880cb3b84032807907c101fe85b806580fe02440328f5280ff01e403f8b5303ce0d5c1a982050872028c0b386b1020e3d6c589847b076e2f2a051c09100f201fc049c353201206ca048c07f01462fba03fc0930cb2024c06f8065012201e4102807f027213f40b3407f8126037c102807901220194770843909fa41f47bd900902ce146c09b8b8b18fe01fc7fd810680ff024c804807901be081403284fd1dc231fc0488f0b01fa005c0b381371ef6146c14a907d01c210e4129807f020e22945c880bd07be1c545924093812201e4102816b01260372094c6af23f6193a076caab0dd60f9206ec09100f242f2048cee10121026e3d883988123024432c80910872037c102814b03da0624408815500f23dec804851b1b7e3da463f809b05ee229405ec41909f636048498c52813701e46548f7b0a2e40dc03c910a812301e410280bd01ba024404d8da324e502f605e80791eba45ea05ec20500f244ca045c465185d01ee5cb893480f301e410280a31db22c8405180790116081421c80e920162c1c075815712fe02e405e807b09721fe43238ee10276096409480ed230a0e9c34d82091b2216c41ff8e4a84132f2469282e114ca109c53040ed840a03a407685171ef504a6094869b0d1e1a842a985b11d4a13341ff825f1c962ad2094c84d021f349c6b5822b19c901ee05e80a300f208148058b0712fe10e42c280a300f2081407580b901d2055c032900b011612ec03d8df91dc204a409d845104b2043c8548c4b020e082419a813c817b01e405180e920160814583897f01d602e41238ee109721fe40ab813b017a402484684c7080109662798c7a848f3b8403c8439048e16141d342479dc2028c03c820501d603a40ab843921164204249892d1b52392a09dc5990b8e100482e838081cb04bc24840bd937a26c44c389c322621d1c81d407981ca02f404580790cb204ea0c5d03516c904ee80486aa80f3039405e80df00ca018c0458205087201e409d84db08c504ee10280bd01ca037c0a68079102201940318af701163b840c5813b19ee0ef4525418b886e038413b85a304ae0ecc2014079817a091c34784391ffa0afc0729011029a037c10281ed086e0384032806315ee20440c5807904b2099420185530de613ea12cc5c7223247fc72485b0848f) (q (ReplayFast.packedGroup 6 0x446a1bbc13d090612543da85db1dc242c4885413d8ea62b944428335090612543da81390ea63d541038c472436176c2ec8801163604f45d7849d06ee125458d82d909033b8463c4377963605642528483092a182420f921b0f6a176c16c87f9177612047ef805d087217ac263837719b9120624184950ff2221490d8fdf04ba192c3da8d57087217ac770848117c623ec03080e317f6127c25f80ce8903192c240449d9c56201c4308aac892b460444283351fbe1fe424a805d0bd6127425b8cdc893b10e490d8b1b05b212543fc805d2302120c3a98e7d098e127420f8885066a3f7c2f5837795be2e3c25b8eeb06ee286c506893f10ee174a263c8ad11ba22fc5d688e2892b3f7c24188850ff21d4c90d820706a610e424e85fd0c9214ec32c82111d8e2cec7708253001e0cd48c0905719ea136c26388fb1c962fcc4038c570929136e7cf85ef1a3e326408b89a104fe26a2263d21b093a17f444282530a763b843a98b3b1d8e196412e87f906a6192424185eb00c22fec24f8c0d17b612fe152848717da326c607449f979a2f441528bd8807300e472d449d89061d4c30585d90ff2214a241c25f110912067cf80e288d3023c696445188a226ec4cd832d126d0ff624f849d0abe0e5a1fdc0d71da649e21f3c42f201e49ea18bc4bb02cd046668385631f15001601191b50332001408c43158a76299a169c3fb08d10b3e5b3806684df0f7c3824243a4be04820ebc42f21d106de0ef81d7037d06960f282d3178105e63908acb156502e67cb877c814334fc05c80a0827f04fc16741539a2a350414f8d20806300c4062c15900eb3d740aa844a806300c412180311ea60ff412e8f5b04aa098406286af16c605240a9831716d23b847fd8cc301b601d40d28e0d03be3f540038fc8818b0ff412e8ffb1eb60f9c12a826101b60204240815309060a6c0628ce70a2e05e418a8703076606dc2798fa715de17a4137431581563832137c05119bd05e61378314818b0a6c01880c500ba0a6c7fd84bf00a205e4696898d0aea289225fcf2d1f4e16dc1d98e0c85370a6c5da448397f2348469e8d41045e19dc4ea89b911a238ec3a28b2922b6262411889c0818b2bd406284c689030ff4225cee122f50ff60ab803122b23d4c770910a87cf0954130825d00620f9c1fe91c7089618248a88801062e3d6c5f88cf901560fbc1f9848102ae1e6c8ac8e2b090631c433c8b8520d60e82241c67517511206130844b0c120fbc1fe83e710023e9c12a877d0902012c11b8f4c8903089428b8ce6889b1d3c35643fd84ba0f9c12a82611eba182405583f307de05547ae815922a20c5c4428e7f1c1a37f21f3c031048702ac22641c78e2e1c7c39381c683d72d942378b4e81b709740f580db16823d6c1218b6508de2d3c0db8e38848707ac80e825507ce2cd459e8b2304860ff45b043e79eb62d920f5c08101b640745a084831eb6095412e80630e3a1c9437f835506b22d9459a8b5716462cf424086db05fa090c47e8a7f1fc227ba06dc06309063d6c1f38b65070a1c9439781eb0e3a036c1f783f9174e2d2c3c98b570dae2452241c72f0e3a40bc225c0311ea50cfe0ab8482863728dc1a3894284df0d540e981df03022ef2073c02501cd098e0139060849f345c64482a51aa501de32c816480e707fc039826f00ee059c0ff855a80ef01cc03b814b06361cb203bc26f00e601da04ac1f1120101de1b5813503fe0254907407380ee09bc03981810676093c19f83190d8e35a46bc424f85ea05540ff81330a363b1a03bc1251ea501ce1aa8181049e12fc03b81ff04de048c092807d00e60cec71f424f849e09bc720833b09b5093e0ff8355030209bc0918125049601f6022911280ef0494091826f03020d540ff81b90896136c2ca83191d46391414a86670d5e30a41278077018e11e45f2813500fa1072127c1b703720494091818106aa07fc700824f04c6444a03bc1b909b604940ff807708f2092c727407780c63dac03b80ca8b2b0d543908ef3245e1b1c07644db830237a418a444b824a048c137818106aa07fc03191851c822b8c0278e01018e19ec2258ef31f1909be0ff826f09b616522a4cd6b180214561dd8ee11a8d136e137831b86763b52137c26f03020d540ff8149024604945ba80c709b606dc18d8a49049a095c7708ff08637136c27c812503020d545ba81231c020cec0ac81ff1f1a48c438a8de9230a152473b426f83020d54137831b0a29165623c855b814e483a137c18106aa07fc031843b0e9e14540ab8159024604945ba855b0efa013c7a3826f1efa15222adc3ed204a40c45f8451589b60fcc28a4549a3863d1228ac1ff241d136e0ff8edc8637048c092831a899b09f467b407da07e01f45d144599dc214ec32c8458898f20f442244af885e1cfc25b80610a91128e0eb81e502cd11662c28f310ef90e6e2ab81032042124c22c851b0d8a469c208839a8923011c014806688ff011c033446987de1822232c65d1f2d118e29d85571d0502360358e5d0ece20b477b808d065641b2228c45106660cc44c74451924a0cbc495443785f23f1c4328eac884f1c5c3a983b0838f07bc30085f7038d10667bf9144882f305c6c68cb0882b37e461d90e2881b28747b98a3088133dc476d43ff8daa269a1dec0a30bf50ece38b922a85bb0b74859417d868e) (ReplayFast.packedGroup 6 0x33e15082a3193102364d685731355011602a81510089021e2208573085a037a034c05503fe2cca00dc0ad231d004609b80108007000c00d80691ef6146c804815b02c200b4031816b059e09cc393871924be094c1228fbd138901a600d8d07000600b4031816b216a033a00dcee1000600b403191590036055c885401b8006018c01691590036097c12e808d00d2084428d810922160154031815d00bd006e001802d00c6006c8ac83a680370154001808d005a018c00d8087026205740ab806900be0c3c53e41318006018c087c02d22b2442a043c063010e31c4046803104c23fec05583f30e0644e4580401b810e3fec638808d0036043c05583f30e063832087c01b04ca000c0318f191b2503c61eb841c81a30f7c20e40cf80c610ec488810e811b40240014089a01201a60018063202e01a2043c0031dc20b64016806300d3456463c403d856a3a8a00dd08d0005001609e82f88007006c7708eef010e000c635826104ba09540198d87197e3424803858f03d61b6432081b1019d000e043801b044e337c7708003196a361a001c0f1197e006c0438ceb007e2d6c7708eef007a00842988b0d0faa1f743ec87d70f1e1dfc3b68833105a023400280cf1d8e3d6c28d81eb0db214bc735850f0546144428985890b16346c31e86510e7a0ad410d800301a21e92001c76d0002000c32480890326065c3d487a700d207443898655026103c60438ceb00363b84777803d04be361c58687d7105a1f743b687d51cda14c401f820b16b600841ba82531a123a6c3ce858f04823064836884305f61ae413482170e6e03c4738878d0c2e184414b8d1a810f006c77083bb1ddd00f600d822719be08a4067848708fa11c40f58ce9007a021a114c01b044e337c7ad81eb08f605646744227845e08a46754087999635ca00dcbe9181208ac66f8ee117f6021c6068f5b019e006c23e8471180a300c01ec61f09e1006e6048be90456337c770801b196a302a00dcc09010e3034803803318be006c7ad80cf1dc22fec2968b0d0faa1f743eb8e6d0eda20b41138cbf04a62fac765879d18320904820906d007a07cc0cd86b91de202cc3b842279dc22fec58687dd0eda1dfc002408798123b845fd822d019e121c113800f0066317c1318c0b161a021c3eb85130c221854309882d17ea300c14b82fb0f3a2fac1848e6b197d098e6048be90456337c12ccee11969021e604822d019e089c0198c5f17d23b845fd848706ea153c58687d50fb21f5c0438833105a0962113cee117f6084429f8c0b044e2f3c12a825d17d636bc65f422797d23024108853f18163b845fd848706ea153c58687d50fb21f5c419882d044e021c12ccbeb04a632fc156852e844f084429f8c0b1dc22fec58687d50fb220cc3eb882d044e300c28986151cd62fd465f886504a60bec3ce8bea845b2fa4604822b19be05642254227981214ac5f4854f0c26078c5f58253197e1b6431e85750a1d07ae606822d19dd079e12c821083c32bb40f083ad073e307a0f0cdd10772308204fc09f222d07660318910837b0d441df41538536054a036c06d0b1a29320ccc37900da1d6a049c3dd0839015677080551682024c1dd8ad88127024c57e80550aca0cfa049c05516820edc02b80931672089c1ab8353037a415459a829d056e066450780630ee623720dec093167201542b281bd16c9024e02a8565012601542b28cbc837b1aac2244199844e0d5c1ac8262812705840494195864e23e206dc0630875015606d819516ba2c8c7ae805503ce07640de819902cd06f6055839883332cf40de819904aa2bc20decb3915fa0d641aa903d168e0d5c1a9825704aa2d84578847500461a6c5b240db832a0d540ec81e106a6036c0f58b3d16c209840de85c71c1907ae0ca9051044e0d541ab8b5d167a2cd402a82fd194e2ce206dc23d032a16940f580db04c906660cc8afc83d707ac02a8b5c84c70adc14e89da83d7079c0ec8b0b16b906563338afd16ba0c7c113821306ae416c031819503d62cd402a8b390cb20a7415b8ad90efa197406888dc83d72d041aa8353053241545a781eb16ca03d42998e870fb220cc33a82630f5e449233ac2ab00aa2ce20cad05b15fa2d0412f8b61032a19d414c875d169d19d659a8afd20b6065411381e706ae015459c829d056e24fc32c8f128ccf3d745ae405583ce07641ab83531eba196402a82f88cbb0d5c1ac835313b6283c0c58a168caf124c8d342d18ab20b42324d041011201a413543bd8b7e0ef2323cce704c9190603180308c47018c45f45ef99c23d5a2f4c5e908c63b8432c910c8bd335f432c85df98163b841dc8d50816f02dc46745a3895a4502011c58d00da39ac41891b4803f008c00f4027880a100c21a85a2803f007c0138bd28ba7018c8ac8eb700bd14be36c852f0c8116de29880e68b3f445c56d91108333066459e4599855a19b2136c5d104d9165639e8fe285630acc15882d91489157e2ac885a8ab7018c401447f805e11fa272c0630f35127e0f0849e89b714c4749420989ca082213dc0c904f50c4e392831288ab1c9422a44d183fa018c5bd44c783f61d42260c4330d2912fe1aa8b10893f074c26841098212424224ed0cd0dcd0c4e3148312892b14dc34444838d6e1384260420389ea02ac1014377a3e6460a09ec7f9027a12ec1bb40bd817a))) (q (ReplayFast.packedGroup 6 0x196463a909300de0eaa06cc063094102f605e83351ff502f609e820706e61c5c42e884d026e059c03180d91222081c1b987171f4e032408280bc81cb19647bd8f1b0005036610387f91dfe3bec252820706e61d343fc864b027a018c06c8f9f1252326408b89cb0f0626a206cc5850f36000a05ec2970127146c7bd408d84de10ea037c20706e61d3438c87170bd606cc03185731b322344037808d094a3f5c40c87ff1392445421e8efb210e3e8c4b8408d80c638142c28e2b221602f48358fcb1ace010c049843a80df018c2b988d103f626942f5820706e61d346cc87171c0a06cc7fd838b00de012483580e5139d012603181391d7a3bb40b380491e320362037c79f0716018c2b988d103f621d418f85eb094a3f5c40a88170fde3afc42c89c11392341c27489890a4e0cd40379087249202320eac3a3191502a672f92788083430c1f78041015209843a7860724be2fc40b08fd481530984744874f0c0e175c1f9915106ee20042ea8099015202ac21a83ef008207542f980031946077434f837f215a0e820eec00308721de43be815702d6178482591531e4907561308e890e9e181c2eb83f322a20ddc04c80a91ca20bd48dd86211ad1050639f83e6808309843a7843503ba01043538da50c0d01061f183ef00820fbc21a866b02820dec3a781d51ad107965568f070c0d077621a866b07de1df45c4908b09721de4901877c82831a745c4877c808310d4335874f132a15ec2be85fd1712469c02081410efa11ec11586c922f9075614c861f0bb6333a020c1dd03aa079402084352345139e21a840489b71a6c6d48f5e87032bbc0c3892b064e269a0c3c32d1c51005e19e86f7030e097431083810c8a1bc437684db09fe0e0c37c80170805136e19e902a870318842a640178df21bc43108297244a005a0c3c621067a0a5c0078fcc802f005c1c08c5d0a32061a24fce5722fd0b9637886ed03dd05f6055817c84e309c417243fd86e213fa1dbc3bb17e90eb62198c62814b029439891528757268c4ea82df132d0e561fe839486f709843a7864506f50e4e3358fc686cb41ec3f584da80df174405985a70b52227c7b38ed1003a205476187bd1db609b43d09027007e0d343b2806f047d0a2e35c90da847711e423841ad998a28b45108325148d001e003839304d2060472441959ec20daa09ac029035a017a061c00b002604d40d4877a80ff07fc0f28043018601fa09dc195076e04ea0cac195075a0eac61a4195985637da003c0070729052e459819511c10456288806311b60d9416c82f713e207e40a5835d063e04520a5c06311b614441b2898705ee27c416c87cf0eea10944fd814b02e628120a5c7cb0f2a01842bb823a822b052c03188db0a220d9417b89f103f2277c4c382d90a2601cc49e832d06ba1f3c3ba842513f604542e485db140a10c488e414b80c614441b282f713e20b6446d84a515d10456288836513be0bdc4f8851300e624f4196806311b6261c0308bf900c614441b2898705ea400c0a581150d22000a0a5c15b005a017a08ac51106ca277c17b89f10a2601cc49e832d02aa321c0a5818d022a1d243a78699141213ec49080a0822b063450181df0a2201cc49e836513be045403188db05ee27c40fc82d9065a0d743e488410f961edc17d82f513d207bc24f86c323d2282450084e7051631a2289c06311b614441b282f713e207e44ef82f513d20b644f68e3504fe0d743e587b718d228048f088651a290d9603188db130e0d94252842f0a2627c429586d48a271fe428843658a221fe44f8851314121cec03188db03f2261c030852f0aca14f429683648a7b27c429589868a5f144c4ef89f1130e1444173852f0ef228142bb8d2c8a5f1abc32f8d688a27261c28887490a5e47ec77986650a2514be03188db13e207e44c380610aca0c1c49e89df05ce0cb41ae852d8f961e5411d452b85ce277a289cdd900050efe2dd85b3077d14465038513027a27c403188db096e1442289ca0700c6236c0fd8a05130e021c17589de8a232ba417489de88e7290c2c88ac288db18d46e7446b88e611b4647846b193112160ba830288db11cc23684851aed015602a85d28a1f01545a141c780aa071a03ec05500f90e6e02a839a8137015404d42c980aa0b22048c055012103b602a80ec8a0301544ff44fd80aa39da278c0551891128602a88b8892b01542a341a980aa06a2246c0551bad11f602a8c1488f70154250447580aa4362172c05505c911c602a8f6888c301545f2445f80aa1252082c055020906d602a81b4835701540d5442180aa166a1f2c0551d4d0f7602a853c877f01546aa43a780aa2cfa1cfc0550de50e6602a8b7486b3015459b435780aa2e0a1aac05516fd0d4e02a8be0867f01545a8404f80aa013a020c0550081001e02a8006861f01543b7430980aa180217ec0550ead0ade02a8728856b01542d842a380aa1c8a14ec0550c350a6e02a860e853301542a0426980aa140202fc05500bd098e02a84fc845f0154734422d80aa1232115c05508c108a602a845e844f01541f241ef80aa07ba0f6c05503d9086e21990f881733d4c770800b0171085e217842083d725ec27184eb09da2b020c3c0170bee19340c3838083630794865419780aa292412841939dc244e2098c3d70e09037e0678d1f055a327c5ee83bb1949) (q (ReplayFast.packedGroup 6 0x5ac02381ff026a3d3c1e1850100d20f7c21d802319420abc01680550721008e3259087163e38cc7188cd51c4a31dc0118de480d3018c0348b1f072901a602381ff00c632844c082af005a07648ac80550935014e0ff834118de2ec4178922d008e018c05581c51e9e0f0c28083070c9601a40298c991a3e0a846a04069868207fc0558047038a48b4183864b18de2ec4178806300a6421c6c440539dc225540018f4d0f3e023452a404f808e07fc1a08c6f009e0fdc77d404f8682453a023c04f024604940ff80631eba084401890951eb6145c28c80c51df6011c03e8149026e16b409c86af000642aa023c1250422146c28c909500c600c4770804f0246011c02981a702fe042c13282511ac2341c0bc840280a73d740238003009e381c0628f2d1df60494108851b1eb6018c0188ee1024607fc0e1805300d21abc03c406982463b847ae90951eb60494108851b018a3bec0278e07008e3cb4029831f00060c1c0ff8063094a055c15b877d018e32e46958d1080a7014416e86af0a260d12023c0c51df60c1c09282110a36146428b8f5b212a018c0188f5d1dc2013c09181ff0b5a3d1c0f68069034e05fc085804700a60994128821d020e0b740d68d2080fb06e40d482651c02065a027c123024a07fc0c08073067601f40278159028e04cc17c8f5d04223d6c28b84fd04960c1c001895520d635fa125caeb08ea37ea099c1250302013c19d81ff22060bc40aa81590632140c099404f9df6013a03ec33b0302048c09281ff1c0243cc4278ae30d8e297a027d0950676018c2c88073060e192c0c08123024a07fc1258fc900fa013c2d389550b49169e7ae80028b4b34c46d580508b3b3b5c42e4591806209922c5ca33064a28922c1c1fd03f62422297c01d0585103e20784028a2b1b3c0f744af83f612ba193c3270a2901fe03f8f6a843b002c10e44178e7a3182153c2a7082d130621c852e885307ec26040ed81da2222204c06303ad0ca6569800285330a64327412b8a420894291862118b101ee194807b13b224d409589ad081227542c591f100b904ae194807b170a276449a812b137216742c8412b866a21cc43a832900f62e14095898900c623442c1813d13a904ae03d89d906522e1449a8a19048a26e42c883310872234411889c1085207c203dc40913aa018c71785a713721694194833d02562b4403d8935239a07c2095c4090b4a018c4ea88d1067a0ca449a887510e626240958ed109d627222d3c06311a2169419e86c30812275443a8873143226240958ed109ba43422d2c329126a07dc4e484eb135a10244ea806311a23b4440b8ebf2361166e4938d068813485c1948935139204f44dc805d065a3d02194c3291372169418389d90b4e07c427489c8865316941df859b13aa0c1c4ec83411df6018c46881fb065226240558203196e274c1328fe5047a1022194c05d0b36275418389d9143226b435c832900c623444ec89c91f3e390a2d3c5a71371166e8c089b9060e27644e484e90b3516962d985a48b37166c2d845b3887210b44ea45b1939213a490b8f228b37166c2d3cc3f13b1166e2cd8307239a24d22d2c42f11a1166e21c859b11a1167621c88d10662166e21781f08b23275449a89b913b23ed42c5c06311a1162605881988943066c250408b9862022c61c458382563b422a6c43b12220efa2a4cb31222d151e2ce85a1045515060f085d4808b05ac78c80448a7f00b48ae453da27232ac725452f8bba176c773406d86f201b2295c81d1fc90e467298019018e0e4491f841c8a2b05d475a441b987617cc20d439590060e52243cf5b201205a2231c4e500050efe77083bf08c619641f0446398020efc88f8d6680db0074294806c889314dc34e8da90b050776081861f03b90efe77083bf0892121c6b591110a76498c231877d22910efe1df8c8d08923b842438f5d1ad50efe1df85151dc214aa28ac4490a910efe2248c01077e14546b543bf88923b841df9110889305847708449201235ba224cd4702ae323432c84491ad512662ab8498890f351c1dd8c008893349c3168565090e112435787f900c605343cd924505b914ae6a38d650cb230046b785330a5614b66ac91108a5719c4353863f1a4d147e770911688f7122c51344718c963d0c64c42a785520a9c64c445f995a370c65d444d901613d486043dd826210ea1d5c51f0a32160a048c0910d9a0a6a1cad0870b0a389a167c4531e250b2e11685828593104c1ca4249859211c2085c10b1fb9078635380768243177401682ce8237116403bc1210afa15ec3a785dd04920b2c1f2869104561b2c1d58cd10b4211ec08d813d03c23d740ff82cb00ed07861a48e0d0cb23b840f043ab85ea0926090857d0b861d3c2ee82490cca0ff427f844d0c3a193a124c1210afa15ec2ee8cd108be48bc1248bb682431d3c2ee8f550b6a0eac090874f0b7a0f7461243fb83f60fea289c4b91e1914461988fae8943218c74843e780c624721dfc5571ebd0eae1df8e0e874716042ab822d01e23922110c221000509d613a825323cd0e862438d4e86ff453415a437b83f6021a0e9c1d31e210dce10381370da5077601b8d69060e049a082c28f0d4e1df206cc81510361ef472a8305039a035a037c20706e61d343fc864b00dd02f60318e0480df02f47fd813d066a081c3fc80d901ca) (ReplayFast.packedGroup 6 0x464c11441d98ba202cc21983fa831f0e3c833906482bf17742d7415b88be3212082c70f1f7d032e35680778cca3c1200ac01500ee20ec23240718ab216b200ac07723be01c40ec874b087217e42ec83071ebe20bc1fc80150efa3c640b5802902ba017c90a8af8802b01c40b081d90bf217647af882f07f201dc88885f90bb23d7c18385db0e4e1d2c8588aad0cae002c009801502be49fc90a848c80e301dc03891cf01963cbc29c828f0b2e0e72065c5c300ee467a038c5c300ee1d2c3058439229a15ec2be83070b86076403b874b0bb6175c2ee821500e20ddc1fc81051e3205ac0ad80cb242a49fc0c783a684a3453411341d980ee10e43a581d904b239ec30585d70bb2085493f8ee108022acc0098f191e0e44420ecc5bf00ee1d2c30585d70bb2076410ad1f31d41076603b874b0c1639ec93f8ee108721df42008f19156501de03b845900ee0eac3a580911ea614ec1a1800f1e620b2c22a88b080ef17fc2fe874b06e20ff41bf807707ca196411386fb1e0a0fac3be41cba3260b920e0c9e30a9906ae0d587f9038106ae56181c1148606ac4ba8275158a11cc32581cb143209443c18a768397290c0e0820700920bac0e582f11a61072e08a81ab12ea290c19981d90382012453281cb042a29dc19a818d06a633ca13acfdf038107660e08fdf157a07040d589751142228c562827504a23eb40ec8a7684eb06ac4ba8ac5148611cc12887f28383070413a8ac48383018c48c8a91009206ac4ba81f314860cb4173835d0f9e1dd42128aaf051a0a9c55e86c11ea207042178ac315721f4c3a48663022a179c0f742a780c624640d5897503e62a44521832d00920b9c1ae87cf103a10bc0d4427580c624640d5897503e62a44521832d00920b9c1ae82750f9d0a36031891900c2012213ac81d035625d41288b1484c712ac7eb41c189562ba20d5c0631232008c54881f9060e2b1439d82510356137428588210fa201247e88a42835706ac0118a9083571d1c02381ff00c62464183825104c606ac55e8aaf03063f1405a81c101020c7c7d041ab860e2b143a3804703fe018c48c8263157a3e1c0c18fc514ee070404080a703560c9459480c90229098e562835b00c624640fd8fe509c2205440b88210f7a21043e88edd148606b453b882318ce48d2128c063085e2462125c0471e2508d6383870f0be900e60238038843f24e44a5925111590876368847083db0e046d941e7808e3702093d04903cd040e4308263024e040c16441e7843e012c20d41e1870630747f641c380c615320d9c25f1ff505fe40183be824302d42e783fa80ab048417e4049938e01544e88063119e05fc4db81b313ae1adc024807b21d60cbc4cb40498366275c024893300e626ac03189c71c0a12c45c08996836701240e1417f8092008c4994055809224cc0c1805509ea151202ac04912660c1c4eb831f02fe01544db417f863e271c024893309d2018c46781fb066e26ac4cb86b90c7612c46b64055938e01244998063060e275c2748e0503e101264e38063119e07cc0bf807b009226ac275878b102e3afc9248996809305fc03d89c7132e18e408b8049139a12a403188cf03e606cc275878b1c42015440c8817136e0b7c3ff884113461224921843d087e275c4e881ed0dc505fe4cb817f138e01244e684a700c6233c0f089d70e720ccc1f4863b03ce2744755843d03db3ecc38783cf07ae102c4df41e182fe271c02489cd094e13ac28e821c82ff271c02489cd094e13ac4d58997022e05fc3fc89b68093018c46781f3138e13ac0f089d7132e07b4024807b03661e2c31c8e211032205c4db88471d7e1d3410385e313560ce4921836f13460b645d2404983da265c25c8663046a081c0244235938e13ac10ec9b7065a3c8a0f0c1e1132d07b625889c683c3271c09c81e100f6478421e84b103cf3a743fe8fa283c3271c31d8117066613ac03188cf03e62b5c3c582df1032268c3d9866f0561047e023811e83b30cd48d441c3860e24ca0d4c1f509c641ca0cbc91b12020bb4464417f9e7e3b041c441478b9e1d0c20541218522130428041198a460a3412840919ea6003400590c301223b8432c81190d4e170c132854704a205e42fe85db155a2ada08cd0c30122119429d8ee11eba19640bf84390756473c42985570232048445885c3021248f41df90590751048604881190a76473c79782348233214c2aa83ab1ea6003486184650a7617fc301826505960944188813d076102460bf85dd03c204642ff860307563d4c29d88532186003c79882cb0aaa09948f38091116104660f081210232214a090c5c30d663f6c0f091cf032e46240a3812103c23cc429c8ab6828f051c0f081a78ab2214a0a3d1890b861acc7ed81e1028e10dc25d41979ea64294213417f9d92473c3a585c11ea614ec42990c3001a003c79782cb1e62155413286c31fce0a6c13a8c4282f31a443654149808e0daa0a3c5c3248d04ce2e890fe824b22d427189168203040402381268247079c00584968093178417b804882170a9c5b741078aa2253413540c7808e2e82062cd8907423252045c43d23c101f602e90dd00ba43c45544079a1aa162a034c49d011501562568fc11e52168a029c79f0005013e23c850080473bec183805302c207fc1a08c6f17620bc4027804719f648b48a7864b00c6)))) (q (q (ReplayFast.packedGroup 6 0x3ba210fc04703fe114c17a91cf06ce14ec61b41d186a20aec15e81d082a310b40a841e18866127c93d41d585ae10c451941b397b60754644419d88663d948bf4151885e0542022c259036642340ce85c30b0a09640e185b90b8a171c3aa81e1083e0fb402280511faa432462c84110ac60b32022c19d0b86161402284a504b211a20f0d08d0b863b842cf419d8b864234770859f03c2170c0e182570462096412f8ee1212a0984022908d094a0fc40ce914f043e2a0426d83291fa9078612c825f06da425413085c30b8e011425280bd00920efc1f8819d229e0b4449584510435077e0168fd4808b00b4770917b0a6a170c12c8adb057e070c0f081df094601147b5418588363252035c2110c8e0614006806a887313741b583fa8173196405c44378b8600542fd421584ca08547f342218b863a242ea8220884b170c00a8e0e863b10bc10540ff931a266c4c98a35131d00660238b2d003203fc18e4215801a3d4a076c5cb1d29019e32186450df2019c10a80ed078238f220dc72b077d018e0318afa809b018c026421f80c6087a0e0c0630381078603181e0832f018c0cb440b80c6160a092c06302490ff60318912808b018c022408d80c602321eec06307b9052e031814a826b018c09a421780c6085a05bc063016d0256031809487f7018c61143f780c62f7a1d9c0631b8d0ec60318c9c8753018c5c343a780c6418a1cec0630b550e660318e1a872b018c5af439380c6498202fc06300bd0dbe03190de8673018c851431780c6243a187c06310d10bce031886685d3018c47242e180c6237a16ec06311d90b5e03188e085a3018c45442c980c62312157c06311f10a6e03188d4852f018c46c429580c623fa148c063121909ce03188b4848f018c479422980c62402105c063120d075e03188e2839f018c47441b180c622b20b5c0631245057603188b282a3018c45b414d80c6242209fc0631215043e03188e68207018c48f406f80c62412033d1930145010e3a791b8805b043c0b084a5020600b4272806302d6010c09e815100923fec12987f900de09cc1588228808719642728003005a084428d900900ce010c087815d00c6091c8468659029a058427281cf036204fc42e8ddf04760ecc228836e839f3b8403182470cb220fa0d8c02d0422146c7709009021e040c03180510592392c16e41518cb2118a087c0630cb23b84087414584b2001440082d682073b8432c815702a2011c0a2802d02060f82080c037020101de03b82d0833f0b9c174807a825f04bc1f980150cb504be2e1825d025e430c2fd4167a3ee445200fc5c30bd6366c336833916f22ddc5d5801f0941056e09b80290495042e05681cf20a5025e6a886d91aa5024e6c38d890dae3602018c09700c600cc0188e5880db082c03640898926423c2658398809f000c024402f886a196a014c1ff008e10e40b5802f0052013c14840298302483c014805e809f011c0ff813702ce10e40b5802f0112013c2e1859d0922279c25d84e724cd02260ff874f00e6015414d81371b8900be027802f0872170c183874f02d63c640ff80ab061e0dac32c91c9011240548e992050805022632c83a0805f013c017813d00a202ac74684bb023d013e01781ff008e013c044813d00a204dc74683168113011c0ff8439026a483c027816b052e473c027843902d607fc02385c310ca0a4409b859d02ce182421a83930975013e21c816b0e9e1964039804f214e067a027c04f087219641ce85e10e9e4724770804719ee1da401684e50111013e21c81ff0cb21d3c0398047021500be0ff804708720b84049802f09f213d40ad804f0e9e1964039810ba01205ac085819fa3de0a6a027c14d087205ac0ff80470c960abc085862b05e60a5402785210c4a06c2085c10b005a0e520adc4390bb610d429f402f8b8610e40cf815b0bb64574014802f0809056e21c8f191dc2056a0cfc4391e323b8421a815b8b8602ac1b58f3881270b84252804702b6024c7708ac706d1024e17084a506d213d40ad8047087205ac7708be7012611720adc04700ae0b84252817d03fe02ac907813d029a10e40b585c309b640541b490a70c961d3c25c91bb0baa47240ad899103ae137427a819e86d310e492e86d5027a28b2170c4391e32011c016877a833f0b8436a836911e2240c47f819f11b10b861b483a705c223c4481819f11fd0b8679182e111de23da1d3c8d705c223621b4c1fb0a0e206c72a8eaf01ae02cc1b441038206442a1d0c5c317e10e762cb85c3233a480c21a92010ef10e560d7805e82b72b1c825815a8723112426d811b201202e21c7c05d010e2f1a1c4c4f506d50dde0fa832306c507a635c81e886df3b8469a42b9816620a477c87ab05721542167c047059d0dae0238fc4868b107c83743399866387c1dd9226866f3dec7638f9c82ff018c0bf43198df60e94381431183fe0cfc23042fd92d228cc5378a5d0f0e2a7a17bc2530bdd0bb617291cf0122214c29d82530abd0b9612c854085bf3b843be42cb87e63e12157c2af18350b260b5851282db0cf40b642b7860e25aa158c5730aee01ea153ce3d1de609a208cd1a5164901ae08c90ef052d0026035800904810a7e2338ee51da10a3663a82ab053e320a13ac2451821033e65980cf1a3e0ab464f42298092260c8df88be83a307443d4826c842b) (q (ReplayFast.packedGroup 6 0x191479781ab012a13743fc85e5022a0e0c18382291b6e2a0c3bb846710b20f3c1c585e107b502563fc86430c8a179479781ab022a0e0c2e4814f073a07c404a8777106a426c54183af10b1053e32186451e5e06ac2f28115070605143fc8307063e053c139886b10da258c4b781f902821d14215815f898e142a0a7c31f0ff2190c32285e51e5e06ac08a8383028a0c1c19688911bfe224c1148a830856053a0a2c1030ff2190c32283070e92251c5168145063e0c8c510816b008a1c0426e815e82d713fc0f784bf049a461a0afc87f10fa0ba41c185e51e5e28ec08a81ab029f131c7c141458ff228b4183894703ea0ba408186430c8a1d243688045008606ac1ca8b1d1f02137427187cf0f8e1f343808a410fea3b0c41b814503de072c2e485e5147243fc93c811508ce14a493b8eda828b198c1ec91868087190c3228f2f04a2010a081c7f9020628b418389470d86288419186c114820ba42718b1d017a06aa081c6c30ff20c1c08181411bfd04d6547876b12c5040e3fc830709a2040c3de87c70f82207436080bd03563dd41148db71da1040e3fc86c10d861ad4183812b026a040a095cdff14d62a3c0958e79099a296209ac35b060e1bac26886c10dd21b0c37686b505b2112417a80bd03561d0c88087cf0f8e20743de8135128e0e548ee8a40826b0d6c268813502830c841968958826b1d0c69e81250a1617b46f541258e8604942198135025603e209ac95923ba29d2095c3271d8a25ca081c12b229a1834779841f094a040a095c487035612942168103a1ae20843e883070e8e43e436a80eb05ce061a07fc1b119820b82075c94706ee2882021c5c30085037e19581e8819f0d1c06340bd8b860dc2054c5c31cfd027e2e18f548127170c303406b84b217a2031c5c322a1017e28d812a80ab12dc0a040278b86009a029c74f084d00be00381c3060e011c2c28df300e61a8c32c85530a763e741d1401b8036017c770802d008e3ba402a401b80a60c1c02f8047003e0654001849108fe0f8420f802f0035014e16c82f51dc2014a02fc3071dc2001c6f9801f0006017c0318161029e0b64023911718f2107c93191b30036029439681ac80c70b6417a8ee10d4e014e00f805318f1017e0318ee10d4e027c03186a50d4e001c770807320d205840a782d901b613d402f406380c6001c6f981610a3d00be00382d903fe011c017406383fe011c00383f3241e13d41f580db0eaa41a40b0814f05b237cc02fc04718f2104c2088495036a392c0d68cc2805f387418f8f4f038a01f426e8fa5096e017c2828079103215cc04380a9108e0fdc3888bb280370be400f800705b23874017840b0156018c0758acd155205ac687909d00c23fcc50585c900362bfa031c40b03fe018c6dd8aa5029a13dc030899913ee2a2468380c904262b8c11c81830f3214ac5504063881601740ff80471d521b541a587cf0f8e129426e84e10eea1ef40ca81bf06d6015c0b781811592040c45387d314a229ec158909d0f02106418183050b9a16a414287a2805f007c00382d9008a15e47d28d3d00be00bc0dd864b0125017e553837b027d00be25b8fa51c3a00bc7eb81fb1032433c1c7402f85ae10e47c7401f800e0b6400f807b017a01240438fa503f60b2200fc307000e02f416c801f094a011c856802d235d007e0398db1212e0ffc5c08bf6800f007c27c813d000e0b6426e802f005a13d402f8435077e0c7c023833b032a12940358063085e0e62035c3d1085e04fa031c3d10766079c145842f1f36053442b8579108e12d202fc2d9027a007c26e802f09f213d4003831f00d60efc02f801f09ea13e4016802f000e011c09e83ab239e17f43018005032a12ec337833b0a29017e00f800705b204f426e802f09f213d418f806b077e0fac325802d01c63f54335800312a900be00f8007035e01140ff802f0cb2143c02f85d502e60ce2017c01f1dc2001c0d78047005e1a9c02acf9d062219a2017c04521da007c00381af03fe0bd4023813d008a17541a9874f05b247240178f9d094a12e40018d12805f1d3c00f91c9000e3b840d781b505460cfc55f8e3c800f011c16c81ff005e1d3c1838ee100aa010491e818304ae00b477484b92392001c63c4055803e00bc770874f008a07fc0238055026a19640c4923d0306181202ac3bf005e0bd403981ff0e9e015400f8ee1060e1374023813d05b205cc204821700c613d4197831717f21adc1af862d076a033a017c01f05b200bc06f809107d631e2035c40907fa085c18b8dd300c500be00f8145005a011c91e801f008a3ba425d849301222db400f84f903fe011c7a78005247a3ba404884a5078604dc325804501fe00bc163831304761484291851b1c9a01aa07fc01f09f2192c023813d05b201741b480ff0af20244539414587e6037e048865a805f037c69c80ce803f011c8a78047015606dc0af804703fe02ac0df836b036e087c110801f0492148c017814483cf10bc1644145808a48148b6401f84a6051411080e905ea011c0f3816103fe02ac0df836b068e087c0228ee108064814821801e828b088402380ab036e087c2ed90c705ea011c055845318760512110c1e70156087c002874f0d3e12e48e481ff008e06dc1b5829d08d6088479241e7815600b40f3421f808e07fc05581bf043e001412bc6590d4e) (ReplayFast.packedGroup 6 0x11c1df8029086a05a451584a500d1022e0468a330716022a046c943146628dc046809585ae1d0c1fb84f7131d02364ee8a3305ae10cc0e081c9091e2872045c74305ae10cc1fb887910f61b44004805d096e11042b9850d0b96173433e881910361f8441b83c50be214cc74a862f145901a6033854b05ad018e2ee82451f3200b467a826515ce048c176806305ed019e16b873f0e7201740048a36808700ac3a48c44801301a417a804304b20c1c04a842f001224ac4a8806100ce028c4b485771cde048449d89610192179c13c879f024e02346db808a81470c1c0158749002a472405d89610e162592045c951128600ac3a486fb06321b0c68c827f12ad019e12c809a80131d240348259005649fc04a842f060e134403482f500860b6401d802b0012267c4c789b509c6019c4d980bb23c2159400a843d00923f0c38791d480cf138c255850710321edc19e9071134d002604a842f060e134403482f5008600ec0158061001228c452d806709ba1bbc04588250176497c3298a970e1612ac54285071032206c40287b71caa217c16280d7071627cc137810a8117159400a822b153e172484d40679462096416c802b0e923c9c37d882f0d521ad436183e50aca29b454f832703b204843df89f3150a1e54051400980c21d2404a842f060e134403482f50086096416c803b063e00ac27180a51e4e1bec41783190d521ad436183e50aca34640048a3300ce47540458d5e8013083c0bb84e30f0a021405e8a57111e297414182c1106a3e0c7b380d90162002205ec20f010a138c13f828114de0b043f387431ece16247df40a5807601a418384d1012a138c17a86ef01a20cf405e80150456172484d80a4817b01a4021809502ee00ec18f830709a210bc03084e30f0a0344770825900561b446cd80bd05821f9c84d87431cc20412068c09500d2010c2bb80bd860e134417a803b067a1094052c2fd0355028e1028238813b1c4484e409580d200ec18f804304b200ac04a80150486209420f8cc91e4d025618384d105b200ec18f835d0f8e1ef43e7881d05ea09640158749012a06ac216834b09ba1bec35a86c30d8204944a381a914810256015809d012a3b840aa828e813b00ac06d80951dc2055401d802b08ee19a48bd86ef082208aa04acee11921010e034803b063e129435380a502c205647708043012a028c04e811700c9029603486a70d260b6425c8ee100761d2463c80a50dde0e7c2ed8268814b00ac05e8fee80d300ac05283a100d2010c01d831f094a028c7a0809c814b01a40518043094a00ec18f8015013a12947a0409d843606aa034c06900ae00ac3a486ad0d5e0054022922f0df630a493e83071dc205a47b58861013a0f0406880da80d300ac0228749245e1bec77084dd0d5a197c33286af24fa49fc2178457060e134400a803b063e01a40d59195163a20545478a2d14b21ef419e8ec514d501a6015802d00d1028e18384d1012a011401d842f01460cf4052809b1b6d029653584a50a0e20543de809b151e1aec09540a380860c1c2688095094a011401584eb0a0e205c75f85e302da00ec18f802b0e9229ac2c3927f14d9026e0158b9280870c1c2688045007600ac3a4833d008605744ab842f0972258c4b287e524fe259a021c307094a011401d831f005643e4791841f09ba20bc0218150812b129401d8343060e134419e8045063e00ac3a486d1012a019c8c184dd1e460ecc2838815101649fc25c90c080cf134435a86c100ce138c0bb81ed1e4621ec16b88790766287403085070dc2036440a88171036020c04287bd10163afc72a8485098a068406b8eaf01e6164c1e980b11025025618f831b21ee06c2033c10f21ee28c2021c37f23c900ee01d84a5060e00ac3a4804524d62da438180a30d8602f426e8ee1097246a4021886108fa056467b8b6302a63e542d381ec808746a426886b50a7a06ac3a18509102a20843de87d1008603ac5164043a3522a0409582d9220100ee015804516d21b0c35e8d790d7e09dc022853b21860c5410a8337099d00ae3228211005a00dc015868b0d1a05a2015c02b03961bdc019803b0086019c06d840480570114033803b006e00ac00786430e921c04360845d0149019e321864500ce3cbc1c181c280cf1bac184835502660c1c7708861005a1bac3a481ef0cc61984113830906aa1bd403382a68057191418387490ff2040c0a2809500561be404d812902d637fa04dc02b0df2040c3a4809503de0c241138355060e04cc33188611dc2026c455402b8c8a040c3a4809503de1fe418480450cc61984113835509fe051432183070e020c7c0a081330222116c430802b023236dc16d80f8823313440a78229026a046475f8817085e141a0a7c2db048e298c4a98b1d03b60d140d5411989562a32015c4d7023200ac7714141860e050443081030e9202541aa81ef0cc60c24113809b204a36b20a0c103012a0d541848133805a05a2094c16b028102563228643070601140818749012a1374380831f0ff2179479781ab022a17243938145060e18b436884d1073a1d0c0a7812906c604cc0c582730f9e1f1c29480b31ffe1dd476180d70a5e09aa094c31f21f212942718f811d3e2cac3e787c70aca14a43fa8ec30252061c1488fd324ee31b20c3c2d91f021f2c3d980b31ffe066c159414f8c86))) (q (q (ReplayFast.packedGroup 6 0xa401680e280533b8429d8659000a452412d4027800a161200cc00501b5005e4ae805c802b00140e140138a623a3c40f400d801a00cc803400f8aae19a2006c25d04c2003c0098703006619040064013801e0984019825d0c82004c050800d87e60032009c005001e06ac3a180ab04aa00cc12e8641010225e41f381f30866004c0f080d50ad6129472a81eb0f9a02648428e4f14f2475c54a820706e6328c072816480270f9c05980b5022a08c4558400f8c82064c320825d04aa02ac009800f04c2001c01983f909f60fcc72583bf099600147258c911a962ee47068ffb23fa3d4c10882a3018a145c2f68bc1009d004e002826104ba02ac12a86410e063f7c06e83f31a96324472583bf094a189c4ad843302960dbc07f400d877e00140d58f53001a0e4a007c6271c960fe4235400d800e107c2f68e3b20be0612003c007005a302a003c00d000a015c003838500420ee41da83bb221a35f41df8d8709b60e6c6c58d750a6611bc1c387d501de01ac18a8d2f19da0a240808d1c800f001c007806b1b0d003e770802d01c1001e0038d7d005a177a006cee11aa1001e7708005192e34bc01680e11b0e136c6c582ab221a12646a8853b062a0df480d857f01ea34747518d74800b009c00281a7000e001416c865b086a19ac2404007827a009c22c802d000e001461d8292800f001c0138459013d001e006802d0026001400385c30e2a1c643a58349001e09147cc80630096030401b8018801f00b40074013804e01540dc8f20801f001461d80271dc211647ea4005800a00b416f4005827a003c0138005005e04dc006801506922f540098ee1005a14b2009c0270c0608b4429400f804e001416c800d005a3b841298cf50cb6000c20f84351faa44248bd80cd01d2124c09e815917ee392c00b864a801b009c006809108b100360168ee11faa003c01b800b001a00d432d84351dc200b4013866b05aa0e5c16c8d5d0026003c005865b086a170c0f24013883e1d4c032800301c6330c88482ad212d003e00680350cb610d4770802d000e170c10885170a36003c3a98029019a19ac16a90810286014c0018109014a0a8c2288cd2801f027c108851b0a2e00d432d84351dc2003c0098029009a0b5407480950546001c2e1810880533b840ef400f8422145c80380350cb6107c21a8ee1005a088c1cb877d1c7a04ec5348b5505b20bc40ac8599005100361de874b0cb610d4770802d004e001c2a19007001600340078b7301520d5c2798e3d038e059a01ac027000a00d420f84590cb500d6013800508b2009c00291c700a20efc21a802d1dc21df43358c12804f04f43a78027006a024a014c6d50051015601680a6806b009c2ee8ee1005a00d40618002806b009c01a854323de0b6492f84a5005a3b8432d841f02e6170c2f580b7212e00243fb80e31b621b5c31d8bbe806b00b477080270422002c2a440278cb2009c2fe80350d4e0106770828e804f009c77080550cb201043be405582f208ac1f282e500aa001c2e1821480ab006c1a440278cb21a9c16f8ee10af61a3c353837f0d9615f415a91a500aa2d340d28077000e196411b802709f601c405240558af615f415a91a50d1e1a9c1bf874f000e170c21085a10806415c0ad84fa80831d3c08d8391019500c605880d6800f00b48618031027a0b640978055094a196c02083ef000e0fcc21a80a304ba2fe469e8b55184e0eec3358cf11945028e1f9841f08a238344fe83a9014615e436a80610d0e3152003c0070061015632d83ef22f500c601880410cb600c4020874f199a00d62ee80b8806302f401a877d1876444432080bd02d200d43be80d10062136c61d813d025e02041f99139221e301c08a819712ee02cc02a40d1817a00d43be80c398763f5201ac03505a502f63208ae704aa08da05dcd4507762ffa053c007014a029c16740a5800e092a051c3e3059502568858b6b22f5023610786190ebd022e74681430cde022c186862924ce13c420a408b9d1a050c33781ef04e2157418590e280cf02cc0ba8171020d00460088943145a022c51b84ef005228cc39b82d703e6019c2e7842b016a12c4567819d075e1f9a045ca2d0022250c033802914660b5c004805d0ae63d22034c33b2355019e01481d51456019c0148a3305ae002451b80111286022c04a8b1513ba20547c5870510160f741e78f931461019e515806700520044034808b1f1501a616b8011128607cc033805d005228cc220870f0022250c06485e7005228cc39e808b07ba107451883cf1f7d019e02e802914660b5c4ee85d10022250c0f98440805300a451b82d707ee00444a183b3077e2c5440d8e55086a28ac7578061131d00a616b8307128607cc3a583b300ce002400a8437077e017404f85c90bb612dc4ee8a2b0a9602cc516805709d62b3c1c58fd507d62a6a008c0290022015c04640298036011c0ff84a51b2a2bca008c0291466006c03383b3008e0fdc16b850d033a206440d80ad0166201472a89dd01a60204034811f03a6030c00884f5067e283c5188a2d1d1628ba034c02907660b5c03383f70a1a01a45158a33033a02cc4ee85e7102a202c056808d06b206040c1898f1f620e2c20e83cf081a0c1c570408d8036019c1d9804703fe0fdc0b48163094a04e4053850d1e420b3c40a807309ba1132014c01b0766) (ReplayFast.packedGroup 6 0xcc768881b106e02d44cd8039008628fa01cc033143228a476888151016166c1e78f7307ae293a01ac023143200cc76888151016206c01a8941007225142cd83cf07ae3dcc4a44039924a20dc05a8042806b28640198ed1103620dc40a880b04ce005c05a8035131a00e450f804386c24a0201cc59b079e0f5c7c98a22806b3b4440b88411d7e20543de81fb0e86068c3728f3d0f862c6404280f3023a090200bc0170086004401c80b5069607c416c831f005a031a00bc0350086004401c803303622c7418f8063127202d40fe919510421f448a28071008a005a038cdf51249010e03180350066008c0d8893903f628644a087f91fbe01744a7904d0d72390c18f8ffb05b20bc45e14039806a137427484df0072024c04140398962137c2748063006a00cc0228011007206c449c894f1292086c40686c1063e010c5688df5070100e60198011008a0c1c16e8c530156086c18f8039079e0f5c0a38a3e80c700d403184dd09be01c40488093a1a21b041838948812301c403184e9006a020e4a7820318a501c603184e9006a00cc05a801100e212c405981fd0ba2435c0ce90990a4e078440a801d0a523b0c1618eda80e3020c0d84063806600d405a8063002207f41a581f100ce06c400881fd00661744038807988820172038c31f002200ec16e832500e60b82033d195102a3b0c40e85d1069e427c3a1889f106a3f6476d8551003a1e8417f8301037a031433982ef0f760862031c03500c6008c0d8406380661d0c05a81fb1da23f640118924806b13ac01a805d00c61fe40fb8033016a46540c8801103e2144418f803b0752223444584c712bd018e0fb8033016a13ac8ca88210fa2018c0338071002201e458b82dc80f3004401a805d006613ac0c88045163a0c7c00bc04b002d01c601a928080cf00d402e8067006a017401d831f03ee00cc05a84eb232a20843e88f790021018e01a805d03ee00cc05a84eb232a20843e8806300ce00ec008831f1ef1018e4f28033053600d402e80599f6a0372018c0590061012e122800c806b00d416c81f7006602d42759195103620dc025862301ee105c1b08011053603840eb404b806602d427580710966012c031856d0c6e19f2038c5670b9a4282025c1f7006602d42759195006a012c438886f102e21040c880df0142263419a8a19098e260a031c1f7006602d42759195006a012c438886f096619c403180a70cf9018e275862f0cee0b0407690a080970b6425988210fa2206c41b8033016a47042ba83ad0b2a004433e85cd0b9618cc317863700963a548cc888a809746644464035806607dc0434033816a01e400880330686038c025403381ca0174024806300f200440198071016612ba019c023012600d40198a191fbe02447d6804a81cb01e48d4801081c700d40198335068202447d6809280f301e402e80e310421f448e0804881c7017425b90d680f30d6c031807903e2038c004804a81c713a4002407986b60c7c01d804b066201e40398092807313d40c181c509aa00e420140e18462094c7fd40dd8ff2004206dcf370021032e18f803a81070c1c16e4067868600ea006c00d04c900fe0a68053097a10cc0658aa901aa25ac276803f04ce019c53887c3047a1eb414f8efc80cf00fc54980cb155203544b582750022045c086821c807f032c554814d00a610cc06a896b162a206c41b88171d7e205476184ed0e86102c44e889b13ee17440598835113e09ac800801d0106163c01f82fb02be041c18f88eb002100fe02989f70ba2032c554814d086603544b58b15102a3b0c27688351136227444f801d0106206c41b8743200202cc135858f00ce16a4136803f1526221c3de8a71175208fc1a640d589ea0346055836a81970adc0a6805308661d0c00880cb02de06347808a93019b045c6d340cb80a6053426c84d3079e2a2414f84eb152503162e880b306a2074415c40c38ba213b484d40bf8aea11b200bc671007638348d4801680db1904202404197f6003c67183df00da3512007c51f00823b847ae84db001e02fa050c98f0142144449240c185620122002c005035501260028048817f00140bf4079800a01e205ec005063902e600283dc811f001404740b7800a36ea05ac0050ab502a60028f32814f001484340a5800a0afa051c0051ff9028600283a6813f001470e4099800a2a6204ac0050ea9024e002894a812300145124077800a27d2038c00513c101ae0028a8680cb00141054063800a073a02ac00512d1014e0028aa4809f0014537404d800a2a7a025c00514a500f60028898806b00144404033800a220a017c005154d00a6770800f805200bc32c8033001e0a32019c02f0cb200a40078a81006600d40d982ab221d00d6002825304ba0c5429d8d59039212642bf83a5056a02fc01a8045080100d6002841101b500ce017865902d2003e002853b1be6003c2c0402f800a00a40168065222e0aac1568bd7198609640038d9b04ba13241fa802f04a6048c0198bfb1a06353c671803f041a00d43b2882b10aa22bc0e1840707be001c68280bb0226066201ac54f0f1e078c10c803d1a9100ce1fa82ab17ae09641ba8e870faa1f743b68033181233ac684803f204e044c42140339d0e1f541ba8007077636e45f4820d1b1e163c2a78630805f00a403282a521260edc12740299dc2)) (q (ReplayFast.packedGroup 6 0x12c02740258d6e027c00084d100461a1c2848817108200d400084d1013e005c00c80230d0e142401f881510161f14009843d23c202647c9881b106e3954546844700c222440188eaf07aa02140cc8fb8800300640c88023002e000405483fb173a45fc2bb80611032206c0ce87e11caa20dc05783cd009e16dc7dc400180320644011809f002e141440c881b0fc2201472a883700020134551806f112a225c2bb804303f601844cc8031009e2d140ce8fb1079a1c442e680af004a039c7f48f0f0eca04b41c640018032004c00081fb0079000604f80190a0a206c72a81910026005c000804f007b00f409f404f80c2034a000c09f0a0a206c72a8815101620643f080170002019401780610d6e3abc06b806b015a073405980af2396130c03b83cf0bce10741c583cb078e15c41b280e708de1b7a000c09f0a0a206c41b88151016005c2bb8fb9168a173c025830f05e604fc00080430eca1f7c626907b0906110c114404b8aee2d142e585cf0a0a206c41b823510321f84030819d079a073405791cb1fd23a0482340438ade16a42f84023802e008c030803f8032027c009801700ca04fc2bb803d09a205742868b45102e1c3c420800d0dc608a201ec073055e00345c082288073027c017813f13f245fc2198930804700f404f803f0a9607ec01c80170032143440d8e5501ae02b4021805512c23ec42f380228087006401f809f03f6143440d8e5501a602041c4403d807e07ec01c809f002e010c00c80150a1a2c3c40d87211caa035c05680b301e200f403b404380aa24ec059819c807f00e406a815c8073027c00b819103ee00e4032813f07623a7440d8837003215dc3f182011f860e2c14b85cf01723e2414a40398032027c2a581f7002e143440d8e5501ae02cc01c802f151627e41eb8705007b0e2c2bb87e2807307dc04f850d1036395406b80b3015a005c40c87e10a9600e401e83bf0aee0f1c03b838b017100f600b83750aee00f47d6806b00ee3edc027403989da027c0fb850d1036395406b80b3015a152c01987e300470e2c01140358dc60032019c5c9213601ac2f38076804703c400a4019885a02f2009c019002610cc05e4013802600640068017016e07ec17584b7010e3bac40c90390009004e05b8019001a005c0fd80530e86266403084f713ee2a242f380c90026006c0ff8047007e2a842178027015605f49078095155201f45388a511fca138469e80d902f6472c683823d079e249c045827a80272a2401f8aa100a61d0c21781fb113625ac68091dd1ece0f547e182c11032205c05880850e1e172c3f08ebf23aa3efc1e78199083a23ac222838b0666004c1e44019829a01940138017001a0bac00c814d001a0bac032801b008e05f409f864b017d00662688086802f005c33882c90092009c05b8431003226ec02284b7237e3bac4c28819102a211c3de802313660c1c4958033187a158438682d900a23a3413e80351a7a121419e89a6806b0c7c02583808067003400b86391361008e02480170ce202dc00c89bb059210c40fd8b8d05b200b4067892b001a012400b8671016e12dc16491bf130a108c4d785e7019210c47758819108e3cac0fd8b8d0916205c75f82a905561dac13c89b5144e04c200cc049002e19c405b84b7059219f431a800c802f01ec16480091376005c4d984ab003224ac024874304c620643ff8423135e26c41f489b5001a0b2402491f11f46269c21e91ac80330b2400489bb009210cc039800d134e2e044d84017802e12c44d8401785920124011807b23c210f425c81390592005c00480571376052449580191361008e3ff881922fd005e164807b001226ec024843303f6005c2f0838b136212c43f888190fc2008c1e34017859201ec00489bb00921d0c4d984ab04c6108c0ce8819102a26bc0e680b3100a202c4c280170716289c8c280fc80470e1416480091376012421981fb008a17848f0838b087a0a1c21489af136a26c425884e90fe20f5440c83d701021ffc20184f5125600667d1800c802f1c147c580b9079e3e444da4011881e0062006c01705d20034011801103f6005c0198743016a045401a8a471f6a49d44a39163228a0c7c0d6806709ba314c8a7810100d100d6019800d002e04542e881fb00f2008c0088017006600ec183831f128e010c58e40238066008c2e881fb0ff201e2011c00d00463f7c4f24023806600d4011803901861fe41584039806600d40fd874309ee249201ac00d002e0452006c035001a008c26e8017128e138c2768a41148e1b048684035802200e400684dd002e010c4a383070069010e00b8033008a3ed42718a470136290201cc0330022005c05a805d132615d48e08df5163e1a1201ac0d118a500360228033001a004458e831f006a012c00b81ac801b00340198ed1103620dc00b80b513261fe402e836114720bc40704035802e264c7ef8017006602d40088cdb163a032c6fa400d801a00d450d8fdf001a00cc76888210fa200d450d8307127e01140088b1d23ae0c7c0258a0c806b00cc768800d0066262c41087d1103620dc40a880b016a00d402e8361238228440088d07124e008c1e783d7127e3e4c50a4035806600d402c893e806b01cc01180db1419003601980b5006a004458e834b063e0b8c02e803b063e005c022800d048a06b201ac0351fbe) (ReplayFast.packedGroup 5 0xe004c013802d1eb6401c00580050006005c0098027000a000c10980071eb6004464a800d00020024696823302461e5c68d87cd05423de2002c013000e00147ef864a800b004c013802d001a0124007841f00f60044003862d000200240028d2d03ea07e400f82d08023001c803800b1eb600b400980270022000c00a80179fbe44f46ae8224802b005400982d91dc200b4013800f2212107c04740158026009c0088003000e401c00580152332017c76f4015801a3b840168013004e00245eb401180260302003c013004e00b400880070895004e00980151dc2029405184db0a6e14942ab86590cd10056009802b005a150c770821122f6002c34b85490531004e008800700ea004400380371ea61aba008c029001900260cf8000800f055c7ae80091dc23f540038641008a0042004c007008a3b840364007805a003c0808641005a01140038f5d07d60fd47ea801508260f7c2038089001230246a78d1b1ae6358c010820f01f641fc02d819880133d7401683eb1faa00542098089080e0f7c32083f5020201140038c73017600241bc858d20f60d941dd87610ad2300c0468bf480130054203804518e60404320802d000e35145fd8c651a2e002483d8e61003a1fb43f486d10eda1fec819819109f612f40098d490d06077404b8d32802700b430c80fb008211ec227400997f60ebc6a14005813a063a000c01700021294004809f003207ec00280250026258c25589990036011c0ff8a8d1506074c03f822e8027006400980010012008c002843303f6009454a8fe5102a202c3e2843d005e4784546402f89560002011c0010046001625880048047008c01280d5151d0096258800080470024000802309622a52011c0190012027c0008013002e12c4011881b106e395440c87e103f610cc7ec8963022a13b42558061009e15dc4cc8fb9151a035c01985e1015a0e2c1e48b0d0faa39b412087c31f3229aa011c4331da22c5427489628033000425882288013004c01d83070012057419e800d055e05d400c80650e8600ec18f80cd04510026004801280030064000801300760c1c268802300ca0574732833d102e00341578ebf249208a2011c0130012000601f8019013e000426880230d0e142440a87ef0026005c012802f12da00e45518a9500622a748f085e10c560e2c67b88590f3e341c5454031903620dc40a880b041215dc11a40258002008c04f84d10d0e142440d8017003220dc40b8841004a01344b38a8f0aee08d401a4025807e006404f800100461a1c00b802509a2142402a881b1caa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25230 : (runProg 6 (evenMask 217) (s25230,get4 s25230 0) p25230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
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
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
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
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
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
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h48 h76 h82 h84 h86 h88 h90 h100 h102 h106 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s25230 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),(R Z5488 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1973 102),(R (R Z6799 u24 24) u88 88),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2899,Z7754,Z2899,Z2899⟩⟩,⟨⟨Z247,(R Z4409 u90 90),Z247,Z247⟩,⟨Z1238,Z5707,Z1238,Z1238⟩,⟨Z2153,Z7067,Z2153,Z2153⟩,Z3094⟩,⟨⟨(R u65 Z440 65),(R Z4852 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1456,Z6128,Z1456,Z1456⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7399 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3227⟩,⟨⟨(R u79 Z647 79),Z5192,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6476,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z7561 u24 24) u88 88),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z5525 u90 90) u106 106),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u48 (R u36 Z2035 36) 48),Z6830,(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,⟨(R u113 Z2947 113),Z7794,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4661 u106 106),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1294,Z5745,Z1294,Z1294⟩,⟨Z2240,Z7100,Z2240,Z2240⟩,Z3114⟩,⟨⟨(R Z485 u12 12),Z4902,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1501,Z6292,Z1501,Z1501⟩,⟨(R u113 Z2531 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3254 127)⟩,⟨⟨Z694,(R (R Z5240 u84 84) u106 106),Z694,Z694⟩,⟨(R u36 Z1821 36),Z6580,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2744 113),Z7629,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1046 u22 22),(R (R Z5567 u90 90) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2087,Z6853,Z2087,Z2087⟩,Z2990⟩,⟨⟨(R u79 Z340 79),(R Z4771 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1362,(R Z5846 u106 106),Z1362,Z1362⟩,⟨(R Z2316 u47 47),Z7132,(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u79 Z556 79),(R Z5103 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u86 Z1540 86),(R (R Z6362 u24 24) u88 88),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2575 113),(R (R Z7521 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u63 Z3271 63)⟩,⟨⟨Z720,(R Z5290 u84 84),Z720,Z720⟩,⟨(R u36 Z1837 36),Z6672,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u86 Z2794 86),Z7659,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3595⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3884,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z5625 u106 106),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2137,(R (R Z6947 u24 24) u88 88),Z2137,Z2137⟩,(R u127 Z3049 127)⟩,⟨⟨Z392,(R Z4815 u90 90),Z392,Z392⟩,⟨Z1399,Z5992,Z1399,Z1399⟩,⟨(R u48 Z2351 48),(R (R Z7309 u24 24) u88 88),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3199⟩,⟨⟨(R u76 Z611 76),Z5140,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1629,(R (R Z6394 u24 24) u88 88),Z1629,Z1629⟩,⟨(R u113 Z2635 113),(R (R Z7539 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3326⟩,⟨⟨(R u79 Z749 79),(R Z5428 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1953 102),Z6739,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u127 Z2847 127),Z7702,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z792 79),(R Z5493 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1978,(R (R Z6803 u24 24) u88 88),Z1978,Z1978⟩,⟨(R Z2908 u88 88),Z7759,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4416 u90 90),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1259,Z5730,Z1259,Z1259⟩,⟨Z2159,(R (R Z7085 u24 24) u88 88),Z2159,Z2159⟩,Z3099⟩,⟨⟨(R u65 Z449 65),Z4857,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1478,Z6144,Z1478,Z1478⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z7408 u24 24) u88 88),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z658 79),(R Z5220 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6516,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2701 49),(R (R Z7565 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z978,(R Z5531 u90 90),Z978,Z978⟩,⟨(R u48 Z2039 48),Z6836,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2956 113),Z7837,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4751 u84 84),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1301,Z5752,Z1301,Z1301⟩,⟨Z2245,Z7108,Z2245,Z2245⟩,Z3118⟩,⟨⟨Z512,(R Z5061 u84 84),Z512,Z512⟩,⟨Z1507,Z6312,Z1507,Z1507⟩,⟨(R u49 Z2542 49),(R (R Z7507 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3258 127)⟩,⟨⟨Z704,(R (R Z5251 u84 84) u106 106),Z704,Z704⟩,⟨(R u36 Z1825 36),Z6596,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2764,Z7640,Z2764,Z2764⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1053 86),(R Z5574 u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2102,Z6866,Z2102,Z2102⟩,(R Z3013 u90 90)⟩,⟨⟨(R u79 Z346 79),(R (R Z4777 u84 84) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1370,Z5866,Z1370,Z1370⟩,⟨Z2327,Z7142,Z2327,Z2327⟩,(R u127 Z3164 127)⟩,⟨⟨(R u76 Z595 76),(R Z5110 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1549 u90 90),(R (R Z6372 u24 24) u88 88),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2595 49),(R (R Z7525 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z728 15),(R (R Z5296 u84 84) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1841 36),Z6700,(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨Z2806,Z7682,Z2806,Z2806⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4007,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1142,Z5641,Z1142,Z1142⟩,⟨Z2141,(R (R Z6955 u24 24) u88 88),Z2141,Z2141⟩,(R u127 Z3057 127)⟩,⟨⟨(R Z402 u88 88),(R Z4823 u90 90),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1407,Z6008,Z1407,Z1407⟩,⟨(R u48 Z2360 48),(R (R Z7315 u24 24) u88 88),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3208⟩,⟨⟨(R u76 Z615 76),Z5145,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1645,Z6408,Z1645,Z1645⟩,⟨(R u36 Z2653 36),(R (R Z7548 u24 24) u88 88),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3376⟩,⟨⟨(R u79 Z753 79),(R Z5436 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1959 102),(R (R Z6765 u24 24) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2855,Z7727,Z2855,Z2855⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3746,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R Z5513 u90 90),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90)⟩,⟨Z2009,Z6818,Z2009,Z2009⟩,⟨Z2912,Z7766,Z2912,Z2912⟩⟩,⟨⟨(R u86 Z276 86),(R Z4525 u106 106),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5735 u106 106),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2214 u47 47),(R (R Z7090 u24 24) u88 88),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3106⟩,⟨⟨Z459,Z4880,Z459,Z459⟩,⟨Z1491,Z6168,Z1491,Z1491⟩,⟨(R u49 Z2514 49),Z7458,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3241 63)⟩,⟨⟨Z671,(R (R Z5227 u84 84) u90 90),Z671,Z671⟩,⟨Z1809,Z6544,Z1809,Z1809⟩,⟨(R u49 Z2717 49),Z7577,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3817,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z991 u18 18) u24 24),(R Z5537 u90 90),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u36 Z2049 36),Z6843,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2972,Z7846,Z2972,Z2972⟩⟩,⟨⟨(R u15 Z305 15),Z4756,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1313 u18 18),(R Z5822 u106 106),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R u48 (R u36 Z2253 36) 48),Z7117,(R u48 (R u36 Z2253 36) 48),(R u48 (R u36 Z2253 36) 48)⟩,Z3122⟩,⟨⟨(R Z536 u12 12),(R Z5068 u84 84),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1516,Z6336,Z1516,Z1516⟩,⟨(R u49 Z2547 49),(R (R Z7511 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3263 127)⟩,⟨⟨Z710,(R (R Z5261 u84 84) u106 106),Z710,Z710⟩,⟨(R u36 Z1829 36),Z6616,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7647,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1075 u81 81),(R Z5584 u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2122,Z6875,Z2122,Z2122⟩,(R (R Z3017 u90 90) u106 106)⟩,⟨⟨Z366,(R Z4782 u84 84),Z366,Z366⟩,⟨Z1389,Z5934,Z1389,Z1389⟩,⟨Z2340,Z7160,Z2340,Z2340⟩,Z3177⟩,⟨⟨(R u76 Z602 76),Z5116,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6380 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2609 49),(R (R Z7529 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,(R u127 Z3297 127)⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5304 u84 84),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1885,Z6718,Z1885,Z1885⟩,⟨(R u63 Z2815 63),Z7688,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4199 u84 84) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1174,Z5661,Z1174,Z1174⟩,⟨Z2145,Z6992,Z2145,Z2145⟩,Z3071⟩,⟨⟨Z406,Z4827,Z406,Z406⟩,⟨(R u76 Z1426 76),(R (R Z6046 u24 24) u88 88),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2373 u38 38),Z7343,(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3216⟩,⟨⟨(R u15 Z619 15),Z5167,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1656 u88 88),Z6428,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u36 Z2663 36),(R (R Z7553 u24 24) u88 88),(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3393⟩,⟨⟨Z758,(R Z5457 u106 106),Z758,Z758⟩,⟨(R u102 Z1964 102),Z6784,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R Z2882 u24 24),Z7735,(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3760,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z941,(R Z5519 u90 90),Z941,Z941⟩,⟨Z2027,Z6826,Z2027,Z2027⟩,⟨(R u49 Z2932 49),Z7779,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4541,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1287 u81 81),Z5740,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2224,(R (R Z7094 u24 24) u88 88),Z2224,Z2224⟩,Z3110⟩,⟨⟨(R Z481 u12 12),(R Z4886 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1496,Z6264,Z1496,Z1496⟩,⟨(R u113 Z2526 113),(R (R Z7497 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3250 127)⟩,⟨⟨Z688,(R (R Z5233 u84 84) u90 90),Z688,Z688⟩,⟨(R Z1815 u100 100),Z6564,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2732 113),Z7587,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3514⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z995 u24 24),(R (R Z5559 u90 90) u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u102 Z2072 102),Z6847,(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z2981⟩,⟨⟨(R u79 Z328 79),Z4766,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1349,(R Z5840 u106 106),Z1349,Z1349⟩,⟨(R u76 Z2278 76),Z7125,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5088 u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1530,(R (R Z6354 u24 24) u88 88),Z1530,Z1530⟩,⟨(R u113 Z2570 113),(R (R Z7517 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z716,(R Z5266 u84 84),Z716,Z716⟩,⟨(R u36 Z1833 36),Z6636,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z7651,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3578⟩⟩,⟨⟨⟨Z147,Z3878,Z147,Z147⟩,⟨(R u86 Z1111 86),(R Z5601 u106 106),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2131 u106 106),Z6881,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 Z3031 63)⟩,⟨⟨(R Z379 u24 24),Z4802,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1394,(R (R Z5974 u24 24) u88 88),Z1394,Z1394⟩,⟨Z2345,Z7169,Z2345,Z2345⟩,Z3195⟩,⟨⟨(R u76 Z607 76),(R Z5131 u106 106),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6388 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),(R (R Z7535 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3318⟩,⟨⟨(R u79 Z745 79),(R Z5312 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1905 102),Z6730,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2837 127),Z7694,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4377 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1180 u88 88),(R Z5692 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2149,(R (R Z7054 u24 24) u88 88),Z2149,Z2149⟩,Z3087⟩,⟨⟨(R u1 Z424 1),Z4838,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6100,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u102 Z2394 102),Z7361,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3222⟩,⟨⟨(R u15 Z630 15),(R Z5177 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6456,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u36 Z2667 36),(R (R Z7557 u24 24) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3412⟩,⟨⟨(R u15 Z766 15),Z5463,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1968 102),(R (R Z6795 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2886,Z7739,Z2886,Z2886⟩,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z787 79),(R Z5489 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1975 102),(R (R Z6800 u24 24) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2902,Z7755,Z2902,Z2902⟩⟩,⟨⟨Z249,(R Z4411 u90 90),Z249,Z249⟩,⟨Z1241,(R Z5725 u106 106),Z1241,Z1241⟩,⟨Z2154,(R (R Z7082 u24 24) u88 88),Z2154,Z2154⟩,Z3095⟩,⟨⟨(R u65 Z441 65),Z4853,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1470,Z6132,Z1470,Z1470⟩,⟨(R u48 Z2465 48),(R (R Z7401 u24 24) u88 88),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3228⟩,⟨⟨(R u79 Z648 79),(R (R Z5208 u84 84) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6488,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z7562 u24 24) u88 88),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5527 u90 90),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u36 Z2036 36),Z6832,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2952 113),Z7795,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z4663 u106 106),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1295,Z5746,Z1295,Z1295⟩,⟨Z2241,Z7102,Z2241,Z2241⟩,Z3115⟩,⟨⟨(R u76 Z486 76),Z4903,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1503,(R (R Z6294 u24 24) u88 88),Z1503,Z1503⟩,⟨(R u113 Z2534 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3255 127)⟩,⟨⟨Z695,(R Z5244 u84 84),Z695,Z695⟩,⟨(R u36 Z1822 36),Z6584,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2745 113),Z7633,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1048 u22 22),(R (R Z5569 u90 90) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2089,Z6854,Z2089,Z2089⟩,Z2992⟩,⟨⟨(R u79 Z341 79),(R Z4772 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,(R Z5850 u106 106),Z1364,Z1364⟩,⟨(R Z2318 u47 47),Z7133,(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 Z557 79),(R Z5104 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u86 Z1541 86),(R (R Z6364 u24 24) u88 88),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7522 u24 24) u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z721,(R (R Z5292 u84 84) u106 106),Z721,Z721⟩,⟨(R u36 Z1838 36),Z6676,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z7674,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,Z3596⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3885,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u86 Z1122 86),(R Z5633 u106 106),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2138,(R (R Z6948 u24 24) u88 88),Z2138,Z2138⟩,(R u127 Z3050 127)⟩,⟨⟨Z397,(R Z4818 u90 90),Z397,Z397⟩,⟨Z1401,Z5996,Z1401,Z1401⟩,⟨(R u48 Z2352 48),(R (R Z7310 u24 24) u88 88),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3200⟩,⟨⟨(R u76 Z612 76),(R Z5141 u106 106),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1630 u24 24),(R (R Z6396 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2636 113),(R (R Z7543 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3328⟩,⟨⟨(R u79 Z750 79),(R Z5429 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1954 102),Z6742,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u127 Z2849 127),Z7717,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5508,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2001 u47 47),(R (R Z6804 u24 24) u88 88),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2909 u88 88),Z7760,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4417 u90 90),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1260,Z5731,Z1260,Z1260⟩,⟨Z2189,(R (R Z7086 u24 24) u88 88),Z2189,Z2189⟩,Z3100⟩,⟨⟨(R u65 Z450 65),Z4858,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1479,Z6148,Z1479,Z1479⟩,⟨(R u48 (R Z2478 u47 47) 48),Z7431,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z659 79),(R (R Z5222 u84 84) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1765,Z6532,Z1765,Z1765⟩,⟨(R u49 Z2705 49),(R (R Z7566 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z979,(R Z5534 u90 90),Z979,Z979⟩,⟨Z2040,Z6839,Z2040,Z2040⟩,⟨(R u113 Z2958 113),Z7839,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4753,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1304,(R Z5817 u106 106),Z1304,Z1304⟩,⟨(R u48 (R u36 Z2247 36) 48),Z7112,(R u48 (R u36 Z2247 36) 48),(R u48 (R u36 Z2247 36) 48)⟩,Z3119⟩,⟨⟨(R u15 Z524 15),(R Z5062 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1510,Z6316,Z1510,Z1510⟩,⟨(R u49 Z2543 49),(R (R Z7508 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3259 127)⟩,⟨⟨Z705,(R Z5255 u84 84),Z705,Z705⟩,⟨(R u36 Z1826 36),Z6600,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7642,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1057 86),(R Z5575 u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2104,Z6869,Z2104,Z2104⟩,(R (R Z3014 u90 90) u106 106)⟩,⟨⟨Z349,(R Z4778 u84 84),Z349,Z349⟩,⟨Z1375,Z5867,Z1375,Z1375⟩,⟨Z2328,Z7157,Z2328,Z2328⟩,(R u127 Z3165 127)⟩,⟨⟨(R u76 Z599 76),(R Z5112 u90 90),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6374 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2596 49),(R (R Z7526 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z731 15),(R (R Z5297 u84 84) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1843 36),Z6706,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u63 Z2808 63),Z7684,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4161 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1153 u24 24),(R Z5656 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2142,(R (R Z6956 u24 24) u88 88),Z2142,Z2142⟩,(R u127 Z3061 127)⟩,⟨⟨(R Z403 u88 88),(R Z4824 u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1409,Z6016,Z1409,Z1409⟩,⟨(R u48 Z2361 48),(R (R Z7317 u24 24) u88 88),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3209⟩,⟨⟨(R u76 Z616 76),Z5146,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R Z1653 u88 88),Z6412,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u36 Z2657 36),(R (R Z7549 u24 24) u88 88),(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3378⟩,⟨⟨(R u79 Z754 79),Z5446,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1961 102),(R (R Z6779 u24 24) u88 88),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2859,Z7728,Z2859,Z2859⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,(R (R Z5514 u90 90) u106 106),Z917,Z917⟩,⟨Z2010,Z6819,Z2010,Z2010⟩,⟨(R u49 Z2920 49),Z7767,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4527 u106 106),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5736 u106 106),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2217,(R (R Z7091 u24 24) u88 88),Z2217,Z2217⟩,Z3107⟩,⟨⟨Z465,Z4881,Z465,Z465⟩,⟨Z1492,(R (R Z6238 u24 24) u88 88),Z1492,Z1492⟩,⟨(R u49 Z2518 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨Z679,(R (R (R Z5228 u84 84) u90 90) u106 106),Z679,Z679⟩,⟨(R Z1812 u100 100),Z6548,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2719 49),Z7578,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3823,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z5539 u90 90),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u48 Z2050 48),Z6844,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2977,Z7847,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z308 15),Z4757,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1314 u18 18),Z5830,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u48 Z2254 48),Z7118,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3123⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5070 u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1519,Z6348,Z1519,Z1519⟩,⟨(R u49 Z2549 49),(R (R Z7512 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3264⟩,⟨⟨Z711,(R Z5262 u84 84),Z711,Z711⟩,⟨(R u36 Z1830 36),Z6624,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2781,Z7648,Z2781,Z2781⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z5585 u90 90),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2125,Z6877,Z2125,Z2125⟩,Z3018⟩,⟨⟨(R Z376 u24 24),(R Z4783 u84 84),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1390,Z5956,Z1390,Z1390⟩,⟨Z2342,Z7162,Z2342,Z2342⟩,Z3183⟩,⟨⟨(R u76 Z604 76),(R Z5120 u106 106),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6382 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2621 113),(R (R Z7530 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z742 79),(R Z5305 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1894 u38 38),Z6721,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2824 63),Z7690,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4245 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1176 u88 88),Z5662,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2146,Z6998,Z2146,Z2146⟩,Z3080⟩,⟨⟨(R u1 Z414 1),(R Z4831 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1427,(R (R Z6048 u24 24) u88 88),Z1427,Z1427⟩,⟨(R u102 Z2382 102),Z7352,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3219⟩,⟨⟨(R u15 Z620 15),(R Z5173 u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1657 u88 88),Z6436,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u36 Z2664 36),(R (R Z7554 u24 24) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3395⟩,⟨⟨(R u15 Z760 15),Z5459,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1965 102),Z6790,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z2883 u24 24),Z7736,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨Z35,Z3761,Z35,Z35⟩,⟨Z943,(R Z5520 u90 90),Z943,Z943⟩,⟨Z2028,Z6827,Z2028,Z2028⟩,⟨(R u113 Z2940 113),Z7787,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z285 86),Z4545,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1289,Z5741,Z1289,Z1289⟩,⟨Z2236,Z7095,Z2236,Z2236⟩,Z3111⟩,⟨⟨(R Z482 u12 12),(R Z4887 u106 106),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1497,Z6268,Z1497,Z1497⟩,⟨(R u113 Z2527 113),(R (R Z7498 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3251 127)⟩,⟨⟨Z689,(R (R Z5234 u84 84) u90 90),Z689,Z689⟩,⟨Z1817,Z6568,Z1817,Z1817⟩,⟨(R u113 Z2738 113),Z7617,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3515⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3831,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5563 u90 90),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6849,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z2984⟩,⟨⟨(R u79 Z331 79),Z4767,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1350,(R Z5841 u106 106),Z1350,Z1350⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z7127,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u79 Z550 79),Z5091,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1534 86),(R (R Z6356 u24 24) u88 88),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7518 u24 24) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,(R u63 Z3268 63)⟩,⟨⟨Z717,(R Z5267 u84 84),Z717,Z717⟩,⟨(R u36 Z1834 36),Z6652,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2790,Z7655,Z2790,Z2790⟩,Z3581⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3880,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R u86 Z1112 86),Z5603,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2133 u106 106),Z6882,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u63 Z3036 63)⟩,⟨⟨Z380,(R Z4806 u106 106),Z380,Z380⟩,⟨Z1395,(R (R Z5976 u24 24) u88 88),Z1395,Z1395⟩,⟨Z2347,Z7171,Z2347,Z2347⟩,Z3196⟩,⟨⟨(R u76 Z608 76),Z5135,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1606,(R (R Z6389 u24 24) u88 88),Z1606,Z1606⟩,⟨(R u113 Z2632 113),(R (R Z7536 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3321⟩,⟨⟨(R u79 Z746 79),(R Z5418 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1923,(R (R Z6734 u24 24) u88 88),Z1923,Z1923⟩,⟨(R u127 Z2840 127),Z7696,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4379 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1181,Z5700,Z1181,Z1181⟩,⟨Z2150,Z7058,Z2150,Z2150⟩,Z3091⟩,⟨⟨(R u1 Z426 1),(R Z4842 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1447,Z6108,Z1447,Z1447⟩,⟨(R (R Z2397 u106 106) u112 112),Z7387,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3224⟩,⟨⟨(R u15 Z634 15),Z5186,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6460,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2678,(R (R Z7558 u24 24) u88 88),Z2678,Z2678⟩,Z3417⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5481 u106 106),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u102 Z1969 102),(R (R Z6796 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2888,Z7740,Z2888,Z2888⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z5491 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z1976 102),(R (R Z6801 u24 24) u88 88),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2906,Z7756,Z2906,Z2906⟩⟩,⟨⟨Z258,(R Z4413 u90 90),Z258,Z258⟩,⟨Z1242,Z5727,Z1242,Z1242⟩,⟨Z2155,(R (R Z7083 u24 24) u88 88),Z2155,Z2155⟩,Z3096⟩,⟨⟨(R u65 Z446 65),Z4854,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1471,Z6136,Z1471,Z1471⟩,⟨(R u48 (R Z2475 u47 47) 48),(R (R Z7403 u24 24) u88 88),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,Z3229⟩,⟨⟨(R u79 Z656 79),(R Z5211 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,Z6492,Z1712,Z1712⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z7563 u24 24) u88 88),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5529 u90 90),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u36 Z2037 36),Z6834,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2953 113),Z7809,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z290 86),Z4701,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1298,Z5750,Z1298,Z1298⟩,⟨Z2242,Z7104,Z2242,Z2242⟩,Z3116⟩,⟨⟨(R u76 Z496 76),(R (R Z5059 u84 84) u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1504,(R (R Z6296 u24 24) u88 88),Z1504,Z1504⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7503 u24 24) u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,(R u127 Z3256 127)⟩,⟨⟨Z702,(R Z5245 u84 84),Z702,Z702⟩,⟨(R u36 Z1823 36),Z6588,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2753,Z7634,Z2753,Z2753⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1051 86),(R (R Z5570 u90 90) u106 106),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2090,Z6855,Z2090,Z2090⟩,Z3002⟩,⟨⟨(R u79 Z343 79),(R Z4773 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1366,(R Z5851 u106 106),Z1366,Z1366⟩,⟨(R Z2319 u47 47),Z7134,(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u76 Z593 76),(R Z5107 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1542,(R (R Z6368 u24 24) u88 88),Z1542,Z1542⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7523 u24 24) u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,(R u63 Z3273 63)⟩,⟨⟨Z722,(R (R Z5293 u84 84) u106 106),Z722,Z722⟩,⟨(R u36 Z1839 36),Z6684,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z7677,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3613⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3886,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5635 u106 106),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2139,(R (R Z6949 u24 24) u88 88),Z2139,Z2139⟩,(R u127 Z3051 127)⟩,⟨⟨(R Z400 u88 88),(R (R Z4819 u90 90) u106 106),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1403,Z6000,Z1403,Z1403⟩,⟨Z2355,(R (R Z7313 u24 24) u88 88),Z2355,Z2355⟩,Z3201⟩,⟨⟨(R u76 Z613 76),Z5142,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1631 u24 24),(R (R Z6398 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2647,(R (R Z7546 u24 24) u88 88),Z2647,Z2647⟩,Z3372⟩,⟨⟨(R u79 Z751 79),(R Z5430 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1956 102),Z6745,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2850 127),Z7724,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5509 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2002 u47 47),(R (R Z6805 u24 24) u88 88),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R Z2910 u88 88),Z7763,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4419 u90 90),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1274,(R Z5732 u106 106),Z1274,Z1274⟩,⟨Z2191,(R (R Z7088 u24 24) u88 88),Z2191,Z2191⟩,Z3101⟩,⟨⟨(R u65 Z452 65),(R Z4876 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1480,Z6156,Z1480,Z1480⟩,⟨(R u48 (R Z2479 u47 47) 48),Z7444,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z660 79),(R (R Z5223 u84 84) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1770 36),Z6536,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2706 49),Z7567,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3813,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z980,(R (R Z5535 u90 90) u106 106),Z980,Z980⟩,⟨(R u48 (R u36 Z2047 36) 48),Z6841,(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,⟨Z2965,Z7841,Z2965,Z2965⟩⟩,⟨⟨Z300,(R Z4754 u90 90),Z300,Z300⟩,⟨Z1307,(R Z5818 u106 106),Z1307,Z1307⟩,⟨(R u48 Z2248 48),Z7114,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3120⟩,⟨⟨(R u15 Z525 15),(R (R Z5066 u84 84) u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1512,Z6320,Z1512,Z1512⟩,⟨(R u49 Z2544 49),(R (R Z7509 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3260 127)⟩,⟨⟨Z706,(R Z5256 u84 84),Z706,Z706⟩,⟨(R u36 Z1827 36),Z6608,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7643,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1058 86),(R Z5579 u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2108,Z6870,Z2108,Z2108⟩,(R (R Z3015 u90 90) u106 106)⟩,⟨⟨Z353,(R Z4779 u84 84),Z353,Z353⟩,⟨Z1382,Z5872,Z1382,Z1382⟩,⟨Z2329,Z7158,Z2329,Z2329⟩,(R u127 Z3166 127)⟩,⟨⟨(R u76 Z600 76),(R Z5113 u90 90),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6376 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),(R (R Z7527 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z732 15),(R Z5300 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1844 36),Z6713,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u63 Z2811 63),Z7685,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4163 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1154 u24 24),Z5658,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2143,(R (R Z6957 u24 24) u88 88),Z2143,Z2143⟩,(R u127 Z3062 127)⟩,⟨⟨(R Z404 u88 88),(R Z4825 u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1412,Z6024,Z1412,Z1412⟩,⟨(R u48 Z2364 48),(R (R Z7318 u24 24) u88 88),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3210⟩,⟨⟨(R u76 Z617 76),Z5147,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R Z1654 u88 88),Z6416,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2658,(R (R Z7550 u24 24) u88 88),Z2658,Z2658⟩,Z3380⟩,⟨⟨(R u79 Z755 79),(R Z5447 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1962 102),Z6780,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2871,Z7731,Z2871,Z2871⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,(R Z5516 u90 90),Z922,Z922⟩,⟨Z2013,Z6820,Z2013,Z2013⟩,⟨(R u49 Z2921 49),Z7768,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u86 Z281 86),Z4533,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5737 u106 106),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2218,(R (R Z7092 u24 24) u88 88),Z2218,Z2218⟩,Z3108⟩,⟨⟨Z476,Z4882,Z476,Z476⟩,⟨Z1494,(R (R Z6240 u24 24) u88 88),Z1494,Z1494⟩,⟨(R u49 Z2524 49),(R (R Z7490 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3248 127)⟩,⟨⟨Z682,(R (R Z5229 u84 84) u90 90),Z682,Z682⟩,⟨(R Z1813 u100 100),Z6552,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2727 113),Z7581,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z993 u18 18) u24 24),(R Z5540 u90 90),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R u102 Z2059 102),Z6845,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2978,Z7850,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z309 15),(R Z4761 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,Z5836,Z1341,Z1341⟩,⟨(R u36 Z2256 36),Z7121,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3124⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5071 u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u86 Z1528 86),(R (R Z6350 u24 24) u88 88),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2568 113),(R (R Z7513 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u63 Z3265 63)⟩,⟨⟨Z713,(R Z5263 u84 84),Z713,Z713⟩,⟨(R u36 Z1831 36),Z6628,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u102 Z2782 102),Z7649,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3572⟩⟩,⟨⟨⟨Z139,Z3875,Z139,Z139⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5586 u90 90),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2128,Z6878,Z2128,Z2128⟩,(R u63 Z3024 63)⟩,⟨⟨(R Z377 u24 24),(R Z4799 u90 90),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1392,Z5960,Z1392,Z1392⟩,⟨Z2343,Z7164,Z2343,Z2343⟩,Z3189⟩,⟨⟨(R u76 Z605 76),Z5125,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6384 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),(R (R Z7532 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u79 Z743 79),(R Z5310 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1896 u38 38),Z6722,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2826 63),Z7692,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4247 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1177 u88 88),(R Z5688 u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2147,Z7006,Z2147,Z2147⟩,Z3085⟩,⟨⟨(R u1 Z415 1),Z4832,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u76 Z1430 76),Z6056,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u102 Z2383 102),Z7356,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3220⟩,⟨⟨(R u15 Z621 15),(R Z5175 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6448,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2665,(R (R Z7555 u24 24) u88 88),Z2665,Z2665⟩,Z3397⟩,⟨⟨(R u15 Z761 15),Z5461,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1966 102),(R (R Z6793 u24 24) u88 88),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2884 u24 24),Z7737,(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z960,(R Z5521 u90 90),Z960,Z960⟩,⟨Z2029,Z6828,Z2029,Z2029⟩,⟨(R u113 Z2943 113),Z7788,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u102 Z286 102),Z4547,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1291,Z5742,Z1291,Z1291⟩,⟨Z2237,Z7096,Z2237,Z2237⟩,Z3112⟩,⟨⟨(R Z483 u12 12),(R Z4888 u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1499,Z6276,Z1499,Z1499⟩,⟨(R u113 Z2528 113),(R (R Z7499 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3252 127)⟩,⟨⟨Z690,(R Z5235 u84 84),Z690,Z690⟩,⟨(R u36 Z1819 36),Z6572,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2739 113),Z7626,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3517⟩⟩,⟨⟨⟨Z88,Z3832,Z88,Z88⟩,⟨Z1023,(R Z5564 u90 90),Z1023,Z1023⟩,⟨Z2083,Z6851,Z2083,Z2083⟩,Z2986⟩,⟨⟨(R u79 Z334 79),(R Z4769 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1351,(R Z5844 u106 106),Z1351,Z1351⟩,⟨Z2295,Z7128,Z2295,Z2295⟩,(R u127 Z3151 127)⟩,⟨⟨(R u79 Z551 79),(R Z5095 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u86 Z1535 86),(R (R Z6358 u24 24) u88 88),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2572 113),(R (R Z7519 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u63 Z3269 63)⟩,⟨⟨Z718,(R (R Z5285 u84 84) u106 106),Z718,Z718⟩,⟨(R u36 Z1835 36),Z6656,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u102 Z2791 102),Z7657,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3589⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3881,(R u36 Z151 36),(R u36 Z151 36)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5605,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R Z2134 u106 106),(R (R Z6887 u24 24) u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3037 63)⟩,⟨⟨Z383,(R Z4813 u90 90),Z383,Z383⟩,⟨Z1396,Z5984,Z1396,Z1396⟩,⟨Z2348,(R (R Z7307 u24 24) u88 88),Z2348,Z2348⟩,Z3197⟩,⟨⟨(R u76 Z609 76),Z5136,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1627 u24 24),(R (R Z6390 u24 24) u88 88),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2633 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3324⟩,⟨⟨(R u79 Z747 79),(R Z5420 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1951 102),Z6735,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z2841 127),Z7698,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4393 u90 90) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1235,Z5705,Z1235,Z1235⟩,⟨Z2151,Z7062,Z2151,Z2151⟩,Z3092⟩,⟨⟨(R u65 Z434 65),Z4848,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1452,(R (R Z6114 u24 24) u88 88),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7392,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3225⟩,⟨⟨(R u79 Z645 79),Z5190,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6472,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2684,(R (R Z7559 u24 24) u88 88),Z2684,Z2684⟩,Z3418⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5482,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u102 Z1970 102),(R (R Z6797 u24 24) u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2891,Z7749,Z2891,Z2891⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3721,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z5492 u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1977,(R (R Z6802 u24 24) u88 88),Z1977,Z1977⟩,⟨(R Z2907 u88 88),Z7758,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4415 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1248,Z5729,Z1248,Z1248⟩,⟨Z2156,(R (R Z7084 u24 24) u88 88),Z2156,Z2156⟩,Z3097⟩,⟨⟨(R u65 Z447 65),Z4856,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1473,Z6140,Z1473,Z1473⟩,⟨(R u48 (R Z2476 u47 47) 48),(R (R Z7404 u24 24) u88 88),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z657 79),(R (R Z5215 u84 84) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1737 u38 38),Z6496,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z7564 u24 24) u88 88),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z969 u81 81),(R Z5530 u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u48 Z2038 48),Z6835,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2955 113),Z7824,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4703,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1300,Z5751,Z1300,Z1300⟩,⟨(R u48 Z2243 48),Z7107,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3117⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5060 u84 84),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1506,Z6304,Z1506,Z1506⟩,⟨Z2541,(R (R Z7505 u24 24) u88 88),Z2541,Z2541⟩,(R u127 Z3257 127)⟩,⟨⟨Z703,(R Z5247 u84 84),Z703,Z703⟩,⟨(R u36 Z1824 36),Z6590,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2755,Z7638,Z2755,Z2755⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1052 86),(R (R Z5571 u90 90) u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2096,Z6864,Z2096,Z2096⟩,(R Z3012 u106 106)⟩,⟨⟨(R u79 Z344 79),(R Z4776 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,(R Z5852 u106 106),Z1369,Z1369⟩,⟨Z2326,Z7136,Z2326,Z2326⟩,(R u127 Z3163 127)⟩,⟨⟨(R u76 Z594 76),(R (R Z5108 u90 90) u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u86 Z1546 86),(R (R Z6370 u24 24) u88 88),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2594,(R (R Z7524 u24 24) u88 88),Z2594,Z2594⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z723,(R (R Z5295 u84 84) u106 106),Z723,Z723⟩,⟨(R u36 Z1840 36),Z6688,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z7679,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4005,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1129,(R Z5636 u106 106),Z1129,Z1129⟩,⟨Z2140,(R (R Z6952 u24 24) u88 88),Z2140,Z2140⟩,(R u127 Z3056 127)⟩,⟨⟨Z401,(R Z4821 u90 90),Z401,Z401⟩,⟨Z1405,Z6004,Z1405,Z1405⟩,⟨Z2358,(R (R Z7314 u24 24) u88 88),Z2358,Z2358⟩,Z3203⟩,⟨⟨(R u76 Z614 76),Z5143,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1644,(R (R Z6400 u24 24) u88 88),Z1644,Z1644⟩,⟨Z2652,(R (R Z7547 u24 24) u88 88),Z2652,Z2652⟩,Z3375⟩,⟨⟨(R u79 Z752 79),Z5435,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1957 102),Z6747,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2852 127),Z7726,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5510 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2004,Z6816,Z2004,Z2004⟩,⟨(R Z2911 u88 88),Z7765,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4427,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1280,(R Z5733 u106 106),Z1280,Z1280⟩,⟨(R Z2212 u47 47),(R (R Z7089 u24 24) u88 88),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3105⟩,⟨⟨Z455,Z4878,Z455,Z455⟩,⟨Z1490,Z6164,Z1490,Z1490⟩,⟨(R u49 Z2510 49),Z7450,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3238 63)⟩,⟨⟨Z669,(R (R Z5224 u84 84) u90 90),Z669,Z669⟩,⟨Z1791,Z6540,Z1791,Z1791⟩,⟨(R u49 Z2707 49),Z7575,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z990,(R Z5536 u90 90),Z990,Z990⟩,⟨(R u48 (R u36 Z2048 36) 48),Z6842,(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,⟨Z2968,Z7843,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z302 15),Z4755,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1310 u18 18),(R Z5820 u106 106),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u36 Z2250 36),Z7115,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3121⟩,⟨⟨(R u15 Z531 15),(R Z5067 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1513,Z6332,Z1513,Z1513⟩,⟨(R u49 Z2546 49),(R (R Z7510 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3261 127)⟩,⟨⟨Z707,(R Z5260 u84 84),Z707,Z707⟩,⟨(R u36 Z1828 36),Z6612,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7646,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1063,(R Z5580 u90 90),Z1063,Z1063⟩,⟨Z2109,Z6873,Z2109,Z2109⟩,(R (R Z3016 u90 90) u106 106)⟩,⟨⟨Z364,(R Z4781 u84 84),Z364,Z364⟩,⟨Z1388,Z5902,Z1388,Z1388⟩,⟨Z2338,Z7159,Z2338,Z2338⟩,Z3175⟩,⟨⟨(R u76 Z601 76),(R Z5114 u90 90),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6378 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),(R (R Z7528 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z735 15),(R Z5301 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1871,(R (R Z6717 u24 24) u88 88),Z1871,Z1871⟩,⟨(R u63 Z2814 63),Z7686,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4197 u84 84) u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1167,Z5660,Z1167,Z1167⟩,⟨Z2144,(R (R Z6958 u24 24) u88 88),Z2144,Z2144⟩,(R u127 Z3063 127)⟩,⟨⟨(R Z405 u88 88),Z4826,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1418 u12 12),Z6028,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2367,(R (R Z7319 u24 24) u88 88),Z2367,Z2367⟩,Z3213⟩,⟨⟨Z618,(R Z5165 u106 106),Z618,Z618⟩,⟨Z1655,Z6420,Z1655,Z1655⟩,⟨Z2660,(R (R Z7551 u24 24) u88 88),Z2660,Z2660⟩,Z3392⟩,⟨⟨(R u79 Z757 79),Z5453,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1963 102),Z6783,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2880,Z7734,Z2880,Z2880⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z924,(R Z5518 u90 90),Z924,Z924⟩,⟨Z2015,Z6824,Z2015,Z2015⟩,⟨(R u49 Z2927 49),Z7777,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u102 Z282 102),Z4535,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5738,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2219,(R (R Z7093 u24 24) u88 88),Z2219,Z2219⟩,Z3109⟩,⟨⟨Z478,(R Z4884 u106 106),Z478,Z478⟩,⟨Z1495,Z6256,Z1495,Z1495⟩,⟨(R u113 Z2525 113),(R (R Z7491 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3249 127)⟩,⟨⟨Z685,(R (R Z5232 u84 84) u90 90),Z685,Z685⟩,⟨(R Z1814 u100 100),Z6556,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2731 113),Z7583,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3829,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z994 u18 18),(R Z5541 u90 90),(R Z994 u18 18),(R Z994 u18 18)⟩,⟨(R u102 Z2060 102),Z6846,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2979,Z7852,Z2979,Z2979⟩⟩,⟨⟨(R u15 Z320 15),Z4765,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,(R Z5838 u106 106),Z1343,Z1343⟩,⟨(R u48 (R u36 Z2259 36) 48),Z7123,(R u48 (R u36 Z2259 36) 48),(R u48 (R u36 Z2259 36) 48)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5072 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1529,(R (R Z6352 u24 24) u88 88),Z1529,Z1529⟩,⟨(R u113 Z2569 113),(R (R Z7515 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u63 Z3266 63)⟩,⟨⟨Z715,(R Z5265 u84 84),Z715,Z715⟩,⟨(R u36 Z1832 36),Z6632,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u102 Z2787 102),Z7650,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3575⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5587,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R Z2130 u106 106),Z6880,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3025 63)⟩,⟨⟨(R Z378 u24 24),Z4800,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1393,Z5972,Z1393,Z1393⟩,⟨Z2344,Z7166,Z2344,Z2344⟩,Z3194⟩,⟨⟨(R u76 Z606 76),Z5127,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6386 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),(R (R Z7534 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3317⟩,⟨⟨(R u79 Z744 79),(R Z5311 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1899 102),Z6728,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2834 127),Z7693,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4369 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),(R Z5690 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2148,Z7028,Z2148,Z2148⟩,Z3086⟩,⟨⟨(R u1 Z421 1),Z4837,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u76 Z1439 76),Z6068,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2384,Z7357,Z2384,Z2384⟩,Z3221⟩,⟨⟨(R u15 Z622 15),(R Z5176 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6452,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2666 36),(R (R Z7556 u24 24) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3399⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5462,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u102 Z1967 102),(R (R Z6794 u24 24) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2885 u24 24),Z7738,(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5524 u90 90),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2030,Z6829,Z2030,Z2030⟩,⟨(R u113 Z2946 113),Z7791,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4652 u106 106),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1292,Z5744,Z1292,Z1292⟩,⟨Z2238,Z7097,Z2238,Z2238⟩,Z3113⟩,⟨⟨Z484,Z4896,Z484,Z484⟩,⟨Z1500,Z6280,Z1500,Z1500⟩,⟨(R u113 Z2530 113),(R (R Z7500 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3253 127)⟩,⟨⟨Z691,(R Z5236 u84 84),Z691,Z691⟩,⟨(R u36 Z1820 36),Z6576,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2743 113),Z7627,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1038,(R Z5565 u90 90),Z1038,Z1038⟩,⟨Z2084,Z6852,Z2084,Z2084⟩,Z2989⟩,⟨⟨(R u79 Z335 79),(R (R Z4770 u84 84) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1356,(R Z5845 u106 106),Z1356,Z1356⟩,⟨Z2300,Z7131,Z2300,Z2300⟩,(R u127 Z3152 127)⟩,⟨⟨(R u79 Z555 79),(R Z5102 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1536,(R (R Z6360 u24 24) u88 88),Z1536,Z1536⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z7520 u24 24) u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z719,(R Z5289 u84 84),Z719,Z719⟩,⟨(R u36 Z1836 36),Z6660,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u102 Z2793 102),Z7658,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3593⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3883,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5606,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2135,(R (R Z6918 u24 24) u88 88),Z2135,Z2135⟩,(R u127 Z3045 127)⟩,⟨⟨Z386,(R Z4814 u90 90),Z386,Z386⟩,⟨Z1398,Z5988,Z1398,Z1398⟩,⟨(R u48 Z2349 48),(R (R Z7308 u24 24) u88 88),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3198⟩,⟨⟨(R u76 Z610 76),Z5137,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R Z1628 u24 24),(R (R Z6392 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2634 113),(R (R Z7538 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3325⟩,⟨⟨(R u79 Z748 79),(R (R Z5424 u90 90) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1952 102),Z6738,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u127 Z2846 127),Z7700,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3642⟩⟩,⟨⟨⟨Z244,(R (R Z4395 u90 90) u106 106),Z244,Z244⟩,⟨Z1236,Z5706,Z1236,Z1236⟩,⟨Z2152,Z7063,Z2152,Z2152⟩,Z3093⟩,⟨⟨(R u65 Z437 65),Z4851,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1455,(R (R Z6116 u24 24) u88 88),Z1455,Z1455⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7394,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3226⟩,⟨⟨(R u79 Z646 79),Z5191,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6474,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2694 u100 100),(R (R Z7560 u24 24) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3420⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5483,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u102 Z1972 102),(R (R Z6798 u24 24) u88 88),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2897,Z7751,Z2897,Z2897⟩,Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25230 ok25230)
