import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s26672 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 57349) (lf 57349)) (node (lf 10805813401) (lf 6862891440528599253016) (lf 10805813401) (lf 10805813401)) (node (lf 12175328513094792527882) (lf 1004393987374891044) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856913489) (lf 1098968476817162276) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9740061028098951421956) (lf 3375481) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 90068884532266470469812234) (lf 9297996768450533867548) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16443416773) (lf 1004411581708681284) (lf 16443416773) (lf 16443416773)) (node (lf 16577781943) (lf 13154091076) (lf 16577781943) (lf 16577781943))) (node (node (lf 10738606222) (lf 864783498371137576) (lf 10738606222) (lf 10738606222)) (node (lf 16443138197) (lf 7084333445201925619756) (lf 16443138197) (lf 16443138197)) (node (lf 942187) (lf 107761266884616) (lf 942187) (lf 942187)) (lf 2105595)) (node (node (lf 10805780617) (lf 6420169578360718196752) (lf 10805780617) (lf 10805780617)) (node (lf 68723839311901) (lf 9150666037728258162766) (lf 68723839311901) (lf 68723839311901)) (node (lf 16712016103) (lf 6174670860) (lf 16712016103) (lf 16712016103)) (lf 3424537))) (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 24741763391493) (lf 8855211858086892765208) (lf 24741763391493) (lf 24741763391493)) (node (lf 12322920481182758551566) (lf 14966636582) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 140753663541484) (lf 11140825126) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5033385995) (lf 3506559) (lf 5033385995) (lf 5033385995)) (node (lf 33538124898317) (lf 8855401011470265925660) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430036119) (lf 122609103241290) (lf 14430036119) (lf 14430036119)) (node (lf 17249018089) (lf 14093615186) (lf 17249018089) (lf 17249018089))) (node (node (lf 12013756563) (lf 1116987276527599660) (lf 12013756563) (lf 12013756563)) (node (lf 16577388711) (lf 8855364991469339918380) (lf 16577388711) (lf 16577388711)) (node (lf 8929278100447367282850) (lf 882780299929878536) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 8658067577)) (node (node (lf 14698373275) (lf 7822176171160722800656) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705601568) (lf 122604673400840) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846266603) (lf 115458653700116) (lf 16846266603) (lf 16846266603)) (lf 3260709))) (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (node (lf 96218610196615) (lf 9298140881439586730008) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033618231379) (lf 105014769614890) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 11408998442) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887652997286160605194) (lf 1134996725959720976) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 61026049810471) (lf 7822203205952626606120) (lf 61026049810471) (lf 61026049810471)) (node (lf 12765696388745191309338) (lf 765686706262343688) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16846250203) (lf 8707908135768241799218) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537312389) (lf 1135007172595253302) (lf 10537312389) (lf 10537312389)) (node (lf 2039961) (lf 8043735274921919152174) (lf 2039961) (lf 2039961)) (node (lf 16443613413) (lf 1098968476816801804) (lf 16443613413) (lf 16443613413)) (lf 3162371)) (node (node (lf 10738704538) (lf 6862972500923845558288) (lf 10738704538) (lf 10738704538)) (node (lf 11953940565910645915652) (lf 1004413776705437704) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104127639725) (lf 7231889378995314442276) (lf 139104127639725) (lf 139104127639725)) (lf 3227955))) (node (node (node (lf 13355786375) (lf 3211631) (lf 13355786375) (lf 13355786375)) (node (lf 11342766245) (lf 7600833263271384809500) (lf 11342766245) (lf 11342766245)) (node (lf 1744981) (lf 14966997074) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 107764085456946) (lf 16712114405) (lf 16712114405))) (node (node (lf 11745222791) (lf 774708756574732316) (lf 11745222791) (lf 11745222791)) (node (lf 11289920813158002606098) (lf 7822347321140702724136) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725718556701) (lf 738665109706276872) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672121417788) (lf 9003074085033454960744) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159239) (lf 981901273039798307) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109995) (lf 9298113878533520130106) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040911015) (lf 14093533196) (lf 16040911015) (lf 16040911015)) (lf 3244301)) (node (node (lf 1826971) (lf 8855364976076177129488) (lf 1826971) (lf 1826971)) (node (lf 127008023109831) (lf 129755190755340) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960527) (lf 801730898994544676) (lf 7449960527) (lf 7449960527)) (lf 3326269)))) (node (node (node (node (lf 90119) (lf 3342663) (lf 90119) (lf 90119)) (node (lf 12953329809) (lf 8855139800492854706200) (lf 12953329809) (lf 12953329809)) (node (lf 13893197963) (lf 14966620196) (lf 13893197963) (lf 13893197963)) (node (lf 70926084153425) (lf 1062939679261425700) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 11342520453) (lf 3506553) (lf 11342520453) (lf 11342520453)) (node (lf 102815948431499) (lf 9150449837458353291292) (lf 102815948431499) (lf 102815948431499)) (node (lf 1098995421161226388) (lf 122608700588100) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528440393833) (lf 13288210502) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1543675923) (lf 1116985074618007587) (lf 1543675923) (lf 1543675923)) (node (lf 16443023509) (lf 7822239236948668891180) (lf 16443023509) (lf 16443023509)) (node (lf 1892581) (lf 9127559176) (lf 1892581) (lf 1892581)) (lf 2105535)) (node (node (lf 3959660571) (lf 7600761199080276983824) (lf 3959660571) (lf 3959660571)) (node (lf 11658900736126696652828) (lf 8855419056655101018196) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 16712081641) (lf 7231862348601457147924) (lf 16712081641) (lf 16712081641)) (lf 3391773))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348921001831055364) (lf 7084387477402337886232) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532684431) (lf 1004411579695415334) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986913395) (lf 882796790993616934) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624270987) (lf 734170311808974864) (lf 13624270987) (lf 13624270987)) (node (lf 59927477723173) (lf 9150666010240467468316) (lf 59927477723173) (lf 59927477723173)) (node (lf 1761433) (lf 12818546768) (lf 1761433) (lf 1761433)) (node (lf 8389615707) (lf 16375513180) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220629) (lf 837765199141748782) (lf 1220629) (lf 1220629)) (node (lf 1499305) (lf 9298113870836938735660) (lf 1499305) (lf 1499305)) (node (lf 7047258181) (lf 1044909887320621064) (lf 7047258181) (lf 7047258181)) (lf 8658034801)) (node (node (lf 51129237069845) (lf 9297915697060171284496) (lf 51129237069845) (lf 51129237069845)) (node (lf 565315) (lf 1004393985495842824) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 134150351650836) (lf 16846250187) (lf 16846250187)) (lf 3227943))) (node (node (node (lf 13221666949) (lf 3309923) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298439) (lf 7084306414808068325404) (lf 127005875298439) (lf 127005875298439)) (node (lf 102158438002440724053245970) (lf 516156) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 11409162282) (lf 2007157) (lf 2007157))) (node (node (lf 1140973579) (lf 783715955561054232) (lf 1140973579) (lf 1140973579)) (node (lf 11142328850567594852366) (lf 9150404808059149271080) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 999919527894007962) (lf 74772159496200) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2072701) (lf 909835981346619452) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 1116994973108994106) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 9150666020136072118318) (lf 1531963) (lf 1531963)) (node (lf 15369543845) (lf 1044926379994693644) (lf 15369543845) (lf 15369543845)) (lf 3260675)) (node (node (lf 221207) (lf 7822239221555506102288) (lf 221207) (lf 221207)) (node (lf 1613957) (lf 122604674056200) (lf 1613957) (lf 1613957)) (node (lf 16980517101) (lf 8707628904894762926116) (lf 16980517101) (lf 16980517101)) (lf 3424567))) (node (node (node (lf 13355901063) (lf 3441009) (lf 13355901063) (lf 13355901063)) (node (lf 15637749927) (lf 8855211860285916020764) (lf 15637749927) (lf 15637749927)) (node (lf 64327135158341) (lf 15571083368) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618513108) (lf 13153894460) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1187857) (lf 837759151358033948) (lf 1187857) (lf 1187857)) (node (lf 16308953267) (lf 7896161319033439420456) (lf 16308953267) (lf 16308953267)) (node (lf 1827023) (lf 9002749773083725561864) (lf 1827023) (lf 1827023)) (lf 1153060609606975724)) (node (node (lf 1253401) (lf 1135026963804553306) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078634) (lf 8855365002464456196160) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9076870068535266164902) (lf 16375513100) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375377)) (node (node (lf 8191210140627507527822) (lf 8043735258429244735504) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15637995717) (lf 12819005460) (lf 15637995717) (lf 15637995717)) (node (lf 16175194347) (lf 1044925280483246116) (lf 16175194347) (lf 16175194347)) (lf 3440961)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 7084306412609045069848) (lf 319523) (lf 319523)) (node (lf 15839346884) (lf 1004411579561197604) (lf 15839346884) (lf 15839346884)) (node (lf 13577380161132323242064) (lf 93469628776486) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 6198790635083801870468) (lf 3375485) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8633913991695816810658) (lf 8043708243428550230044) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1540295949585891398) (lf 122608834707526) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 1693419988264583272) (lf 134153707094086) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5570256915) (lf 783720904101576748) (lf 5570256915) (lf 5570256915)) (node (lf 65424633258023) (lf 8855274919476792344620) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925351) (lf 801715504489578504) (lf 1925351) (lf 1925351)) (lf 2056383)) (node (node (lf 10537361555) (lf 8855139796094808195088) (lf 10537361555) (lf 10537361555)) (node (lf 516143) (lf 9298276022413756923988) (lf 516143) (lf 516143)) (node (lf 1925227) (lf 747678906030800916) (lf 1925227) (lf 1925227)) (lf 3408159))) (node (node (node (lf 2483101701) (lf 3244381) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 9298023787849274884120) (lf 11611185285) (lf 11611185285)) (node (lf 1071978770998018190) (lf 122606687322150) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255332435) (lf 1062940778772791334) (lf 8255332435) (lf 8255332435))) (node (node (lf 909820593553129611) (lf 783715955024183312) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 130303739125925) (lf 6862963506918730334248) (lf 130303739125925) (lf 130303739125925)) (node (lf 136353804877976) (lf 122609640112210) (lf 136353804877976) (lf 136353804877976)) (node (lf 8255266875) (lf 882803388063383602) (lf 8255266875) (lf 8255266875))) (node (node (lf 10182981046451145187346) (lf 1080959579020197934) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16711688375) (lf 9298140892434703007788) (lf 16711688375) (lf 16711688375)) (node (lf 7315693605) (lf 9932275724) (lf 7315693605) (lf 7315693605)) (lf 8657969217)) (node (node (lf 51131384569877) (lf 7084324422609508073488) (lf 51131384569877) (lf 51131384569877)) (node (lf 1614019) (lf 860285394489851912) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314408036) (lf 81370035126292) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244331))) (node (node (node (lf 2617319431) (lf 3309929) (lf 2617319431) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 8043537106642709839900) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133604958691475) (lf 14966882372) (lf 133604958691475) (lf 133604958691475)) (node (lf 13724936103172250681444) (lf 134151828045866) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301723143) (lf 954852741401444376) (lf 5301723143) (lf 5301723143)) (node (lf 855780147877691534) (lf 8043618178033072422952) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241869909) (lf 81372987424776) (lf 6241869909) (lf 6241869909)) (node (lf 68727731888189) (lf 945863679390908484) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 5838675991) (lf 963875884313002048) (lf 5838675991) (lf 5838675991)) (node (lf 33539064422427) (lf 8855392018564662329398) (lf 33539064422427) (lf 33539064422427)) (node (lf 7047274567) (lf 93464662720524) (lf 7047274567) (lf 7047274567)) (lf 3178761)) (node (node (lf 1319067) (lf 7600923328666862616592) (lf 1319067) (lf 1319067)) (node (lf 12027736546106338197510) (lf 122606686879756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104127590573) (lf 108862657576996) (lf 139104127590573) (lf 139104127590573)) (lf 3359035))) (node (node (node (lf 13745036271623) (lf 3539313) (lf 13745036271623) (lf 13745036271623)) (node (lf 15637749897) (lf 7822203199355556839452) (lf 15637749897) (lf 15637749897)) (node (lf 51132995510293) (lf 1004410480989077554) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986896951) (lf 753724) (lf 7986896951) (lf 7986896951))) (node (node (lf 44531361882121) (lf 981874339434151964) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816619585683) (lf 8855401018067335692328) (lf 102816619585683) (lf 102816619585683)) (node (lf 1585337443753263136) (lf 747672308961034248) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 139105000128748)) (node (node (lf 1261025489527685140) (lf 5756068777307456864272) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 35738222026797) (lf 9298113881832055013440) (lf 35738222026797) (lf 35738222026797)) (node (lf 66528037642281) (lf 5369200652) (lf 66528037642281) (lf 66528037642281)) (lf 3178773)) (node (node (lf 4362346525) (lf 9298122862643030704144) (lf 4362346525) (lf 4362346525)) (node (lf 1613961) (lf 1004411578487455764) (lf 1613961) (lf 1613961)) (node (lf 16040943823) (lf 882795693092667428) (lf 16040943823) (lf 16040943823)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 9150341748868272947224) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 122606553104420) (lf 1695823) (lf 1695823)) (node (lf 141303419347177) (lf 11140562982) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2885787659) (lf 3359103) (lf 2885787659) (lf 2885787659)) (node (lf 1417261) (lf 8043735265026314502172) (lf 1417261) (lf 1417261)) (node (lf 14430134471) (lf 1099000917913403462) (lf 14430134471) (lf 14430134471)) (node (lf 2040055) (lf 753744) (lf 2040055) (lf 2040055))) (node (node (lf 12013707411) (lf 927836092177694764) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 7896071249239915102252) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1990891) (lf 1044909887320457224) (lf 1990891) (lf 1990891)) (lf 1958111)) (node (node (lf 12550627475) (lf 6420223621556246741008) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 122606687084582) (lf 1564847) (lf 1564847)) (node (lf 7449960523) (lf 93468420816916) (lf 7449960523) (lf 7449960523)) (lf 3522847))) (node (node (node (lf 4630618117) (lf 3440993) (lf 4630618117) (lf 4630618117)) (node (lf 30239321546759) (lf 8043735262827291246616) (lf 30239321546759) (lf 30239321546759)) (node (lf 62127843434513) (lf 12819185706) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662547) (lf 1044926379995037734) (lf 16443662547) (lf 16443662547))) (node (node (lf 24740957921293) (lf 927831143100301328) (lf 24740957921293) (lf 24740957921293)) (node (lf 15839109290) (lf 7895981175048344272936) (lf 15839109290) (lf 15839109290)) (node (lf 51133398278171) (lf 134155384815708) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599003) (lf 97862709542962) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537312403) (lf 864791194952532022) (lf 10537312403) (lf 10537312403)) (node (lf 1581209) (lf 7822257252446690033710) (lf 1581209) (lf 1581209)) (node (lf 15906709733) (lf 90163980304396) (lf 15906709733) (lf 15906709733)) (lf 17249050817)) (node (node (lf 85837127663781805736280076) (lf 8043555114444149587984) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 1004410478170505224) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314358828) (lf 747687703466000420) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3359023))) (node (node (node (lf 4765048839) (lf 3244397) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241189) (lf 6420241642551826022428) (lf 57727112241189) (lf 57727112241189)) (node (lf 8043744303020015894674) (lf 14966931530) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114419) (lf 909820588586516522) (lf 16712114419) (lf 16712114419))) (node (node (lf 11745239183) (lf 1116982327987077144) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 7822284270745919422504) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725718605853) (lf 9002677715489687502856) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329235005) (lf 9003056050843736145988) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10268893331) (lf 1135012670153392192) (lf 10268893331) (lf 10268893331)) (node (lf 67623924949035) (lf 9150449853951027707962) (lf 67623924949035) (lf 67623924949035)) (node (lf 16577798375) (lf 13153894412) (lf 16577798375) (lf 16577798375)) (lf 3391755)) (node (node (lf 1826977) (lf 9298023783451228373008) (lf 1826977) (lf 1826977)) (node (lf 13893165191) (lf 107764957872140) (lf 13893165191) (lf 13893165191)) (node (lf 1957999) (lf 11006607396) (lf 1957999) (lf 1957999)) (lf 3522875))) (node (node (node (lf 9739988966106397196292) (lf 3277173) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32438613270539) (lf 7084387479601361141788) (lf 32438613270539) (lf 32438613270539)) (node (lf 16443416787) (lf 1099000916571226162) (lf 16443416787) (lf 16443416787)) (node (lf 16712130791) (lf 108864805060676) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035389081661512728584) (lf 774711505823563816) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1466533) (lf 9150666016837537234984) (lf 1466533) (lf 1466533)) (node (lf 942181) (lf 6567806576947399835656) (lf 942181) (lf 942181)) (lf 1007735)) (node (node (lf 10268893321) (lf 7822104113566684741648) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860077) (lf 7896161339924160348238) (lf 68723570860077) (lf 68723570860077)) (node (lf 13282196226605860044840) (lf 1044942872669356044) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3293461)) (node (node (lf 270361) (lf 9298239956233342550032) (lf 270361) (lf 270361)) (node (lf 1663051) (lf 1004418175557320724) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 909817290051633188) (lf 16040714415) (lf 16040714415)) (lf 3260741))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 7084252369413516525592) (lf 10805813393) (lf 10805813393)) (node (lf 12175328519691862294538) (lf 1004396186398179364) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 70926084186217) (lf 945846087875969060) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731907719) (lf 3408249) (lf 9731907719) (lf 9731907719)) (node (lf 102816082665643) (lf 7600923335263932383260) (lf 102816082665643) (lf 102816082665643)) (node (lf 14295802005) (lf 1004413780731969604) (lf 14295802005) (lf 14295802005)) (node (lf 16577650871) (lf 127556503011396) (lf 16577650871) (lf 16577650871))) (node (node (lf 87970662170760) (lf 954855490918711336) (lf 87970662170760) (lf 87970662170760)) (node (lf 1351829) (lf 7822203208151649861676) (lf 1351829) (lf 1351829)) (node (lf 876611) (lf 111059801817096) (lf 876611) (lf 876611)) (lf 2105591)) (node (node (lf 1319065) (lf 6715317483540607893520) (lf 1319065) (lf 1319065)) (node (lf 68723570745373) (lf 9298239990318203011150) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638257833) (lf 127550328799244) (lf 15638257833) (lf 15638257833)) (lf 3473689))) (node (node (node (lf 1204363) (lf 3473751) (lf 1204363) (lf 1204363)) (node (lf 55528357437477) (lf 9297933715856727310360) (lf 55528357437477) (lf 55528357437477)) (node (lf 12322920481182758518798) (lf 1004400584578973734) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 140753663541480) (lf 127554489745446) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5033517067) (lf 3539327) (lf 5033517067) (lf 5033517067)) (node (lf 59927477723179) (lf 9298122869240100470812) (lf 59927477723179) (lf 59927477723179)) (node (lf 9076798001593970114710) (lf 1099000918181838922) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105593) (lf 134154512400466) (lf 2105593) (lf 2105593))) (node (node (lf 14161240211) (lf 1116999921515298860) (lf 14161240211) (lf 14161240211)) (node (lf 16577388695) (lf 8043735273822407524396) (lf 16577388695) (lf 16577388695)) (node (lf 1876069) (lf 8560172030501967134728) (lf 1876069) (lf 1876069)) (lf 8658067569)) (node (node (lf 8043618171440365453450) (lf 7895963147455695224848) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705601568) (lf 1004384089891045384) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906726091) (lf 9932865556) (lf 15906726091) (lf 15906726091)) (lf 3309861))) (node (node (node (lf 11074084997) (lf 3162467) (lf 11074084997) (lf 11074084997)) (node (lf 127005338443943) (lf 9298275989428408090648) (lf 127005338443943) (lf 127005338443943)) (node (lf 47834460741651) (lf 1062972119015325738) (lf 47834460741651) (lf 47834460741651)) (node (lf 16846315699) (lf 107763548586026) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887652997285959254020) (lf 734172511369134104) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 61026049810447) (lf 9150368779262130241576) (lf 61026049810447) (lf 61026049810447)) (node (lf 138003407855819) (lf 9126903816) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 107757508788284) (lf 16846250171) (lf 16846250171))) (node (node (lf 14295474325) (lf 864793393975787578) (lf 14295474325) (lf 14295474325)) (node (lf 16711688361) (lf 8855392014166615818286) (lf 16711688361) (lf 16711688361)) (node (lf 15906676933) (lf 765703198936973324) (lf 15906676933) (lf 15906676933)) (lf 3187075)) (node (node (lf 10537353364) (lf 7822203192758487072784) (lf 10537353364) (lf 10537353364)) (node (lf 11953940565910645915652) (lf 105012487913480) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726061) (lf 765702101975515172) (lf 15906726061) (lf 15906726061)) (lf 3277107))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 92919941079177) (lf 7822194192156302082076) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132995625029) (lf 1564764) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664461525) (lf 11946033202) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13892706439) (lf 774704902311346204) (lf 13892706439) (lf 13892706439)) (node (lf 11289920815357025861650) (lf 8855364989270316662824) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12839492372788973043740) (lf 7231862342004387381256) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 114852675792886373586534460)) (node (node (lf 14429642887) (lf 981901277938794580) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109979) (lf 9150666026733141884986) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577781959) (lf 753676) (lf 16577781959) (lf 16577781959)) (lf 3260685)) (node (node (lf 1237135) (lf 9150512881256066826256) (lf 1237135) (lf 1237135)) (node (lf 118211393151111) (lf 129757338238988) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449927727) (lf 882795691481989156) (lf 7449927727) (lf 7449927727)) (lf 3350935)))) (node (node (node (node (lf 155655) (lf 3162443) (lf 155655) (lf 155655)) (node (lf 864779649611399312) (lf 9150287705672744402968) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 14698504331) (lf 1004400584444756004) (lf 14698504331) (lf 14698504331)) (node (lf 111225898279995991999184976) (lf 1098968476817260580) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10268844169) (lf 3539321) (lf 10268844169) (lf 10268844169)) (node (lf 129205167038635) (lf 9298023790048298139676) (lf 129205167038635) (lf 129205167038635)) (node (lf 1761367) (lf 1099000917779185732) (lf 1761367) (lf 1761367)) (node (lf 70926621122665) (lf 13288308806) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1812111379) (lf 1116985077504344104) (lf 1812111379) (lf 1812111379)) (node (lf 134152365310100) (lf 7896026213243641315372) (lf 134152365310100) (lf 134152365310100)) (node (lf 1925349) (lf 127552476479496) (lf 1925349) (lf 1925349)) (lf 2056439)) (node (node (lf 6107144219) (lf 7822122127965194256400) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 9298140914424935563348) (lf 532543) (lf 532543)) (node (lf 136905372803241) (lf 7748371182666264117268) (lf 136905372803241) (lf 136905372803241)) (lf 3490077))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 10773348923200854310916) (lf 7822257240352062128152) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1071978770998051014) (lf 1004413778718703654) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255348851) (lf 891803990382575654) (lf 8255348851) (lf 8255348851))) (node (node (lf 11476885643) (lf 734172510832263184) (lf 11476885643) (lf 11476885643)) (node (lf 59926403915789) (lf 9298239962830412316700) (lf 59926403915789) (lf 59926403915789)) (node (lf 2040021) (lf 14966030416) (lf 2040021) (lf 2040021)) (node (lf 8389615675) (lf 129757942218856) (lf 8389615675) (lf 8389615675))) (node (node (lf 46730922074131) (lf 864786796906020910) (lf 46730922074131) (lf 46730922074131)) (node (lf 1499289) (lf 8855401020266358947884) (lf 1499289) (lf 1499289)) (node (lf 7047258149) (lf 9002956938666584981512) (lf 7047258149) (lf 7047258149)) (lf 1056889)) (node (node (lf 51129505521677) (lf 6420241635954756255760) (lf 51129505521677) (lf 51129505521677)) (node (lf 581699) (lf 860280996443275272) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 81369229656084) (lf 15772246187) (lf 15772246187)) (lf 3309863))) (node (node (node (lf 13221798021) (lf 3178857) (lf 13221798021) (lf 13221798021)) (node (lf 6715398561535624495238) (lf 7600815248872875294748) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 102158438020455122562727954) (lf 1564732) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867093) (lf 11409260586) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3154255887) (lf 837759151089598488) (lf 3154255887) (lf 3154255887)) (node (lf 11142328850567594819598) (lf 7084387486198430908456) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1126021967331868826) (lf 74772964802568) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727732084845) (lf 6174670908) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1677910035) (lf 1135009371618508858) (lf 1677910035) (lf 1677910035)) (node (lf 33539064487979) (lf 8855274924974350483510) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892455) (lf 11408850956) (lf 1892455) (lf 1892455)) (lf 3285391)) (node (node (lf 221199) (lf 7084387473004291375120) (lf 221199) (lf 221199)) (node (lf 14295801989) (lf 1062972116733624328) (lf 14295801989) (lf 14295801989)) (node (lf 139104396091565) (lf 97867541135396) (lf 139104396091565) (lf 139104396091565)) (lf 3473719))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 9150359765465805717532) (lf 128104447402121) (lf 128104447402121)) (node (lf 46734814781461) (lf 15839256684) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 13288128572) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898509) (lf 864780749122306076) (lf 44531361898509) (lf 44531361898509)) (node (lf 12550824083) (lf 8855392010868080934952) (lf 12550824083) (lf 12550824083)) (node (lf 8657805393) (lf 6272640657369000624136) (lf 8657805393) (lf 8657805393)) (lf 1153060609606975724)) (node (node (lf 13745439023113) (lf 1117024659922944112) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004372998078618) (lf 9150512907644345892928) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1908841) (lf 97862709297164) (lf 1908841) (lf 1908841)) (lf 3457297)) (node (node (lf 1318945) (lf 8855391997673941401616) (lf 1318945) (lf 1318945)) (node (lf 1908935) (lf 14966489108) (lf 1908935) (lf 1908935)) (node (lf 16175194343) (lf 1062939679261163556) (lf 16175194343) (lf 16175194343)) (lf 3473729)))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 7600815246673852039192) (lf 352291) (lf 352291)) (node (lf 1654980) (lf 1004413778584485924) (lf 1654980) (lf 1654980)) (node (lf 13577380161132323209296) (lf 765703200144965670) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1138699) (lf 3391869) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 8855364982673246896156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1540278906820018198) (lf 1004418178912763974) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 1693423836756623464) (lf 13556645962) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 5570453523) (lf 819749701120606252) (lf 5570453523) (lf 5570453523)) (node (lf 65424633258007) (lf 9150422824656682041388) (lf 65424633258007) (lf 65424633258007)) (node (lf 1990887) (lf 801715506637062152) (lf 1990887) (lf 1990887)) (lf 2023663)) (node (node (lf 10537361547) (lf 9150287701274697891856) (lf 10537361547) (lf 10537361547)) (node (lf 1581247) (lf 9150666044325327929434) (lf 1581247) (lf 1581247)) (node (lf 7449976939) (lf 7231871355800711905300) (lf 7449976939) (lf 7449976939)) (lf 3440927))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 7822347312344609701912) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8781650092016033906830) (lf 1044957720237375526) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 1098969576328626214) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944059559947) (lf 819744752043212816) (lf 15944059559947) (lf 15944059559947)) (node (lf 11611226276) (lf 7084324435803647606824) (lf 11611226276) (lf 11611226276)) (node (lf 1794139) (lf 1062972121699680338) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 1044932977064640562) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182981044251920580612) (lf 1116988376039227438) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12282306713) (lf 9150666019036560490540) (lf 12282306713) (lf 12282306713)) (node (lf 7852564549) (lf 81369229328396) (lf 7852564549) (lf 7852564549)) (lf 1056833)) (node (node (lf 51131384569869) (lf 7600833256674315042832) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630403) (lf 105012487749640) (lf 1630403) (lf 1630403)) (node (lf 13429734148749317144620) (lf 6272640672762163413028) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3260715))) (node (node (node (lf 4764803079) (lf 3342697) (lf 4764803079) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 8855193845887406506012) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605361377491) (lf 13289119814) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724918087124272316500) (lf 882798990016872490) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5301985295) (lf 954846689523949592) (lf 5301985295) (lf 5301985295)) (node (lf 1071961176664260774) (lf 8855274917277769089064) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8389369947) (lf 666607515668217864) (lf 8389369947) (lf 8389369947)) (node (lf 70926889558109) (lf 107758314192964) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 3691175955) (lf 981890282822516800) (lf 3691175955) (lf 3691175955)) (node (lf 67624059232299) (lf 7600923351756606799930) (lf 67624059232299) (lf 67624059232299)) (node (lf 7047274535) (lf 1062942977795899404) (lf 7047274535) (lf 7047274535)) (lf 3211529)) (node (node (lf 1319063) (lf 7822284257551779889168) (lf 1319063) (lf 1319063)) (node (lf 12027736550504384708614) (lf 105014769303564) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676909) (lf 111061680865316) (lf 15906676909) (lf 15906676909)) (lf 3391803))) (node (node (node (lf 22541129293831) (lf 3178869) (lf 22541129293831) (lf 22541129293831)) (node (lf 1044928033423917192) (lf 9150368772665060474908) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 64327672045589) (lf 1004411580500721714) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986798647) (lf 15570108476) (lf 7986798647) (lf 7986798647))) (node (node (lf 44532435656713) (lf 1080953531236483100) (lf 44532435656713) (lf 44532435656713)) (node (lf 133602945163411) (lf 9298122875837170237480) (lf 133602945163411) (lf 133602945163411)) (node (lf 193522637078560) (lf 747672310303211528) (lf 193522637078560) (lf 193522637078560)) (lf 140754468897004)) (node (node (lf 1261021641035644936) (lf 6198790635077291409424) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 35738222026781) (lf 9150666030031676768320) (lf 35738222026781) (lf 35738222026781)) (node (lf 13282196226605860044900) (lf 6174507020) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3195157)) (node (node (lf 270365) (lf 9150566924451595370512) (lf 270365) (lf 270365)) (node (lf 15637979273) (lf 1004413777510744084) (lf 15637979273) (lf 15637979273)) (node (lf 16040943791) (lf 8560172045895129923620) (lf 16040943791) (lf 16040943791)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 9297915701458217795608) (lf 1400995) (lf 1400995)) (node (lf 44535523139655) (lf 1062972118612672548) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011731837160) (lf 107763280150566) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5033271307) (lf 3383707) (lf 5033271307) (lf 5033271307)) (node (lf 33538124898341) (lf 8855392004271011168284) (lf 33538124898341) (lf 33538124898341)) (node (lf 16577650899) (lf 111063492853834) (lf 16577650899) (lf 16577650899)) (node (lf 16712114409) (lf 15570108496) (lf 16712114409) (lf 16712114409))) (node (node (lf 14161191059) (lf 963864889196724268) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503480342) (lf 8855301941074556616748) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1925283) (lf 1098953083654209544) (lf 1925283) (lf 1925283)) (lf 1958079)) (node (node (lf 14698111123) (lf 6862945479326081286160) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 122608834625599) (lf 1581121) (lf 1581121)) (node (lf 8255266891) (lf 9932603412) (lf 8255266891) (lf 8255266891)) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3473761) (lf 2483200005) (lf 2483200005)) (node (lf 56628540153895) (lf 8855392002071987912728) (lf 56628540153895) (lf 56628540153895)) (node (lf 7583965201) (lf 14966669354) (lf 7583965201) (lf 7583965201)) (node (lf 16443662515) (lf 9002956955159259398182) (lf 16443662515) (lf 16443662515))) (node (node (lf 80999653353768227677749252) (lf 1080953530431176720) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15839109284) (lf 8855211866882985787432) (lf 15839109284) (lf 15839109284)) (node (lf 67626206978123) (lf 666607512983797768) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980598971) (lf 8707809056576439468082) (lf 16980598971) (lf 16980598971))) (node (node (lf 117108525670547) (lf 927841589735833654) (lf 117108525670547) (lf 117108525670547)) (node (lf 2040001) (lf 7822284274044454305838) (lf 2040001) (lf 2040001)) (node (lf 16443580645) (lf 882795691481792524) (lf 16443580645) (lf 16443580645)) (lf 17249018097)) (node (node (lf 87971467575444) (lf 8855211853688846254096) (lf 87971467575444) (lf 87971467575444)) (node (lf 1459221260487139394) (lf 891817738707189768) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 139104396091627) (lf 747687704271306788) (lf 139104396091627) (lf 139104396091627)) (lf 3457327))) (node (node (node (lf 9597689991) (lf 3260781) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241161) (lf 6715389547731715719196) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929188018558074372242) (lf 655423) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549875) (lf 1044928579018293290) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892722831) (lf 1134996726496591896) (lf 13892722831) (lf 13892722831)) (node (lf 1466419) (lf 8855301938875533361192) (lf 1466419) (lf 1466419)) (node (lf 8389369941) (lf 6125057697579801018376) (lf 8389369941) (lf 8389369941)) (node (lf 68726792364093) (lf 9003074065242245660740) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10268893319) (lf 981897979403911246) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550665754) (lf 9298023806540972556346) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638257863) (lf 13288128524) (lf 15638257863) (lf 15638257863)) (lf 3457291)) (node (node (lf 1269911) (lf 7822347307946563190800) (lf 1269911) (lf 1269911)) (node (lf 15503909063) (lf 122608700391436) (lf 15503909063) (lf 15503909063)) (node (lf 7584211051) (lf 127554355527716) (lf 7584211051) (lf 7584211051)) (lf 3178813))) (node (node (node (lf 9740061023700435124228) (lf 3309941) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 58827831877675) (lf 7822257242551085383708) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916693) (lf 122608700391484) (lf 14295916693) (lf 14295916693)) (node (lf 16577880279) (lf 111063828348996) (lf 16577880279) (lf 16577880279))) (node (node (lf 87970662170760) (lf 783718705078321192) (lf 87970662170760) (lf 87970662170760)) (node (lf 1466517) (lf 9298239969427482083368) (lf 1466517) (lf 1466517)) (node (lf 827459) (lf 8560054936911655288840) (lf 827459) (lf 827459)) (lf 1007727)) (node (node (lf 10268876937) (lf 8855121781696298680336) (lf 10268876937) (lf 10268876937)) (node (lf 68723570860061) (lf 8043735292514105196622) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282196226605860028456) (lf 1098986069003108364) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3326229)) (node (node (lf 4362346513) (lf 9298275985030361579536) (lf 4362346513) (lf 4362346513)) (node (lf 58829979639883) (lf 122605479362580) (lf 58829979639883) (lf 58829979639883)) (node (lf 8855513644349823500462) (lf 945846087204864036) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3293509))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 155653) (lf 155653)) (node (lf 12953329821) (lf 7822122132363240767512) (lf 12953329821) (lf 12953329821)) (node (lf 14698537163) (lf 11006369828) (lf 14698537163) (lf 14698537163)) (node (lf 62129722695761) (lf 9002956954059747770404) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11342520455) (lf 3424633) (lf 11342520455) (lf 11342520455)) (node (lf 96218878664843) (lf 7822284264148849655836) (lf 96218878664843) (lf 96218878664843)) (node (lf 16443416725) (lf 122608700489796) (lf 16443416725) (lf 16443416725)) (node (lf 9150697582724241866934) (lf 129755526299716) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10738606216) (lf 981877088682983464) (lf 10738606216) (lf 10738606216)) (node (lf 2007205) (lf 9297942734051098345516) (lf 2007205) (lf 2007205)) (node (lf 876579) (lf 9127460872) (lf 876579) (lf 876579)) (lf 2105583)) (node (node (lf 1253513) (lf 6862891436130552741904) (lf 1253513) (lf 1253513)) (node (lf 11658630518499585654812) (lf 8043744303011894837332) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 136905372803301) (lf 127550328897548) (lf 136905372803301) (lf 136905372803301)) (lf 3490073))) (node (node (node (lf 1335435) (lf 3490135) (lf 1335435) (lf 1335435)) (node (lf 10773096719422698307588) (lf 7822203197156533583896) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 131405532717255) (lf 122606687060006) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663525096) (lf 134151559610406) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 80396297311661228071944203) (lf 92369916026920) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 59926403964941) (lf 8855419025868775440412) (lf 59926403964941) (lf 59926403964941)) (node (lf 1761493) (lf 115461539381328) (lf 1761493) (lf 1761493)) (node (lf 2040041) (lf 15570108508) (lf 2040041) (lf 2040041))) (node (node (lf 14161436819) (lf 1135001675037114412) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 8855392013067104190508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315726437) (lf 8707745983091911983112) (lf 7315726437) (lf 7315726437)) (lf 1056893)) (node (node (lf 1286173) (lf 8855193839290336739344) (lf 1286173) (lf 1286173)) (node (lf 1441222253865320480) (lf 860277697908342792) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15906726059) (lf 127553281785876) (lf 15906726059) (lf 15906726059)) (lf 3326245))) (node (node (node (lf 13221568645) (lf 3228003) (lf 13221568645) (lf 13221568645)) (node (lf 100617059360903) (lf 6346436651858344083484) (lf 100617059360903) (lf 100617059360903)) (node (lf 63228026216531) (lf 12819251250) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 108863060230186) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887652997286160605188) (lf 774708756306296856) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 61026049777679) (lf 7084369471799921393704) (lf 61026049777679) (lf 61026049777679)) (node (lf 120410684874907) (lf 74770817318920) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 1044942872669356092) (lf 16846119099) (lf 16846119099))) (node (node (lf 14295408773) (lf 927843788759089210) (lf 14295408773) (lf 14295408773)) (node (lf 16711688345) (lf 9150539919346505515054) (lf 16711688345) (lf 16711688345)) (node (lf 15906676901) (lf 11140382732) (lf 15906676901) (lf 15906676901)) (lf 3195139)) (node (node (lf 10738704532) (lf 9150368766067990708240) (lf 10738704532) (lf 10738704532)) (node (lf 1745093) (lf 122604673957896) (lf 1745093) (lf 1745093)) (node (lf 139104396091621) (lf 765702102780821540) (lf 139104396091621) (lf 139104396091621)) (lf 3309875))) (node (node (node (lf 13355835527) (lf 3375473) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402149) (lf 7895981168451274506268) (lf 128104447402149) (lf 128104447402149)) (node (lf 64327672045651) (lf 1826908) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980549861) (lf 127555295051826) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892968591) (lf 783715955829489692) (lf 13892968591) (lf 13892968591)) (node (lf 12550856883) (lf 9150512894450206359592) (lf 12550856883) (lf 12550856883)) (node (lf 1827035) (lf 738665111048454152) (lf 1827035) (lf 1827035)) (lf 139105067245805)) (node (node (lf 14429905047) (lf 1080980466318344227) (lf 14429905047) (lf 14429905047)) (node (lf 138001260044443) (lf 9298239979323086733370) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577781927) (lf 15570108428) (lf 16577781927) (lf 16577781927)) (lf 3293453)) (node (node (lf 1564815) (lf 9298086833846011674640) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 1004392886789505044) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449731119) (lf 90165322678308) (lf 7449731119) (lf 7449731119)) (lf 3375425)))) (node (node (node (node (lf 155659) (lf 3195211) (lf 155659) (lf 155659)) (node (lf 1335331) (lf 9297861658262689251352) (lf 1335331) (lf 1335331)) (node (lf 8634058124478159274122) (lf 122606552842276) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242088) (lf 8707908128071660404772) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11342585993) (lf 3187075) (lf 11342585993) (lf 11342585993)) (node (lf 102816082649227) (lf 7822347314543632957468) (lf 102816082649227) (lf 102816082649227)) (node (lf 65426781003847) (lf 1004413780866187334) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259515496) (lf 127556637229126) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3422724115) (lf 1116985074618228776) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 7084387488397454164012) (lf 1499191) (lf 1499191)) (node (lf 1990885) (lf 129751499767816) (lf 1990885) (lf 1990885)) (lf 2056431)) (node (node (lf 3959644179) (lf 7895909104260166680592) (lf 3959644179) (lf 3959644179)) (node (lf 516155) (lf 9150666041026793046100) (lf 516155) (lf 516155)) (node (lf 16175145129) (lf 9002749779680795328532) (lf 16175145129) (lf 16175145129)) (lf 3522845))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 11611218085) (lf 9297996766251510611992) (lf 11611218085) (lf 11611218085)) (node (lf 999912930287337614) (lf 122606687223846) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 91265639612454) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624369291) (lf 756694357259911184) (lf 13624369291) (lf 13624369291)) (node (lf 59927477723149) (lf 9298275991627431346204) (lf 59927477723149) (lf 59927477723149)) (node (lf 1745049) (lf 129757338239056) (lf 1745049) (lf 1745049)) (node (lf 8255332411) (lf 134155988795496) (lf 8255332411) (lf 8255332411))) (node (node (lf 46731190542357) (lf 954858784151683107) (lf 46731190542357) (lf 46731190542357)) (node (lf 2039991) (lf 9298122878036193493036) (lf 2039991) (lf 2039991)) (node (lf 7852630117) (lf 1044909887320719368) (lf 7852630117) (lf 7852630117)) (lf 8658034753)) (node (node (lf 33537050976269) (lf 6715389541134645952528) (lf 33537050976269) (lf 33537050976269)) (node (lf 614467) (lf 12818907144) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 1044916484390223892) (lf 1941613) (lf 1941613)) (lf 3522857))) (node (node (node (lf 882795696851320965) (lf 3211625) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 8486322024707362447522) (lf 7822176177757792567324) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605361361107) (lf 1826876) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528306045013) (lf 127554758180906) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5301739535) (lf 864780748853870616) (lf 5301739535) (lf 5301739535)) (node (lf 96218744414351) (lf 7600896320263237877800) (lf 96218744414351) (lf 96218744414351)) (node (lf 1126021967331803290) (lf 1044909887320064008) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727732084797) (lf 134148203872316) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1677910023) (lf 927847087293972544) (lf 1677910023) (lf 1677910023)) (node (lf 33539064487963) (lf 9298023804341949300790) (lf 33539064487963) (lf 33539064487963)) (node (lf 7449944167) (lf 93462515236876) (lf 7449944167) (lf 7449944167)) (lf 3293443)) (node (node (lf 188431) (lf 9150422809263519252496) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 1099000913752653832) (lf 1630279) (lf 1630279)) (node (lf 16175177901) (lf 11006345252) (lf 16175177901) (lf 16175177901)) (lf 3506487))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11342749833) (lf 9297933718055750565916) (lf 11342749833) (lf 11342749833)) (node (lf 64327135158293) (lf 16376127604) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147479) (lf 13556596796) (lf 8121147479) (lf 8121147479))) (node (node (lf 44531361898505) (lf 927831143905607708) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308986035) (lf 9150539916047970631720) (lf 16308986035) (lf 16308986035)) (node (lf 6241787937) (lf 91268592222216) (lf 6241787937) (lf 6241787937)) (lf 140754468946164)) (node (node (lf 18143619751945) (lf 1135039058432458864) (lf 18143619751945) (lf 18143619751945)) (node (lf 1126004372998013082) (lf 9298086860234290741312) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66528037642343) (lf 1044932977064558604) (lf 66528037642343) (lf 66528037642343)) (lf 3490065)) (node (node (lf 2214830105) (lf 9150539902853831098384) (lf 2214830105) (lf 2214830105)) (node (lf 1630345) (lf 1004400583371014164) (lf 1630345) (lf 1630345)) (node (lf 16175194319) (lf 1098968476816998436) (lf 16175194319) (lf 16175194319)) (lf 3506497)))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 7822176175558769311768) (lf 417827) (lf 417827)) (node (lf 1933514) (lf 122606553006116) (lf 1933514) (lf 1933514)) (node (lf 13577380161132188991568) (lf 8560054953404329705510) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 8633913990596238000266) (lf 9150512887853136592924) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1540295949585891350) (lf 122608834805830) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 1693423836756607080) (lf 127556905664586) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 10134659219) (lf 837764099630121004) (lf 10134659219) (lf 10134659219)) (node (lf 11437260579116744491030) (lf 7600923344060025405484) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1892547) (lf 8707664918298619166728) (lf 1892547) (lf 1892547)) (lf 2023647)) (node (node (lf 12550643867) (lf 9297861653864642740240) (lf 12550643867) (lf 12550643867)) (node (lf 1564859) (lf 9298239996915272777818) (lf 1564859) (lf 1564859)) (node (lf 7315742795) (lf 7748380189865518874644) (lf 7315742795) (lf 7315742795)) (lf 3473695))) (node (node (node (lf 1409392645) (lf 3375457) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 8855364980474223640600) (lf 1368103) (lf 1368103)) (node (lf 7583965263) (lf 1062972118746890278) (lf 7583965263) (lf 7583965263)) (node (lf 16577896691) (lf 7748515307749944885286) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944059559941) (lf 837759150552727568) (lf 15944059559941) (lf 15944059559941)) (node (lf 129753983303844) (lf 7600833269868454576168) (lf 129753983303844) (lf 129753983303844)) (node (lf 51133398278219) (lf 1099000918718709842) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 1062947375842558002) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182981046450943836164) (lf 1135002774548742190) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711606441) (lf 9298239971626505338924) (lf 16711606441) (lf 16711606441)) (node (lf 7852564517) (lf 747687700647411724) (lf 7852564517) (lf 7852564517)) (lf 17249050873)) (node (node (lf 85837127537679366701088780) (lf 7822194185559232315408) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663171) (lf 122604673794056) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314407980) (lf 91270471270436) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3309867))) (node (node (node (lf 4764852231) (lf 3178861) (lf 4764852231) (lf 4764852231)) (node (lf 1384489) (lf 9150341751067296202780) (lf 1384489) (lf 1384489)) (node (lf 133605092909203) (lf 14966898758) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936101522781798484) (lf 93464662868010) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9731956875) (lf 954870333587488792) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176664260750) (lf 9150422822457658785832) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6241869853) (lf 7231790284410349322248) (lf 6241869853) (lf 6241869853)) (node (lf 68727329366109) (lf 1098986069003206724) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838659603) (lf 1080969474624847936) (lf 5838659603) (lf 5838659603)) (node (lf 67624059232283) (lf 7822284280641524072506) (lf 67624059232283) (lf 67624059232283)) (node (lf 6912794663) (lf 11945787404) (lf 6912794663) (lf 6912794663)) (lf 3293449)) (node (node (lf 1319055) (lf 8855301925681393827856) (lf 1319055) (lf 1319055)) (node (lf 14430101703) (lf 1564684) (lf 14430101703) (lf 14430101703)) (node (lf 16980484269) (lf 11006509092) (lf 16980484269) (lf 16980484269)) (lf 3440955))) (node (node (node (lf 13745036271621) (lf 3195253) (lf 13745036271621) (lf 13745036271621)) (node (lf 1400875) (lf 7822239228152575868956) (lf 1400875) (lf 1400875)) (node (lf 64327135043605) (lf 1004413779524010034) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 15838576700) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035172900632860393480) (lf 1116982328255512604) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 133603213598867) (lf 8855419032465845207080) (lf 133603213598867) (lf 133603213598867)) (node (lf 843877) (lf 747672311108517896) (lf 843877) (lf 843877)) (lf 1056887)) (node (node (lf 1261025489527685128) (lf 6346364587667236257808) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 68723839311931) (lf 9298239982621621616704) (lf 68723839311931) (lf 68723839311931)) (node (lf 13282160193960349040680) (lf 127550328635404) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3227925)) (node (node (lf 2214797329) (lf 9298140877041540218896) (lf 2214797329) (lf 2214797329)) (node (lf 1908873) (lf 105013293219860) (lf 1908873) (lf 1908873)) (node (lf 16040911055) (lf 8707745998485074772004) (lf 16040911055) (lf 16040911055)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3277139) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 7084324427007554584600) (lf 1466531) (lf 1466531)) (node (lf 61028331806791) (lf 1099000915631702052) (lf 61028331806791) (lf 61028331806791)) (node (lf 1153054011731837160) (lf 108862791794726) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 2885804043) (lf 3408255) (lf 2885804043) (lf 2885804043)) (node (lf 24741897609229) (lf 9150539909450900865052) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134423) (lf 122609103142986) (lf 14430134423) (lf 14430134423)) (node (lf 16712114409) (lf 15838576720) (lf 16712114409) (lf 16712114409))) (node (node (lf 12013723795) (lf 981879287706239020) (lf 12013723795) (lf 12013723795)) (node (lf 12282388647) (lf 9150449846254446313516) (lf 12282388647) (lf 12282388647)) (node (lf 1990851) (lf 882780299124572168) (lf 1990851) (lf 1990851)) (lf 9445859000902036996286)) (node (node (lf 12550627467) (lf 7084306408210998558736) (lf 12550627467) (lf 12550627467)) (node (lf 1441187619047702560) (lf 122609103093823) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7181262891) (lf 107762072190996) (lf 7181262891) (lf 7181262891)) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3490145) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 9150539907251877609496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1513271052884099088) (lf 1004410480452206634) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577880275) (lf 1044926379995136038) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887580933094851559428) (lf 1116982327450206224) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1433647) (lf 9150359772062875484200) (lf 1433647) (lf 1433647)) (node (lf 67626072694811) (lf 738665108095467528) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846315739) (lf 1044932977064902706) (lf 16846315739) (lf 16846315739))) (node (node (lf 14295408787) (lf 981884785264377910) (lf 14295408787) (lf 14295408787)) (node (lf 1384601) (lf 7822347324439237607470) (lf 1384601) (lf 1384601)) (node (lf 15638241477) (lf 90166127788044) (lf 15638241477) (lf 15638241477)) (lf 17248952513)) (node (node (lf 87971467575444) (lf 9150359758868735950864) (lf 87971467575444) (lf 87971467575444)) (node (lf 1459212463387459588) (lf 1004411577682149384) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16175177963) (lf 93469494558756) (lf 16175177963) (lf 16175177963)) (lf 3506479))) (node (node (node (lf 10134560903) (lf 3309933) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 6862963500321660567580) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929206032956583854226) (lf 1564752) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662549) (lf 1062942977796309034) (lf 16443662549) (lf 16443662549))) (node (node (lf 11745222795) (lf 756694358065217564) (lf 11745222795) (lf 11745222795)) (node (lf 32439284424723) (lf 9150449844055423057960) (lf 32439284424723) (lf 32439284424723)) (node (lf 6241820701) (lf 6272631650169745866760) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672658419804) (lf 127550328897616) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159251) (lf 1080977171206242382) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 9298086856935755857978) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638257831) (lf 13556596748) (lf 15638257831) (lf 15638257831)) (lf 3178765)) (node (node (lf 1269903) (lf 7896134284241535614992) (lf 1269903) (lf 1269903)) (node (lf 14430036103) (lf 14965932044) (lf 14430036103) (lf 14430036103)) (node (lf 7584211023) (lf 129753378816036) (lf 7584211023) (lf 7584211023)) (lf 3244349))) (node (node (node (lf 9740061028098481635332) (lf 3342709) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 32438747488267) (lf 8855274910680699322396) (lf 32438747488267) (lf 32438747488267)) (node (lf 117112149942421) (lf 122608834625596) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880247) (lf 13153992772) (lf 16577880247) (lf 16577880247))) (node (node (lf 87970662170760) (lf 819747502097350696) (lf 87970662170760) (lf 87970662170760)) (node (lf 2007219) (lf 9298275998224501112872) (lf 2007219) (lf 2007219)) (node (lf 876647) (lf 97865662087176) (lf 876647) (lf 876647)) (lf 974959)) (node (node (lf 10268876937) (lf 6198808649475800924176) (lf 10268876937) (lf 10268876937)) (node (lf 35738221912093) (lf 8855392031758801862734) (lf 35738221912093) (lf 35738221912093)) (node (lf 136905372803303) (lf 111056849027084) (lf 136905372803303) (lf 136905372803303)) (lf 3375385)) (node (node (lf 270353) (lf 6198808653873847435288) (lf 270353) (lf 270353)) (node (lf 58829174300683) (lf 1062972117538930708) (lf 58829174300683) (lf 58829174300683)) (node (lf 1974385) (lf 90166128148516) (lf 1974385) (lf 1974385)) (lf 3342661))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 286725) (lf 286725)) (node (lf 12953329817) (lf 8043483061248158040088) (lf 12953329817) (lf 12953329817)) (node (lf 15772278987) (lf 12819136548) (lf 15772278987) (lf 15772278987)) (node (lf 70926084186193) (lf 1044925280483508260) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 9731907717) (lf 3449251) (lf 9731907717) (lf 9731907717)) (node (lf 129204361732267) (lf 8855301932278463594524) (lf 129204361732267) (lf 129204361732267)) (node (lf 134704470204565) (lf 1004418178778546244) (lf 134704470204565) (lf 134704470204565)) (node (lf 2039929) (lf 134153572876356) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 1080956280485314600) (lf 1204243) (lf 1204243)) (node (lf 2007189) (lf 7084369473998944649260) (lf 2007189) (lf 2007189)) (node (lf 106994141370981130044981282) (lf 115457848393736) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2105567)) (node (node (lf 1269787) (lf 7084252365015470014480) (lf 1269787) (lf 1269787)) (node (lf 11658900734477227884572) (lf 8855401042256591503444) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16175145189) (lf 90169885884436) (lf 16175145189) (lf 16175145189)) (lf 3522841))) (node (node (node (lf 1597579) (lf 3539287) (lf 1597579) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 7822239225953552613400) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 113813078204559) (lf 1004410480183771174) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 801731997163995174) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 95668450910254) (lf 11476787339) (lf 11476787339)) (node (lf 33538124849165) (lf 9298140883638609985564) (lf 33538124849165) (lf 33538124849165)) (node (lf 2040023) (lf 122609640030288) (lf 2040023) (lf 2040023)) (node (lf 2056315) (lf 15838576732) (lf 2056315) (lf 2056315))) (node (node (lf 7748434236364146507923) (lf 819750800632234030) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581239) (lf 9150539918246993887276) (lf 1581239) (lf 1581239)) (node (lf 7852597349) (lf 9002893888271801679880) (lf 7852597349) (lf 7852597349)) (lf 8658067521)) (node (node (lf 15944730714125) (lf 9150341744470226436112) (lf 15944730714125) (lf 15944730714125)) (node (lf 140750441922720) (lf 1004392885984198664) (lf 140750441922720) (lf 140750441922720)) (node (lf 16040943787) (lf 129752305074196) (lf 16040943787) (lf 16040943787)) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3260771) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 6862945485923151052828) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020456222141603906) (lf 14966734898) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9224480056519836713138) (lf 111062083518506) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 878296495538143256) (lf 1171471) (lf 1171471)) (node (lf 11142328850567594852390) (lf 8855256902879259574312) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1126021967331868874) (lf 882780298318807048) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9298289549712696230074) (lf 1062957271447273532) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7822122132367603810436) (lf 1080966176089964602) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1116998272919339160) (lf 9298113871936450363438) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 16443547845) (lf 91263491948556) (lf 16443547845) (lf 16443547845)) (lf 3219847)) (node (node (lf 270359) (lf 6863008529720864587792) (lf 270359) (lf 270359)) (node (lf 1876165) (lf 1004418174752014344) (lf 1876165) (lf 1876165)) (node (lf 16175177957) (lf 8560054952304818077732) (lf 16175177957) (lf 16175177957)) (lf 3359031))) (node (node (node (lf 11208417415) (lf 3408241) (lf 11208417415) (lf 11208417415)) (node (lf 11342766217) (lf 8043555121041219354652) (lf 11342766217) (lf 11342766217)) (node (lf 51132995624981) (lf 15570821224) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549845) (lf 129754318340146) (lf 16980549845) (lf 16980549845))) (node (node (lf 7600842263877932630150) (lf 819744752848519196) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12282388627) (lf 9298086847040151207976) (lf 12282388627) (lf 12282388627)) (node (lf 1827031) (lf 738665111853760520) (lf 1827031) (lf 1827031)) (lf 141304224719085)) (node (node (lf 7896026202252887867526) (lf 1080980466318344259) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 855786745484361882) (lf 9298276008120105762874) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15503777959) (lf 15838576652) (lf 15503777959) (lf 15503777959)) (lf 3326221)) (node (node (lf 1826959) (lf 7896161305839299887120) (lf 1826959) (lf 1826959)) (node (lf 1630405) (lf 1004393986301149204) (lf 1630405) (lf 1630405)) (node (lf 110620845065368920025317422) (lf 90166127984676) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3408193)))) (node (node (node (node (lf 548875) (lf 3244363) (lf 548875) (lf 548875)) (node (lf 303139) (lf 6346436649659320827928) (lf 303139) (lf 303139)) (node (lf 15906463941) (lf 1004410480049553444) (lf 15906463941) (lf 15906463941)) (node (lf 13577312605488510992464) (lf 9003056033251550101540) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11342651529) (lf 3219847) (lf 11342651529) (lf 11342651529)) (node (lf 6862972516324592599178) (lf 7896134290838605381660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 47834326425623) (lf 108864469598278) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693423836756623476) (lf 129755660517446) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 5570207763) (lf 1134999476013858856) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 7822257251347178405932) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876131) (lf 134149546344456) (lf 1876131) (lf 1876131)) (lf 2056415)) (node (node (lf 6107389979) (lf 8043483056850111528976) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 9298239993616737894484) (lf 516151) (lf 516151)) (node (lf 9150666052579048063144) (lf 91269397528596) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359007))) (node (node (node (lf 1409359877) (lf 3539291) (lf 1409359877) (lf 1409359877)) (node (lf 11342749829) (lf 9150449835259330035736) (lf 11342749829) (lf 11342749829)) (node (lf 1071978770998050958) (lf 1004418176765280294) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 1044926379994873894) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624500363) (lf 774708755769425936) (lf 13624500363) (lf 13624500363)) (node (lf 11068532865973856059404) (lf 6715389554328785485864) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 2039961) (lf 134155384815696) (lf 2039961) (lf 2039961)) (node (lf 8255266907) (lf 134156257230956) (lf 8255266907) (lf 8255266907))) (node (node (lf 10182728842672787832836) (lf 954858784151855150) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953510057) (lf 8855419034664868462636) (lf 12953510057) (lf 12953510057)) (node (lf 7315693637) (lf 738671705165299724) (lf 7315693637) (lf 7315693637)) (lf 1056881)) (node (node (lf 51129237020685) (lf 6862963493724590800912) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 14966390792) (lf 680003) (lf 680003)) (node (lf 68727060930605) (lf 8707745989688981749780) (lf 68727060930605) (lf 68727060930605)) (lf 3162411))) (node (node (node (lf 1006706695) (lf 3228009) (lf 1006706695) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 7895963154052764991516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120410819158163) (lf 13154902084) (lf 120410819158163) (lf 120410819158163)) (node (lf 112434676557187077582389332) (lf 129753781469226) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5301723147) (lf 954846689523687448) (lf 5301723147) (lf 5301723147)) (node (lf 131403384971431) (lf 7822257249148155150376) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956382669815962) (lf 6051198663690790535176) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732019261) (lf 1099005860212703292) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3691192343) (lf 954868685058244672) (lf 3691192343) (lf 3691192343)) (node (lf 67624059232307) (lf 7822347328837284118582) (lf 67624059232307) (lf 67624059232307)) (node (lf 7986815079) (lf 882798990016725004) (lf 7986815079) (lf 7986815079)) (lf 3318163)) (node (node (lf 10551816850932691550222) (lf 9297996761853464100880) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 47834057990151) (lf 122606552645644) (lf 47834057990151) (lf 47834057990151)) (node (lf 16980484325) (lf 107763145932836) (lf 16980484325) (lf 16980484325)) (lf 3522871))) (node (node (node (lf 1122313) (lf 3506545) (lf 1122313) (lf 1122313)) (node (lf 15637749925) (lf 7600842270470639566876) (lf 15637749925) (lf 15637749925)) (node (lf 64327672045637) (lf 16376389748) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147447) (lf 655420) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143082815497) (lf 954852741669879836) (lf 18143082815497) (lf 18143082815497)) (node (lf 16308920467) (lf 9298113868637915480104) (lf 16308920467) (lf 16308920467)) (node (lf 193522637176864) (lf 6567788562548890320904) (lf 193522637176864) (lf 193522637176864)) (lf 140754468946156)) (node (node (lf 10330320810210796666888) (lf 1135043456478969976) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9224227823600260169882) (lf 8855392024062220468288) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66527500754985) (lf 107756703416332) (lf 66527500754985) (lf 66527500754985)) (lf 3522833)) (node (node (lf 2214830097) (lf 9298113855443775946768) (lf 2214830097) (lf 2214830097)) (node (lf 1908933) (lf 1004410478975811604) (lf 1908933) (lf 1908933)) (node (lf 16175194287) (lf 7748515306650433257508) (lf 16175194287) (lf 16175194287)) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 8855193843688383250456) (lf 1351843) (lf 1351843)) (node (lf 1933508) (lf 1004418176631062564) (lf 1933508) (lf 1933508)) (node (lf 132507192107241) (lf 97867675353126) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1812045835) (lf 3539325) (lf 1812045835) (lf 1812045835)) (node (lf 8633913991695749628042) (lf 7896161312436369653788) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1540295949585793046) (lf 1062972120894373958) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16712130793) (lf 14093533264) (lf 16712130793) (lf 16712130793))) (node (node (lf 10403094675) (lf 864785697394393132) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 7822284272944942678060) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1892515) (lf 882780298319200264) (lf 1892515) (lf 1892515)) (lf 2023615)) (node (node (lf 14698127515) (lf 6346436645261274316816) (lf 14698127515) (lf 14698127515)) (node (lf 1564855) (lf 122605479125012) (lf 1564855) (lf 1564855)) (node (lf 7315742763) (lf 9002758786880050085908) (lf 7315742763) (lf 7315742763)) (lf 3490079))) (node (node (node (lf 2483134469) (lf 3408225) (lf 2483134469) (lf 2483134469)) (node (lf 30239724216359) (lf 7896161310237346398232) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465169) (lf 1099000915765919782) (lf 5436465169) (lf 5436465169)) (node (lf 16846332147) (lf 9002893904764476096550) (lf 16846332147) (lf 16846332147))) (node (node (lf 24740152582149) (lf 864780748316999696) (lf 24740152582149) (lf 24740152582149)) (node (lf 129753983303844) (lf 7822194198753371848744) (lf 129753983303844) (lf 129753983303844)) (node (lf 67626206978131) (lf 129757338239068) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980599019) (lf 8707746006181656166450) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182981046451145187332) (lf 837769597188259894) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1581225) (lf 7822239238048180518958) (lf 1581225) (lf 1581225)) (node (lf 6778560549) (lf 11006148620) (lf 6778560549) (lf 6778560549)) (lf 17249050865)) (node (node (lf 85837127663781805736280084) (lf 7895981161854204739600) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 882810539452432392) (lf 1728707) (lf 1728707)) (node (lf 13429788191944845590572) (lf 747687702123823140) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3391789))) (node (node (node (lf 4764917767) (lf 3195245) (lf 4764917767) (lf 4764917767)) (node (lf 22542605918217) (lf 9297915703657241051164) (lf 22542605918217) (lf 22542605918217)) (node (lf 8929206034056162730178) (lf 13557555274) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724936103172250566740) (lf 1044928579018129450) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 9731956871) (lf 1080953530968047640) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176664227982) (lf 9297996775047603634216) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133398294557) (lf 7748299118475156291592) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366077) (lf 8707908145663846449220) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838921751) (lf 1116998271643877440) (lf 5838921751) (lf 5838921751)) (node (lf 32439015923739) (lf 8855301948771138011194) (lf 32439015923739) (lf 32439015923739)) (node (lf 16040927463) (lf 491532) (lf 16040927463) (lf 16040927463)) (lf 3326217)) (node (node (lf 1564833) (lf 9150449830861283524624) (lf 1564833) (lf 1564833)) (node (lf 15503843527) (lf 1826828) (lf 15503843527) (lf 15503843527)) (node (lf 9298240007368016167084) (lf 115459727441956) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3506491))) (node (node (node (lf 22541666230281) (lf 3228021) (lf 22541666230281) (lf 22541666230281)) (node (lf 32438747504683) (lf 9150404801462079504412) (lf 32438747504683) (lf 32438747504683)) (node (lf 14295916741) (lf 1004418177570586674) (lf 14295916741) (lf 14295916741)) (node (lf 16712130803) (lf 16375513148) (lf 16712130803) (lf 16712130803))) (node (node (lf 10035389081661512728588) (lf 1134996726765027356) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 8929061901273685835922) (lf 9150566937645734903848) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 876645) (lf 93467615510536) (lf 876645) (lf 876645)) (lf 1056879)) (node (node (lf 1261025489527668744) (lf 7600743184681767469072) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 33539064438813) (lf 9298276011418640646208) (lf 33539064438813) (lf 33539064438813)) (node (lf 13282196222757368004648) (lf 107758314094604) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3277077)) (node (node (lf 4362346521) (lf 9150666003643397701648) (lf 4362346521) (lf 4362346521)) (node (lf 127556637982856) (lf 122605479264276) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040911023) (lf 9002893903664964468772) (lf 16040911023) (lf 16040911023)) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 7822194189957278826520) (lf 1351717) (lf 1351717)) (node (lf 44535523106831) (lf 12819152934) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507124990184) (lf 11140726822) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 2885902347) (lf 3441023) (lf 2885902347) (lf 2885902347)) (node (lf 59926403964965) (lf 9298113862040845713436) (lf 59926403964965) (lf 59926403964965)) (node (lf 16577650887) (lf 1004418179181199434) (lf 16577650887) (lf 16577650887)) (node (lf 2040053) (lf 16375513168) (lf 2040053) (lf 2040053))) (node (node (lf 14161207443) (lf 1080958479508570156) (lf 14161207443) (lf 14161207443)) (node (lf 12282290327) (lf 9298023798844391161900) (lf 12282290327) (lf 12282290327)) (node (lf 1990819) (lf 7748515291257270468616) (lf 1990819) (lf 1990819)) (lf 2105473)) (node (node (lf 14698111115) (lf 7600815242275805528080) (lf 14698111115) (lf 14698111115)) (node (lf 1441222253865320508) (lf 14965932095) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 16040960235) (lf 9932767252) (lf 16040960235) (lf 16040960235)) (lf 3227941))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 9298113859841822457880) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728595) (lf 891817740988891178) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 97867943788586) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887652990688889487364) (lf 1116999919636250640) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 25841409253391) (lf 9297933724652820332584) (lf 25841409253391) (lf 25841409253391)) (node (lf 12765696388745191374874) (lf 747672307484426248) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846315707) (lf 1062947375842820146) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537345173) (lf 1080963977066709046) (lf 10537345173) (lf 10537345173)) (node (lf 2039977) (lf 7896161322331974303790) (lf 2039977) (lf 2039977)) (node (lf 15638241445) (lf 1044925280483049484) (lf 15638241445) (lf 15638241445)) (lf 1157563659344281792)) (node (node (lf 87971467575444) (lf 9297933711458680799248) (lf 87971467575444) (lf 87971467575444)) (node (lf 1459221259480481796) (lf 909832137216704520) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980484331) (lf 765702100633337892) (lf 16980484331) (lf 16980484331)) (lf 3162419))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (node (lf 1333122667058085924) (lf 7084324429206577840156) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 8929206034056095482002) (lf 1826896) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980582645) (lf 11945869362) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892706443) (lf 774704900767768604) (lf 13892706443) (lf 13892706443)) (node (lf 63225878470707) (lf 9298023796645367906344) (lf 63225878470707) (lf 63225878470707)) (node (lf 8389369885) (lf 90169080578056) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658288700) (lf 1062977062656868444) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429642899) (lf 1135020366734786638) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 8855392020763685584954) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911047) (lf 655372) (lf 16040911047) (lf 16040911047)) (lf 3195149)) (node (node (lf 1564827) (lf 8043708236831480463376) (lf 1564827) (lf 1564827)) (node (lf 15503777927) (lf 14966030348) (lf 15503777927) (lf 15503777927)) (node (lf 7584210991) (lf 134151425392676) (lf 7584210991) (lf 7584210991)) (lf 3277117))) (node (node (node (lf 9740061028098951421958) (lf 3252619) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 90068884478223274941366282) (lf 9150422815860589019164) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134704470319253) (lf 14965932092) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781975) (lf 115461874925636) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731948680) (lf 837761900606865448) (lf 9731948680) (lf 9731948680)) (node (lf 12013838485) (lf 6862972516317008347180) (lf 12013838485) (lf 12013838485)) (node (lf 942183) (lf 9127297032) (lf 942183) (lf 942183)) (lf 14093889000144529899582)) (node (node (lf 1253525) (lf 6346382602065745772560) (lf 1253525) (lf 1253525)) (node (lf 68723839311917) (lf 9150539936938691559502) (lf 68723839311917) (lf 68723839311917)) (node (lf 16175145191) (lf 1098989367538040844) (lf 16175145191) (lf 16175145191)) (lf 3408153)) (node (node (lf 532513) (lf 6346382606463792283672) (lf 532513) (lf 532513)) (node (lf 12175256455500754599946) (lf 1099000914557960212) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856946281) (lf 1044925280483409956) (lf 62129856946281) (lf 62129856946281)) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p26672 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x93610c824c84a70864129429584360a5222fc3b708bd11661db84588497086412544a389ce128a17bc21d05ed0a5e10d829687cb0ecc1f2445d876e11727fdc5ed1ddd133e27284ce8997139426544c989ca1322266c4e509993f7e1d98fde9f670edc7d94f9d84363e727fcc2051f0516d610c85b49fef17bc3114ff582e23fce41c8781910e1e0216ac24b04a2158416a4ff185a2038406c80908f231e440e74825907e20923e4c8870f913fbe2f7861c9fdb0a0c1b34feb832a06ea7f4c6531fcf0f047f2c7fb10f5365e0868e3a9b27364c6cb4fe3840a0e9a103c207074d3f863bc887a9fbf01ac2b383e49fbb038406e802887830ea41e04fdb8e6613ba7eccda31c6b39c40d68d629b2b1ae4376445b876e116a6c9cd931b2a11d471a4d9388da11a46c94fd7873203647874fd58a1208ca7e9c2170aba3dbc00982509fa321040db878d8fe21e327d7c1ff1f5d3f3e35d83688bd317ac2f485209f9b20e4442c88711093f2e0f984dd09dd3f262ae858e8a93017c0208090809715240254e3b875200f40998ef10781116e322845a96272c4c5448a7f06e229aa71bc1930375365e6cb8e3b08d638da7e3cbff196a11ac6454ea39d0e36a42358ea288b7049422d4faf8e6613bc7a983a2963b0ed42d5852096273ebc58e837316250dae1ca836a9f8b010c02f80909f87046c22e4fc19f623ed27dfc041028e3ef600e80909f77139c2584fb985ee00a41468fb7833a0db27dac05f04a13ece27284e708ad3ec62b285610e390b8610a82e09f5f0ddc1be8b589f5b0ab469b4fab876e046c22d4fa98d760daa7d3c3b708b53e96428875590661d52405c2190aba09323dcc80b0f713e8e06582ca86db0e541b64fa1872a1aec1b64f9f832a07027cec5ab015e0a527cdc20302010b5e1cc82d69f3314a42bb4f9785a63e562fb85f30a410ef61d483bc9f27084c04c82809f2314a41e0474f875a16743a78f8a9f1f00e41e14f8d872a18dc31d83689f17084c0518280878714bc1e147fb90661fea78ec10f007611b478e8f1702651de641987789f130ea40d78f211e923bc63fe877b8fc61dea025c04b0465211628885130d8d1ec62b38ef08f531c3438783d508551dae39c86ee8ce310ec0fe872f0bbe0e440658349106a20ec44d886d0f1e1ee444c876b10d63e1c16580f701f2184430982750aa6014404c802d0b2e149414087b50f6220cc43f874d108a1ea40088507047e054c33881cf0dfe061c353836c9f0f177c1c880cb0591219e449889510cd3e1606c81009f071ce41d34f818bbe16bc30843a18e4e0e827bfc72f087613c27bec209074d3dee1d4852f077d3cce04c8f329dff14b477f4f798d6e1cd438e47bf876613a427383e4820b22343df40ff820a075407f4f779b9e095c70d4f75824a117a18cc38f06313dce01983bf00f23dc63a987f49edf14fc1194f4f87163d3a7b6c033077d3dae1d9806501ca0f927b4c31d1de13d9e44d87b89ecb20dc3c4c8950f113d8e40588128d6f1adc35a85209ec3375470f82571a0908ce10b8232849f08641274ef184323bc27afc53b0d3a163a7aec6b90ddd3d6e2ef86129eb3177c11b82ca885f13a4072842e9eaf1af422684ca9eab13c47a9c7ed107b20fc41e4f51871e3d3e0ff83a49e9b0e5436185e90e393d2e27283950d8a1c720e2c0d9041203ea0e1c1c303a20712796c5071e5a16da7a4c475021a04d27a3c52b04513d162aa805907a5145605585170a2a144414b819900513d0e113807b1e831e743a9c88f0ea53cfe2f786209e7b21643cf4f3b841e09741144f39903e226c3be4f3784ba089a79ac6d50b6d3cce01680f1017d3cc63a187f29e5f141c796c855111a210a795c6d508e61952791c20f006e3c8a794c20f053608aa793c3bf0b6e3c963fb885990fe21623a5c74b10f21952791c2ab04553c86299803d08ea0f0a78fc46d021e04d278ec53504553c6e0f981cf09de1e3c44d88349e3304d478bc7a10eef218c3bb4f1582a219b40ba86931e271e1441f88889e2317b431040278b4a148401382949e1f17bc16b46a1871e053c337831b0d261a5e3e3889b1101189629082950d7e0bb41b545b98d2e1a8438e45b58aba09a418f806704a113de2dc84f70b69187e30f87050c493c3627e85749e17045c08a81e89e131efc4468872885f17e42174f0787320b52782c4e90bf210ca379c2a31b891bc637887010de53c0e0348028902313a421748079066201a405c89b10c91ffe446880a8e871d0c3ff4007800e00144084f018ffe223442547af911a1eba406c80110193bfe36b85b68c9f212c439864e903b1d2c40e484d8aa20f423a3c7471099193e2bb84ff0c9d20461a5862f05c51f0e3a587c290031d1c400474f88021d3c3da42d187320b423a7c74f10211e9e44687a69dfb1f0477dc87f0f613be641d8ef790da1daa77ac15f02c600a20adc16102ba00a20acc15b02b200a21d3c393074d3bce31085390c453bc603582509ddf1394202842e91231f4444d889087470e2c1d14eed854a36f2775c1d303b60702010c219004214541294ee983aa07740e04227841e089a773c7090e0206541b54ee59cea18147394e679cce18147324d2f8e121c1c031806703d132ee7728cbb005a00c46974cbb9dca333c01b8cba9dcb00bc01a803b19793b8e15182a91b79) (q (ReplayFast.packedGroup 6 0x3e285ac0cd01ed42ce83683c09f8317740668fc0a1133a741548dd4a10b422414183a703a2075484250b183aa0e9a178c24505e200a2857c73d1ef9420e0c49082a15b06440c98028a1070dec8414f8384123e0a855c197038142a677b879290cb219430850a7832a3e82852c76710bd428e8438f7ea14309dc720509f8cf61c7284ec6bf06d618fe31f871ca13708142f2c73d074d0b262f282c89f3f08147cf50998aee425e3a3879ca12b1fb4849c83d09e542461c083a08bc70dec2f1508f819603da846c4df0e4a13c2845c739040d422614187010e0a0db40ee905ea10f20ec4358ef7106a3d9c06585df1eb6223c12d80f8a10b417c386836ca1071aac1ae50818b4a0a4283ec72720f941fe39e8622a0fb0e8c37088630fcd3fee7fd840501c6037c264844f00511d7e3a3875ea0f71ae40cb9044a0f3408c308507789e63fcc0ba50118e5e40447bf507587f210823b4c0b90ed1416e2e4905aa0e714dc838c03f077641be114906d8f4a1ff2835cef909e51da6065827701ee3e1c7b38768a0d30e8c8108174a0cf137c817c1f3087602e47bf902f1076072c77b80f69e6719d40ab84968fa3173430f45e38d5606241c684df0e4a07cc41a88370fa21e24431835d06b606dc0dc86e10dbe3ccc04c85970c5e04342d988550f5e04143cb827f05c219cc2f18798a0cb10ec7aa50298bba40a2831c0d70205418606c905f85063c1a82ec1a10999416e2c6861e912f1b843c6c78d112d416604680fe9f0316347c0505784ae03d282ac18f0981414e1eb8520a0a3017c127504f8aba093a826c15102e9412e0cb84cca093077407e50478d521302822c4050999410e29882ab1e46410679e85b6a05f07cc817503f840640d281ec4090161407e202842e913f1aac44f85df04ee21947b387d1203e0b2281dc4050def068436284cc8c2b0f54216460f8c2a1bdc307503983e240de39883a2a06b036c08050338eda1fb2818c0d91e0d198e2e786630dd140be7bf8f659eca06e2816c5c91e211ef641e87bca057036480b4f558e663d541d15029819a1082813c86b0c25195e7f28656a04b1ae426648718fde21c2811d01909e540863c287eca03f072c1ae501d8bba184a80dc4f1203320f443750178bde3c1a80ac5f91e0d404e2f282ca8edf03e43b78612a0231b84807c863106d40367bf8ef901f1402e12d8ddaa013377c803c62d1bad40163ac8834a007016c02e81e8a00300443ca4fff8a72163a7f6c1cf108d3f0607b86110edf1dbc4384fb98bda10c27d6c01b01213e8e2998fe89f2f14e47e44f918bda186a7c4c0cd01f13e062f686229ee7373c2998dde9edb1c947a8c4df09dd3d262348d9c9e8f21ac3084f358bde0b4a3ecc7d910811b8e43186e29e671b7c29686e08ce30e54338462584361892795c21d1f713c9e1d48f2685ab086416a4f2987323e5a78ec2191f81228e1d48f728c9f149c32748a18e5613ba44fc7231f01009e10d8026913b14b4795489b8a5a3cd244cc3951fd922560198f908e9f028c3a7489385523eb2447c3911f450e861c583a0911b083c78e43c387520f0a443c3a91ed921fe01e8f8890f30a94799486d8e7a1882426c3ab109920fe29a8f289067083c7a3482d8e663d423f8c03d1e9108961078224874b0e2c1d242c987220b22140c213050109fe109827e87a70eac1e9431b871e0c6a11fc211047d08f6108823c85970e441654401875a100218bc38f062d0c561c78314858f0e441634229841e08a2115c20f04550b8e10a82e2873f0e2c1cf439d87160e721dfc3a9077d0eee1d483ba88930ebc22443d187560f42223c3af088d1e3e3f8878e8fdf1fc43f747d98fe21f623e7c7f10f9d1eb63f887ac8f0f1fc43c3476f8fe21dba0e7c83f039d1e2e41f878a902f20fc40b47e3907e20b23b6c83f0ed91e1641f87848fc31f8c3f047a58fc61e923b3c7e30ecd1d5e3f18756802320cc008476590661d923a6c86d0e9921ae436886a902b21b440a47bb90da1eea410c8871041029644a80a490c72254449482b912a20aa3e9c8950fa51ede44a87b68f33226c3cc475991361d62414c89b1051207e44d881e9027226c40947d191361f423e3c89b0f8d218643188788fbf218c3ef483190fe20c2407c87f101d1f7643f87dc8ec321fc3b045e7911e179a40cc88f10311e5e44687968e8322343a0481b911a206a37fc8a30dfd212644e86fe908f228437f4843913e1bfa3ccc8990dfd179e43085e68a0f211c28347979086141a3cac8490a0d073e3cb81ce8f271e540e7478f8f32073a3adc793039d1d663c781ce814b1d64052474d8eb60292008c74d00211d263a480108e8b1d1400847418e8200421adc38d06b50d761c6835c87ff0eb41ff4403875a100a225c3af08953f6e0ff8fda9fa709947e94fcf872a3f3a7e2c2631f893ed610c8fb4963b086c58e4fa9872a3ea27e1c3b71f853da62b38f689eff07f47bf4f4f8e663d3a7c5c59d1f153ff61048f849eeb19147ba4f2187523c82791c5311e453d161d58f449eaf13947ab4f0f87323c3a169c39905a50b661cc82d8886713a4219428f84360a3a149c21b05250a4610d8290898f1394263440d876a1032216c4e9085910ae274842a886313a42184325872e0c9222bc3b708ad0dbe1ca836e86d30e541b44367872a0d9a128c21904a1) (ReplayFast.packedGroup 6 0x30e23dac7b50eca44f207dcc1f1faa0a641cc8397072a0934288824b00360a5c8b0912d22be07940eb80fb05722f0c5dd8bb717622ecc2078bbe97870e540eb81df188a312c5ea834b0382318c8b181b313092efe1a58bc3177e106c3a7518784ca319a8c1cc1f230646161318c06a307307c1dc826522be0fda8adcc1f0532456c61c829d17a93c9e36a8f2684cb0fbc1324ba5872a0e648c04265989e460c29b8397183e0e64405826504d62e9412a9138a3070e5c60f8399101609946034ba5807e00cc5d24f7180660f047b8807aa3030aec159917f8b4a0a5a89bd137044d45f640387949fab0e5c1cc824b00260e5c1cc8fd50499456e1ca839707320a448ad828ea2f71d548b8426384c644b28bcc7c90eb545de0d88134902b205441151759e2605c28b9c4751b2d44ce01f9133045145c6029807ca2671e743a39132a2c30e541cb83990496093400e9160a2df026405f516d872a0e648b5c5ab015e0a5a8b4c0311065459e84b8574a2cb165c3cb50938b3a1002654d0930f99329620d8ca9096a32925facca9035e2fd28b1c0f118b9458628982f6900b207440250998a564264419515f872e0e648aec56700d6094a8adc5110036094a8acc537007e45428abc09b229942ce859822aa2ab18142d951538ff60f028a8d1370455453e3e6878502e145363d187650185452e4308650a29318e433451478e421a828a2c1250c8a0bda8a1c225228344ec05f513f872a0e64840513d8132030a89dc7610f3d44e611491378f4644d63fd83be9e2f06bc09a43d38aa2014c1e94133807604cc78b8228a26715447cc46538456194c898c8610f4144be3178652a25b0e5c1cc912b80be092a894c38d0d561e62893c7ef0dfd41b601f83bb20da089a892c21b04320b4a891c455094518fe321863ea2431aac37050cf80523f74867511f9e0e0b5c14382430a4144760ea8810a1c707f406690e309e5446e10181c0a23301f47a0cf410451445e028803300fa3dc41de4f0383d2047c78151158cda054439581f902e21df43c2881f1112125c3499113879a15ac1fb511183421b1426546df8e4a1b7a06bc0d501ae00a2819d03307490d6e0c486ab06b5443e2ea86eea21b1a04192510b8e4a134c2784d2f8e0a34bc16b50b583fa10dc85a5103878a122287fc67502ae0c6a87ec1510cda125287cc2db0c920c2a878c4df15dd42f629b83c0912f0dec44b47cf8f9e2102853c2eb06d53d960f9818b09aa3d94277507b829e19bc18d5077a03a2cc426a8a6ca03b134c26f8a66972715c480e4b8182ca128a5b9c4d314192d8e0fc8174969319b43474b0b829e054458549f7829e27da08fc123023e07a2599c143037527de39589f383f241da4f1c19506d9273638086bf0d863bcc29048bf83ba0f342138493087e13220c9c9f70876278c0c9905b21e218944e28ee9117e273483d89f30de2199c4f684d1066e275c1b88fae917f22fc45e86bb032a3ea437786f10c761c14218881107ae101c332852093ef3ba482d89e3138a41ec5c989f721e218940c98417082a102459983e721ed2cce0fe8b491666429c5b190fd066e2dca4f1d03f13c52cce14985f12179064e0c989e3a0b641644e2c9c513ee10dc5c049c5887610d44f14193a0b643c47fc903f032641ec31290f7166643e44e2843b13ae27cc87f89cc938b43dc4e24b33a1ee2dcc4fb8b9303fa2cca87bc5f901ca10c2599cb4921fa2d8c4e2d0a71dd243d4057842c8327416c87881930c4b43dc59941938c4a416c2e785bf076643c41eb89c522060a4488581930a41442e21d896a83270f641d9851f0325442614e8c06a07b037c81e4193a20e3ba48848029032640f2884c1390385441e0a081c2a20b37346ab829d1c81440e1eb85cf0b7e0ecc35d81951f52429c10e90f5220614824e2c5cf076616fc1eb88bd0a421adc4e2910381be1024408865b22031c1437649c5938a3fe44eb90f5214e27341b890a08c4b173c2df83b321e20e6486b85f901ca10bc80a819505ae10241218624a1ff07fc87ec27706e21acc0c7839d06ba43ee3e987e6a1f310ec4e250f7887626f287ac5a5052543ce0ff839ca0ab1acc82a50f18baa08b415d5053832a3ea2694d0d5034234a41b64663878a1ae420290450cc6131c20881dd089a16fc829842c90cb1e6443250a38e4607f421d84db214543be06681ef086e4234876cef901ed3f0639781fd1f8143ae070824505ad42a685480f6a0d707f483580f8a00b054480284f2a1d3014411f50db8bf2436a873c2d103c60c92872c6a90dc1438e2108815107504ee0c8813b03791b7e277900f0dbd43863e786fea1bf3f7416b50dd876e0ed426450db81ca0b5a86cc1cd01f1435e2178f9d20294356205819f0999434e20290d29e8f3d1c0ba50d38e021c143c6c4cd03ba20420dcc78d0371225e0c486ab112e06e27a3c7810eb51bee2d7843b0e4a3dfc808883b0df63d1a868c529077d433e1428f06a19b0774266501581ca4052865c0bf21931d9c3fe50c78e8e1fd2862c1c31dd2070407e8041010642b284ec3952139430e0bd804120060242860d00f09dd42fe3c087e9074942f62d58810a08b1ae482250bb87b210b27aac1ff1ea941760d0836a9a530a4c14785ab20b933ce410883899cb34a4672825919e506d609681b4a17320ac41b50b780ee))) (q (q (ReplayFast.packedGroup 6 0x13444ef41118612121c20982ff0222119465781e703b20f9c1f88c9901fa2f341e7c41b01e22772088c309090e104c17f84b5083e120c63481e709ce076427284e9170a2dec4b0817f14720fc41f381f902a203f40b889e90f0210dc0668839195e32445cf8bc50eb613cc1e7802d00ee0444369864e883f104c343848c85ff107c17f448d82fe120c7dd441f994611f464f8465173a079c27381d909ca13a4241817f193a0f9c1f88c8d178203f407889db12f227a44f3841f02a21abc25c848d238d0bfe23e8c9f194618b4634852708ca0ebc615848305fe1e544038755193a2e740f384e703b213941f883e7178203f4646802d01e2279c0299153091e123420f807913d212e425b91c685ff083c10a8c1305fe31d2615c4e709d2154c2a88c2b1fbe32320d5c039035603bc05e47878f0e1bfa64ac437019a41aa644c4e709d2154c2a88c271fbe32023a4c3ad239e044c3a44a9989ce13a461b8fdf1931121e24383c50825121e8cc8cb11942079c0ec84e9090e322465583f107ce03f464a44878772104a184c48717d60c2420944ed8b4a175a275c72f20f10c2620a919703ce139c0ec84e907e20f9c07e8a99173a327c6508c9d1782323418480f1097212dc26889db13ce13ac276841d083e12342478fec9533079c0ec83f101fa0f9c8cb84e9153232c46558c959792472464a4a9983ce07641f880fd07ce465c2748309096a329c5e38c9301e2106c26889da861307640f084e50612474c0e08a9914cd474e27284dd1646137c2ea8b8a8613079c0ec83f101fa139418480b909ba27a2184c30903ce07641f880fd03c2139427491d303822a4421b8c15054e31fa8e9c1d903c213940e0898e9533139454c84db0baa2a9a8e8c52b006e08aa243c48717d5473e25a8bd8890f121c20951cd877a464e8c987fca397221442151c783f21e3c8e351c981e2106c4ee89daa38f107427586fea38b01642aa83d0903b1394274841b096a2a423a4c81d0e91470e22c8fb3003a144c3df49dd89ce139427489dd0882277a8e0c1f90e5613bc8dfcfcd0d2546f623d9198a37718bc32a51b982a207e43928ff509dd46de3a587f8a36b03c420d89dea36707640f084e5025206bc0de84b508ce2a628d8c0c30ec61ddc09b447d88fa466244dc2a5113546be2728a9f09aa2e2a8d6c4e509d246ae05785ab08190346078898a819f033c0688740a35322143494c3f88d230fa7f0c4e709ca4642520cfe10ca9281e50384d509be2902164c0d30591469e8c88488a34b467427851a38b9218728d0c7190e0e1872813d0270749467e397843b1efe467680c8612a04f409c3f5519ba26a21428ccc4e709ca46528cbc6391f65465608d8458a3271dec09a5191876e3dd28c7c5a30825463654f918b89a62a628c4c6c503420db2514c38106f628a25b9c4db0c9622847e6868e940f2dcc5035187a18e15d28c2c11f08f23e9a824c1d1209108f602c823ca2ff14042254805854e45fa223c805088d3cbe7979154a3071ae4263517f835a3c641155163a12e089a8b0c169096108e611c82e2a2b703c40624111875e044404b8740a2a7154402983d081f7154407d51518896201442651398b2e0a947c951198d761baa85ec5510aed42ce38587030cca1baa800c0ad015e0db25c0c68317013f9e144819d06cd3f5608982e3047208aa27cc03b0696043414087b30f5e1f0c3cd82e309f208aa79ec03f217908ee17187f106f6195211cc1050f3508461088239047640025ecc11317b1329629b803f04552f8629b803f21652f66319844a97a7312c6038bd9007e14dc8a8829905360aa45e9913f17c1326e29b803f077d323e3f7888a8fb704143ed4c638e5a1a3c44587ef0749314e39683a4988316b415a4c3f9fce195260fc5190cd12fd617091530f892efe3a087709777014412b9118976f00fc89c4bb18556089a44dc597113516ce04d84b5080509962a880530aea01ec21c83d084c73cf42d940fb80a6098a010cc1f22be03ec0108c5281f7461c07d8c1f04aa09745dd4021a30e00845d8826501f614ac113879d0e8e31745d5c551017f18142ba402198d62f540f28bbf081e2ec413280fb230e14ac60f915f072e0e64010821903be02fc896805f008a095412982270a221e6c3d187ff0eca2eac05880291872026489e8bb7191e326c5fa859d0236100c6528400976f026460f915f18a62edc62b4bab976209941ca8399052e024c0618c630366312a05fcbb104ca03ec8c3852b072a0e645d6825d22c6089c3d1876522de02fc5d5809322fd2eae5d8826501f6461c2958c1f22be2f4c61f8bab1882014c12e80f11e852f0e03d8fa50ae92efe5d8826501f6461c295822b04ca03ec8c3852b0f461fec1df8c4e977744b45d64bb78b3a106c2004bb1a2b603ea132c0fb006e2f52131c41b07a103ee60f918501f62eb40168bd481f703ec1328bb1180e319c6358c1f04c609545db88510eaa2eec5d68bd500a6458c03d4bbb983e457c6294bb7983e09548af8c530aa214942ba860518b92ece2a88574976303ec8c18265180e319c627840f183e098c12a8bb117aa307c8af8bad22c601ec3a8874318a6317462b841b10992ec660f826322be2eb40298c5293c3106c4f040fba30603ec603480d901a100207dc0fb072a0e6460f8397049a1444125801b052e) (ReplayFast.packedGroup 6 0x3f40688c1490bb2ed44028ba090032d243cac81f11011e1e3c3830118c11e1e2478529079e00f408783c10ffa1dec09a8c65036231323abc72b1ec913fe60c81b1181911265be843713d50ff62b583fd00ae2f421fecc31079e13fc61383fd0a520f043fe877b08923c5c5e845b3896a45fc2d944ff878a0f3c1f88c2d175204a40f381d903c230c40de8bd101fa11de0d780d08893139c272810f021a30bc8c88c2287fb00f401f840318010f3e1e78505222611841fe84e70d3e061425843fd879e3144224803b0a560f3c23081290a0a0c2427384e509d211d47e38c37076e3dd422c8fb318f2041c011801d0a26189c28c840d194611dc170830d04a20954899868709620ff40478bcc87fb14ac10783ab00a63cec3cd87430e821e5c1fe915288ef44d43e24449879e11dc27f8449181e11d460e444988c204a427384e50eae11d47e38449186d1d5e23084e709ca309c643844984c211647d9801d0a26112227fc47708c2465c1828c1688ef0f3c235846d181e0c1464543cf87e2141423b87870f2a0f3c2338c17178e329c295825d0062014c27f87510eae1d0c42991531756106c659840f193d0f3e3ca8c19179232ac295825d006220043ab885317560f3a400cbc900a613fe27f807c8f2b1e5465c846d19611e56239846719691e1e23084e709ca13a48cb84591f66008c28c840d0f2a11cc60e8bcd19461e1c657479598322f246558ca10f0f097420d91690d9b454c357c8070f4511de18284610d5e32e42368cb108ee30c2357c46108e6119c61b8cb508ef11dc7d943cf83ce07645e48cb1196e103c5ef8ca1195603f41e744778a2611da327c4e709ca470a27fc16909fd14162828c548adf459c114450589d2139c7ef8c2089ff139c240869f09610c262a8830919120f9c62a447784c2139c272847708b20074224c25106560cb425843098aa2154c3c3830908c211d42358a99232e1aba184c7870aa2154c2a784f509fe139c274830915321a7c2828fdf07da193c22482fd184514163c3803d09ea15442a9830915321a7c1e087f3020a153c27f854b185215bc282864f08920bf46394449807a0f043f9881b020a139c0868e3b05c205a40b5831b09621f3423c88250d5e125c224456f861a0c74639810d05c10c263c3803d0ade0c242a885530a9e153427a84ff1fd21a2c610803d07821fe443086551fd21e5427384e91fbe1b3442187c90f7e0be463947bf807a0f043f98105021a0b8483d8e3a8d9b13a42738fdf0d9a31f23cac4e709d22e6c7ef8b988adf13d427f856e8f0f15442a984f509fe100c5f58309237a12e401f86af153211a42b7cfe9078215bc8374745a26208a2369c7f710b216c2357c4e709d230bc7ef8c928c9f139c2748bbd1fbe2ea22ccc25d22d114161338fb48613139c274830889731a7c25c44bb8eae202225cc17f090a3eea247c30717d5123642587431e891116109852522c9100e1818bea87ff193c555430188f2465a02bc0570602103c24784e509d2168c2068093081e46b46348c5121a21ff43b3848d018631340d98c6486032fac20183ff00ae0c0c63491ad180630641808c0f0b2e0a942928c1522aa21743b2887909710c062cb82a5013214941d48039088a30748de8c1708c63e3c3f987fd0fee206c3b388590602030c2db8c0b09b22f6223fd0c71f3111161d4846f11363c947c7440387fe2ff41818c1a87ff015c63484bb0b3211145fe840309ce13a42a9855107fd100e8d68505006e11fc5e5840304ba107c3d1875500f603c4656447f8a5646b4282803708fe089c3d1879d0eca1d1c8b78575087632b223fc03704aa096461a817b0a9203a48b787650f464742222c44517d511f618e824a888b16642cb8057235a12ec282803718d214ac10f87190e0e187415b844518c211f48cc8c5108fe31947938c6e888b083c295859709ce13a43578c551fbe30842a984448d5f165c2a8844598be0ebc27384e50c0a3cbc5958445165d193e26a8b948b33015c8d68c3a8a0b0aac14e8c428977015c8d684bb053a30ea25dc03718d214ac28287fd077e12ea282cc690f4a474225dc057081e314225cc3f1174d123e01c8c50891b31341508c3a890f106c8e2441f8a563cda201c4e709d2014c02883ff992e3f7c61a43fb8b4a0a52184c5530aa230047ef8c1085ff0ebc2348894835707fc39983a502233d4c7ed405798d2139c0ec81e109d20c240888bfb17e62e5c0de8bff075a026c29382ff17de00e423783c10fe61ff43fa87a70ffe1d5c3b38747083e015c20185050b32166c1fd8bf11fbe0fb45f38ba300a206ac12d87411f3201f411f81530d121a2c3c3817087f72ffc5fd8bef08de149c01c83c10fe61ffc04d81d903c206f402b83ff08362fda02bc41f08de149c01c83c10ff221843f98743075a2e5c27384e5096a12ec5fc83b71eea2fb410a862f225e1a2434587970b320fec4238825090e124424a805707a1121e27384e909aa2a3a20fc4e709d2154c2a88be71fbe2fc217fcc6905fe2fe425a8bf703ce076427284e907ce0fc45f88ba301fa46d217fc3b101360eb427384e51eea11dc5f68fb308b208542898107003a0fc43df8ba317e22fdc016841b00a61d14400915282230c240f381d909ca13a4243841308fa0bfc24183e707e203f40888ca719262f1c20d80f113b6)) (q (ReplayFast.packedGroup 6 0x15521f1c3e300d945d609c81ba9fab137c7ea516985ca3f9a597c195165e0daa5abc0ab16ad459e0fc8caaa2cb1cb41d1515b8236051a18ac14f062945562af83e4a26f036c2164f4380623d0a880c2ef220144d60ff81f303f2280a5abc5a7052d2a1e5ba8a8706f62d5a15bc21b042e0ada28ec70d0e2614743238451005144c638d870d0e321c14898513387ee12a41f251319f62094a891c023028d447e0ee836ea19f074c867511387ea187a448c89122413c6e0a48324831713540c58f1a9f771c840f6812d0c963eea880c1d303a21c343898647060e049a873c2ed186917ce10d8219043a439a1dbc71302ca0edc5c083b31f2a086410e8324876f17cc2fb8713076e30c47ca821906491a5e34b80c4a1db114c323478b83fa10dc27944e18a2614642fd41b7825a07dc1c084e107421fa43f687810f1606da7ddc14f0cde3eea1c3c7db070d4176176905ca1c708cc02180fe92c317244b050d186d2300e601836a833b06741494c97992e1d6a09dc0ff02022e9c09d81bd0082035a867c1e30201431e20f90c18d5e0f4a84ac1d1074d1bd60a786f49fe73fcc27750918b3e175a846c2e506d53f367e68690a0f31c3488041b7836e05c22abc5570b1d17c62fa85f0a0df0bb41b5506d8e42192c347506982ca41a45c04f139e262a3a834c645064930c610e83b70c8a1482463c8c5118e1482491c9211246148237ac1f9025a3fd47e546958436086461846918d2a1bd434850678cce1bb2832c197037940e604580fea023029c14950059e722d8a371c72106fe07dc3718fe986fe0e827ead0c122413f1e08780d09f83161c7d24fbba2ea1a3a7d9c72b09e53e962e3861e9f3305941924f8f80ee27da7c2c02d00f53dd621d8435136512ee3958af880f7014c1e984bb00f51eae3d5823c8ceb0e3c33a90e121fd3d9639284db09dd3d66172830a9e833ce40ba4f3b89be3cde1c08fae8c1710d40fc860a9e5f053c4f94f2785ca3ea278ec2e51f523c660ed83248633053c18c4f17899a131c0cd8fa699531cac6544d2f8cda125a654c1f9195134a639784f299c7053c0b84cb999421df265bc12905b60c2a654cca920f532ce2a890989877014c61d8bb299633c2c0b3460b8e5e182c27946e38dc61f9a656c1a103321172655c72b02ea3c4c3474229807e08a22aac03f226d08f62aa823c99431f1c18d482b90561f9a64ec037000644ec11341b9831606e487242399e8201ea0bbc62f047105ce0bb81c702e506de0e481b6992f1f2418c4c9188ea2f82646cfdf1ed60b42626cf85189932264d28435133d3136626810098ff07dc8344c7d80d6093a62fc06718bd2da621b8b6898f3323c3494c778cde2dca63ac75100f531ce337814f1fd9017602f805d0649318639581f909e51eae3d588071e89317e18f8250988707fc6214c59805e338a5fac62f021a2fd262acff509e5313606d85fa98871ccc84a90f298773e9403d4c37a37e13ca062c66f0d25030641c866f2351000e062800301812c8621b8b20986b06541b54c33a3961a4a434c88510d130c606c82d08c1720ec435860a985f0b3c2fd4c2d95662afc1ba8ab08e93026c3a44bbf977e04d2615c203037530a601e84750c5e3e8a611c15113e5306e317810d05c530668c383be982b154c2ba4c1395be0e0c5244c1185f20daa006c135001a030a606c10d079d300e055829298030e9c0e8836a8e9308543a44bff8c663f52180c30123092ff689290ce97f73e5488f49cd8e1a27325fbc1f920090bc610e82f0817f149405f4bf380720efa5b9c72116e52fc6016915a97db14dc8364be3886e438a5efc4391f812f763628d28913f0de444f4bdba25a3c725bdc55716f5279e0f989e693bf07f44ef4bb1806e2ec25ecc03b04512eae2928baa97a303846974bcf8706419a5e6c1fd20c92f2e1c88f5897930df481c441f8062107a5e3c67b22450d6e1bd835a978b07c48484bc183e6423244ac3a911292ef609484029753036c7dc43fd87fa30ca5d3c1d103ba04025d0c529110d0f0629983c0973f080c8624b9d8812037c2164b9b8aae156438e4b9989be404218cc66f06312e5e0cb84ca972b1c4c38686470bd12e1635e819708a6132a5bdc59f0a721482032c06503d12cbe17d81be9533008412b8bac951f07dc0b849e789aa13ba2f8c5f10a41277e065843b21da3dfa4eec0cd0872177421149618e0a1c34374489b81b6082408048798bba467a402ca8f086a2a823c3c72b1691141642084778fde3d3a1e7c62f05c10c26087810d18ed03f6783824e81a300ec78c822880af1e1c62880d10a0a1c6438384e90ad6120402b8053091e0f3c01780fd0b5a149430d8c5f175618144288b7d0eaa10dc03d40fd8902123c02b802f079e0fc418280d1060203f46538c15021e14ac5ee880518fd03f61e781290a0a079c0ec81e101fa0c2420d8c59037a103c5f18477196d0c2618484e922a6276c3a180f10876212c5e7852b0ae9015e1f8856b10f2015c5d0487986020fc45e38481079e2f142b5889b1796468430288789137103c5d08bc923662f0243ccbc503ce07642748b7d086e03f44f5485d95c210d457540d1860a123c3c383cf01a214ac12e803b060221741f88c8718f62f6c087880490bb2f1c087885c81a307640f081290376079c6078c0d179e0fc424081ad174e) (ReplayFast.packedGroup 6 0x6363d7809f050206343a04c978c660b825e6c2b121e91eb626f8381179904260858109021a325a12fc237018a097c3d6888a8b0b10ec7c7457d8b0a15f4290521f8e0a10c2810c5ef1e1e408416946538a6a194a78ac1f500ee3c528a8c01b01ba0944787463d8c8218f438e50a58cf61c7432084a29bdf11946f74e0388d2380a810c0dd0529404e31b86350e392d260fd872d16920e921d1c1fb06fe0e8a30dc5890c353cfe39d8f3e9e03034c80946318e6607fc1d287e9110a19b434987ed107a13cc8528151204219b439981ff071610d430081ab074a1fa43f2878110421e645478d2f21fa18c425b810f00a6454233bc7e90fda208441e8d2f0f162ecc780884c8ba319e433b85208b8317042e8521d8bba10e4308521783f6485a90dc66d0d2548660fd8077242f40cc07c521580ee40865b190211e9d42960a8866d0e5a0e943f487811042221454790fd08da1a3a697c1511a5d3d6e397808097970f5487b47f78ae21ca40658f5b0f722f2a346c7290876020441c883b110a21ac34686fd0c2502060fe843b09e501fe27b90a500050006040800100fd138e2398f210fee138a909c5a30819158e2b1871ca42344940148fdd00be0b5a907c21905b1307e2a08c1f0bad483673e8e9908e2367a905ce3d1d023aa423a8da2a41311c473f52078a1214442eb4c7998f20e92902ce811d4211ac6d152038baa1bc20dcc1ef070602e40dc52018b42175a30ec70d0e0218728ffc57f0b0e1ada8fec6670de13b967728e6ea3f7197c37841378e1a1c04310405780ae31a2098c58b0e76188a002c137000a04c22dcc5390a2216842dc858ea34b1cbc0f991a4948f0dd452351f9835e06cc6cd4adf815e45ac853802895072a0c5a9837b16d92b2e5248adf06f62b2a873c37515554376167883096eb1cbc3928b7499f7137467d4fb7853a3932617c2891f6d169e2d38c2e9c1b14dc70650698d0641a282ec6c520b92ec62988bb09e071afc8734c7d8d72412a5e3c56718f9057e0af8bc687670ecc7814ffba1ba3fea8e1d1c31a5147de2d88f2507753bb602191f09a9b3b8c7768d39053e3532776c2ab1dd9477e2b8887082f305e40f451dd8ec21f0272bcdd517c239f26bacd75053a395a6d9cf9d082520c602f8f728fef20c43fb4d8d815a13140d14d4f94ea08dc5384bb78a6e2eda69acd35054236ca69dcd3b05360a9c6a74d8b9b16477c6c64d8b88d211d46c54ea39c52378c12c8ec48caf14cc01e84750cad36868ee8da11d4547d66b282591a8919963328e72a3e315141194e3d9c7a36a42378d9c9c7b11cc2388e8699b3375474d82591c3d19966e682591c310ede66c905901fe3e0c04183b7030a1c4c8f89078876f061438687190e0a2f6c7b9832d20f2199432d8667076e12c26ddc76710be13da67accf51b76097412b8e3c8ac31584126487190e23f4280dc72f203618428f8c66705fa47c28f9c2e51f9d47c61a38f99096130be2b08c2e9aa70a9c6a942398a56014c11c51efa37a3aaa8f6caaf141e27dc55e51bd9a1a09746ee5093886a2ad26e0c499024d21c643891bc9a8740dc4388f489637028c8494b1196222c6a69dcdc1054234ea587cb1714c60dcc5874d2d854e0a6c6a14cc18536330267accf519ce0964696411f8e361c6408f8fa6a3d729a48f4c43514c1352669f82571a9133ee2688a5099bb11bc7d146578cae0efa666cccd197a0a8466e4ccd997e0a7467d4cbf997e09646664e079a7e096c69a4dbb9c0e096c6dd51e7a3ca0d1a707c5331c1d479618e830aa3c714d47574e0d8a5e14a470651e18a5614c429b8ed69ee7158412748a38a66228a695c2592131349e0198fa29a3f11ec8ad4cd98cbe41e266bcf730a6a14dc7434cd59a3e335466b846919b1347e68f847508d634aa68fcd2708da347a8efc46b1c09476e25184b0a017402c68591db19bd402e8ef900b1b69477e12e82571c454776751846d08ea39fa8edc25d04b233b267dccfb04b233aa8ecc62d0ca938be7178d1919c209646784e2f9c5e37a412d8db69c5f095c12e8e2ea3af37bc6c4846d1bed38e67268e730536376a70ace8317c2376a6ffc147061536e6332865b0bd133966dc8ce49b8f371c12d825d1b65371e6e382571c2936e66ff825b04ba36e26ffcdff04ae38e211cc0310471475601e84751f45474e02980511c3941061559040a2ff19148bf514381320a748a151cb807633528e4cdd50556357a727d1c71dc6393c14d8ddca38f390473a829f1b99470e397919ca033085c1178028991f1cb464783a496232c44534837114f93f4639883a4862f19bc18b4f498e6218426d0cf491b41183e80c860e823304640a347bb9fa213ba18dc31b0f760b1a0dac1ed036921a6434860ca37f00dc84c51bd8e6218328dac40508592c461be8373162146ce8ad8646a1070f3421f8b66833b3f3c0ce8fa896cf19b424847d997821f648414a7f96ce0dd41c08a7e96cf2ab41b98b66a35326144ec4b578e361c642d3829716ae029c0f446df8c96136c36f4c8f991e1a428d0c5cd056d467e10d8217056546462b580c49ea3050c0e149cb8e423d424c2c985130e0dec4e548919122420a3e5c65b06151eee3dd87caa30f074c1d3498586ea0e044c24b49991e2d228c2c1ff09e517462e88520986f1cac3368c36a2ff049422e45558a6e)))) (q (q (ReplayFast.packedGroup 6 0x14dc114411382260d2c1718efd1f15464e8db83baa2eb06541b350b78e4a062a84ac537044d3be60fa90b68edf033421c85dd0ae21dba703c71305a53526703825d1a91397677c90b4998b1c041d34cc1998a330465e461b8bba13aa2f1c5e31781125639c90951f51110e39d861a82ab1d040aa8443092938260ed81d3037d1bce72e86f31c11397614d82a91cb93c162f6842a9dcf039478243b59dce3f8a1d8c3b1076a104a0c8c19122e945ee10281be8f9f07e44e587cf063141963d890da84030804832517986ea1b7a8b9c71d098618f422e512186ea44828aac0ad081944e62618488a233167c2d0871ca21f053c5b150e78c720c2a802d005074d43162e985c30a4142e61be8994a13f13142094e0d95362dbc79d8b8e96cb0c0c1594b218b3e16948184a879566291479d8abe94fb2a1c5908a7d07022d92590c37321cd26ee59089ba95c710dc5714df5a3c238346fa85251be503761cc80dd015a07a279cc15102ea3ce4249508f8e72446283ac1ad000541be39d84ce947f169451f502d8a6645ca802c1d505ad3fbe01e83be9f67010c11680909f3314a42a98c189e831cdc3114bcf8e061c4c31145cb8b960ad251fc3fb0522029c16b4a39835a35b251bc10d232528d621b8a3494671cf47fb4a2b82a23d046974a2782a240146974a1f8bda455250ac0d905ad277e39d85891fed219e0fe8fb2902b172439b8fee884319b40a884390bba0334210881509291836433860c9127224c6ee82a71acd25e63418f9888ff11fc5d047b58f6a44e246ac3d5245d111e22383d291a7094440580631e0d234620f825d119f45ec3d1489b834e03d244bc14f22f20c6240bc29d22b11da61538be08dd7146422e468d8fda205c21c85dd019a41d43f5886b243a16b420a460f89ce427a278c0d91f35109e31f82f6850f10e46a1428180820a020f7c38f029e1e3a0dcc67d05d20c92060c4f121721302040d0c5113625e40408a05050e287c0dc8a3b179e28fc39c8337142a15c40f7902f01820ddc2d68a2b0d761bac324868c83df06e451d81ef113625e41438a1f010228145e78a3f0e7202e426a8a390c1e1ae42d686ee83df226c4bc81b914760a1c50f8081140a109c05c8a250ed2277c51584d517ba28e20dcc427113625e40408a05050e287c05c81ef037228cc06680f7084e0204502889b12f207bc77b883b1f6506e639e8427113625e40408a05050e287c05c81ef0e563ecc41d8ef7211e289480f8f11147216b42e484d5037228fa43cc25b0d25109e44d8979010228141438a1f017207bc1c988d111aa21e451f8721119e28ec39e84df086e28cc27485ed1e223f0431185ad0b7a15fc44b81b90a4228ac51c86bf0c7a109a467c89b087625e243cc89b12f221e421d8a3a90f31ce443c902d146521e644d843712f10a1e44d8979119e28fc39c88791476172c14384371e2228ca143c081140a233c51f873910f228ec513872b0bca07640ea85cb113625e40f7839311a2235427888351ece234c5128fef0ad630dc1438a3691a70ae413a8f1124b50a1e2e585ef1fde3c1c14391ff0b0e48aa43cc8cf147e1ce419b8a150102281444d897903de15c421d88d3186e28dc5138879179628ca513c4d514721ae488748d3913625e450a8571233a2892467c337142a226c4bc906f14761cf42f281d5064e289c4678a25046e17347889257146610dc70f48cf94760a6444d89790102281446988cf210a3c3c51587b10bc63ee48d2506fa0de020450284df066e285444d8979087615c406086d71cdd46965198437178141be0408a0509be1c8444d897903de13bc41c88850d1e19bc92a4a3d8d7e41ba3b5c6bb0ed5226e19b889b215e28ea44dca15067628f42b88ffd144a177c7c18a3f24b2020450291a5086a226c519525fa40e3ffa92ec05f05a9496e1648a32a4b3020426f8a049ee301442948f70a4af1584405862281030204862c33b1479183e5ef901f1465030621d860f1efd0206102808112f2234446a90c4810308142f28a3b1ff228fc19b9255142a15c439080c1010149561938a26a4a71c3438c870517363d7a8cec5df0e5e3d6c21d919c8ed307bc3b450c9a2fe2e0285fc17303ee42fa64bc113192d162e2c5861e996332c40f440bda19202f2928c4132426105a770c52f0a5214cc7704e0f8a52383a89dc037045644ec05d524f8a22142c2c7524d8a2e143c2c7520f8436483a789c72d02a23c4c90d4ca1806a06b406147878a62098c5d846778fd22214410878103fe49143958d2f02a2486c3c3921516c6149c0298676838f22040e38ca0a3f347e469881b11aad492e15891f0a197084c04c8740910f432c44347458a6a1d148ec52498336049a923c52b04ba107c84b90bca48b3d6c7a98fd0899f17a4311419f833e133a921c73b0e6e19a2919c4b107aa48ca213c4050856109c4085233a46610c2920c40507aa433291fc4050f1948f62028410a4770684362836aa46f0ed491b5227876a150491352398b12188a267c19b0051109e0ee8427099d48de2038520a46b10ac21687132467078c25150cd885610b438690cc8d831af43608520a46314d423286d923b148be06d8430a45b1c4c21284a2a45748a438e5123802a448a914c5590cf61482913c5a30a4148963d28598a44713f42d85221803a051a140c11b0051) (q (ReplayFast.packedGroup 6 0x467c2eb82a28c1b143c28d818b215e467c2eb82170436393c48f45f3843a086410d836906ce1c2c78c42a3842e086c7274277842e086c727891283170cdc0c5420d8c1a43920c5c18b04ee08348d0821704320cec926900a853f0814855420d8316468414c8211042e086c4568907121e07f42ef843b041a23fc14f88dd040a0a8c620901a8547134c8558904853f1aac10b821b06f631045cc420d88762294108821d041a086c8ba86711782237213bc01f00320ce4048418b8726084410b850f0a36086410d818b0bae393c47c8925115e247c39280cb03fa177c21d90871782442c470891d040a13940cb829f037e430c805418b84220e4410e801f0432086c00c82770be623e449288af10de1c9406581fd02d202441518757122608dc0a78cef19d60d2c48a926322ea24740c588e08eaf147c10e850f0a36086428b897912361a3419889228d1b0544392866d19562d8c36c8ff28547084410e8217043233c467082a3046e09642c48913124225e478a891a8be7229c13b8211003e00642f9833901220c9c3ab88b5046e1a3448748b592820de449b4757842e086410d8cdb053633aa2f9c211043a085c10c821b22ea0da41b3870b03b61ac419285f3121e08dc4a045f384221a341c1823711cd09de10e821b04ee22bc460875707060de42f94757917622b213bc21d043607f445a88f9121e1a3419d890b04ee23fc9319175120a1d5c46e42778422085c10d86ab04ee1b7c6df890320e60f1472948b580ee21bc45d88b50672236a45dc73d040d22d61c18379116a0ce446148b5843a086c8ba8339119521be28f850f0a36145c19c88c68edf07442f2469591d202e445a468d843a086c47c838306f223fc8ba88dc8be722d48ba88aa840f007c10b82190032081c6e68e190122095c67f436f8ae2184a1aac3550f310a8e10b821920150a7e2b5924d0c260d1443788c50eda3be2108c211053e1a5449888ed086e24d445d429f8ede0844151821d0432086c34a91251e6a0b4445685d90e1a22ec0ee836f066e22d410b821b116e07fc8cf88af06e239246ea829f1a850c46268894e85470a8c3b782110432086c89282d10e0a075418883a712010c4610882a3224a1c4c2f98311066e24e2188c2110546086c10c8f35066e2554397821704320cf419f88cd12ae27dc630806f107209cc442919085470844464821904361ccc15188fb128e43cc346912505a21c4c2ec80c70be60c4449d49478546251610e821b1cc60d2c72448fb86920e6c10b821b126a310c1ba8911044625b2151c2110546087410c821b224a3cd4168870d223e251a476c8c90432086c79a895c85471ccc464821d05463d54879868d128a498c4ad84d509a623b4829895e8547232447d89450546467c48a42a3842e086c4a68bdf05460aa46e1494d842e086c15082a71b850c461c7821d0432086c39881fb1cc6392470f8357061f0d6418783111fd924d610c821b1e691dbe108821904363cd43b748b98cd60c923b7c21111921a543b78931117610dc4ae476f8432095410b8cd9249a0cec108821b04320b440638695042e1dbc45d89550e663d8403792168edf1cbc10b821919b215ac108821b05a2031c34a825500323d840378ff11172485c10888c9116e253439781fd06821dbc4ab48b98422232445c8f31116d24c610888c9087624c2499c43b115d24c621a88b891df24c447884d111dd24c626a84dd12c524ae1ba8914925324a44708373122924a61b8837d11d1249e48b895906f2250a48cc91906e22512488c91f12aa0dc44a348fb843a086c1b3836903ba1c3490748e59a9232fc65e428783f60a1a464c0e50bf2483a458cd5f053a3752100c13f04010846108919f1222229e10b821b220908468cf8911042224ac1b8837f1252466c49a42df89be39c213dc3c5082d09e62c48f908447175415a4211926649ac19d825506722324472801f042e006410888fb215e24c4458421191ca086c72082210446229c934892911ca0c9c493827b04f249bc93882df05ba0842938c21d1cbd49be472926d84323862499d19f122123969348929233e24441bc837711ca24d20b7c1f500ee05ba472cff911c924c6048807719c123ee47d8933042e24c492685711bd149ae19b88faa4d3087410d8cc586ce074466283689bdb38cc6f682571a35498e0d09262a337087410d8fce973f0ec45cf50f98cde053c3c087c9110a05c418c868f025243e2135c55d04d63ed2798c1ff086a17748134795a4361e5469746d389fa1b4a426c52900b2466c2ba8435109a3cc41df52678aa614ac12c8576a4cb14dc2948dda911b3a5c74f8d9f111a375233cc6790ad11b0e1d886bf0d8615f291cc73b24713f668fc8fd89ae335c476581af1b55498e10e821b0d8a0dba82fca4d15b23cec57750278e62409a44cd05f03ba2262930c72509dd496e26d81aa9feb3fd445051218cde1a3a807c70b0dd918861db86209fb744848078fdaa2f31aac0ff91789a6b21042774d2d83ee3f42358cd2d1a691ab63cc86ad0d623cb2308c43b0c2149662ea91fca4ab1ccc282918498ab07e462a522b886a186a4f3c72b13cd2a3e0a88a8e8eaf02e43ab43a38e4a0e8c7a9878aa3c315c490d51a5832a45ea143c5dd050d044e319811297ff14ac5ff50fb8fde2f121add0fb06b53bf60f0871c8453) (ReplayFast.packedGroup 6 0xe4410e8219043622bc48f89170196177c0fd8731206e390470c87e506ae0d643ac830f0f32052445c89128447087410d80071f9e085c10382231229081e45380198032062c0c9cba72235063e19f8922803f036c408401983260a8c15b8019003e0dc4103818f234207ec10880cb0722087410c88f9067a0cfc46289210e5a0e943f681cf029e054448989791235081e151801f06e2064c0038737234217247ae891c803f081c00381930e6e007c4a985c91eb9007e10381932342245c00382170436172437886f30cce0c4200cc207054608441aa8019058224e200cc21d043225e41958355040e254412a8211056e032c1518391003e0064466809103ea01dc0a88f47043a086c1a8834d19f10d561aa894505450d5615b8437000e064c39b821d04363f3c8d085c91e222462160c23709f10ade10382a3000e064c10b821b116e0dc42e588ae856b08dc67642a3843a086c0038fcf0326085c8d089150b92393a13bcd4b053634da0c9c18b000e3fe40c94207800e3fe40c54193856a064c4aa8207056e24020c9c18b043a086c0038fcf04220a8c160833d067e23640c988bd12d625240fa85df06e2248413b8fd085830a8c15a821d0436001c7e782b711fe242c1b8865f240623e2151c2b5043a086c0038fcf05820adc48382a311fd0ade00f821704320064805818501210a8e1b882b70ae20a8a160c72d042e0cf41608355115207dc7e887e921f20ca4459435585820b0e0fd9244840f0cfc19e8477043a086c0038fcf042e250c45b88cd12ae081c21d8353058624e21a9cc6121f220e2161c43b0422032c2ef8391043a08644bc833512a23d6c4ab8bf70cda0d5441a42c1867a235c0ff8733042e0cfc1948f4f12d6183449f42b7843a086c732834b1c990ad6352856b0422085c10d924d067a11dc15b82c1056a087410d80071f9e480c48842b78ad60b04324924d067a11dc2b582b6856b177c43890270b5a3b8c15a8932856f323c15b42c1842222dc8ce8954856f084445e919d12d5083615a85d5000d081e399872b0e5e255419d896a8317062c00385d5056e062e0c5821d0436001c7e78211043216bc48a88e1031207cc16192711c320d6416082bf06a6244c10689170e723e0c197820711f10d4e10882bf05820e4411b830f11f21ccc1d042c391c207cc10e821b000e3f3c48a818904220e4410b892906960d4c48b908b06762314490872b064e244c33790f9112e0b0c421420d84220e4410e82190e6643cc3f687e5039e08343cc45af8316085c453829b054234da1d0c337122d062e0c5919f11c2086c7208d4b0366392a0c5c21d0436001c7e7818b074216bc4a143a1843a086c0038fcf06361a546a5418b8436062c1bb8e4086373e0c003418b8be6001c10883a111e6177c0c5837111d6422c19d8337064e230c47a88dd11ce08dc0a7866f06350e8614c821d0436001c7e790af074223aa2f9c21b000e084410b8d4d0be622ac39188f30e4e172410b821b1aa63722393c007042e086c2e491c68e47177c3978f870f7218422f9c377114d16be14c821d0436001c7e783a1925239020c5c21b1c81001e0c588a7000d062e1d080070532062c10e821b06fe0e0c493917511d50e86003818b043a086c4ac83a106e20df44a5917511ed0e86003821104360e84487926d046e25042f990a112950e860c58959042e0ca419e833f0e4509de3f5886b042e086c6208f48800f062c10e821b0b5e467c492800704ee0e041b3819511c1001e8cf89250b5e001c28f850f0a36145c1d0833d118d0e8619481f707421fa419f89210e4e085c87c89128e47250446d896f03ee1cb48b2860da1f21fa22d7c18b233e245a27cc21d0432086c708834b1c2d13064078b1a88ef07fc0fc88cc84ef24ac48b4007800e062c8cf8917124a23e448a872706ea07fc87987ed0fca08441c8821d0432086c70c8e411cbe08dc16082bf06ae244c89481cf041b19ac78d40078316087410d926306d20d9c3538187032a08344ac896911ee001c13b84d5098109de23b882e800f083448785f312820d241088237043a085c10c821b000e3862106c21d04360d9c0ca81870be60d240c58211042e086410682770b5e08dc30688eb0e46001e6da8e111c2e3e2c2ce80a309f21ecc3d78d8f0f861e6c18380071c491c8e93188f109a620b44159046800f001c41f460d8422062c10e821b06ce065410682770be616bc11b92630702254c26c82191c4116be49c838111cd09de480838111b908360c5821104ee083411b82a3a33e23e213bc21d04360d9c0ca83690d4e17cc93182171272244c49e88e703e21364620907c841b062c1a49263043a086c1b381950432384c0c38211041a23ac4788727073e1fb43f287e31ece3c04269874f208d083610c84df1c59062e10e821b233e0cdc306818b05462494391827706d21a9c10642778c1a467c15189250e46062c19b89150d56083610888f9046e177c1c8833b06722484462866f21c241ea0c5c2110c1a177c19b850f0a36062c857919f0bae087410b8219043609dc93191750be624f447388fd1282244c26c83830e4616bc7188deb04b2083213bc50f0a36062c857919f0bae09dc108860d0bbe0cdc8cf8391043a08644bc82a311f2249448a891b0e461aac19889210cda210c44291e08547143c28d818b215e))) (q (q (ReplayFast.packedGroup 6 0x218c86580550f2114de29b8d968fe311d43f88ef1078123ae35d86ec91cf17b4408842f202123260728fb8918b377c756825d1a1d015e02b88c480cb015c032456380ae158a0bcc05702f1037602b80dc9183015c88c481d80ae45ca38ec0571961109e02b84268e33015c852463d80ae18f238ac057202516e602b85b88e1f015c5cd463f80ae18fa1d9c057076518ce02b909c8c1b015c80145b380ae3ec227fc05717b513a602b860c89cf015c7a644e580ae3c2a26bc0570e3907a602b81e88277080c09d440380ae086437286e70b7e3ec429044018216069c09a43fd89fa10021ddc0391f450ebe8a091d0861318b4460427d8a1a163a11ec0312131079e078820683b300c45dd405780ae319207ec7ff103616ca02cc2a91949015e02b81d9078a139c27480591fbe0fdc02b83c500b21c640f384e509d209a42ae841324a246b400d80fc83b3016402f826700ae12b41e281e703b213942749251002a040404841e189a6294202cc05907fa31a402b83c509ae100c18382fd17d608f412c847903c108f602b8461181e302c27f8529077600f451b41e180ae0f14230870f061214ac83880d1036231ea02cc3f507d6135c02b8479090a0f14201846103b2078417e81bf0e1e083c38a8bef184e321c63d8c7119022ee4642803b06120ebc0d8863300b2207412b813519061dc48d687a7020a1d0461e823d04fa0b8a38ac05708c2326c01f90730ffa1dec38a88c9061245da464cc2504ae2ed238acbe704ae2e8a387c057078a11845f28c0f182e13fc0878707807a4732329c0370ca51ba623d854785f6191a26bc4d70a8e0fd42018c2118122ebc12b805708c2335c604907118a1193e29a91ba8c2304f4014454788060ff426b8c691192015c2308c0918a209648384403860a135c6378403177a015c2448fe117ae314443f8c4689af0f1402b44b9895612b41a344718b06148202bc64f00ae12e4183841311e2172423888e707f23f6430844b991e21c3c38386ee891f10d454640578c9e0f9c38c83ef0e2a015c11a85690a8e23c427288e711de1c3c38386ef0b7e196c29044718e1e23c438386ef11ce135c3279197091e11c4643840f193e329c20d83e7192511c63279197091e11c425c8bf8891f119c247864f91e21c3c38384e709ca13a4374864f2426103c011845911e623ac65a8463191523ae23288ea8c2316b40f381d909d22a3454d86110202262a478c8e711ea23c48d748f589a2139426e84db154d193e47388f311ea23dc32784d791f6135c47e48f79946119447b48fd89ca13a426e8a908c9f106c327846508c632641f38c8a91ef327c8cc88f68c9f193c23788f72332324c1f38c868c9f32d43278c9891f7139427484d1152123d647a8ca7233232bc47bc47317d523d62328cae91e7239c387870711e21bb48d748f191ce139426f918a8c23177421a872f20523d8c30848ed807634aa475c46f190d23a62e4844291cf07640f081c091bb236c59484d31645236e26d84d1166123664f484db13e9235e0a1917a919b054462a48cb8c8e1482464c5270a563072463c45d0c721ad437646b18d62384c6a3829d1b6d22965148a0106ea280a1e5c1971ff60f2c45241818b7a171c2904179802a006c0558091030205e2330c6610cb21482462c3930e7a18f2461c26f0095230629b803f187d22f6299846f0daa46dc1e148bb9a6e415c6a24415880a105245cc1fd01ed01a629c85d680cb01a403248b783421b1484648b583421b14888845b06d522ce39c9066916320ac0de48af815e16ac14948ad85d600a2455c0e3005122a61be8f548dbf07f436f4663a1a6198a2e0c5c1051642cc29048a7887607f4806457ba2fa0f42225c10f0895145e28b855d0ab601b401445798d820d940d144f58af613d42bc45638abe158a452c40508250ec61d8906e90df0ec456f4843876243122e0c3b10b8120fe1d890de85030ec414046c187621b02417c3b12451067e1d8819e899f0ec4267482d87624842415c3b1215917461d885d0901f0ec48ff457d876215f23dcc3b11b711ece1d890188be30ec42f8413b876204ea3abc3b117291d3e1d88b7a8e4f0ec45fe40d78762035a391c3b117f51bce1d88f948d6f0ec44e646638762198a178c3b105e117a61d885e88d670ec4795469587623ca2306c3b11ef1182e1d886b682b70ec40ad4159876205622f9c3b11de900a61d880288a430ec429045cb974e02c22d7c6d509ed147e72682591c2109e639d82788a3b25e425844cb8996494227cc70d0c4511de0ef8efc856f07cc15b43e983f60e921d0c03907790d6638d925286af00fc84a43558e6646121a8ca99180d0c6e29b8e0e862307ec7e8430f8e662dd2180c3b1057a08447ee42c1871e31ca15bc7251fa90a8e28f851c847300dc8a142238bba182a106c6390601081e12e8238831f07b44e5418ba02a3232012c8b11c91006629785b0800f001c0c580190e6e1724377870d1eba009428d8ee9031e10347c8843107d2105a0c7c019000e172420a4019844600640c582110722147c287851b0a2e083415182b7233e0b041038917123e244c2ef873121e61f9488d8197123a1acc3cc866f031d0b0619482b7a33e081c00c82170a1e086428b88f90cca1a942c742a3863608360c580071ff2085c10d820d003249c410382230422) (ReplayFast.packedGroup 6 0x12ac0fc823701a60edc58b82cb163e1ef47b24b958d760fea25fc25507360d1c25f8589148112fe1cd84bf139b09541a345d18e76086492b902b0bde3cfc5908ff71de617444e644bf832610f41cd89df0956129c25f82550e76495c34382550d3e1a9430f86651dda2e52586c37b16192ff65e383f6897f07fc39981ab1e9e3d4c25f4bfb8d72135a596ca6507022cb2587c95f1e9e1fa43c081ab0e6642fc5878b6292bf288c1c089fe88ef077c23b819512bd2c3e0a881b114c912fe25f88b5161e3f2c7b28a6c97f333848ac8d16873f1cb41cf4ba381a642da5cace2f00960c0c17c8ba2875f00dc1d748db87da15a22d9c0210b6512fe80e88db165110f614c9059097e10f23a7c5270e9d124649d8f1c887b03fc5d7843d172a09dc2d290af000e0a645d384910a72186430b857f0a422fe43198a7889232e9c8679039087a2e5413b85a5215e416414c84f9179e2fe453c836b09224374311873b05ca0d1a248d0af000e2e5482c82ed092224565ba834685e30dac14682f0887b0fd421e4819883639b221ed039172a2e9c54890af20b217f407484f907da0fc47398e6b1cde373413b82991cd2326c54087f51c32206486e843d1252106c1a38e6d063a24525fcc4f120223e6a5fbc0070382070c020882a97df34f41508dc485370a9c14d8d50874343c452640b183b602c40ad40bd807202f41d04beb9c5e33346e382a11a910d8e1b1812105ed2f9e72a8d73053a379a5f2c2591ae92f7e1858feb05ed2ea61eb8ba897b7363c70d91d51c492f662728146922318344884bd78e4a3cba5e1c4dd09b6295a5e0c01b07c92ef638a86688cff19fc2b446df8cfe1b7a5ddc31b232521fe2f788308d87357c73e8e9f1b3e398c43f8e988ba317443614bb99eee34025dacd591b9e0a747214baf8b922e565ca861e97472e8c5d7825b1c5236447138c291c652ebe7628ecf1d6630a46d64ba39a36345c6698c291a212a9e2688aa696b70be41924a81807e154c12c890282b3056c0ac83468e9f096c3a7428f98060a3a0cfc5090a2619a2056c0ad033e103214ac5f302b60a52051c59d01452036297846f0daa47da051c0a3083620342434a7996b62a0453c837915152e6e02980511c55015643f8054972b0fd407f450b97aa31ac1558c06851f0a44147850b002a08ca5c8ce7319fe096c70c4b7b9b9a39cc12e8cfe96eb0b9419242958ab21a12149c0ab052a0a4c0cc85ef10592a061b8837f15012d9e4528a0c96b70df41c1837716b52c6e6b282a11c9923b62a988ec95bf30e414d8c06954b1c5431f830a84ef441413b82a7054236f254ccdcd20e239a2548c299227e28da528c5bb0b8a182c4aa4893912637346ab82ab1ce9188639b862094831cdc1db8622946f30e48848bd4945300f46c34a018a62478a4facdd520e239f24f4c3ef082527660a7914f20f516d60f185b505ad273614a90210aba45424a1c7151285272e055829492d314e44b449878e1e3d7a4b7c08320c525b6394869292d71144290494587fe137c2698aa489cf0e5426b84e7128925a646085d692c74514244495f91821b1a0bcd0f50b4a40440bc451b8b9e16fc49d450f8a36143c2eb495d8c7a3e9a4adc409102113e638084f892b30fdc1e284b080cf019c12549579e2e115a4aac93b09ad248600d892084a30af4108839909ae0b5c49d856504a1254e26f91b892a317bc15e821107321cec2e884d6929f16cc128494d88f2132a4a5c281027a476a4a4c20b068e0c7c0f449478b42251635f85209243004c490460f8c1e19fc29046f99316274c79d89ee8dbf0f6c2b4445583fa1b7c37c8b7288a3114422a84b0893b12740f448d991b2134426989ee928718f4244418b83160fda4a0c6c121d924fe5c884df153924f626d8aac92771a0433e852092731b040cf84cc926f183c58e4935947e0b4a499c2bd04220e642d282cf09d124c605583fa925707740f183011b823daa494c6990d46135a493c3831461039e05380e6896b290409a4447896a111a492c4a107ed0eb61d583ad1d9124762a284ec9233247448c44e989d2175a491c8c10a41248600e882c923f07740dfc1d5037d246e48d837f06fa2a7a48ec37f2171246e5b88383150924664c3838313b1245e609837d06fe295a48ac36b1f39244e10581e89223059c0f442f585ea1482487c7b107ed13a62e884e8920f2ecc9128852920b099c82849038a5230622bec539000e15fc39e86170af92406194915c8e9f01442a98bc289c313843a7457d8c66148225fd0e30a7e3e92248c5c70b7a15f41d841c9907220d441088290922124c37c81c9097d23fe4508cf316cd16a636085a891fb472474e400d801a1e8a47dcdd51abe0a9c73748f783ae079408048f581ae02c40144723833649247ab81e30e45003601a87790eca0032112d14d0449224674c8e931122357a479c53517b123c61c487df0ec523be7ab840c8b5316a42064891813606bc01a91b08f231b0426646c3872a1b0c26b412782022e9c09380d68c9f0664014415d82ba049a29bc371188514162828c60878346248bf406780ce018c0f442e188ea00ec1e087f910c21fcc082810d0c5e14dc327914705c1069e12e907280ab14cc01c862f0756043423a8f21205a1fc43f987f903da3e8c0d3810510c230341718655029e1aac39086e11122)) (q (ReplayFast.packedGroup 6 0x1bc24882770f96244417d805d12f21c2c1b483070a36335c25884611ea20b2c39d491183863f645348a6b0ae229122bdc96322b239e473d8e1b1cfa028c7214491868e277c00385a507f615ec2a084910bad236e70d82591b9d21fe185845b1b411f2e74191591bb5100e02f809100560d1c18e854907e20fd44ef84030532174c2ea87cb120a144c8f291810cd20d2423084791c2a0ec47ec852915ad1f2e0d084030baa1cfc1a38549072e001c1238843056643745524403868e15241cb81a10f9624142899207080647923e5c549034221fc1a38247063a001c2df85cf0f96148243fc34706420e5c39f88c10bae15048f242d5a25a017c89580d905a919f633e851320a2460450e8324887315c44f6843916fd1ef600b8fbc8edf001c49d91e506160b9417491810a4217dc2b4473b8cca2a622bdc9df1dda0d1c1cb817907f60b94185804100ba024438990ea8a3f18bc6e543b19b9e39845ff8e7e8343009c4ef911314460fd42e385bd09f22f3c0d0851f14460fd48898eed03421ef4207857b000e171c1d8862707da17f4343869f0c42167469b8dd91b9e00e466e459d893a39e47418e1b1ab2154412c91be8af7444c3de83f509f2009c4ef857b068e41fc2f585ed0ede103c46d84ca8af70c9c51183f50342444c5e784f91dda1724013805d04ee070c7ec8a6d148a297c332837514ba0b941b4451fa1ea0fec2f789511e1e41fc0f18914893b147c8ac41bd8b3a15ea02ec04101220bec02e41a1a226288c01389df037a43d416681a107da3ee20d0d113148e009c02f8091002e0fd427c912d179e21fc26b873b13be288c0de90f5059a0fec83f85492426068488888db048e070c105849d1221236e90985bd0b8e001c0c088db1501100e2e78402847b097411e44e18c2e13823f8c03d0fe1100601a840091df1cb4890483fa24a20fa34ac0070d291afe35f88ee923b07cc7b648eb85622472321c73911d50606003818086c7190c1b145c58112021400380288b7717142dd80070a4116ce11a85b2910f00cc4434897871e225a0c6c213031904261c7810892bf009c62647b58e522e4a3c3c1f91e710a9615287b48e3f0aac3c345b98b3e16e20dec02707ea21fc311871f20fe152488985c909f2288c77685ad148e2c042029015178e3ee40ee81d5037a0db413b8fd914da257c52f4b01a226291c013805f01220f241fa887f0c461cec83f85490b92288c77689df00de484c7e084f904ee479c580901703ba132c23c91489603093c289866908c2129423c9111172e0b2c25f4ad7863a00346c391591b3900365658dcf1ab200341154acb97c21c1c0868dca9503114c2584a51885e2f1a523c02700be02441e484128a3f2ed45db91f5053a147a520c5a90995288e2e6911282b3001c1a3893b02b128760ed8a3c82b30d1c4ef800700863f140ac8b5a93bf00547d649cd965a2c624b7c0290517066414549639ba2374c6da8dd5014636f247ccecd1d8611d46d548199cd6206473745cb8052035c2e5428b800e0a2c1b64121824207a2477c2ed06d1009e07f83f5004d20c64188acb07020dcc56b483194ae291c52447d185d60d9a310cead1bbe38945408e8683e307c483e4579977a0c2a17ac4e50af10a2e14582f506d5183e4b1830a8b0f45ac51e8b1c89e34574139443d81560a5a149cd091c42095c6ec4137a28a0c2a013c7d1004d034e30784d6804f40e485780d320b6009c069821914820a4c09b40d3804e034c13380fe81a7009c2c380d3087a2acc55e8a87040625bc27880d3087a2afc013904f09f223ba2c3c73b065a0cfc4ef9256804f2ebc01383390b0e009c069843d06560cf45578abf01a610f455e8ab3004e07fc63b84ad156d161e2578027975e009a149c397076e1cdc2bf8a510c4104de2c48346804f10f40698831065a0ca41938a87040625bc149857f0b0e2afc47c8ab3157a23bc07f870b026e021c0134831852616342c4883085270a4c07f42b786f60ada4afd01d1e763f6c52e429385260824101861f0b92034c21e808d150d23d650e8a231e7627fa149c61f0b920a4c196808d01a610f455f80d3087a2af427c8327156623be21e80d311f23cec522813b165e2adc8bc8ab08527023414941139bc237ec6fc8dc302263792149c831087a034c5078aaf029e01bc1494831a15e0d1a149c61f087a034c25581f9156e2d8c3c088391eca172455f421d8e6e1bba069c0ff01162ebc07f90cf052617bc12a88310e26034c0dc8325043a3f042f448db91de1482149c29301fd12fe25f8dcc85270fd414942cba26a23d2149c0ff052641fc3118bcf0596236a25fcbe11cd10b2e06982471752021c2898509087a0b2c0748ba705e20fc412a861f1dda13e40378413115e0db489a84f9097e257c25283af11eb2c4c5878a1d11ea2c7a4afd12322b6132a1d7ce731aae37347208099075d12fe27c91e5248611e423084a50996024c25f80bc91eb1a3458c44bf9fb22c3c52f40bd9aae39a47ec80bc85e3020c1018bf68527001c25f825520a240ac30f80d309f2021c590829305e23e743dec3f1082517464af8a1c897f187c0438083179e034c7d28027a19e2e9c0dc8b75064a148401382e70b4623d223bc19708ed0b2e19680d3a15e27342c4873b0c4609542e88fd7067617b421e85d9097e28745808b07162a) (ReplayFast.packedGroup 6 0x429c8c0460d956e2afc5078abd155e3eec5224495892a291218fc05d001a08247fe831f1efa1c040038ba7020203548c0836b05d6021c06b431f80ba00347fe82090202035487a8393174e433c3068f830342143c04383f107da035c1d3831f0e06252a2e5cddf1ca235a440b8e86892b2afc15b8ab085e319740aed227082502466b28ddb1f6e1f2a006c2f1001a3bb47d9805b00c2017417c8303060a16b40d0809107e2015405e804508621c147f18fd924162932048c2f100ba003477682f90086492c7d980611f8a3fc41818305064e001c2d681a1092a0fd41f88055017a05744e280910c4e2f6c261cfd92416353a0aec15d0ae2130a0aecd651b4a06b40ae44c39fb2482c54d4495801a121e18181c285e301740068eed05f23ecc02d806106060c141938f51078a3bb4021924b198a17547e285ad0342015405e83f5094a0bc405b8fd9087625f2178c3c51fe2175400381a100de0bc404884310c4e1c141d38fd903d605742438bdb14e608dc53b44878ae22824555868d15410bc61e280bd034227147ec813b0ae205767418e651d5a1fc46d2413b952610dc4c840b794a62bec15b8ad28123174c42185f1086215a40ea8703074d01166448ae308763222006c3f507e2011405b85d300ba277c17887bd000e06841f6800d00820c1c17d809100b604ec0ae9181076a051c209847b222246ac1c2c5f10861057637982d68277016c020813b124210c48c0905d24a104ee38987050e1a191c7f18d1e801b0a6402f87cb0baa174c193800707360034289813b138a43dc8c08a3d03a2077490f83a6801b09ac0ae82fd0019057613589510616335c17b834902ba35646e78d9d23a206b43d087df070905768ac83bf1a6e361c3fe81ad0fc20e1209dc5d30b4a210c09d865d0c7218d40ae84b121ee48d425181db0b0d04ee14c826b061604ec17690f7230109ae135841d9ab200d46ce426ba2b2172a0aec8430cba18dc31c86350962128c0ed84ca82770a6402f89510ba60c2c1768c311b4204ec307885c8277335c3e5857111b618848ac83bf1a6e361c6eb87fd035a1dec78f405f9baa456473e4045816e17542e9829900ba0c9c3de854900be09ac8958fb501224214289802b008a0bdc3e5830b001b19a4230800c816f01744ef82f1064e1ef400390f507f6107405b85cf0e7204ec24a900505da1bca05bc9df07f643d40d0925f240e13b47da85230a86436c0d0806f016e1f2c24384c302b9121e3128cd9157902de0d088fb138a1cac1f680b6883b010417d882d0e0a1c3460040b78442469405b42219aca376c1538e72816f10741108c890e7602dc2438d368443236c11085cb807234da20ec41d0e76121c6e78db51ba2154c4264487854e2edc6ac441d8cca15c446d83bf0fe61d0c2bd8d371b6a37446c391c5090e06b420e8be3132115ee15391f48a371ce485842f187ea0fc402e851b04ee0684159806f064e0e4c39c83a703aa497417886250f96130c4888041060e024437680610e1a10c228dc05d064e0acc0d092071f6a09dc28d85d70b460fc41f6857a8a3701bc02e83270566068492f92071f6a0bc413b86250f7a150c3e583ed063e15ec09480410122016c261840508621c147f18147094a146c2b8843b132d146e59a8a21165625148dc44c3937615c484942f1804a057666c91ec82771ce44ef84ff172a1ce43de83930a9244ac86e84ff210a109c372830a80ab355c6248e6b1b3639dc72f80551cd102f66af8d9f035a100a02ec13b1dda010c92582f900ba0d1c5d38367042e2e7c867808307da0fc418183050a8a06842e185d512761cfc5ad80bd120a144c2d986c705962e040ae84b12272172a165c4c3082502f689a8ba706ce03a42d69031202a176438686f30c8e114401480931fb2482c36180bd106229f421a8a8323be2a5209dc34705e204ec15985a50532001c02e81a107e20fb41fa87cb12a2175486781b9173e174c421893b16ea15a453e88310be233642b88a7f086a2daa09dc2f1000e0d1c02e81a107e20fd45d390cf02763c9c16582fb0a360c92165c3b7147e0c7a09dd0cf174e001c1a380e905960bec4bc83250e161c4c09d836b147e19f2165cba7068e30ac18f84ed0a820c2c172876f0f9625441658a868edf29e4332873b9b9a2edc734431f84ee24443e542f185e2175417882b321ba0fc41a3831f063a0c8402f800700ba06841f680870ba61cec3b743b19ab2373c01b83b092a337348ac8e688e77104c057873a8edf2e9c003839723ca1dbc48ac73f17791dbe23c815d08260ebe057802885e30d1c178805d07e203a40d0806f07ea2e9c0c98f2708263e7413b83af0f962c4c488872b02522c442b88ab3217e283a178c3f1068e0c7c18e832100be001c02e80e90342497c90390511642175c2a091e500820fb45d382f10cfa36cc146873b929600a233ec27706ce0ebc54387cb05970b2c58941599ba2121c6e9413b827612c2006c15922b214ac6ac8d9d1d0206bc00641599a6e361c6e78dd9035e2b2a02ec05d1dda15142e18158880739f47318e9f0fe2367a165c57114f901762018347072e0fb41f883f513be001c16585d30b86175449d805d0ede0bf44bc832503b6074c0f1820d0e7619a433e863721ee132a39dc65d108615a42fa84918e1a132a165c403068e0fc41fa80070342))))) (q (q (q (ReplayFast.packedGroup 6 0x20c453e87cb0ae219e2426c4dd09b62a9a33cc67916b20dec5bb482da2d2193c1b34817813639623dec165170207a484f845c8a3343dc92840918a320242030c7bd00c22dc41bd8b548f9720c453e857114fd1ef6030838106e62d823b7cd8b23ad15be2a9856e8dd729f421d89848d8f3b4c8ac8dfc8be717cc21a843b13c90bde17b84488817102c0144581a2b237ec2348e0089d314e42c084e884731b1c11c907317ca1ac2364c5df0bba29ba17bc43505ed1b1e8ac82388d67047435946af88ee06ea33ecb170702298a11ccea31ca608e46b7467994fe2a2233ac5710f29199637386e5051119861eb92368caf10bc7ef4653877610ec51a462180422fa463388ed180d182656c841d24a9180686484b08be727e421b8b828b97047401441218be60fb4251411d823a04822cec04500bd15ee6cd8e691cee1fc472f45498e863d1424584b086bf46041af82b28a47154c70e451f9b9a2fb47344511919a2bca287c73917f5142654d843b13151036375840c89ff3d7c39c86e50e1d1076575843b13410bce17983248073107401e80391a61130e933852b22c5124673e8dd51d3e32446cf43bb92f610d44bb43b1885a10ac87b81d503c62d5a080c10113690bde21d89da85ab1cd43764289872e255213ececb1b0206b46d8426b8d5e3d1210bcbe11a6d080e83290f6834320c447c41959da2119476a407f8db606cc03f41598ece41d2093cd9f08e63a7a080c43b1649020e041916a81d31c0443740d78cde053c8b3400d87e20032043c99708762aea006c00d082d020e91d91aa80bb10ec4d6405b8a2609f202ac05518862b6202acacf15b20dd4577404395b22bbc1c08a4c808314ac64e400d801a1a7c021800d067601043438055042e0c0c17c82b109560fc402d8ba7173e0d9c90585d51fb2018202dce691cee366c6148e5e80ab0fd402180870106003419d832d00820a640d0806f0956129c1f883ed0d321a8c3e588f7174e017c460805d04362e7c4a8810102520bec89180550baa016c8958297147a0dac421870d0cf1016e14190f714fa182421a8a83035642fc26e8b6680ab010410d8b9f22460bec14c895100be23dc3e5800d06760cb434381a100aa03a4313805b01ae174c379410180820a644a8821b00be1f2c66b800d06760cb434381a104d621fc02a862701d2174c2ea884320be19e4093870d0de621bc08040e9846a44ac4a7828321ee1a9c2ea8a7d0c12180421a8b790cea2d3a02ec0e905aa017206bc2fb00820a642d28a150f96016c057841280b7086c14b82810692016a06ac21b024a4514144802880b7016c1d8404387ea010a02ac0551a6e377c1dd8dce80ab45646ac86531d0d010e02085d50f7a277c0038041001a068402185090a22144c02a88eb07da035433c870d0de617c414b84ab094e0fc434f8fa702b20bec61a8fbe81ab1ef4196854922560a0c17b869f0615016e8ac900880ab06840218509001a144c3de8007067616b41f6805b0cf2080c38685f1060a0c0c17c84ab06d2129c1f88fa70d8601546d0849123f2070c030ca7b153e0dd4542405b80823f14159404393be001c006832d00820a6434381a11f6a010c2d288eb0cc212ac25383f100be2544421805b10fe3efc781918121b6035c022812722b2377c36c8dd880b7189c020829912a2335c3e5805f13be003419d86870342016c7df8f032302436c06b80d50922049c36c91591bbd016e1358bdb032a377c7d18dce808700341968fb50f7a01040d0820300863ecc1828ff100c2016c1f882f90606001c19686870d8612ac25386990b86210c3138bdb09861c342fd8647085a101422c44c3886201140e184c28923112421d81ab13a5080e1598040832b154c12c88ed213200dc698404187ea0102048c50d0bad01060068041065a065410188f7076e024451f86bb125102460068041065a06540488203801a010432f832d032a1b2477686870342080c89f817921b60fc406bc0d7008a0c7e47d805e81af335c093866501ae34dc6ef8bf30cae1fe46c3886105f6147c3284203801a010432f832d032a1b2477683f1001a1a1c1f68cd70b96167469b8dbd1b9e12ac01c8bf30cae1ff46c387671f7e09dc0d2913c832b1cd47da8567225613fc87b86bb0d720fc420992511f3a0b544ef4041808206849038eed001a0cb419d8fb5032a169427685230a860c7c39d849112be080c24ec917150d124650a88af08250c7e006832d1f6a3bb466c81270956129c1f6866501ae34dc01c81011f3a22bc05790db116a49420cac1a1240e00341968fb5008202460748eed07e20176048805d1ab2373c72188db04710176932849d1a6e36f401c8bf30ffa1d9c13b916e80831ef44ef81a1240e143c776800d065a3ed402e85a521ea0fec276866121b614342a184ab094e3e9c0ac80411f7e20fc0ca849082b30c2c1b0835f0995049e46d8e8282030efc3f9874301ae05646da40d78af6456206ac04513e901760d09207001a0cb47da87bd1dda1a1c1f683f10b3a12ac25386990d461a7c6038d371b9e377c46080390bae37642868cdd1f4e401a006c3f500ba0354776800d1efa1c1438182f90606151402182171ffa0c9c10490cf0202049c2e180d722560fb42b4896a81ab017400682091f063ff40d0831f249a497c0438ba702023df406b80d50e02) (q (ReplayFast.packedGroup 6 0xfdc02a84ab0e7e0474209916b0ba6094413984b9051222dc0d042518b4a086c2b3915d128e0a2208ec5d500aa12ac39f84a507ee056c158821b05320e641418285023a0f5c1ec8611032b2a94421411d88c23f7c139900b05ae01140ee81d5166620c4441405587ee17540ad821b00aa04748b6916b0ba60654351869912523d2c0d0c94707ae46aa0cac5d302b60ac414c873f032a2ef40d0411d80aa0fdc2ea815b0562086c12886870d4604745e3900b08fe01141eb88111086077405386332301047608e827284a3174c0ad82b105321cfc0ca8bc7201606844938bbc83432f1c480805f05f610720cac15b05621bd4139411d866a457202ac3f70baa056c2d282b105320a0c20985d31502047434f86a3094e0e6419685790f62080c8058045032a015208ec3990e7e2ef4141811d2016436c16b8901008a3ba417d81a100a904761cc873f177a0a14141821b00d6159c16687b111a2094408e91e504160bd44a44a8187320fdc1398243067e086c39f833d09620f542d448d191a2070a53fcdcf1d060974680457988b618f4185411d86560d040bf81830e7e04742bc41e19062295c37b81e094fb377c53dd1591d0d2406185817f0a39234609c81410e4d172e11a802104360b3412082850b951bd64808bc68d9b373467f80310de9107e6e68e7319fe39ac366841e8deb37347398cff11a239aa179cb71169a1bd4545415b81fe0bcc0ad4a2f885a10ac0718f728f233eac8ca85130f21107620e8da10932116a20ec41d1ed2402a294c5551cf10eb66ef85551d0d056e159830302b60fdc0c5920b05660be418185d5017a001c17b83d710861afc0e18060837b0eb40de447f9cfa3a6c682847f1c3d06f673b8e7319fe390472f8e191cd639b42938b9b042618bc2a981bc82b7056c179c3050565062e4f6852882b70acc118830305f208b42a28461000e12ac2568347061a062c01c82470baa170c7a8893b145e02f419286f90dd6076c0ad903d0be5091e73b8d9b1ce639a472f852717e9062e159822d095612b41a382310a8a0bcc123818a949b34dc5f68d588df33f9c37c418b894a062a443ca47149114a614c8d571ce633fc7208e69013214a444349a199a2340467e87f11a1d0bce70382f28f5b2bbc57589a115b21eb45264a739baa3a6c12e8d0494df0c047834a5197da3752524cdd90aaa3a02523cdd91d4a09746844a439c3233fc88b8e6885e71a5416881e305e60c024f2c1b30db227924e8c43508762742219cbc7049615840318432946b12947ef49f5800e10141c289f51089201653e843b035646a2364c4df100a04ec33686c9073d22ae0d988aa941b44e4510494588762512455c8ab141928c60c88bde91572ab488a8aa281bf037c4554a2f9f922ff2213c8e51a7e41cc6bc411d823a109a510d1a7061527be381900e93a710d44c4467fa21a0d1a1f0c3e10cfd21a604c8ca0873f1ca4434896c84730e7c5fc8239144236dc6f48f711bc515964e989ef0702262a187c30f0ac928b65178a430702282a511c1d91b2528463878ffe91073b0c5f68de48f57177c3d5428795362a144c5828715191be60ad832488ef1be421d8e0c88c70c6c29a852b1db108e65f0847704710e7e6f28be11d850d8e441846314210d6e17d82db068e0d8c1728ad915de010c5268aed159e0d6c1cf4a219a7203c46f2463d8c7a3eaa508cdef1bed220e7058e031be11b7667380f11a7919068c4917f06d20d9c3208cac8acb06ac5088a490dea2b1228ec51d068d0b6600386bf06ce1bcc16c447781e235ba1b1cf5923ca0184717424d80264882033c24d00ce092c2b0856506c6144c23b8581802600746ff41958d8e16040ca4691938a17cc395864b0d22220c43184db0db92876385871301a50b2e1658fc28fef14243fb4a15882610949284601859618021b1c24d00ce0d8c2d9412382463632231c46f08c63812509c34100191c5e38587130e2e034a1e0c3c122891fde54e8a9b14ea29c44c587f714991af68bf90e708b9138627092510d7a135a501c0af06c20a5a4fac1dd06cd1b168a286c522fd27b66ab8e6f01e233fa4efc4dd0355249e6278bb7180d23b647689df140523b61be8926893f127c47649e59a8245646bd481d95da268456c8b4915d1126e24d881c93bf0dfc50649dba4aa2aca1f1c97f086e29820b1c16307c5267666f8cf7053a330a4cdd14b10b50f0e0fe9260803300641e141a79a0a375474d81a71cf925ee5db8d3692ef39f45db8dd492d707e41a9496392fa26a415b899a92bf19bc8e043e381c60f8a4aac99d12fa0e044d4494f8286250a058c1e30161252e525838315cd24de05481e892430de41bf8b528da71c2c2b443a3956e2bbc56c89a107462b821dfc3bf0da6240a1b2c58722d60d948b689368b5707f40f9897080333c9400c45a98b5602bc2d480d283c3137c0f049178052076c0ee806c84c714c4131822a914b22945b38a3106e628b233cca7f0cf1011e02391f0922337542aa8e7c920b10c4071904e84472d441118b4e8a7b14f47e448f98c36292a47bc1f90c35234e50c897313fa284c43380b91cb915762ae88d291db135c2b1868491b716fc29042d983ba0b62466ca511fbd22d62048611828a184223fc55308fd21fe2f8842a90bb264c21d8aa88c9f10ec4d3428d86d20dac146864e8f97) (ReplayFast.packedGroup 6 0x17d4159871d085a0ec414580de84bf0224288815f050a17120f2c185001a099c13682551cfa387c7448dd503ca0d5c23085490f35079612a826d14a1022e046808b0019058e67d83a082b3361c5f08d9c823b222444087850f8e05c465b831881d30fac28c40d5947a30bc1458916817b46a44c28f1313e102de74f8e7d06123a5a041c0ff007101564c68991130219b42ef839e8073035423081e50baa015429c856b0b5a0ce419d8337064e3e5c2ab8f510106087c18182b1060a0be411882d3198a129405b86c3007227142f9872b1fb215ec09d86c9087627141dd843906f6270412f89c680733e5c3618fff0ab6152c02d80070a7210641c280df020e00e47ec89a1087a474c1e888090e861dec3f98135077a367205bc963016e02f44f6408380aa079419d83371ffe156c06a805b0a72155c7cb8461000e0a6415980e90b3a017c0418cbb12a22ee48ac83bd1b0e337c69b87fd01e20562041c2fb027a05144f4883f010503a615990db10fe2e741c280e303ba075430883a7009a03a206ac0d50562015418182f10d4a3ffc0f285d5064e08c408e82050322247c71b8e090a2d04767cb853900b61a547ff811d1fb21fda08ec19f2415035602a86a50baa0bc47ff819f00b63e5c1f581e5000e0c9c15980d5040a06445188141075d03560f282b300aa1a9419c84b1064e17541788fff033e3e5c08e8f6105960c2c23f804d0532368406a8163138a17cc3258a7c85970a6402a81e50baa0bc43528f971ffe067c08e8f610672156402d85390aae0bcc28489e905260b2c48785f285e7079419c80550baa0bc43528f971ffe067c08e8f610ab2016c29c85570ad616b44f482930d320b2c2f986910c961b446f642cba46610147e1411d83ca0acc02a86a5067212c419385d505e23ffc0cf805b1f2e0fac003853905320b2c026830b05e61c0408e804521b621fc0b1851510dd0bce2ac83930e1e0e9c36282f285971a942588fff0ab2016c29c85570cca0b2c363804521a63f0c91942cb8ab20e4c38783a705960bce0e984a285e30cdc0f2c0ff00aa1a941788f970a72155c00381e50972493c49d89470baa1cfc1448fff05e60c0c18282f9046202c437c913910890bce00382b306ca01341ff82fd05e50ffe1858a0313d10d9617d814505e7104c37c916a85e30a640f2805504de09542c180070baa1a94194884305e229f42308a4d12a23d44179830b05da183a179c4a5095a04a452486d91155079602a85390d4a175439f800707d60bcc9278f970aae0d9425486a500b614e42ab873f000e493c7cb836503063ffc2ac817f0d5e067c14c83ff05620be40f284e18d86482c17b447799fe39a44f68e7723a6228a0f2c87f070a27d40f2870e87ff240402f845b1b4211da1b2c4b1068e14745c0860105110bce02a826f0baa14e414c82b30b4a1af42c180070a721694290826f04d209541f586a5067a0ca425882f31e0616a48b583b085e7169429c882f124e2544290873f0ad616b489a8413149202bc1b2916b0b0e1a6427085d920ba076c395922d140e452453e86d907fe21c417946bd84de0acc134829921b60a0c2d4c583000e148413783eb0d4a0cf44a8805f09620bdc4e285f3105e057c32586eb14fa2e1418386bc875f3bac2098ee900da0eba1b2c36521b616a2058c2b116b608c4058494785a616d4158832505f60b9c026883e927f1554603493d8c960bda45bc1b1036634ca45ac6e5130d1c76003916b015e25ba10dc6a5060e050c10d46bd9c121af42514449989e0d445f68c068873264c4af8982814f10e4224405581fe015419c80a68ceb01dc513443d90ba0ed639583b50cea10ec0fa8a53087a2a821dac3b512f919d621d8a088a231a540af82d186020b42201ce1f1d36096c682435f808a3f7c805418b87ae0fda053c5d500aa0cec19b8327014e0ac418282f9060633140c581c306be3f6442e8a771326282c556807717ad0d7e2ea85ad15fa2b5415b8a5483170ac4662833b0baa16b439581c307ee0f340c5835f094a3f6420183b5134203c403b8d691aaa34c48168d5886bf070c25884991b420d7c23fcfd90a11062e0e1818a86bf3f6423f920b06bd11fe905898a887b01dc51543b5931a25c433a8990831702dc4b1818b017b10ec05e435f81023e3c53a40a780aa0cdc45b80a720160cec4d38af9087611fa053c8b700aa0c9c19b80a706be402c19d800705320fdc02f804507aa0f5c17884b086bf402c02682b30b86001c18583f708260474057804504060f64501835f10dd029e45b82b300aa0c9c19b85c307260c1c17d85111fc60ed4102813902821c1441f9181087a006c05381e9124a1c72288c1290baa1cac80580070532221c33284a511a2144402283f708260f6445a45118a22243e4f289508a23144450d48d1949e44544fe48b780aa0c9c19b890e91072bf426f8a548d3324fc26e893c8ccb2f0c1d044f1865e13c22c0c0771341094e421825305da160232bd15914fd0b3e16788d08c670a0c14286110c1d15e61b185550abf39fc74384651d01107632b83f6866b19941a342f5a40a09462339208834300cc01e8cce80ab03fc02a415b8c222a9202ac3f700aa06840ad85a50abe17ec212841284370bec48041a182b60ac402a82cf201609cc2fc8045023b0a6402f40558baa056c2d282b10436))) (q (q (ReplayFast.packedGroup 6 0x2f9a124c8fb092107863818716837b03c409bd1a9130a273c1b98994822f456c1e0830a81470f5c2fa842a80ab03c446c4041810601047ec80a30d4a070c2ea840f075e0cb419f86870a860a641e283e700aa0ac417c80bd0a1204dc20c82d1022e06f209bc13b0be6136c0d589d0822f001c43f90cd0d7e1bac4028945132902f61878e6e80ab015409081e1061e402c14382ce81631ec467240a3816206140208083038617542078249016205a42a18299065604dc15982f904be3f641f78007078a0f9c3fb81270146045c8c48641109a02f2051c41905a221fc05181bd0d7e1f2a12fc1c3000e0a641018283022f3f641f783c507ce0c6c73589ed052e045a09bc0830082150c05882490baa0cac2e1840f02d20ac409b8fd903860a6418583ef000e0f141f387f70d9a049c12f82cf05da21fa09bc2b10106010405882490baa0fbc7ec832b038605a414c8203026e2234167c0450be604ec1e28a4709b6123a141c2830d7e0acc37982f9113104de1588283026d0a1e3d88ee70865092619e80b0824f049c74c41179b3e3a7c74c8473112102c604185430b86001c08b8347127601040e185d5081e16b41e283c9059e0ac417c80b10a7a3f64168824906360a1a124c6bf105a0924290431b8f9601847528da508e63ab2187cd9f1d3e3a641458473153d0b462178bc7145d0b3e1a38f5923ca0c2c7ec83ef059d0a1e73b8d9b1ce211cc14342cf801a0d6c8058a57106229543258e76852f39b420d898885173a7c36c8e9884a710ac21680632261045e1168083022e0fbc0f3c3f104e506de6b18ea51bb234240f38e8a82ef3ab46ef8e911a1e079c6b4411784c20104185832901060acc0e18299081e099c0bb826902420f241e285c30baa001c258873f022e122c151825f04a60d842d9417787ce020a0acc66d02a2200424b40a39d2a388c72680a31d19046645b8d70822f08b402081c304160c2c2e582b2822b34240788d62817b3a846d1846d1d51010604183c50081015614b8ea4808305fc04183ef0081010e7ff8f970cfd01062d680830a860104181840f0baa170c0218055001a001c1f384a701fa0bec05e40fda32a065c3c840bd9dd210b414c8121017a01142f98a470db2231205ec281051501562d680830a860104181840f0baa170c021800d000e0a645b2834705f624ec7748eeb064a0154216895909160a8c02289c50be60bdc32588c480ab2f1c03582ce8087003402481290532051c8ad824d0232041c08a81170566132402a832d07ce082c0ac8121017a402c0218163061d02f6166824a80ab0acc006800705320d1c49d83e70946048405e8349050603f4140831b02ee255452381b705a201540d98d64836f06dc516431b9a1e34242328d0685a325542b8899113aa0e044fc40bd80c21f2c33c88a50502342c6b280f101790a5e6848dd9248e3a2a020c08307de020c1f8833d067e0c0c12a80830092150c14c827307ce120c20785d50b860a5c0d28ee912b210b424582a3138a17cc49e8d0f1d5a35a46ef80f100810a8e6828dd51d12431c74d4297846a008400381471a3e04541dd41b793ae264c0db89fa81fb1594145817719be343c6848d071986340c91880fd10e505de0788d691aaa359469b81770b310a2e6828dd51d123a647318e931abe3a5c01880530e910a0674f8e9908ca3a5a090c819083d020e041812104e20a1212fc6eb052e2e742f9419588c60c6c6fb85271be505660a39123174a1392090c1210106056419c800c82b30cdc090c083050a020c1408305032a097c2e9859f0116001c1b285d5053209544888a49060e048423080070532070c32e82fd12a205642f881b10be604ec375843b09a648ec4c741218d3e0224047819f229217ec5ce81208503020c1408285830a0032140c08305320d940ca826d0112021412a85d30b3e1c3404580070baa29241d68911050211841458489050a2e742fa85f118620a8a145c26d027a17145ce90d5082646ac15942818532020c1b2819504be09b412a8a49011202142e9808b0baa0a04905829912220eb4003828b050b17cc36c851e8503104c0448085011e09b43868007050a171414082d1022e17c42654285815e0aca12fc083030a174c0ca8083000e1bcc2fc8365001a099c12f83ff0c7218ec32c800d04ce0a1401185d3000e12c4242872324a10b4609c82d087ff020c0068267050a008c04480850ba6065400386f307fe0bbc15143ff86ca020c00682670ba6065400386f304be0ebc258419581060614006833701060ebc2ea81950e7e0614006832901120214133826d000e0d942e18413077a0acc057916d02b6210c2b4870b10de436c4a68632877b077421880ac832b020c2ea8185001a09b413383bd075e095449380070e7e12c436f8194877b020c0c2800d01120214133826d000e0d9417d83ff077a04e420982b3087302bc2e243ff827a18443938fe7082645ac15943bd9a3e001c0a39123022e174c20982b3077a43dc2c386d310dd0ef620984cb0da62902090c73f09621c5c09043bb8e7e12c450e84a2875f0cfc50943a181be10c21b2c3ed01050d5e6c38bb71b390c662358e7c861337645f68e8085a31c3438982fb23650a1604485c5050a0b42179c02901be256a178ce831b4a3ab48168e6485a727444ea42cb9d0615546ed428b8e1a) (ReplayFast.packedGroup 6 0x15417d8f690492402c02283d5059e12c413b84610125010e0348055000e010c2a28041008e012c77683f70b1e3f2402d8559068e0be45ad86c303c63f641c2808880db48041b48a78808701a402a800d00da12c4040834705f605945c080431a3e0f241fb408180da12c4034800d00aa082c003830b068e0b9c17480810a86103c0548fd910fe0222040c397000e013412487bd01be03a2036c0690082003402a800708c20f14036847b028a04f41fb83bb0a723f2413b83c1097e0d6c1498bb90366085a03dc5110a2a0a9c110406d878a01a40068055000e0c2c02684b905ce0fdc12485390aae0e84074406980aa02042588069045a1514117807b07ce0fbc207806d1a3e02a4057842b01d33f6404440afa0f24242054c127022501b6003923506060be4130806d1fb202f4044c13b0876064203dc069010212c404480690a8a08b420985a30bae27bc83c822f010212c402a820b000e48cc03d83dd07b61284056860b14821bb4054870903d1022624c807b84da09bc1fb4069810212c402a804100d20fc41f383ef0792103c194807b1a3e0c2c8bf86f7228901ee13982350652122c12a9135246a02240db8177015e0884206807b1ab635846618d5d08ca18b422340af84fa13240948fd88113122c042c8fb054501a602a8081008212c412a80070826168c04285390b060fac034882f0a4241e40448c3108a60c2c89180e9115e0f044bb827704fa1374524408992ee128c2da81c0810b0204258832900820954042827307ee08d41ea849912ee0674026812905f614541cf4085800e0154040841306520214044819d1a3e045c18580af024a00a20cec00700aa010412a8977033a104c13b851507760bac7ce41c1915e09dc0cec27d0af20c220c8c9d30275044e7ec92551509020602a820b000e12941e28113045a1514117832906060be4136826104de256420991030102168c83c89ef034a20fc0c8819d024506961e28023089e114420f85208323064428983df0816117a0c8d0790c161bb4384806505e60f92089c3c5094a118412a80550416001c04183290826044c23d8145027a0eb41e04113878a104c185860f220628845068125072a0bb480084c517ba171402683010d660ecc0f48bd112b20a54376896881270d6c1ab851f035a2932040c545240e024439f909124021a1426b8c4f17d231b46228fd90fe101b62df85cf20f227bc2b4860b1195015602a849703ca0892033c9bb087625d202ac1e5012608141c984971ea212c40d285ad000e0c9c0e0854307e20f9c1f783c9081e0a7c7cf81c31dd23bac0c8848300da124409482fb0c2a006c11a84a307f619ac38189ef00ce1c5c15e8591010200944e280450be61cac089864b00aa136c12f405599d2382c02a8d408227088c4e240818636020408986250be626ec264906d038e0172089c11304d2332412e8d8284d309a404c881684d300dc061875d0eca1ebc3d1827f23a2396a0e0c0931ea212c424b8205000e441c14f81c31dd23bac20981910906070424885a307ba0ebc8aa408181022c9c5928b090b0a26d20f2c3370127125c04981e5044b011c0e141e58126003424b8f510962122c0d281e507ce0fbc2078ee90c2a089447d8221008a27142b88269054f097466182a719fd09a669b8cdf1ba6374407889e0844b0a8c022862502ee26ec2b884e51d2a376c6858d650c9a026c078913a83cb3d442588497012600341a38165000e441c0e1841302720bec021851107ee0f5424c83ad04ee195c2ce4093890e125c7a881e504d20fc41fa809304ee070c20981390871024e12a81a50386104c09c82fb0b8a024c20489bb09ca292453e851108de08946ac426983ca0ca412a84971ea212c4245826907ce0fbc20781c31dd210b41398129046a0e7c110840d00f6356c2658cc280f70a9c01b89ed1cd601ec67f440d9ba234dc2848cde873f26ec26481ff13a109a624b8f510962001c1348277220e070c209813905f622bc7ce83ad015e2f2c91d840c84d3079419484971ea212c40039107038604a413483eb07ba0f541398483046a07ac26442699ea212c424b81e50826168c0e181291dd63ba488386250652095424585ad000e0fdc2b5826900d201b483c8483086207ac4dd8a4914fa132402e84e50cde11bc1cf87ab1cf1079647d851707e20fb40f2451791f609547a884b1091625dc1f383ef0545089601b82248a2b14445db8e69054e3562288cdcd1b9e377c6ec8dcb0db211bc3178bba8a1303c47c244c9937610ec26444e5887626d2265d0c10b3113264ba89ad13b226f224bcf510962122c14c85d501060fc41f383ef081e070c774861506060482111c081014e1a841114121854604840db85f30db205da248cfc301221ce4463448f9d862edc6f24483905607021b1c36308c72edc2af441f8b0649441eb83f707ff099c2b443c184ee0d6c184c3090a3e06cc52643bb875a104a1d7d22d08610eb67ce80af115e4444909802907b243da13eca69087625fa08cc11904f90dce33d864709461c048c343658cc210c21b0ca1915ca23dc57c40b7816e37521adca5f14d20b0c4bf431b932e2af45078aaf03ea2762187c5a5033a4202058c0b107ed0b3e185834723ca0b9486d908085370a6c6ec42979bbe39dc1538d68850f1dbc5118cd4850707e42d5425f8536)) (q (ReplayFast.packedGroup 6 0x2c2c0b887831dee05144f680cb036622ea0a2c157136503764b1849504be0202042cb0514b20adc57f4047804a0fac01285390afe001c30c8617027a148411a8021008e253c2584047804a14e42bf80070c32185c09e852101aa08d40108c5f028a23240ac834706420a2412284e702e60c0c09480070a721b0435380d50b5a037489183fb04ee011c0e08951026e229433c807701090376003815b041603744f44173800e1b0406a8aa523e2005492841598c32185c09e857f064e17948a8855d03a215f41fd4145846a00842bf80071016093c19383210512006c00e806309ce1b040d18948827b08d401085a511820c842ae402b941e2af455c872102b10096012834707ee00ac258868307b612640b981811ed205da015cf51004a0d1c003802b028a0bec89183f709621a0c1ed85c7027a06020a2c02b004a0fdc0a28173868e12c428e83db05d206020a2c007004a0d1c2e385bd127600ac1fb80d51ed2159c8f2818123e20054258813d87aa2504928402b804a0d1c1fb80d5000e00ac18182fb08f6051409e85bd0b8e24ec3ab8043146a0c940ed83bb06ce094a015c4a5004a0d1c1fb83cd01aa16b4244843f0b7a171c123802b05f20b946188173047238bc4b1848f04bf10dc5258acd056e2b9a11cc83114f208e2129d00b10621cea015c489087e118418683cd00560c2a123c025068e122421f84a508c20c341fb83cd01aa3da48f2802ba3e200ac123849d047224644768fd90b0108e647a89cd02a21e1c2498077104e26c44bf90fb137d05de27c8646804b094c19380d5000e009417d81c307ee1ec439e83930b8e16f41fb841302ee12c41ed818104be2a920bbc3f7094a440c50685631861009684d8253064e0c2c2e383f7000e09a418581290b8e0fdc3d885fd01aa001c23084a508f6051409e87570776010c012827d04fe05dc4688a5482ef06540bb86b10172330421385530aea214442987fb0f4a2e842cc8d3b1bc505de55f823913ca05da13fc9a912e6268c4a9897c84fb33d44728e2f17d606cc1f142698e7a41fc7f1824d01d1097e2f785ad099e402c1768495210209da129c5c707ee035400391f105f2004c074907e82af26b44d589bf137226dc1c78157174503a63ab8499143d0096672802501d108c62d0849f1181088e1c984ff24bd085e661825b1a89067e49e85f2833b0134537418b8b9a020a0b9c57f031503562ea819d060a1734041840f0a8216b4240869f07de0fc41f382b307920354194833704e605cc11a85a70042245206ac307038603520b1c1b71d31035634f86690c6e452426383050566067c003821701aa402c0b1811512c5085e34f86690c6a45240cf823518be0b4401084a30b4e12c45de83390e7d07c634f851c833b17340ce41e983f640cc07a41e589620d1c02b8372822f1c9408b86e0822b045474c41c7a0fe17bc278419d833a00e419c80408383258c41889ec833b173419d80408323070c3d68fd913162a5c5428a0502a248520bcc5f301121bac16f40e7859a039a005c755001601f20bbc1770aaa1b720bbcd2101e235da0b9cee704a5057e00383ca81c7038c85d413b8bea0f82090ca910a15022e04580fe823b44fc0bc4119a336170208bc1f90d19044e426918c81fb135457b40e9948a044c55e40df8a7211c2021c04305e502f607e850d1f55029e2c183ed07fd02162e889cd02e619b43be8785103e222487e906d08822cc2023cb2914c62c8c58b804709b207c202ac30b009a22b2023c91b0cf9010e1ec83a08073001c02a804300ba151401c85d50e720cdc023804b074e0be40ea86c31fb2104c376907901121ad41b2403980ba15140218337014e017402a8039000e021404483031fb100e602e854501d200e4053c5d70096463a01cc05d01d2003402a8303007204641e280bc8103020473740858a8a08c404183c507ce103c258887f085a057c06f407b85f21b0a033cf751375017e14188a080bb010c02a80e9001a045c193812100be0f141f383ef0962122c042804501122714805823500ba08840db84dd014d01764dd80670ae21ca4350805c80bf04840218327022e03a4006805500be01ec02280b10a723f2492f85570c8628fc13b40b187ee1ec4805407b80aa03a4006811700860c9c090805f00f63d847cb80b080bf017c0228089138a26ec03385710e5201740f680c5029e0472089caaf141e07cc0894121822e03a400682990baa020c1e283e707de103c258848b0241045e074804300aa001c19381170276150c1f3840f015e10aa09dc007064e045c09d8203001a0c7c1fb8127079a0f541eb808709621cec0b285cf0c1622ca0b2c43d07062bec21d89a8827714e402d83eb24be146c1c2412787ee1bd48054117840600342e98083078a0f9c1e4840f086612c4159887f0f520ec428980d482271cac1a940e9866e010a054cb4b0876271a03dc3930b5a0d84469848f03f202a4074837720f201ec32189ef0a1e135456840e991f2294a054c72b1296186c1a98093864e2b1a03dced3176e37f2034c25f17de2f9a021c05500d2010c1e683e7008201ec02382f90d86024c044885d07aa0ed2049c0471fb102066af82a11c9101ee02183eb07da0f9c040807b0102010402183eb07da0f9c02a835b12a2221c28881b322b23562040c0690082010c1f583ed07ce) (ReplayFast.packedGroup 6 0x16c333806080b7004c19f8013002e09b406a800707da016c048920700c21504913920109da0cdc17e8f5110fe0da40bc831e80c3016c00b805d802609b4047805c80b7016c030406d8aea2ecc291405b800e004c00b8271179e197402d40618026005c1388bcf09f209b403086e90616191424440618026005c1388bcf000e016e2e381810bd2029a015c3d510fd005e030805b002e00ac009865b0dca1b9c2a080070b7e037c29085b304e501964bd8d5880c3035400b805b000e0244903815c80b7005c0098055867e0cf401c404d85a610ec5b4402b8026009619f833d060a00e200bc013067e004c2c6802b04e613e45e783f7067a0be4182801709620f6c24c86470301005e009858d094a00ac139830506060fdc7e08007220600942f485eb089a005a012c0d500261634015827306063f041fb822f05f213e45e785bd000e188c012870921a20c1488184a5067a0ca419b80070826070c0d2820b024601943d98167126d00ae009858d07ee00ac2f786f48057004c2c683f70ace06040358261038e457c27c8bcf0b7a035419e86f500aa0f5449284990056001c02d82fd082601340e180ad1256244a02dc64705de0bb42098f9d033901561fb806b01aa001c7ef841d0962435c204865d0c220152015c3070a8d009616b80e101d1005e2098a15084a2f02009c0130d4a004c34f80130682004c196833b001a12ac1fb84a70d461ec400b80250056402c304920b05aa41e4388863d06c500ae2e48016804b004c06a80070a8a47c416a80150d72182c1eb9250802f0354009833b001a12ac1fb84a7065a1ec43518017004a0244805860924160bec7d584630a21009606a8013065a0cec00684ab07ee129c35180170f62003427c8623201617b42f78a1f003643d41d1920b049a09dc4f18c2d12a1005e18180172416064200bc0070a8a01843114013850a004c01280170dce00ac45a830501b900ae009802b002e001c1fb86e70dca1504182865b065602c402d85210b3e249c118405b924e158a015c0170026150401280d5000e00ac927835904460cd2015c3f70026005c37386e50a82001c17e86670cb6236c2b385630726147200bc02500260c1406a925f07ee0f3460f84a50122001c9039227119a1214256854121221924805831f0e7600ac1af816507b22044883882b037d004e14280250026035400b808502fe12b4254807b08b60c2c2a280ae802f004c06a80252122151404887050e1a1c6c50883f7010a0ce4195817f095a12a40c180b10c1225dc0228da10852047a009c285004a01b404284ad02fe12a403d845b0026016c7d38457033641142704013810a0cac1fb87b1095212b4036807b08b60ce406a890123e2004c00b8fa708b2144c35a923f226501ee0128339065605a4256817f1b4218246d080250b9e040402d83eb024e01ec1244127800e0bdc1c2891f08fd040606a83f701621ec417c840317220bc408082f7042e436c150830f1c7e3664721902d1ca101b601280d5240e497c048808506720cac0bf84ad0952060c39f868524160fdc3d880d50122182405884030a8a0be447581010d5e01b45c84085807200961428025060a02142f780d50a82001c3dc85e90cba0c1c31d86390c2e17ac2f6864907ee049c37a873b027a04dc19c84a92266207400d90f51f1a30b414d825106ad04f63898979064a058450f41378c2e17bc09385e90e0a0d1c7f185e50c1a440413b804d077500ae0158abe810b009404287370cb6188c2bf85ba810b0a1404240e9851a24d2042c025060a02142bf861903021c5406ec351124d021601282fd060e0c142a0864920fe021480580dd229207c4254881d05ea0d5a06ed07f09f22f3c17e8307060a12e419281db1c120dac129408589f20fdc01282fd060e0c1406a86f50ace01ac003804d12560a346d98f06804b17240124061a3e20be400980e8808f05ec0064025850a009425480d5004a011c29c857f0c32185c042832b02fe018411280070616116c06e913f1b42312c56f844881bb2a94342892280c30094023817f010a0ce403086170c3215fc185845b1b42060482f83510c7d018600380d5004a0cac023857f0c32185c0bf80dd07d6021419c816905f20184787893503ba1adc1b5406181aa47c400a857f179a060423b86bf2416018206ec539046a04f47e98021154a1482042c32b067212e202bc9af136226fc8bc89bc808f009425484ad065605fc19c8169008e0fdc3d880d5044a0654058830b08b60a1c55b8aef15b20dfc5214047804a12a4256832b07ee1ec41e6817f067205a406a8047032a02c4185905f08b60a1a023c5bd0b5a47c417c8015008e436c810923b24a1011e27c828f06d207045c8813714f219e403089cd03fa368471e843f11fd009601283eb000e00942bf86190c2e011c02b84a5030241a40f28347072618fa02bc539046a317c09e80210a420fac38c4047804a0fac02380250c2e18642bf80d500ae426c1a3839703020ba4883851d12863dbc10d4057808e009430b86190afe14e406a80070b7a060402b8347072e24ec14481b909ce078c51f8fb902e604a4181827712a2229433c91151399015e012857f008e06042de86170c32035419385e500ae40140f581d103aa15f47dc8a3f096216b406e848902520c0c13b8f5705263d840428a0707c6)))) (q (q (ReplayFast.packedGroup 6 0x43644f9410980ea291439581f9021230dc611857100ee0562084c075148a1cac00f8013004e29a42b884350f2a29841e6922e80eb04c40638a6b00ea4954009802714d212943188a6481f318bc08684b4818f12ac03ac0750026031c52f835510821fbc39983e912fd031e0468075002625fc03b80c714d21cbc7ad883b1dee3be40e689f2818f01d400980c714d6007c474401392fe007c21d8a691e820fbc00940c780ea25fc03ecf8f022d01d60138a690e5e298c0fc807509e621043f78f831e9e297a03ac02714d2007c21a8a61003a036c2688eef14cd007e00f8075095e29aa03ac01f00ea40e41f18a6112fe03340fe8165021203da00fc01f13fd01d62548074803f007c07c8a6a803f007c53485ed02c2031c530401f803e25fc7ad843b107601f477b81092169007e0fc802701f241645348a6b148a15c40aa815d14c2036c1ea8615236a299c2528a6309a2007a0aec72f086a408c3da415594ca01d48f48c3680eb29942ec84190bda17e45348a5907221cbc03a843b12fe40e406d89ff01f241645358a450cda15c490d91c10f2a222444083cd104a1e648da90fd096e299a03aca6900ea19b403e897f207227fc630905910722914442857112d901d6535807512fe40e44ff80f982ba054a03aca6b14d201d425789fe80fb01f40fa8a610bf2296406585ed14d21ca42ec88e311be3184275919d106a20ec843856d1ece3bdc7c3888f117203e404c8597005a014406182a50eba1e9c3a0818d047e0b7444b407d94c217e452c80cb00fa059445c407d93fe29842fc8a59019617b453487290bb207f42548a6510ce467441c88351076421c2b688211ece3bdc522888f01f20144016807d06661d4452d874307a23cca084c1fd02ca3e2401680cd0e56176447188df10ce2f8c41a809b1026108c029815513fe141403b8a5f01861d743a0814b02ce042462a4167948a0cbc52d415590ce20e4410809b005a238c46f84a9095a2994531866d018605543ae41659dee20ec433415d82ba1a1c0fc816114d201d421a897f14c2036c1db8a6d00d63d9400f8839226e185441083cd14ca3ccc1968a5a82c3009c2f683e282bb495419d8a5e82a712ac5314131866e297a03ac1f90e5e176447188df08763d6c2758835107621047b388131dee21ac30985250262054c52c85f914c232545f189dd216a01d404d90bd0ebe030a0a9c525087607e41c880cb111e3e1c45c80f900a2154c2cb802d013215dc42587a70e82063487481530f1d04c641d8ef700ee421c7c48a590bf22982063c02712fe1cac2828c9514be01dc046c3371489007e81c801f011a003200fc40514ce0fe42f68a690e5e40e44ff81f909de20d4414905514ba17e4457870d20920db200ec01f080a299c00e801314d21cbc21d897f207248bc46a89ff079a29940fc84ef1072072441084411a5e298c2558a6a803b101c47083c50792103c5318043003a0f9c1f78431245e43dc1de901112fe10ec53484431e823e445358a6d0e7a297c8bc87d114b9007e00f842b12fe10ec53483e70027009c1f185ed11c2004c4ff84ad14c6031c268806b14ce172402e923e818f12bc53584a914ca19b439584ad14c617b4013897f03fa228441c8885018e3d045b98a6c818f15ac3494013804e0f8c2f6897f03fa04c45228077002610ac2028a67018e299425384a514d6298c26888a1035620e452f8781221e045e1938a5a818f009c1f181310026232452c83910bda10ac2028a670862031c4bf8a4500ee07f40a8921514be1cf491c8a6b0e563c54826856b0efa1dfc7a08f91103e1d644318a6d20ee16b487e84bd022d004e52285ed004e25fc1e683d514ca19d45358013088504c601383e302ba0f540988a6482bb17b42c6907f14be3d04215840520ee06aa098c02707c617b42c6907f14be25fc0988a6b02b719dc7a740a38bda23840ad840508261e3405183c70d81056e533907709a2172413d8a6282b329a4013897e820740e4006810282af1cbc25d414583f23fd209ed039001a03fa09dc52d0f821f0c08288590a0e21cc2d8856d0ca104de1388046824f192c7e68f64823f00dc113402585620094025811f0247009c00b411f856200940258017056200948f8801507f60be42a284ed1f523bb48244025823e09b407f8024823f098413785a505623c3c81081dd09f23042080ce6519fa09746e540fd8e5625aa074cd37198609746b240e19d36375468282071d11037e28184fb0b6d037629890411761034e449893104ed02b607e8a5480d7137426d8a6c8053086403580288153078425140a79dc2029c76c852d1dad029e29285271db5023e18784ec810b495452f407b940237742928dda80bb203c30e405b84f6005e036805b0026005c06a83ed094e129402e8c1f05fa099c4bc86e70dca1504324848b04da09c412a8007066e196c04285bf124e1cec29080d3027617dc033804d138a43441b881ff18c619bc054405d80b6129c00b805d00db004c00b827104da01ec133805b0bfa122c12a83ed00d901ee9328dcf0a563a0a036c08f00f608a43cd879d0e861d1c0368e8d1e8a388a03dc07b1bb5023e73c8e1b1e8a201c4288bb31d05021670f8e7d1baa3a24135822880f737446da848d1765016e009833f00b6004c00b808f0961016e009833f00b50186187827680b7) (q (ReplayFast.packedGroup 6 0x1f8442c80c300060e2427b80950e62181490b40e5855a1b5c01a86890d16039409787750ec21f7442c8003071213dc2ff811e81cb0ab40a780e503ea07dc478800281cb0ab40ba877d0eb21e6404a85ff1b763282039c0111d4d012e0088d6703360be46b58d811996181400f802f1ce20294039874f01ca0a6402582611a89039636b860509ee217c3f081ab0711029600883051d5e007c05280e503620c1475440e5860a39da052c3051cee0c1475483050106004418186db0de202940e1861f1556181475640a5860a3a7a039c10d0c0a1b5c017852701da03cc039812f02d601dc03880a51096215491180be814b18bc08682150dae149c0828c1b181a0e341a5834d039e1e4c3e680a50b62216c42b88610e8e194460a907a814b140c2ca874d0e8101ce076862f021a085430286d7005e149c3b887750ee61de408288590e8e21ec60d85b10ca20e341a7834b069a13f428185950b261a2434580bf109201cc052874081b718146dd8bf081b3345c43b885909ee0ab466340bb84b63e62012c475004902662a6912881070fbc020408183de222c06240418022105a012c533021a18bc11d4011817600441368eec802302ec182804100960094008801f05f2343c67b8cff19fa0d2c60d87c50eca330c15088688083020c05d854521c6005a008c041027a004400b40418022020a00ac1ad189500460208261067a0cfc19b801504ea004400f802f05f20c1418180d9038608b47ec8013007202042b585fd09f20da404c8a790e6e1bb204cce771aae059470c40158082004400f802f060a0cfc19e8261004a036401c85fd1a96394470881651c910046008801501320096137822d0a8a0be407280250156023c84084f906d502661378e4c802b0044037801502e63932008c01100830264025401180de05cc07f8011060a08b4084801f01fe036c037817305f228e402041098c5e3ab207fc2750532230c58d8e728023004406dc06f02e639ca05dc22d013304f406a4011803e01bc17c801102e635b40d680db00830c0c0ae4011803e00bc0378305021a0d2c17187c50f821de477d8f8b0022010409a81b102e63612020c40f1afa11cc6bf40118eca1de4109802f035a02647c980bb025e140c0388010803f007c19f80ff06760c14084813d0082012a00ac2b10029042619f813d002d031e2938108803f0c0c063801f1b4d042636c846f0321020e06c8016803f042406c810904c20cf419b822d0336020c17c83050606007c01c81c309f208b42e485bd21a2366c6688d31037a367a084c13d002e035402540418212010207fc0c70606369a041c0ff018e0c0c0ca83ef1b5e020c00b41958606031c07f806d07de36ba07fc303018e03fc0368da681ff0ee407f80171b4d03fe1dc8da7010714fc137808321c5031e06383b90b5a105a063c3031a6203fc06383031b39031e136804b030a031a07fc0ff0606334207fc305060636a40ca86d70b5a1bc407f8d9f038603c47ec8994833709b414241958606366a0c8c6551fca22520accc61107222143958ca90cde21e44fb41338e520dba03cc077217d00260298158800300b409787750ee61d843a9800100f20954004804b053202ea005c03b11e604cc00587a2823b022c08e40e780c6039a058c2550161063629283be83031624274417b8936257203fc2ad00fd005600a91f082f3342c0788e9a80d7004c03584df165105de17b84db0be505ce06d88c282b3026c01680f102b231d20b8c52b0c0a3c3438f416781e23d0a0b2c0f10e9d02160e1808482c34474458415d8386004a0acc7ff0e86014c20d83fd07a1055612a804706a101f61ca8393189601f44184043800e010c02241538a661952098c03704b2130a093c72d18f1047e398838b0cde449c18841178bb63bfa084c5cd0095040e85e8bb322a60f4c2109170802b0054072c0251799036e07f80d481b309b407f406d804e0fbc03640c7845a0032060c03722ae047a046c0370062330a042c2771fb2004a03ec7090e221bb202dc02700b501d60218066803f15140038075126a1c1438686f3003e196c37640758a8a0be401282d8803f17bc8484013802627fc81c897f003e01f421d8a68803f004c4ff92550672297a00ec5ff0d59004e03a8a69003a25fc21d8085066e004a00ec013066e007404240138026297c00f801d24a9007e03a835b0027291403a8a69002629b439281f9003e0234063897f087601dc06c8a6101ca204477783f914ce41dc35480c10396229a06cc01314da1c9464a40c7811a028e10480d9020502360468a6b148a01d453481f914b2028c4bf801d0662296c11b8d2910721f2487f84a714c9028e03a8a69002629b48518152803b01d45348013003e10d400e408d948a01d4534801303f2007c2b8808d14b246742ef815d12fe470c00eca61003a036c7779076811b05a4006801314da01d45348a450ae207e40938a630e4a023441c888524361294532408d80ea29a47ad81c512fd01d600f8075247229aa03ec027003e01f203ac075004e007c03e808480eb009c00f807500fb0f8c051801c80eb009c4bf807d0119004e00f80c714d6042453280750026009c46a91ea80eb031c5358075148a1cac0fc84f31072221408b8a690ae225b437e91c2822f031c535872b03f213cc41d8ef700ea2914013897f00ee) (ReplayFast.packedGroup 6 0x442c36d8b391682487481d8b3c814f01e4512801f0116270c39980d504f22cf4066843724320cfc5604079895e007e04589c303fa01e459d801f0672289200fd16100f22cec04589c3014e20e43c0801f00ee031a053cb45019e1cac04589c304221e2c4508b3d0bda0f5421584051682134c5a385c900ba087200fc0cf00f22cec39e808b1386029c00f843715823e0459e40a7968a022c4e1872b16c60734835401f84aa05a4067807916761cf404589c316c6443c21b8149166e2cf434185ed07aa48cc78280a7024a0c9400f907e80f3495406780790b1a03645128b450116270c21b8b3d0bda3d040ad81ab168e2cfc26983d516821014782407981b228945a2872d0116270c0fd80cf15823d3c282815b0356485403b80790fda10dc59f81cd02521db459e80f507aa06bc7dc891f14e103660458f4f0fda20f44e181fb019e2d1492a8437167a17b42548b3f0cda2284093856b0c463d048698b4709a62d02067c0cf16762d0c04582c31385033e5a1808b13863d6c41d886b1072221421d8b45066e2b042b881330dfa25b2063c337158103161bf8c428187000415d40c18b3200c4467401380262f62053c01302f502960098180813b004c4a44099802624a204bc0131181025600985b88107095414240818876310a03ec92116ba0dc45b640738226135426e84df171501460948020809f07b4671404b91263f640ae404180261264106403584aa0a14012c00120150086000830a803f17b487b8904803b05c484b8bb080333a6c2a88e88802b14c42958eaa8027000400983f1180e006400a8c670a561a1c0108235072e0e4c5d68273068e05a40ec401980260fbc3108c0702aa048400e80190026008411a8397072605fc0f38346803b008400c8c6717aa1a1c098401997aa004c01080190d3a31b429a83f3175a317402881668033006400e8271175900765ea802100a20c1c636853502ce317200cc39707260d1c183813f00f900561f780138026313c1ca81d703be0e646258c3922d6315c00c9081052231ac5ea85910a5e0ab400a82ad072a0e4c1818155180e030406e838116190066000818b0575004e000801904ea075c0ef8bd3146e06ec1598012803309d4627800102aa28dc49f40158376004e009801517d100462188088801f359c0788e9c800709d415c40018336004400f82f9060a020c05280011dc2000c0078e6305f2007c04180a5000200441828ee10006066c007801d007a1b5c23a8fef0ff221840a985011cce006200ec01f0336020c052800100220c147708003001e0be472f400f9fde1fe443087fd0ef61fcc3fa84750c5e054c365912f0e420414606866f205a053c3f881ed1836062401283a9003a3464007817506ba1df404c8444803b1fc481681ed020a306c0c48c0d0c5e043410a8475007a0ea4007835d0b2e1e5c00e80810a9a0b0200ec04f013a1d02007c66f071e053c0868215007a0ea43ea87d70fa61f2444281cf10921efc06280cf0a9a17fc2c982c50bcd000e18282f9003e004400080a500063ad43f880831dc23fbc3f98105183611d43fc88610c5e0adc0a940038106004418280011dc2007c7f787f910c21ff43bd87f3020a02940cd82f9004a3b0468a800303623afa001cfef0ff221843fe877b0fe60414012803d1e3e3aec75f84750e0e041c36c80c709c6189c259800f08bd000605280830336004400f82f9060a00042398003003a029c7638d251d6e1b640d88040803b004418280010de2029400f847306060f1401a86d90039010601780f8806b000c0088e748007000405286d5000600d41e28011060a1bc4052801f08e6020c30f8ee5171d00d61e280a50daa004418286f1003e11cc181801d8362070c54f4003814a000436a852d003e11cc041819b00220be400181b1003a18bc07c889d005e3474691860501b1007617c8e60801f129422e40039d8a3ac4317889d10e621dc082885918360d2436a852d1d86104430285af0b620a642cb8f9d1ca500060008e35003d00060208e71010600046b2808300223b7c00f8083014a0be436b82ad1dba3af4001875d0ec61d9c082886110be003c08b84f680070ab4041819b02f2000a007c52d0dae18bc32880f3071a0d3c606800f0cde0e2461987df0c0e216c27b400f8c5e03cc1a7838d181a1944337872d1865000673880a50336007c17c8527009600d403986d7055a007406d8eb9042a043431780f3069a0d3c1c68097001e0254061800101de037c34480e50ca23c241e740ef8a4e180c345899b09ed039636b80f3071a0d34317810d0a4e19bc33983130eb219443f2887b10fa21d43bc87e10e8e04bc1c48d2d0ae500060b680ef0001037e01a8fed02d61bfc09787ef0eea1f741d28388818715342c98f2c812f007c05286d7055a03cc1a7862f042a00d42938ca10eba1d8c3b388610eee217c32880df09ee1a2434585ff071a007c086834d025e1d040b5816d009e3fb200ec2ad0dae00d42938d13021a18bc061865101e60e341a7801d069a039465091dd079d007636b82ad01e60d3c1c685270c5e00d40618651021a025c00e80e507121f6c1e740f3870e306a00ec38b012e003c29386d70c5e00d406186510d161a240868215055a0d3c07283cf0f8a1f0409d877910b213f409784f7003a1f9469640c3855a21ec43e88770eca))) (q (q (ReplayFast.packedGroup 6 0x16c57c408180da021c56180a3134e025426d84d315da020457b4095840a01f455e86fb06f23f8c56a8701165d021e03e8abd113e3e7c56a407d800a015457e80710c9e2be484d80d504f62b7403cd25b15d901c60138af9086a40fc572405b804e269c39e805b000901b602a8afc80bb172439b890b00ba1bba02dc43700922b9202bcafd15ba29541c088831f5d014e04589a6809317b406c8f10808719c47bf40318c72255a012c02500860012010c06705a200d40434019978e1584218400b857e073a002c0010042001412a800b1cfa4834038400b80163a7c0108d9f1d320bf47318e6f021a06c41f78dd51b3e001412a8e9b0a560f9c02480d0801700c400282550042367c6ea88f30f3a1d1c3cd87430a6a3a6423980791a0a00bc02b843f18b6014c74483ef1d3600640058cb307a6454c5d9862b0c521a2c87e85dd01d9014e1f380318042367c74c847300f9008674c802100020c1c17d8e9f1cc618bc00c83e71cfa11bc036402186060fbc18f4005800a00841f78e7d00623a6423783071d3d00c601083ef241a0012010c031000201e46828e9b1baa16643d183e7004100c60188005000201266cf8e9b1baa14ac107807914e634147448053075600bc02b843f18b6166407080c10f361e8c3ce81f5025605ac3a187550e8e1d0408180c90142026c8544031860e3a7c0bf8e9b00023754295807900ae001468282fb1cde398c2cc862f0f42218400c849900620a2c328403188c21a1c258401980f2341474d8dd50b321e743a387a30eaa1e6c3a1852b0062083c5398057087e316c744801901c20eac85e915317661e5c08186890d1617842ca859b10c90016000805b00f229cc0028d9f00b601b4024805708f6046c183817f028e39bc02a828b15dd01b603c806c80b700146cf83ef1cfa0c0c6ea8e6f0ed2357a002c00100f200143528dd507de39f48398f6100b6375447e8be0800b01e4682800502da05ac02b843f18b63a6c0008dd5012a02643bb8e8900321664070823d0f361d0c1e9915321fa033441188271dee1e3c20080f6813301e41f381a680db00040d3400581321ddc03680048133000404ac7f90f4201e46828dd50132166404a40999e7a39f202dc1231f2d015e74b80791a0a016c74f862d0002375401885350132367c087846d00ae1e6c3d187a110361de4430844b026a476426c8e9880af02646cf80011baa016c74f807911e6015c539409980f234140008dd501323a6c2cc80991d36016c74f8e9700f234143cd87a30ff602a417f8e7c8153206c74b805b0002026403c8a731a0a37540188e9f05f6398c74c8281239e1d1474986d5081e3a7204cc00100b63a5c74f83ef1cfa11a403ec08b1cfa37545f0801711f9015e1f7805680b7016c74b83071b3e119c74c405b80f201f41838d9f000229cc1f7805a80fb01f41838d9e80fb3a5c0388e7d00fa02561f78e9a80fb00046ea852b00da3f1a03cc3f1030a0034136808312ed01c683980011ba901b66af81ad1cdd016e1fa80570d3614ec73e8e9708d604a46ea907304aa3d847e4806d00b5015e094800100ae14e402dc0951cdd015e74f8e9707ea341473e85330d4a00046ea862d08d6043c2b59073016e349c71d825504ae01dc7b082e11f92398c038802700b60c744e440219d361fec73e8ba11a09004e0bf808b002e150c06a80132402424418380990071004e079808b002e0f142a1840f01aa16f41f783f10606012417d817f1e0a2f3c27c80070042129c00980a91a3e426c82580791e06015c47d816311b227b421b807c80af237408a8056804305fc07a84b10bd21a7c32380bd004103d60bf80990961004e0e981e31dd6004a079c08b07ce005a077c08900ce0df4026405780ae26d201ec03f034100ee01e803b18b1012e15d804a81db2094423403781aa171c00b83c904660f1403685fd01da00d46b18ea51bb2388429580370add03b601a86648043456c22d802081cb0d1400640df84ba007206ec0fb0836130440140db8072423a06cc06d0c45033e03b81ed0fd21fb43c0876d039e226c0b740c78cde443c0a782371971002e293825d0015029e1e28c1e814b1e84280874a813f00c48e540959d2e367c84483191cad015602a8307038501d603a8a291b9d01d601f803b1b3901862c6827280ab1bc40c9807500aa018203ac0610e6e16344b091a280c3064c00381c3027e1bc42ea80610b92025483c80a5007101860e186f10baa011c0008ff900ea1724030407591f6027a030c001038604fc0a080470de2064c83c85d505f6414c0a1813900ea08840308277052e24d486b8f9d05ee011463e85cf0072291c49986870e6a11942a588c71bae08f46834075800e01d204fcdd51a0a3a6c12e89da8103065c46b407983863bac7e180a880e30c5c3908696803f01c459d833b003d01c604589c300f228940fa80a7073a1f9c3db87e90f021f941c5892d125e1ccc0678b3f02a22a3c0408c7f035649540178b0300e203b407880c70eb216b40d4810b055e027c5df40cf894e007a063c01f0116270c21d8437168609e459e4081811601e451289c301aa029c00f8151242a0204560858b1685029e00f80a716060dfc1b88b471672197c35d82d4814f029c5a187311e9e1fac43587ed107a022c4e18079144a07d400f843b1efe03548fd8b4706ea) (ReplayFast.packedGroup 6 0x6e8458b6f0222422c7a78b6e802f005c5c4400793ce001c5c7401781160bdc5c68017095210148668821170e420c8c14017971a1cac41c808b13d6005c202878b16f9005e5c68839011627ac0fe801b1476318417b842f2482007c5c380cb02a2005a00dd1830d722e343958839011627ac3c58b7d0952434c0188d94802f409437b818716be0e343ad400b9072022c4f581fd203e101400f839101961d6c0c39045171e247454d800b2482433445f8b8680271014005401180262a6c0088055171d00464f581fb00ee3d3c3f6876d002206ac2698003082a2e22009c9eb002e0e6c7a787ed107a2474009401780ee1ccc0f481cd2429004e4f5807716de05a412a8b8f071625944b380b9016a02cc59285d51e9e001407580cf029605343a0885509ee0034686401193d62df417b8f88800f015454d40038006015400840038026173400b80010026000c00383f100c1001e00183290026006c0028017078a0f2400182670b1a13e420780010a86001c0108243048224e403983e702c500868ae81b700d601cc37b80270999006e2e48013802e022c06a840f0a86000c2d6833d067e0cdc1948013240e02442eb873f014e0f1404b8685003600140bb85f30ca601344e28067033e1b8a009c08b00060cfc19e80130071006e1ea805a8027022c0018337067e0cf400b840f0a860c1c02a865b0cce12c406a80070056001432980ef01120bdc0968d9a80132dec39d4003800a005c1f7800300121724008c0130385002600180090116035400b85430002001c2078055240e424400983c5079200440228177006a4144523401181c60582001c0090116035400b85430002001c1e4840f0006008413b811d21ea023c00d802308fa00d401280450be218ec05740038116035400b80010b92004c2de8009081e0f1400180730dee0a4402140038006172400980090002010c04580d5000204745234003802e17242de840f078a022c00480d500021994738849d06720cec19380030c1a01a402f827511ce20d40088f67086e0b244cc4011956a252c570899f08aa2b9a004c01100022054009804300220a1440a801701160354207842f0b7a0f241e280130bde48e427c80090002070c01b80e700c602ac4e581990dee00a4039816280c7133404e807306561ec40db40118116005c207842f008a020c04580d5002e103c21783c5001201140008a47002201540778b7a802310bc0bb40098116035400b8543000228cc207842f004201141e2803505ee0fc41f380e9148e002427680e70b4e015426e80108013267471c80091ba6374406e8dbc801300044ce8017000a0a742078e4700120fbc7264009853a097400483e71c8900661258063003100fe038806d15b600fc92d8aea80db01c404589a500da285c0fa803f15d60cec001832718ee2b1a038c07115b62bec02a807914a501c619d800315f60154529803f15d613740368a17025a05140a7809280db00fc575807d15ea134404589a503fa0ce456d806d15f612bc00188a10c9620e444288ef06562b1a036c07100d901f6038820114a501c60388afb21162b6c03cc03f13be2baa038c91d10821fbc19c8bc515b500fe03e803f15b612ac001808b00e2269201fc4ab000601e457d8725011626940fe8339142e0c9c0008ac701fa43e401f883915ea020626983c2807f022c022803f078a48f203ec4ad142d01e61e2801723f901c6252815b15e101b602a8a5280bb0fbc20b40178116005a02dc42b01aa005c2a180ae807f0f1400b4033806600fc66f4057901a140445e4053806602ea024c03f013d010e1598084804f0a64069400b90221c34825400380ae002c57e805b14aa000c03c8af9004e269c55e80b921de0122001c05b14aa002c57e804315aa017457c80530d560dec5cc843b0b5a000c3ec405d80ae016c52a804315aa002c57e8299121a24242fe873d0b9a01b42f1405795ba016c005888315fa3cdc52a404380b6002c4418afd14aa010c79b8adc80872424486805b0016220c14c80571586022c4d3804315f217940e8890b01aa3f044368a3d0bd1015e005805b210a015a005c05d001601c457c400ba072020455e8f8315ba017457c805b14aa07cc03e8f4f0fca3d9c1db90611586177c00582c7046a0d1c78e91f306461a040dc811880170edc8308ac30fd21f243f68f8315ba0e2c81c8a1904ea3e847e791f3030e0b6c5648315029e002a040c07d00ba055c57c805b14aa07cc04080ad20762b9421a922b09e616b4420876b0fde2f2456e408180fa017457c805b14aa07cc04089a70c9e02e47bf88a9106e20ec56e87891dee422c07b8a19039606d4576866701b5020602e815715f2016c52a81f31a6a1fbc5e48f8315b901f602e815715f2016c52a81f315aa062403e8aed09ba020455e8377205e269c81c8a19025a1eea040c5d5018501f602d8a5515aa496455e837700ba2be4485807d15ba43cc3f687e3078a02043318ae5086a14da040c05b15ee02b482a83f9082501f602e8af900f300143278435041240d4572406d804e269c21b8f1115c9016e036808115f2009c4d38087086e2b9402d8add03fe01f455e8fe900f21fb40af883d15ee134c930408780b62b7403e8abd00aa031457e4081832601c6327800480b7016c03889a70c9e10dc57c804995ca1cf4024405b8102)) (q (ReplayFast.packedGroup 5 0x741548008803b000c00780050c0a37d411587a30f3a1fec3a38f7b14fe02fc27e8262802b001c00c80110006003c7418f7b0ffa1e9402c8e7280270fdc003c007060e000c02540078006003c0038cdf1a1e00540094007800601ec00283c507ce003c00380191a6e376c6e880f1005a007461d8a4700fe2dea003c07b000a001c69b8d651ab603a400e8906800f001400f8d871bb6377c00e800708e6376200fc005001e037c012401399a2342466f801f1985001e0098006804f14a46e840258002376c6b28ead0006003c00a8da5003e3a9200ec0030c0a003a00cc003002a087c1f88083026e011c001800f00ca0aac010821f07e2020c001800f000a007403240158032005400c800f004a0c1c53d8d0f07de3ab406f8004804b0c1c6b44019843e224a00ac005001e14b4046822b0f3a1d1c3cf8859082e0fbc10f80150c0a16bc1318a470031005620b8005001e14b4046822b0f461d941f78d0b1d4a35945f881b31ce5003e0138ddd001e343400a817d001a09541f88024804f0c0c00a400f8002002c03791ef001e3a3c1f38026801f37740058eab001e081a013c0251bb9005600a800b1d55005600a8e850002377401391bd176d005600080271bba0fbc8f780151d56369c686802f10661e6c3d1879d000a1d0c3aa874704ca0f9c7474027830a0fc4006826d1bba0954012cbb71d09008e6ee8dcd0dae377a010c25504da0b2a00fc6d508e614c479180a52085006e352869f1189004e001805d0025004601e80490021006627e80be802f376c6da8ddd1b9e18147cc40138006187a008c03b1b11002e001805c800f005c005800714760ce470640078116001c01f801116de27ac03b81690032005c5c78013171a002c54d80230c92035a00cc007007e022c5a88019147600441938b6e80330cac5a84017802600648458b6f002e495200cc013000e00fc0458a3b00222dbc1938b510032001c01f81591719004e009833b16dd004e0458007007e00442578a3a800f0cfc19e8337000e2dba005c005011601545c7801916de0bdc00f8a3b00162e1c01081aa8017022c17b801916de01545c7815100162a3c09481ab09a6247c0098b888017022c4f5877d0f02207c41c800b0035007e09f81c2803300941a1803f011627ac1a28a3b00ee039417b833116a2080c00f80190569009619c8a3b171a022c4f5833705ee00fc193820300ee2d44063801e804728ec5c6818f10720c9c3c08b510f9e013c16d80508043134c01040079476022c4f581fb171a314c3f6883d18c2056c0d582f7170e001c010d2411711001e2698006803702045c4401780aa2a6c00d84d5002d) (ReplayFast.packedGroup 3 0x16001c0c2800d000a000413682670106000c1f683f107ea003c01380210c0a2eac429884f0f4a216400484f700ea0c1c00c8022801337d40008227002d000600180011125001e0008009000a000c00780071b9e376c30280331ef61fd43a38011031a240c27a854f0a9a004c324802280271c846028003001e1a3c44087990d9e3732008c01300120014001800f000e373c66f8ddb0c0a014c6da856700663dec3f9810504aa02c47b48bc7061a040464b8dd709323dac6ec80571bbe006c23c8041030612c2004c0070006003c00c8011002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26672 : (runProg 6 (evenMask 217) (s26672,get4 s26672 0) p26672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h48 h70 h88 h90 h92 h94 h100 h102 h104 h108 h110 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s26672 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z785 79),Z4909,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1894 u38 38),Z6172,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2865,(R Z7277 u104 104),Z2865,Z2865⟩⟩,⟨⟨(R Z167 u36 36),Z3858,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1048,Z5137,Z1048,Z1048⟩,⟨(R u108 Z2176 108),Z6536,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3062 127),(R (R (R Z7527 u24 24) u88 88) u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z4210,(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R u90 Z1324 90),Z5316,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2518 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u92 Z608 92),Z4753,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1516,Z5835,Z1516,Z1516⟩,⟨(R u100 Z2681 100),(R (R (R Z7018 u70 70) u104 104) u110 110),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z876,Z4949,Z876,Z876⟩,⟨(R Z2001 u47 47),(R (R Z6240 u24 24) u88 88),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z7316 u24 24) u88 88) u110 110),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z212 1),Z3885,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1084,Z5180,Z1084,Z1084⟩,⟨(R u108 Z2224 108),(R Z6616 u110 110),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3114 108),(R (R (R Z7553 u24 24) u88 88) u110 110),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4306,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1376 92),Z5394,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u113 Z2540 113),(R Z6844 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z660 79),Z4777,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1629 u28 28),(R Z5956 u70 70),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2731 113),(R (R Z7089 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z949,Z5050,Z949,Z949⟩,⟨Z2084,(R Z6322 u104 104),Z2084,Z2084⟩,⟨(R u113 Z2955 113),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z271 u38 38),Z4046,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1142,Z5215,Z1142,Z1142⟩,⟨(R Z2319 u47 47),(R Z6716 u70 70),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3164 127),Z7630,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4466,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u92 (R u90 Z1436 90) 92),Z5489,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u113 Z2572 113),(R Z6916 u70 70),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3317⟩,⟨⟨(R (R (R Z721 u70 70) u94 94) u110 110),Z4801,(R (R (R Z721 u70 70) u94 94) u110 110),(R (R (R Z721 u70 70) u94 94) u110 110)⟩,⟨(R Z1736 u36 36),Z6000,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2788,Z7192,Z2788,Z2788⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3820,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u92 Z998 92),Z5080,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2136,(R (R Z6380 u24 24) u88 88),Z2136,Z2136⟩,⟨(R u90 Z3006 90),(R (R Z7491 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z343 79),Z4126,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1259 u26 26),Z5285,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2367,(R Z6753 u94 94),Z2367,Z2367⟩,⟨Z3201,Z7852,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z555 79),Z4653,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1491,Z5692,Z1491,Z1491⟩,⟨(R u113 Z2633 113),(R (R (R Z6953 u24 24) u70 70) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3375⟩,⟨⟨(R u79 Z750 79),Z4880,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1808,(R Z6094 u70 70),Z1808,Z1808⟩,⟨(R u63 Z2820 63),(R Z7220 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3651,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z792 79),Z4918,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1901 102),(R (R Z6180 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2876,(R Z7288 u110 110),Z2876,Z2876⟩⟩,⟨⟨(R u100 Z183 100),Z3863,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1057,Z5146,Z1057,Z1057⟩,⟨(R Z2187 u110 110),(R Z6556 u110 110),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3073,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z408 1),Z4245,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1334 90),Z5345,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2525 113),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z621 15),Z4760,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1526 u26 26),Z5844,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u100 Z2690 100),Z7043,(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z888 u26 26),Z4991,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2022,Z6260,Z2022,Z2022⟩,⟨(R u49 Z2914 49),(R Z7343 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3974,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1094,Z5190,Z1094,Z1094⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z6638 u104 104) u110 110),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3127 63),(R (R (R Z7563 u24 24) u88 88) u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z459,Z4322,Z459,Z459⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5402,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u49 Z2544 49),(R Z6866 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3269 63)⟩,⟨⟨Z678,Z4783,Z678,Z678⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5968,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z963,Z5062,Z963,Z963⟩,⟨Z2107,(R (R (R Z6357 u24 24) u88 88) u94 94),Z2107,Z2107⟩,⟨Z2965,(R (R (R Z7404 u24 24) u88 88) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z302 15),Z4062,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1153 u24 24),Z5245,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2343 u110 110),(R (R Z6724 u70 70) u104 104),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3177,(R Z7697 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z512,Z4506,Z512,Z512⟩,⟨Z1447,Z5506,Z1447,Z1447⟩,⟨(R u113 Z2577 113),(R Z6929 u70 70),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3323⟩,⟨⟨(R u15 Z731 15),Z4831,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z6016 u110 110),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u102 Z2793 102),Z7200,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3828,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u92 Z1005 92),Z5085,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2144,(R (R Z6392 u24 24) u88 88),Z2144,Z2144⟩,⟨Z3012,(R (R (R Z7512 u24 24) u88 88) u94 94),Z3012,Z3012⟩⟩,⟨⟨Z353,Z4142,Z353,Z353⟩,⟨(R u90 Z1265 90),Z5292,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6763,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R Z3224 u110 110)⟩,⟨⟨Z565,Z4706,Z565,Z565⟩,⟨(R Z1495 u94 94),Z5729,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2645,(R (R (R Z6958 u24 24) u70 70) u88 88),Z2645,Z2645⟩,Z3392⟩,⟨⟨(R u79 Z757 79),Z4884,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1847 100),(R (R Z6114 u24 24) u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u127 Z2834 127),(R Z7245 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4926,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z6200,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R Z2883 u24 24),(R (R Z7293 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z188,Z3873,Z188,Z188⟩,⟨Z1071,Z5167,Z1071,Z1071⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6576 u104 104),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R (R Z3095 u28 28) u44 44),(R (R Z7538 u24 24) u88 88),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z424 1),Z4254,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1356,Z5360,Z1356,Z1356⟩,⟨(R u113 Z2530 113),(R Z6807 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z645 79),Z4765,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5852,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2700,(R Z7057 u94 94),Z2700,Z2700⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3745,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z907 90),Z5011,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z2028 u104 104),(R Z6280 u110 110),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2929 49),(R Z7351 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3990,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1109,Z5196,Z1109,Z1109⟩,⟨(R (R u108 Z2291 108) u112 112),(R Z6660 u110 110),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u63 Z3139 63),(R Z7578 u94 94),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4358,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u92 Z1427 92),Z5411,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u49 Z2548 49),(R (R (R Z6887 u24 24) u70 70) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u63 Z3273 63)⟩,⟨⟨Z690,Z4788,Z690,Z690⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5978,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2774 u38 38),(R (R Z7154 u104 104) u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z967,Z5068,Z967,Z967⟩,⟨Z2119,(R (R Z6364 u24 24) u88 88),Z2119,Z2119⟩,⟨(R Z2987 u26 26),(R (R Z7410 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z318 15),Z4094,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1176 u88 88),Z5253,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u48 Z2349 48),(R (R Z6734 u24 24) u88 88),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3187,(R Z7748 u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u15 Z519 15),Z4530,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1455,Z5635,Z1455,Z1455⟩,⟨(R u49 Z2597 49),(R (R Z6942 u70 70) u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3351⟩,⟨⟨(R u79 Z742 79),Z4851,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1788 u36 36),(R Z6040 u70 70),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2797,(R (R Z7206 u24 24) u88 88),Z2797,Z2797⟩,Z3589⟩⟩,⟨⟨⟨Z146,Z3832,Z146,Z146⟩,⟨(R u92 Z1016 92),Z5095,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2154,Z6412,Z2154,Z2154⟩,⟨(R u63 Z3031 63),(R (R (R (R Z7518 u24 24) u88 88) u94 94) u110 110),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z366,Z4170,Z366,Z366⟩,⟨Z1273,Z5300,Z1273,Z1273⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6768 u94 94),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,(R (R Z3228 u94 94) u110 110)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4733,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1502,Z5737,Z1502,Z1502⟩,⟨Z2665,(R (R (R Z6985 u70 70) u94 94) u104 104),Z2665,Z2665⟩,Z3412⟩,⟨⟨(R u15 Z761 15),Z4893,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6136,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u127 Z2846 127),(R Z7253 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4935,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,(R Z6220 u110 110),Z1977,Z1977⟩,⟨Z2896,(R (R (R Z7309 u24 24) u88 88) u94 94),Z2896,Z2896⟩⟩,⟨⟨(R u1 Z200 1),Z3880,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1076,Z5173,Z1076,Z1076⟩,⟨(R u108 Z2217 108),Z6600,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 (R u92 Z3107 92) 108),(R (R (R (R Z7548 u24 24) u88 88) u104 104) u110 110),(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R u65 Z440 65),Z4282,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1364 u28 28),Z5367,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2534 113),(R Z6836 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z656 79),Z4769,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5890,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2712 49),(R (R Z7068 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z925,Z5037,Z925,Z925⟩,⟨Z2040,(R (R Z6294 u24 24) u88 88),Z2040,Z2040⟩,⟨(R u113 Z2946 113),(R Z7380 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z261,Z4018,Z261,Z261⟩,⟨(R (R (R Z1126 u70 70) u88 88) u94 94),Z5202,(R (R (R Z1126 u70 70) u88 88) u94 94),(R (R (R Z1126 u70 70) u88 88) u94 94)⟩,⟨Z2302,(R Z6700 u110 110),Z2302,Z2302⟩,⟨(R u127 Z3153 127),(R (R Z7614 u104 104) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4426,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z5447,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u113 Z2568 113),(R (R Z6906 u70 70) u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3294 127)⟩,⟨⟨Z695,Z4794,Z695,Z695⟩,⟨Z1712,Z5992,Z1712,Z1712⟩,⟨(R Z2779 u38 38),(R Z7181 u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z974,Z5073,Z974,Z974⟩,⟨Z2131,(R (R Z6372 u24 24) u88 88),Z2131,Z2131⟩,⟨(R u90 Z2995 90),(R Z7461 u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z334 79),Z4114,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1181,Z5261,Z1181,Z1181⟩,⟨Z2358,Z6747,Z2358,Z2358⟩,⟨Z3196,Z7767,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z539 79),Z4550,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1465,Z5661,Z1465,Z1465⟩,⟨(R u113 Z2622 113),(R (R (R Z6949 u24 24) u70 70) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3363⟩,⟨⟨(R u79 Z746 79),Z4858,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1798 100),(R Z6062 u70 70),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2806,(R (R (R Z7211 u24 24) u88 88) u110 110),Z2806,Z2806⟩,Z3596⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3847,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1031,Z5127,Z1031,Z1031⟩,⟨(R u108 Z2165 108),Z6448,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3049 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4190,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z5310,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u49 Z2511 49),Z6780,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u92 Z599 92),Z4744,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1509,Z5817,Z1509,Z1509⟩,⟨(R Z2672 u36 36),(R Z6998 u70 70),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3418⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4902,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1871,Z6148,Z1871,Z1871⟩,⟨(R u127 Z2852 127),(R Z7265 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),Z4910,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1896 u38 38),Z6176,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2870,(R Z7279 u110 110),Z2870,Z2870⟩⟩,⟨⟨(R u100 Z174 100),Z3859,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1051,Z5140,Z1051,Z1051⟩,⟨(R u108 Z2177 108),Z6540,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3063 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4226,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z5320,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u49 Z2519 49),(R (R Z6798 u24 24) u88 88),(R u49 Z2519 49),(R u49 Z2519 49)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u108 (R u92 Z610 92) 108),Z4755,(R u108 (R u92 Z610 92) 108),(R u108 (R u92 Z610 92) 108)⟩,⟨Z1520,Z5836,Z1520,Z1520⟩,⟨(R u100 Z2683 100),(R (R Z7019 u70 70) u104 104),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3721,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z877,Z4951,Z877,Z877⟩,⟨(R Z2002 u47 47),Z6244,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7317 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z213 1),Z3886,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1085,Z5182,Z1085,Z1085⟩,⟨Z2241,Z6628,Z2241,Z2241⟩,⟨(R u108 (R u92 Z3116 92) 108),(R (R Z7556 u24 24) u88 88),(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4308,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u92 Z1377 92),Z5398,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2541,Z6845,Z2541,Z2541⟩,(R u63 Z3266 63)⟩,⟨⟨Z669,Z4778,Z669,Z669⟩,⟨(R Z1630 u24 24),Z5960,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2732 113),(R (R (R Z7091 u24 24) u88 88) u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z950,Z5056,Z950,Z950⟩,⟨Z2087,Z6344,Z2087,Z2087⟩,⟨(R u113 Z2956 113),(R (R Z7401 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z272 u38 38),Z4050,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1145,Z5220,Z1145,Z1145⟩,⟨Z2338,(R (R (R Z6717 u24 24) u70 70) u88 88),Z2338,Z2338⟩,⟨(R u127 Z3165 127),(R (R Z7690 u94 94) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4470,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u92 Z1438 92),Z5491,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u113 Z2573 113),(R Z6917 u70 70),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3318⟩,⟨⟨(R (R (R Z722 u70 70) u94 94) u110 110),Z4806,(R (R (R Z722 u70 70) u94 94) u110 110),(R (R (R Z722 u70 70) u94 94) u110 110)⟩,⟨(R Z1737 u38 38),(R Z6002 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u102 Z2789 102),(R Z7195 u104 104),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z999,Z5081,Z999,Z999⟩,⟨Z2141,(R (R (R Z6386 u24 24) u88 88) u110 110),Z2141,Z2141⟩,⟨Z3008,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z344 79),Z4127,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1260 u26 26),Z5289,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2373 u38 38),Z6754,(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3203⟩,⟨⟨(R u79 Z556 79),Z4654,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1492,Z5705,Z1492,Z1492⟩,⟨(R u113 Z2634 113),(R (R (R (R Z6955 u24 24) u70 70) u88 88) u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3376⟩,⟨⟨(R u79 Z751 79),Z4881,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1809,(R Z6096 u70 70),Z1809,Z1809⟩,⟨(R u63 Z2824 63),(R Z7238 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3661,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z810 u112 112),Z4919,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u102 Z1906 102),Z6184,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2880,(R Z7289 u110 110),Z2880,Z2880⟩⟩,⟨⟨(R u100 Z185 100),Z3864,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1058,Z5147,Z1058,Z1058⟩,⟨Z2189,Z6568,Z2189,Z2189⟩,⟨Z3082,(R (R (R Z7535 u24 24) u88 88) u110 110),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z411 1),Z4246,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u90 Z1339 90) u94 94),Z5346,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u113 Z2526 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z622 15),Z4761,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5846,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2691,Z7047,Z2691,Z2691⟩,Z3456⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨(R Z889 u26 26),Z4995,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2024 u104 104),Z6264,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2917 49),(R Z7344 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3978,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1095,Z5191,Z1095,Z1095⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R Z6640 u104 104) u110 110),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u63 Z3128 63),(R (R Z7564 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z463,Z4326,Z463,Z463⟩,⟨(R u92 (R u90 Z1423 90) 92),Z5405,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u49 Z2545 49),Z6873,(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z686,Z4784,Z686,Z686⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5970,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z7121 u94 94) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z964,Z5065,Z964,Z964⟩,⟨Z2108,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2108,Z2108⟩,⟨Z2977,(R (R (R Z7407 u24 24) u88 88) u110 110),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z308 15),Z4074,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1154 u24 24),Z5247,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2344 u110 110),(R (R Z6727 u70 70) u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3182,(R (R (R Z7714 u94 94) u104 104) u110 110),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z513 15),Z4510,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1452,Z5595,Z1452,Z1452⟩,⟨Z2594,(R (R (R Z6932 u24 24) u70 70) u88 88),Z2594,Z2594⟩,Z3324⟩,⟨⟨(R u15 Z732 15),Z4838,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1756 102),Z6024,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2794,(R (R Z7202 u24 24) u88 88),Z2794,Z2794⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1006,Z5086,Z1006,Z1006⟩,⟨Z2145,(R (R Z6394 u24 24) u88 88),Z2145,Z2145⟩,⟨Z3018,(R (R (R Z7513 u24 24) u88 88) u94 94),Z3018,Z3018⟩⟩,⟨⟨Z357,Z4146,Z357,Z357⟩,⟨(R u90 Z1267 90),Z5295,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u48 Z2468 48),Z6764,(R u48 Z2468 48),(R u48 Z2468 48)⟩,(R Z3225 u94 94)⟩,⟨⟨Z567,Z4722,Z567,Z567⟩,⟨(R Z1496 u94 94),Z5730,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2647,(R (R Z6967 u70 70) u110 110),Z2647,Z2647⟩,Z3395⟩,⟨⟨Z758,Z4886,Z758,Z758⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z6116 u24 24) u88 88),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u127 Z2837 127),(R Z7246 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4929,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110),Z6204,(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110)⟩,⟨(R Z2884 u24 24),(R Z7296 u94 94),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z194,Z3874,Z194,Z194⟩,⟨Z1072,Z5169,Z1072,Z1072⟩,⟨(R (R Z2211 u44 44) u47 47),Z6580,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R (R Z7539 u24 24) u88 88) u104 104),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4262,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1357,Z5361,Z1357,Z1357⟩,⟨(R u113 Z2531 113),(R Z6814 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z646 79),Z4766,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5866,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2701 49),Z7058,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z913,Z5029,Z913,Z913⟩,⟨Z2029,Z6284,Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R Z7352 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z249,Z3998,Z249,Z249⟩,⟨(R (R (R Z1123 u70 70) u88 88) u94 94),Z5197,(R (R (R Z1123 u70 70) u88 88) u94 94),(R (R (R Z1123 u70 70) u88 88) u94 94)⟩,⟨Z2295,Z6668,Z2295,Z2295⟩,⟨(R u63 Z3140 63),(R Z7585 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4362,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u92 Z1428 92),Z5415,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨(R u49 Z2549 49),(R (R Z6894 u70 70) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z691,Z4791,Z691,Z691⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5986 u94 94),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2776 u38 38),Z7173,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3800,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z969,Z5070,Z969,Z969⟩,⟨Z2121,(R (R Z6366 u24 24) u88 88),Z2121,Z2121⟩,⟨(R Z2989 u26 26),(R Z7434 u94 94),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),Z4095,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1177 u88 88),Z5255,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u48 Z2351 48),(R Z6737 u94 94),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3189,(R (R Z7750 u104 104) u110 110),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z524 15),Z4534,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1456,Z5655,Z1456,Z1456⟩,⟨(R u49 Z2598 49),(R Z6944 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3352⟩,⟨⟨(R u79 Z743 79),Z4852,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1789 u36 36),(R Z6042 u70 70),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u102 Z2798 102),(R (R Z7207 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3591⟩⟩,⟨⟨⟨Z147,Z3842,Z147,Z147⟩,⟨(R Z1019 u88 88),Z5100,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2155,Z6416,Z2155,Z2155⟩,⟨(R u63 Z3036 63),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z371,Z4178,Z371,Z371⟩,⟨Z1277,Z5302,Z1277,Z1277⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),(R Z6772 u104 104),(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,(R (R Z3229 u94 94) u110 110)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4734,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1503,Z5750,Z1503,Z1503⟩,⟨(R Z2668 u36 36),(R (R (R Z6988 u70 70) u94 94) u110 110),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3413⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4896,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u100 Z1860 100),Z6140,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u127 Z2847 127),Z7254,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4936,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1978,Z6228,Z1978,Z1978⟩,⟨(R Z2906 u104 104),(R (R Z7310 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u1 Z201 1),Z3881,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1081,Z5175,Z1081,Z1081⟩,⟨(R u108 Z2218 108),(R Z6602 u104 104),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3111 108),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z441 65),Z4290,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1366 u28 28),Z5370,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2536 113),(R Z6838 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z657 79),Z4772,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1606,Z5918,Z1606,Z1606⟩,⟨(R u49 Z2717 49),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3761,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,Z5039,Z926,Z926⟩,⟨(R u48 Z2050 48),(R (R Z6296 u24 24) u88 88),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2947 113),Z7387,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z268,Z4038,Z268,Z268⟩,⟨(R (R (R Z1128 u70 70) u88 88) u94 94),Z5205,(R (R (R Z1128 u70 70) u88 88) u94 94),(R (R (R Z1128 u70 70) u88 88) u94 94)⟩,⟨Z2303,(R Z6713 u70 70),Z2303,Z2303⟩,⟨(R u127 Z3154 127),Z7621,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z492,Z4438,Z492,Z492⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5457,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u113 Z2569 113),(R Z6907 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4796,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5994,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2781,(R Z7184 u110 110),Z2781,Z2781⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3814,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z980,Z5075,Z980,Z980⟩,⟨Z2133,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2133,Z2133⟩,⟨(R u90 Z2998 90),(R Z7471 u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z335 79),Z4118,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1235,Z5265,Z1235,Z1235⟩,⟨(R u48 Z2360 48),Z6748,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3197,Z7768,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z543 79),Z4630,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1470,Z5662,Z1470,Z1470⟩,⟨(R u113 Z2623 113),(R (R (R Z6950 u24 24) u70 70) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3366⟩,⟨⟨(R u79 Z747 79),Z4876,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1799 100),(R Z6064 u70 70),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2808 63),(R (R Z7212 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3598⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3848,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1032,Z5131,Z1032,Z1032⟩,⟨(R u108 Z2166 108),(R Z6496 u94 94),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3056 127),(R (R Z7523 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4194,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z5311,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u49 Z2512 49),Z6790,(R u49 Z2512 49),(R u49 Z2512 49)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u92 Z605 92),Z4748,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1510,Z5818,Z1510,Z1510⟩,⟨(R Z2673 u36 36),(R Z7000 u70 70),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3420⟩,⟨⟨(R u15 Z766 15),Z4903,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1885,(R Z6156 u110 110),Z1885,Z1885⟩,⟨Z2855,(R Z7272 u104 104),Z2855,Z2855⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z787 79),Z4914,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1899 102),(R (R Z6177 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2871,Z7282,Z2871,Z2871⟩⟩,⟨⟨(R u100 Z177 100),Z3860,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1052,Z5141,Z1052,Z1052⟩,⟨(R u108 Z2178 108),(R Z6544 u104 104),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3068,(R (R Z7529 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),Z4234,(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1329 90) 92),Z5326,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u49 Z2520 49),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u49 Z2520 49),(R u49 Z2520 49)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u108 (R u92 Z611 92) 108),Z4756,(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,⟨(R Z1521 u26 26),Z5838,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2684,(R (R Z7031 u70 70) u110 110),Z2684,Z2684⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z885 u26 26),Z4959,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2015,(R Z6252 u94 94),Z2015,Z2015⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7319 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z218,Z3907,Z218,Z218⟩,⟨Z1086,Z5184,Z1086,Z1086⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6630 u104 104),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u108 (R u92 Z3117 92) 108),(R (R (R Z7561 u24 24) u88 88) u110 110),(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4310,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,Z5400,Z1393,Z1393⟩,⟨(R u49 Z2542 49),Z6846,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z671,Z4781,Z671,Z671⟩,⟨(R (R Z1631 u24 24) u28 28),Z5962,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2733 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z960,Z5057,Z960,Z960⟩,⟨Z2095,(R (R Z6350 u24 24) u88 88),Z2095,Z2095⟩,⟨(R u113 Z2958 113),(R (R Z7402 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z273 u38 38),Z4058,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1148,Z5236,Z1148,Z1148⟩,⟨Z2339,(R (R Z6720 u70 70) u94 94),Z2339,Z2339⟩,⟨(R u127 Z3166 127),(R Z7694 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u90 Z505 90),Z4482,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u92 Z1439 92),Z5492,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u113 Z2574 113),(R (R (R Z6918 u24 24) u70 70) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3319⟩,⟨⟨(R (R (R Z723 u70 70) u94 94) u110 110),Z4811,(R (R (R Z723 u70 70) u94 94) u110 110),(R (R (R Z723 u70 70) u94 94) u110 110)⟩,⟨(R u102 (R u100 Z1749 100) 102),(R Z6004 u104 104),(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨Z2790,(R Z7198 u110 110),Z2790,Z2790⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1000,Z5082,Z1000,Z1000⟩,⟨Z2142,(R (R (R Z6388 u24 24) u88 88) u110 110),Z2142,Z2142⟩,⟨(R u90 Z3009 90),(R (R Z7498 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z346 79),Z4130,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1262 90),Z5290,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6757 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3208⟩,⟨⟨(R u79 Z557 79),Z4661,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1493,Z5706,Z1493,Z1493⟩,⟨(R u113 Z2635 113),(R (R (R Z6956 u24 24) u70 70) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3378⟩,⟨⟨(R u79 Z754 79),Z4882,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,Z6104,Z1817,Z1817⟩,⟨(R u63 Z2826 63),(R (R Z7241 u94 94) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,Z4920,Z811,Z811⟩,⟨Z1923,(R Z6192 u94 94),Z1923,Z1923⟩,⟨(R Z2881 u24 24),Z7290,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u100 Z186 100),Z3866,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1063,Z5165,Z1063,Z1063⟩,⟨Z2203,Z6572,Z2203,Z2203⟩,⟨(R Z3092 u44 44),(R (R Z7536 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z414 1),Z4247,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,Z5352,Z1341,Z1341⟩,⟨(R u113 Z2527 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z630 15),Z4762,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5850,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u100 Z2692 100),Z7052,(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z901 90),Z5001,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R Z2025 u104 104),(R Z6268 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),(R (R Z7349 u94 94) u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3982,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1096,Z5192,Z1096,Z1096⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6648 u104 104),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u63 Z3137 63),(R (R Z7565 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z472,Z4341,Z472,Z472⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5407,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u49 Z2546 49),(R Z6878 u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3271 63)⟩,⟨⟨Z688,Z4786,Z688,Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5974 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2753,(R Z7125 u94 94),Z2753,Z2753⟩,Z3515⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3794,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z965,Z5066,Z965,Z965⟩,⟨Z2115,(R (R (R Z6360 u24 24) u88 88) u94 94),Z2115,Z2115⟩,⟨Z2979,(R (R Z7408 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u15 Z309 15),Z4078,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1167,Z5250,Z1167,Z1167⟩,⟨(R Z2345 u110 110),(R Z6728 u70 70),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3184,(R (R Z7717 u94 94) u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z517 15),Z4522,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1453,Z5607,Z1453,Z1453⟩,⟨(R u49 Z2595 49),(R (R Z6935 u70 70) u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3325⟩,⟨⟨(R u15 Z735 15),Z4847,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,Z6028,Z1765,Z1765⟩,⟨(R u102 Z2795 102),(R (R (R Z7204 u24 24) u88 88) u94 94),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3578⟩⟩,⟨⟨⟨Z139,Z3830,Z139,Z139⟩,⟨(R u92 Z1010 92),Z5087,(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2146,(R (R Z6398 u24 24) u88 88),Z2146,Z2146⟩,⟨(R u63 Z3024 63),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z360,Z4158,Z360,Z360⟩,⟨(R u90 Z1268 90),Z5296,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u48 Z2469 48),(R (R Z6765 u24 24) u88 88),(R u48 Z2469 48),(R u48 Z2469 48)⟩,(R (R Z3226 u94 94) u110 110)⟩,⟨⟨Z576,Z4726,Z576,Z576⟩,⟨(R Z1497 u94 94),Z5731,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2652,(R Z6968 u70 70),Z2652,Z2652⟩,Z3397⟩,⟨⟨(R u15 Z759 15),Z4887,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6120,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u127 Z2840 127),(R Z7247 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4930,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110),(R Z6208 u104 104),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110)⟩,⟨(R Z2885 u24 24),Z7304,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1074,Z5170,Z1074,Z1074⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6588 u110 110),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R Z7543 u24 24) u88 88),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4266,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1362 u28 28),Z5365,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u113 Z2532 113),Z6816,(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z647 79),Z4767,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5867,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2706 49),Z7062,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,Z5033,Z917,Z917⟩,⟨(R u48 Z2038 48),Z6288,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2940 113),Z7356,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z258,Z4002,Z258,Z258⟩,⟨(R (R Z1124 u88 88) u94 94),Z5200,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2300,Z6672,Z2300,Z2300⟩,⟨(R u127 Z3151 127),(R Z7586 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4366,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u92 Z1429 92),Z5416,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u49 Z2550 49),(R Z6901 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 Z3291 127)⟩,⟨⟨Z693,Z4792,Z693,Z693⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5988 u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2777 u38 38),(R (R Z7174 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3810,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z970,Z5071,Z970,Z970⟩,⟨Z2125,(R (R Z6368 u24 24) u88 88),Z2125,Z2125⟩,⟨(R Z2990 u26 26),(R (R Z7440 u94 94) u110 110),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z328 79),Z4096,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1179 u88 88),Z5256,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u48 Z2352 48),Z6738,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3194,(R Z7753 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z525 15),Z4542,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1457,Z5656,Z1457,Z1457⟩,⟨(R u49 Z2610 49),(R (R (R Z6946 u24 24) u70 70) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3357⟩,⟨⟨(R u79 Z744 79),Z4856,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1796 100),(R (R (R Z6046 u24 24) u70 70) u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u102 Z2799 102),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3593⟩⟩,⟨⟨⟨Z152,Z3843,Z152,Z152⟩,⟨Z1023,Z5120,Z1023,Z1023⟩,⟨Z2156,Z6420,Z2156,Z2156⟩,⟨(R u63 Z3037 63),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4182,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1280,Z5304,Z1280,Z1280⟩,⟨(R u49 Z2509 49),(R Z6775 u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3233 63)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4735,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1504,Z5751,Z1504,Z1504⟩,⟨(R Z2670 u36 36),(R (R Z6989 u70 70) u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3415⟩,⟨⟨(R u15 Z763 15),Z4897,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6142 u104 104),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u127 Z2849 127),Z7255,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3703,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4941,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1983,Z6232,Z1983,Z1983⟩,⟨(R Z2907 u88 88),(R (R Z7311 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u1 Z206 1),Z3882,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1082,Z5176,Z1082,Z1082⟩,⟨(R u108 Z2219 108),(R Z6604 u104 104),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u92 Z3112 92),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u65 Z446 65),Z4294,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1369 92),Z5371,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u113 Z2537 113),(R Z6841 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z658 79),Z4773,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1627 u24 24) u28 28),Z5922,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u49 Z2719 49),(R (R Z7085 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z940,Z5040,Z940,Z940⟩,⟨(R (R Z2053 u36 36) u38 38),Z6312,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2952 113),(R Z7392 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4042,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1129,Z5206,Z1129,Z1129⟩,⟨Z2314,(R Z6714 u70 70),Z2314,Z2314⟩,⟨(R u127 Z3162 127),(R Z7627 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4450,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z5481,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u113 Z2570 113),(R (R Z6913 u70 70) u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z4797,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5996,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u102 Z2782 102),(R (R Z7188 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z986,Z5076,Z986,Z986⟩,⟨Z2134,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2134,Z2134⟩,⟨(R u90 Z3001 90),(R Z7484 u110 110),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z340 79),Z4122,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1247,Z5266,Z1247,Z1247⟩,⟨(R u48 Z2361 48),Z6749,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3198,(R (R Z7827 u104 104) u110 110),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z550 79),Z4638,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1471,Z5686,Z1471,Z1471⟩,⟨(R u113 Z2624 113),(R (R (R Z6951 u24 24) u70 70) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3372⟩,⟨⟨(R u79 Z748 79),Z4877,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1800 100),(R (R Z6076 u70 70) u104 104),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2814 63),(R (R Z7213 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3601⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3849,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1037,Z5135,Z1037,Z1037⟩,⟨Z2171,(R Z6500 u94 94),Z2171,Z2171⟩,⟨(R u127 Z3057 127),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4202,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z5312,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u49 Z2514 49),(R (R Z6793 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u108 Z606 108),Z4751,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1514,Z5820,Z1514,Z1514⟩,⟨Z2678,(R (R Z7012 u70 70) u110 110),Z2678,Z2678⟩,Z3432⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4904,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1887,Z6164,Z1887,Z1887⟩,⟨Z2859,(R (R Z7274 u104 104) u110 110),Z2859,Z2859⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z790 79),Z4916,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1900 102),(R (R Z6178 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2873,(R Z7287 u110 110),Z2873,Z2873⟩⟩,⟨⟨(R u100 Z180 100),Z3861,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1053,Z5145,Z1053,Z1053⟩,⟨Z2182,Z6548,Z2182,Z2182⟩,⟨Z3071,(R (R Z7530 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z406,Z4242,Z406,Z406⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5341,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u49 Z2524 49),(R (R Z6800 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3251 127)⟩,⟨⟨Z618,Z4757,Z618,Z618⟩,⟨(R Z1525 u26 26),Z5840,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u100 Z2685 100),(R (R Z7039 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3724,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z887,Z4984,Z887,Z887⟩,⟨Z2016,Z6256,Z2016,Z2016⟩,⟨Z2912,(R Z7321 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z232 65),Z3915,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1093,Z5186,Z1093,Z1093⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6632 u104 104),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3124,(R (R (R Z7562 u24 24) u88 88) u110 110),Z3124,Z3124⟩⟩,⟨⟨Z455,Z4318,Z455,Z455⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5401,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u49 Z2543 49),Z6847,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3268 63)⟩,⟨⟨Z676,Z4782,Z676,Z676⟩,⟨(R (R Z1656 u88 88) u94 94),Z5964,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2739 113),(R (R Z7093 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3771,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z961,Z5061,Z961,Z961⟩,⟨Z2104,(R (R Z6352 u24 24) u88 88),Z2104,Z2104⟩,⟨Z2961,(R (R Z7403 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨Z300,Z4060,Z300,Z300⟩,⟨(R Z1151 u24 24),Z5244,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2342 u110 110),(R Z6721 u70 70),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3175,(R Z7695 u94 94),Z3175,Z3175⟩⟩,⟨⟨Z507,Z4502,Z507,Z507⟩,⟨(R u92 Z1445 92),Z5493,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u113 Z2575 113),(R (R Z6921 u70 70) u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3320⟩,⟨⟨(R u15 Z727 15),Z4826,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6008,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u102 Z2791 102),Z7199,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1004 92),Z5083,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2143,(R (R Z6390 u24 24) u88 88),Z2143,Z2143⟩,⟨(R u90 Z3010 90),(R (R Z7499 u24 24) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z349,Z4138,Z349,Z349⟩,⟨(R u90 Z1264 90),Z5291,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6760 u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3214⟩,⟨⟨Z562,Z4663,Z562,Z562⟩,⟨(R Z1494 u94 94),Z5707,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2636 113),(R (R (R Z6957 u24 24) u70 70) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3380⟩,⟨⟨(R u79 Z755 79),Z4883,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6108,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2829,(R (R Z7244 u94 94) u110 110),Z2829,Z2829⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3665,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4921,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1956 102),Z6196,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2882 u24 24),Z7291,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u100 Z187 100),Z3868,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1070,Z5166,Z1070,Z1070⟩,⟨Z2204,(R Z6574 u104 104),Z2204,Z2204⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z7537 u24 24) u88 88),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z415 1),Z4250,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,Z5356,Z1355,Z1355⟩,⟨(R u113 Z2529 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z634 15),Z4763,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5851,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2695,(R (R Z7054 u24 24) u88 88),Z2695,Z2695⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3741,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z904 90),Z5010,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z2027 u104 104),Z6272,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),(R Z7350 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3986,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1100 u24 24),Z5195,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6652 u104 104),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u63 Z3138 63),(R (R Z7566 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4343,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u92 Z1425 92),Z5409,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u49 Z2547 49),(R Z6884 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z689,Z4787,Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5976 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2768,Z7135,Z2768,Z2768⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3795,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z966,Z5067,Z966,Z966⟩,⟨Z2116,(R (R Z6362 u24 24) u88 88),Z2116,Z2116⟩,⟨Z2986,(R (R Z7409 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z315 15),Z4093,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1168,Z5251,Z1168,Z1168⟩,⟨Z2347,Z6731,Z2347,Z2347⟩,⟨Z3186,(R Z7731 u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z518 15),Z4526,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1454,Z5625,Z1454,Z1454⟩,⟨(R u49 Z2596 49),(R Z6936 u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3326⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4848,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1783,(R Z6036 u70 70),Z1783,Z1783⟩,⟨(R u102 Z2796 102),(R (R Z7205 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3579⟩⟩,⟨⟨⟨Z141,Z3831,Z141,Z141⟩,⟨(R u92 Z1011 92),Z5094,(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2153,(R (R Z6400 u24 24) u88 88),Z2153,Z2153⟩,⟨(R u63 Z3025 63),(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z364,Z4162,Z364,Z364⟩,⟨(R u90 Z1271 90),Z5297,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6766,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,(R (R Z3227 u94 94) u110 110)⟩,⟨⟨(R Z586 u28 28),Z4730,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1499,Z5735,Z1499,Z1499⟩,⟨Z2656,(R (R Z6982 u70 70) u94 94),Z2656,Z2656⟩,Z3399⟩,⟨⟨(R u15 Z760 15),Z4888,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6132,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u127 Z2841 127),Z7251,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4934,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110),Z6212,(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110)⟩,⟨Z2886,(R (R Z7307 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u1 Z199 1),Z3879,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1075,Z5172,Z1075,Z1075⟩,⟨(R (R Z2214 u44 44) u47 47),Z6596,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u108 Z3105 108),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z437 65),Z4270,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1363 u28 28),Z5366,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u113 Z2533 113),(R Z6829 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z648 79),Z4768,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5882,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2707 49),Z7067,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z922,Z5036,Z922,Z922⟩,⟨(R u48 Z2039 48),Z6292,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2943 113),Z7361,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z259,Z4006,Z259,Z259⟩,⟨(R (R Z1125 u70 70) u88 88),Z5201,(R (R Z1125 u70 70) u88 88),(R (R Z1125 u70 70) u88 88)⟩,⟨Z2301,(R Z6696 u110 110),Z2301,Z2301⟩,⟨(R u127 Z3152 127),Z7595,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4422,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z5436,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u49 Z2551 49),(R (R (R Z6903 u24 24) u70 70) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u127 Z3292 127)⟩,⟨⟨Z694,Z4793,Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5990,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2778 u38 38),(R Z7177 u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3811,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z973,Z5072,Z973,Z973⟩,⟨Z2130,(R (R Z6370 u24 24) u88 88),Z2130,Z2130⟩,⟨(R Z2991 u26 26),(R Z7441 u94 94),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z331 79),Z4110,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1180 u88 88),Z5257,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2355,Z6742,Z2355,Z2355⟩,⟨Z3195,Z7766,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z531 15),Z4546,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1464,Z5660,Z1464,Z1464⟩,⟨(R u113 Z2621 113),(R (R (R (R Z6948 u24 24) u70 70) u88 88) u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3359⟩,⟨⟨(R u79 Z745 79),Z4857,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1797 100),(R (R (R Z6048 u24 24) u70 70) u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2801,(R (R Z7209 u24 24) u88 88),Z2801,Z2801⟩,Z3595⟩⟩,⟨⟨⟨Z158,Z3845,Z158,Z158⟩,⟨Z1025,Z5125,Z1025,Z1025⟩,⟨(R u108 Z2164 108),Z6428,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3045 127),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4186,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1287,Z5305,Z1287,Z1287⟩,⟨(R u49 Z2510 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3234 63)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4743,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1508,Z5752,Z1508,Z1508⟩,⟨(R Z2671 u36 36),(R (R Z6997 u70 70) u110 110),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3417⟩,⟨⟨(R u15 Z764 15),Z4901,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z6144 u104 104),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u127 Z2850 127),Z7256,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,Z4945,Z864,Z864⟩,⟨Z1984,(R (R Z6238 u24 24) u88 88),Z1984,Z1984⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R (R Z7313 u24 24) u88 88) u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z211 1),Z3883,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1083,Z5177,Z1083,Z1083⟩,⟨(R u108 Z2223 108),Z6608,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 (R u92 Z3113 92) 108),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩⟩,⟨⟨(R u65 Z447 65),Z4302,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u92 Z1375 92),Z5372,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u113 Z2538 113),Z6842,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3264⟩,⟨⟨(R u79 Z659 79),Z4776,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z5926 u104 104),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2727 113),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z941,Z5041,Z941,Z941⟩,⟨Z2083,Z6314,Z2083,Z2083⟩,⟨(R u113 Z2953 113),(R (R Z7398 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4044,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1141,Z5207,Z1141,Z1141⟩,⟨(R Z2318 u47 47),(R Z6715 u70 70),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3163 127),(R Z7628 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4458,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5488,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u113 Z2571 113),(R Z6914 u70 70),(R u113 Z2571 113),(R u113 Z2571 113)⟩,(R Z3316 u112 112)⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4798,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5998,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u102 Z2787 102),(R Z7191 u94 94),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z992 u24 24) u28 28),Z5077,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2135,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2135,Z2135⟩,⟨(R u90 Z3004 90),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z341 79),Z4125,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1248,Z5267,Z1248,Z1248⟩,⟨(R u48 Z2364 48),(R (R Z6750 u24 24) u88 88),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3200,(R Z7849 u110 110),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z551 79),Z4646,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1490,Z5690,Z1490,Z1490⟩,⟨(R u113 Z2632 113),(R (R (R (R Z6952 u24 24) u70 70) u88 88) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3373⟩,⟨⟨(R u79 Z749 79),Z4878,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1801 100),(R (R Z6088 u70 70) u110 110),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u63 Z2815 63),(R (R Z7214 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3602⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3854,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1046,Z5136,Z1046,Z1046⟩,⟨Z2172,(R (R Z6508 u94 94) u104 104),Z2172,Z2172⟩,⟨(R u127 Z3061 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),Z4206,(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨(R u90 Z1322 90),Z5315,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2515 49),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u108 (R u92 Z607 92) 108),Z4752,(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,⟨Z1515,Z5821,Z1515,Z1515⟩,⟨(R u100 Z2679 100),(R Z7015 u70 70),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3433⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4905,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z1893 u38 38),Z6168,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2860,(R Z7275 u104 104),Z2860,Z2860⟩,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26672 ok26672)
