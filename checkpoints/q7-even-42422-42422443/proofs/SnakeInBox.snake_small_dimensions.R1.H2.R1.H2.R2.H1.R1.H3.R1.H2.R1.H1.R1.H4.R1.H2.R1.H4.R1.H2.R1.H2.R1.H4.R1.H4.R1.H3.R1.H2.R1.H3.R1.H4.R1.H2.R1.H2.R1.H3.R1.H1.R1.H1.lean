import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s37730 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 7305757404690416893960) (lf 57349)) (node (lf 121508719730829) (lf 1135026963804553306) (lf 945857084065988664) (lf 121508719730829)) (node (lf 11806208975238779568160) (lf 119858445107246) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040927463) (lf 945832893937762316) (lf 16040927463) (lf 16040927463))) (node (node (lf 1188963496839159814) (lf 3260743) (lf 7453313345080875483148) (lf 1188963496839159814)) (node (lf 12282355879) (lf 113259361976336) (lf 12282355879) (lf 12282355879)) (node (lf 99740291233316286277107722) (lf 9150593969139103825978) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040714415) (lf 115461539381284) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 3506545) (lf 7453331363877431509012) (lf 13892968591)) (node (lf 16174817425) (lf 8043645190834743672856) (lf 16174817425) (lf 16174817425)) (node (lf 5839151175) (lf 1117015866312949856) (lf 5839151175) (lf 5839151175)) (node (lf 66528306077753) (lf 1044957721445335096) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7896026202252887867526) (lf 1008892084880695324) (lf 111057922768932) (lf 7896026202252887867526)) (node (lf 136902151184567) (lf 864776895462899740) (lf 136902151184567) (lf 136902151184567)) (node (lf 1135030266232520860) (lf 9298239996915272777818) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138689183988937637950) (lf 1044950575089516626) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1335431) (lf 3260709) (lf 666609713080860684) (lf 1335431)) (node (lf 86441664369572614215221262) (lf 9297843639466133225488) (lf 8560280145480326545468) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 7600923349557583544374) (lf 1630403) (lf 1630403)) (node (lf 1621361843598311524) (lf 860280997248581652) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 5033271307) (lf 3162451) (lf 882782500026875916) (lf 5033271307)) (node (lf 15637880969) (lf 9298122862643030704144) (lf 15637880969) (lf 15637880969)) (node (lf 59929625468997) (lf 1008911876090331200) (lf 59929625468997) (lf 59929625468997)) (node (lf 1990771) (lf 765703202493775910) (lf 1990771) (lf 1990771))) (node (node (lf 1187977) (lf 3473789) (lf 9003056024455457079316) (lf 1187977)) (node (lf 16443187379) (lf 981868287690899480) (lf 16443187379) (lf 16443187379)) (node (lf 8120967193) (lf 16912449612) (lf 8120967193) (lf 8120967193)) (node (lf 2056315) (lf 1098983325056270396) (lf 2056315) (lf 2056315))) (node (node (lf 828746454143238280) (lf 927843788759089210) (lf 8117414160427787976742) (lf 828746454143238280)) (node (lf 32439015923739) (lf 981870486714155036) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101304993) (lf 801715506838388744) (lf 15101304993) (lf 15101304993)) (node (lf 2105473) (lf 134153237332076) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630814725) (lf 3457327) (lf 882782497342259212) (lf 4630814725)) (node (lf 4362346525) (lf 8264925050528321617936) (lf 1098986069003436100) (lf 4362346525)) (node (lf 12027736550504854511682) (lf 131953610063926) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742795) (lf 945837291984273428) (lf 7315742795) (lf 7315742795))) (node (node (lf 42332338626571) (lf 3391835) (lf 1044912086612508684) (lf 42332338626571)) (node (lf 2885984269) (lf 9297861658262689251352) (lf 2885984269) (lf 2885984269)) (node (lf 13893165199) (lf 8265123235300205346880) (lf 13893165199) (lf 13893165199)) (node (lf 2007157) (lf 882798991828877354) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 927831143100301328) (lf 93465736462372) (lf 12013756563)) (node (lf 31339772796951) (lf 8043744270026546003992) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003542139083) (lf 131955220676686) (lf 138003542139083) (lf 138003542139083)) (node (lf 9298289549712696230074) (lf 122608700719172) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627467) (lf 13423108172) (lf 8117396148228301717546) (lf 12550627467)) (node (lf 1548349) (lf 8855446047466539712540) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 1044940126038065160) (lf 1990887) (lf 1990887)) (node (lf 17249018081) (lf 666607514057605128) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 6567806579146423091212) (lf 10134560903)) (node (lf 15100813457) (lf 8265006115321614434320) (lf 15100813457) (lf 15100813457)) (node (lf 15638012103) (lf 13423296570) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 122607492284452) (lf 8389501005) (lf 8389501005))) (node (node (lf 85771571798148) (lf 3228003) (lf 747678909252026388) (lf 85771571798148)) (node (lf 11142328850567594852366) (lf 100065759117336) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 138551887888460) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 891817741525762098) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876933) (lf 83567984271384) (lf 945859281344233508) (lf 10268876933)) (node (lf 9076653868811560468630) (lf 95667980976156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057741) (lf 138553095848026) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304224719037) (lf 122608834936902) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127663781805736230924) (lf 1008919577168183374) (lf 1098971775352274986) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 927851486078681134) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693637) (lf 765688908842614796) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 1098953083654012936) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548869) (lf 3375389) (lf 9002857859474782650376) (lf 548869)) (node (lf 8117414157133615939724) (lf 1135039058432458864) (lf 1098979471933669432) (lf 8117414157133615939724)) (node (lf 11806492703664705568800) (lf 138550143057966) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911047) (lf 1044940126306500620) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187370119) (lf 3195211) (lf 828739304498331660) (lf 110511187370119)) (node (lf 15503646887) (lf 8855364976076177129488) (lf 15503646887) (lf 15503646887)) (node (lf 129206509461643) (lf 109964048302144) (lf 129206509461643) (lf 129206509461643)) (node (lf 70926084186217) (lf 120952655151140) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10035172900632860393480) (lf 3195253) (lf 7453367392674450538516) (lf 10035172900632860393480)) (node (lf 63225878437907) (lf 109961363947544) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804116164807) (lf 1135043458961997944) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950943288) (lf 1099000916973879352) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1677893641) (lf 1134996726765027356) (lf 1044956066809085988) (lf 1677893641)) (node (lf 1581241) (lf 9150449837458353291292) (lf 1581241) (lf 1581241)) (node (lf 794719) (lf 9298276037806919712880) (lf 794719) (lf 794719)) (node (lf 2105567) (lf 122609640243282) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1335443) (lf 3211559) (lf 6936642381429482881036) (lf 1335443)) (node (lf 1564833) (lf 702640711807500304) (lf 7453376426261984362564) (lf 1564833)) (node (lf 1459221259950268482) (lf 9298023804341949300790) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 136904835915977) (lf 860288693830090772) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403029131) (lf 3293523) (lf 8560181039900245147660) (lf 10403029131)) (node (lf 3154468875) (lf 9298167898639304491024) (lf 3154468875) (lf 3154468875)) (node (lf 12249124504285601153092) (lf 113262583201856) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8255332403) (lf 1004410480183771174) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422724115) (lf 3383707) (lf 846767993437601828) (lf 3422724115)) (node (lf 12685090965) (lf 1134990677303197720) (lf 12685090965) (lf 12685090965)) (node (lf 189124053745688) (lf 1135024762163740748) (lf 189124053745688) (lf 189124053745688)) (node (lf 8255332411) (lf 909834883244310596) (lf 8255332411) (lf 8255332411))) (node (node (lf 1946378251) (lf 1135009371618508858) (lf 882796793678037030) (lf 1946378251)) (node (lf 94905178124558541550600218) (lf 8265069172313467502620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942181) (lf 882810539452432392) (lf 942181) (lf 942181)) (node (lf 8658067521) (lf 6124949611188743929864) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10000375941) (lf 3309875) (lf 990868890009763852) (lf 10000375941)) (node (lf 6509830169) (lf 7084369458605781860368) (lf 990900776921169990) (lf 6509830169)) (node (lf 98531217821735768159698950) (lf 9150593966940080570422) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181262891) (lf 1044916484390510612) (lf 7181262891) (lf 7181262891))) (node (node (lf 42333143965709) (lf 3277149) (lf 765693303332306964) (lf 42333143965709)) (node (lf 7315218445) (lf 783709903146827800) (lf 7315218445) (lf 7315218445)) (node (lf 13893181585) (lf 9150593972437638709312) (lf 13893181585) (lf 13893181585)) (node (lf 1675405039932162148) (lf 945860936517435434) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1220629) (lf 981874338628845584) (lf 846777889042399268) (lf 1220629)) (node (lf 65424633159703) (lf 8265123213309972791320) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029675210) (lf 8265105228598277226574) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366077) (lf 909835989198389318) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1286173) (lf 119860190535770) (lf 7305757423382114566186) (lf 1286173)) (node (lf 4094124061) (lf 9298239962830412316700) (lf 4094124061) (lf 4094124061)) (node (lf 1925315) (lf 74774039224328) (lf 1925315) (lf 1925315)) (node (lf 17248821441) (lf 666607518889443336) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355835527) (lf 3506497) (lf 7305676342096147333132) (lf 13355835527)) (node (lf 303139) (lf 927851484065415184) (lf 303139) (lf 303139)) (node (lf 13490495625) (lf 1008908577555447866) (lf 13490495625) (lf 13490495625)) (node (lf 7584211047) (lf 105015977410596) (lf 7584211047) (lf 7584211047))) (node (node (lf 3154255887) (lf 3178857) (lf 7231889370199221420052) (lf 3154255887)) (node (lf 16040452267) (lf 7084387477402337886232) (lf 16040452267) (lf 16040452267)) (node (lf 12470404365078690807826) (lf 14362935382) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130775) (lf 1044957721042681906) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691192343) (lf 963853888912646168) (lf 1098981670956531748) (lf 3691192343)) (node (lf 66524279136281) (lf 100066027552796) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492374438441861196) (lf 136355548954736) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1153060609606975676) (lf 1004418179181199434) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103914386186381) (lf 14631067738) (lf 882803390747803698) (lf 103914386186381)) (node (lf 16980091037) (lf 1117002670428586030) (lf 16980091037) (lf 16980091037)) (node (lf 6778560549) (lf 860290892316508172) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 6936741458422261956616) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 882780301003620360) (lf 77978150488493595035746308)) (node (lf 270359) (lf 7084234350616960499728) (lf 882808888305942588) (lf 270359)) (node (lf 12953526433) (lf 9150593962542034059310) (lf 12953526433) (lf 12953526433)) (node (lf 15503777959) (lf 76973062479884) (lf 15503777959) (lf 15503777959))) (node (node (lf 13490004101) (lf 3342667) (lf 8560136003903971360780) (lf 13490004101)) (node (lf 1368201) (lf 119856431841296) (lf 1368201) (lf 1368201)) (node (lf 1053962173196812426) (lf 981894682815184960) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657395039200723052) (lf 127558314950692) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224996691971768328) (lf 3252619) (lf 9002893894868871446548) (lf 1224996691971768328)) (node (lf 12550856883) (lf 981894680130830360) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568553951430) (lf 1008919572671742028) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956283577) (lf 891816086688284732) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 101715094462613) (lf 12215148598) (lf 134148204101668) (lf 101715094462613)) (node (lf 2039993) (lf 13423050780) (lf 2039993) (lf 2039993)) (node (lf 1843423) (lf 630578720997998600) (lf 1843423) (lf 1843423)) (node (lf 2056415) (lf 120953527591004) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409359877) (lf 3326251) (lf 8559955859918876213260) (lf 1409359877)) (node (lf 1564827) (lf 8855139796094808195088) (lf 8560199085085080240196) (lf 1564827)) (node (lf 11953940561512599404548) (lf 1117002670965456950) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136904835899593) (lf 882786897200971796) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624270987) (lf 3424599) (lf 8117477196528920117260) (lf 13624270987)) (node (lf 129204361715851) (lf 6715317487938654404632) (lf 129204361715851) (lf 129204361715851)) (node (lf 1695823) (lf 9298086860234290741312) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 1004423674323501094) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 89620667195420) (lf 828755793682972708) (lf 5570453523)) (node (lf 103366442500244) (lf 9150512885654113337368) (lf 103366442500244) (lf 103366442500244)) (node (lf 51133398278219) (lf 1117015860944044108) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 1004418178778546244) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107127827) (lf 927847087293972544) (lf 909818391442309158) (lf 6107127827)) (node (lf 102816351084699) (lf 123155772080156) (lf 102816351084699) (lf 102816351084699)) (node (lf 942115) (lf 1004411577682149384) (lf 942115) (lf 942115)) (node (lf 8657969249) (lf 6936606350433440595976) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1105927) (lf 3211577) (lf 6272640659568023879692) (lf 1105927)) (node (lf 10805813401) (lf 7084387473004291375120) (lf 8560280153176907939914) (lf 10805813401)) (node (lf 8486466157489772093634) (lf 900825491073138746) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250155) (lf 122605479493652) (lf 16846250155) (lf 16846250155))) (node (node (lf 81000833945388945089052676) (lf 3408225) (lf 891794094777729044) (lf 81000833945388945089052676)) (node (lf 7315365901) (lf 8264925054926368129048) (lf 7315365901) (lf 7315365901)) (node (lf 15101141137) (lf 9298276011418640646208) (lf 15101141137) (lf 15101141137)) (node (lf 16712114419) (lf 105014769844266) (lf 16712114419) (lf 16712114419))) (node (node (lf 1243006692703223812) (lf 734172511369134104) (lf 945857082320945188) (lf 1243006692703223812)) (node (lf 100617327796375) (lf 9150593950447406153752) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 119861129461846) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 945864779774967878) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237020685) (lf 1335372) (lf 9002857878166480322602) (lf 51129237020685)) (node (lf 8389140541) (lf 9150404811357684154414) (lf 8389140541) (lf 8389140541)) (node (lf 1597603) (lf 860268902083624972) (lf 1597603) (lf 1597603)) (node (lf 3195139) (lf 801715503818375176) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7305658333200028598407) (lf 3195205) (lf 9002776796880513089548) (lf 7305658333200028598407)) (node (lf 1368227) (lf 1008916277358231568) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 9298086856935755857978) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 107758515421220) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 3342697) (lf 6936804515414115024916) (lf 5301985295)) (node (lf 131403384971431) (lf 8264979098121896673304) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361377491) (lf 16644636792) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 1004406083345154104) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893319) (lf 819744752848519196) (lf 107759387836452) (lf 10268893319)) (node (lf 11511308769138242404376) (lf 837755297698627612) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 12839492374438441746460) (lf 8855419057754612645974) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1153060609204125884) (lf 1044946171204460618) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 103914654638229) (lf 16107462768) (lf 846777892263657528) (lf 103914654638229)) (node (lf 516155) (lf 963865983540887598) (lf 516155) (lf 516155)) (node (lf 134155989721284) (lf 1004410478438940684) (lf 134155989721284) (lf 134155989721284)) (node (lf 3375377) (lf 7748434226463977652232) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 945830695786921992) (lf 1335429)) (node (lf 221199) (lf 7895891089861657165840) (lf 8560199080687033729084) (lf 221199)) (node (lf 581699) (lf 102266795671606) (lf 581699) (lf 581699)) (node (lf 66528037642341) (lf 105013292859412) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13490135177) (lf 3359055) (lf 7453367388276404027404) (lf 13490135177)) (node (lf 15637733513) (lf 138548129792016) (lf 15637733513) (lf 15637733513)) (node (lf 42336231399437) (lf 1135017070146060352) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974511) (lf 134153237332004) (lf 1974511) (lf 1974511))) (node (node (lf 9731940489) (lf 3219847) (lf 9002920916466635718676) (lf 9731940489)) (node (lf 16308986035) (lf 1135017067461705752) (lf 16308986035) (lf 16308986035)) (node (lf 9076798001593970114710) (lf 14630469708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284664) (lf 1044957721713770556) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715094446217) (lf 1080963977066709046) (lf 7231889380094826070054) (lf 101715094446217)) (node (lf 136902151184537) (lf 1117002669220626460) (lf 136902151184537) (lf 136902151184537)) (node (lf 1843297) (lf 747672311309844488) (lf 1843297) (lf 1843297)) (node (lf 2023615) (lf 127550597431391) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483134469) (lf 3506477) (lf 765688905285795852) (lf 2483134469)) (node (lf 1826967) (lf 900815592649768976) (lf 8560280149878373056580) (lf 1826967)) (node (lf 1026930679425286276) (lf 1116992771199696950) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16712081641) (lf 1004411578487455764) (lf 16712081641) (lf 16712081641))) (node (node (lf 7453250302387237781643) (lf 3277145) (lf 8117513225325939146764) (lf 7453250302387237781643)) (node (lf 1053937981793255562) (lf 702645109854011416) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13893198023) (lf 131954281152576) (lf 13893198023) (lf 13893198023)) (node (lf 16577880243) (lf 860285396771553322) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 837759150552727568) (lf 909820588183601188) (lf 12013707411)) (node (lf 134153036513428) (lf 123155503644696) (lf 134153036513428) (lf 134153036513428)) (node (lf 104576584825608357357895706) (lf 1135043453861691468) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 1044942872669577284) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550643867) (lf 1008911880586788928) (lf 7231925411090868355114) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 8265105201110486532124) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 945860934235734024) (lf 1990885) (lf 1990885)) (node (lf 17249050865) (lf 8117197971152999383048) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 7305658327697637818380) (lf 4764803079)) (node (lf 10805780625) (lf 8855274904083629555728) (lf 1044950569519480914) (lf 10805780625)) (node (lf 8486466157489704943750) (lf 8265006138411358617658) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742797) (lf 105014769303588) (lf 7315742797) (lf 7315742797))) (node (node (lf 702640716170477700) (lf 3514795) (lf 81371108507668) (lf 702640716170477700)) (node (lf 1351139265865875468) (lf 7084369463003828371480) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 131955221397648) (lf 119860189937740) (lf 131955221397648) (lf 131955221397648)) (node (lf 16712114405) (lf 1098971775352168490) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268876947) (lf 864780748853870616) (lf 1098979471933243428) (lf 10268876947)) (node (lf 7010591510958326464662) (lf 9298275989428408090648) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 138552827412566) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245789) (lf 1044943972181205062) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127537679366701088780) (lf 138549404860492) (lf 909820590465564714) (lf 85837127537679366701088780)) (node (lf 106115557187741) (lf 8265006131814288850990) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852597349) (lf 76972189581324) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 909801896485879816) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9739988966106397196292) (lf 3342661) (lf 801717706734059532) (lf 9739988966106397196292)) (node (lf 1368103) (lf 9664299024) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 136351925076026) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943823) (lf 122608834625572) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222795) (lf 3408241) (lf 828743702544842772) (lf 11745222795)) (node (lf 1974447) (lf 864774696439644184) (lf 1974447) (lf 1974447)) (node (lf 1089988771729391762) (lf 1135024767264325718) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2039929) (lf 1004411580903374904) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 927831143905607708) (lf 108858899480612) (lf 14429642899)) (node (lf 12416639129) (lf 8855274910680699322396) (lf 12416639129) (lf 12416639129)) (node (lf 139103322218653) (lf 9298239994716249522262) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007727) (lf 122609103372362) (lf 1007727) (lf 1007727))) (node (node (lf 121508719763613) (lf 16913031292) (lf 882806689282687032) (lf 121508719763613)) (node (lf 1564859) (lf 8265069182209072152622) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 909832137485139980) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 7453313342881852227592) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 90117) (lf 3277077) (lf 8117414143935113560072) (lf 90117)) (node (lf 6936696433977169445004) (lf 1080987066810892384) (lf 8560280143281303289912) (lf 6936696433977169445004)) (node (lf 11806492703664705601592) (lf 123156980039726) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577798375) (lf 1004418175020449804) (lf 16577798375) (lf 16577798375))) (node (node (lf 1188963496839159812) (lf 3293511) (lf 7748461250260765179916) (lf 1188963496839159812)) (node (lf 11745419399) (lf 7896134284241535614992) (lf 11745419399) (lf 11745419399)) (node (lf 99740291233317385788735498) (lf 9298167921729048674362) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8855513644349823500462) (lf 115455096930340) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842263877932630150) (lf 3539313) (lf 8560136008302017871892) (lf 7600842263877932630150)) (node (lf 131954281660560) (lf 8265006119719660945432) (lf 131954281660560) (lf 131954281660560)) (node (lf 7986667591) (lf 1135030264822464608) (lf 7986667591) (lf 7986667591)) (node (lf 8121131065) (lf 105015709368376) (lf 8121131065) (lf 8121131065))) (node (node (lf 1253401) (lf 1008895937198424092) (lf 1098989367538040868) (lf 1253401)) (node (lf 12416639129) (lf 105563585773596) (lf 12416639129) (lf 12416639129)) (node (lf 138553297944732) (lf 9150666047623862812768) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105595) (lf 1044950569250971730) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1204363) (lf 3309861) (lf 6124985642184786214924) (lf 1204363)) (node (lf 1319067) (lf 6420169578360718196752) (lf 990895279363031100) (lf 1319067)) (node (lf 1663171) (lf 105565330604086) (lf 1663171) (lf 1663171)) (node (lf 1621361844068098150) (lf 1004396185324437524) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 2885804043) (lf 3195219) (lf 9002893890470824935436) (lf 2885804043)) (node (lf 127555698213000) (lf 8265123208911926280208) (lf 127555698213000) (lf 127555698213000)) (node (lf 51132458639373) (lf 1080969471202000960) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852679251) (lf 1004403883113906214) (lf 7852679251) (lf 7852679251))) (node (node (lf 1319057) (lf 3506557) (lf 1098959680724369428) (lf 1319057)) (node (lf 12685041813) (lf 1008889885857775640) (lf 12685041813) (lf 12685041813)) (node (lf 189124053827670) (lf 1008923970718318668) (lf 189124053827670) (lf 189124053827670)) (node (lf 8389615723) (lf 891820491177246788) (lf 8389615723) (lf 8389615723))) (node (node (lf 828750302635278472) (lf 1008908582051905594) (lf 8560136018197622521894) (lf 828750302635278472)) (node (lf 94902964506261946789871642) (lf 1008892084881031196) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1153045214564941984) (lf 828737104602660872) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067577) (lf 134148204101727) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9463472261) (lf 3506479) (lf 891789696731217932) (lf 9463472261)) (node (lf 6509830173) (lf 8855220860888101011472) (lf 8560199086184591867974) (lf 6509830173)) (node (lf 12027664488512300269574) (lf 136351656640566) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742763) (lf 1004418175557320724) (lf 7315742763) (lf 7315742763))) (node (node (lf 42333143932939) (lf 3490139) (lf 9003056020057410568204) (lf 42333143932939)) (node (lf 7315218469) (lf 6715398552731947221016) (lf 7315218469) (lf 7315218469)) (node (lf 8781650092016033906830) (lf 9150566950839874437184) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867123) (lf 891817740988891178) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161240211) (lf 10939924496) (lf 1098971775351734308) (lf 14161240211)) (node (lf 31339772698647) (lf 8265105198911463276568) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733373595) (lf 136353267253326) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 1098986074036666436) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 113263120769102) (lf 8560118005998136262698) (lf 14698111115)) (node (lf 4362575931) (lf 9150593952646429409308) (lf 4362575931) (lf 4362575931)) (node (lf 1892547) (lf 1044909887320743944) (lf 1892547) (lf 1892547)) (node (lf 17249018049) (lf 6272559592575707807752) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 6789167508031340363788) (lf 11208302727)) (node (lf 15101075617) (lf 9150449830861283524624) (lf 15101075617) (lf 15101075617)) (node (lf 13490512009) (lf 1008916280176803898) (lf 13490512009) (lf 13490512009)) (node (lf 110016824881924623630630988) (lf 105015708942372) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1171471) (lf 3260771) (lf 9002758786880050085908) (lf 1171471)) (node (lf 11142328850567594819598) (lf 8264961083723387158552) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618214931) (lf 13826064462) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986667575) (lf 945860937054306354) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 927825091356811288) (lf 990895278289027108) (lf 10537312389)) (node (lf 1515577) (lf 8264925057125391384604) (lf 1515577) (lf 1515577)) (node (lf 53332555702301) (lf 131956428636256) (lf 53332555702301) (lf 53332555702301)) (node (lf 141304224522429) (lf 1098987173548294214) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 86322065875085) (lf 1080977171206242382) (lf 8560136024794692288562) (lf 86322065875085)) (node (lf 12953559197) (lf 13423198254) (lf 12953559197) (lf 12953559197)) (node (lf 7315693605) (lf 860285394758287372) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 6936723444023752441864) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 90119) (lf 3391773) (lf 7305793433487435923464) (lf 90119)) (node (lf 8117414155484147122316) (lf 5756068777307456864272) (lf 7453367414664683094076) (lf 8117414155484147122316)) (node (lf 12953559225) (lf 8265105211006091182126) (lf 12953559225) (lf 12953559225)) (node (lf 16040911015) (lf 1044912086343999500) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490004103) (lf 3244363) (lf 9002839847275296391180) (lf 13490004103)) (node (lf 127005875364007) (lf 9150512881256066826256) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173398212802) (lf 927851487286640704) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161132323242088) (lf 122610311200804) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1224988445433233416) (lf 3277173) (lf 8117450179329202356244) (lf 1224988445433233416)) (node (lf 11289920815357227327522) (lf 927851484602286104) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 118211661586583) (lf 13825065036) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554793) (lf 882810542942093372) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3825410069) (lf 11678277678) (lf 120953527566372) (lf 3825410069)) (node (lf 12953526425) (lf 9298023790048298139676) (lf 12953526425) (lf 12953526425)) (node (lf 778331) (lf 12818571300) (lf 778331) (lf 778331)) (node (lf 2105535) (lf 1099000918718709842) (lf 2105535) (lf 2105535)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 7231790286609372577804) (lf 7158066364012550996100)) (node (lf 1826977) (lf 7600761199080276983824) (lf 891820485607211076) (lf 1826977)) (node (lf 1459208065340948484) (lf 109963377213494) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16712016103) (lf 828743701672427540) (lf 16712016103) (lf 16712016103))) (node (node (lf 11476770955) (lf 3342675) (lf 891789699281633292) (lf 11476770955)) (node (lf 90068884532267569981440010) (lf 9150666003643397701648) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249124496039062568972) (lf 7896134310629814681664) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7718199347) (lf 1004411579695415334) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 3506559) (lf 891803990382395428) (lf 5570207763)) (node (lf 16443220153) (lf 113259898847256) (lf 16443220153) (lf 16443220153)) (node (lf 1549304248956272664) (lf 1008926169741606988) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8255266875) (lf 1004413780731969604) (lf 8255266875) (lf 8255266875))) (node (node (lf 3959660571) (lf 109964049014848) (lf 9002893904764476096550) (lf 3959660571)) (node (lf 103916399648939) (lf 8855364982673246896156) (lf 103916399648939) (lf 103916399648939)) (node (lf 876647) (lf 882780300131205128) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 6272523563778688778248) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221601413) (lf 3326259) (lf 1044912086343516172) (lf 13221601413)) (node (lf 4362346513) (lf 100065222246416) (lf 1044943972449714246) (lf 4362346513)) (node (lf 118211393167559) (lf 9298167919530025418806) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943819) (lf 1044957719029415956) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167521805) (lf 3293533) (lf 828743699055018004) (lf 5167521805)) (node (lf 4093943821) (lf 7600842268271616311320) (lf 4093943821) (lf 4093943821)) (node (lf 16175079631) (lf 9298167925027583557696) (lf 16175079631) (lf 16175079631)) (node (lf 1675407238955417700) (lf 1004423674591936554) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10182728842672787832836) (lf 1008895936393117712) (lf 882806686598234148) (lf 10182728842672787832836)) (node (lf 93696104730989123407855638) (lf 9150566928849641881624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 8855401038958056620110) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329235005) (lf 909835982755938374) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537051025429) (lf 123158725419104) (lf 8117414162626811232298) (lf 33537051025429)) (node (lf 8389107771) (lf 9298275991627431346204) (lf 8389107771) (lf 8389107771)) (node (lf 1925283) (lf 122604674187272) (lf 1925283) (lf 1925283)) (node (lf 9482761497348356702400) (lf 9002677715489687502856) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 8117333081340843999244) (lf 11208417415)) (node (lf 319523) (lf 13422952464) (lf 319523) (lf 319523)) (node (lf 128106595131529) (lf 1080966172667117626) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211023) (lf 103360468844580) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301739535) (lf 3211625) (lf 8117333085738890510356) (lf 5301739535)) (node (lf 11745419407) (lf 837753098675372056) (lf 11745419407) (lf 11745419407)) (node (lf 12470512451469747699730) (lf 14631370842) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130743) (lf 105015306715186) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838675991) (lf 1008889885857439768) (lf 909834881834975268) (lf 5838675991)) (node (lf 66524816023577) (lf 9150404801462079504412) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839366271999406604316) (lf 138554572243056) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 9445872513900345000124) (lf 990902975072010314) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506572230797) (lf 14631329882) (lf 1044932977333436466) (lf 121506572230797)) (node (lf 1135012671898730652) (lf 1135017068938100782) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443580645) (lf 882782497342480396) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 765686710691774472) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 891787500258377736) (lf 1106053)) (node (lf 270351) (lf 900803498021683216) (lf 8560181066288524214332) (lf 270351)) (node (lf 17248559289) (lf 9298167915131978907694) (lf 17248559289) (lf 17248559289)) (node (lf 9076870068535266164902) (lf 122604942622732) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10268844169) (lf 3391821) (lf 846753703007846412) (lf 10268844169)) (node (lf 1908903) (lf 123154966773776) (lf 1908903) (lf 1908903)) (node (lf 8634058124478159274122) (lf 1008916280579457088) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200723048) (lf 12818677796) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956877) (lf 3449251) (lf 8117477200926966628372) (lf 9731956877)) (node (lf 12282388627) (lf 1008916277895102488) (lf 12282388627) (lf 12282388627)) (node (lf 999917328870719638) (lf 1117005965339246668) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641238713) (lf 1004423675799896124) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 101715094462601) (lf 13087719478) (lf 6567806593440074252326) (lf 101715094462601)) (node (lf 16711622809) (lf 963880281889751068) (lf 16711622809) (lf 16711622809)) (node (lf 1827035) (lf 666607518017028104) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 122610311331932) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483101701) (lf 3375405) (lf 666609717912698892) (lf 2483101701)) (node (lf 1826971) (lf 9150287701274697891856) (lf 909834884116725828) (lf 1826971)) (node (lf 125907571875973) (lf 1135017069474971702) (lf 125907571875973) (lf 125907571875973)) (node (lf 16712016101) (lf 1004410478975811604) (lf 16712016101) (lf 16712016101))) (node (node (lf 11476885643) (lf 3473751) (lf 8560199054298754662412) (lf 11476885643)) (node (lf 129205167022219) (lf 6862891440528599253016) (lf 129205167022219) (lf 129205167022219)) (node (lf 12322848423038629232654) (lf 117660629778496) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16443662547) (lf 1044926379995160614) (lf 16443662547) (lf 16443662547))) (node (node (lf 82814444134824463330082835) (lf 734170311808974864) (lf 846770192460890148) (lf 82814444134824463330082835)) (node (lf 134153036562610) (lf 9298086838244058185752) (lf 134153036562610) (lf 134153036562610)) (node (lf 67626206978123) (lf 1135030259721961548) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599003) (lf 990899676537126980) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 12886237248) (lf 1098969576329019430) (lf 6107389979)) (node (lf 138001260109995) (lf 131951865233436) (lf 138001260109995) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 909832137216704520) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969217) (lf 7231754255613330292744) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1006706695) (lf 3277113) (lf 6789149493632830849036) (lf 1006706695)) (node (lf 10805813393) (lf 900822189719633936) (lf 990902975944425546) (lf 10805813393)) (node (lf 7896134315035445444742) (lf 864793388137316410) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772246187) (lf 1099000914557960212) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321394720907) (lf 3440993) (lf 909808493555646484) (lf 86321394720907)) (node (lf 1351139265865924644) (lf 9150368770466037219352) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 16174882961) (lf 113263120072780) (lf 16174882961) (lf 16174882961)) (node (lf 16980549875) (lf 93465736896554) (lf 16980549875) (lf 16980549875))) (node (node (lf 1243008891726479364) (lf 783709901133471768) (lf 990893079265738788) (lf 1243008891726479364)) (node (lf 135801968418983) (lf 9298167903037351002136) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 123159664394326) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 1004418178912763974) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569877) (lf 1597516) (lf 882798992701292586) (lf 51131384569877)) (node (lf 68723839311901) (lf 102266258800686) (lf 68723839311901) (lf 68723839311901)) (node (lf 8929278100447367282850) (lf 666609717040283660) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 828737101985251336) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3227973) (lf 6789203536828359393292) (lf 1122313)) (node (lf 1400995) (lf 1117002668415320080) (lf 1400995) (lf 1400995)) (node (lf 50033081294923) (lf 117660227125306) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194343) (lf 122608700391460) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 3244397) (lf 7231952420594004721684) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 9150422813661565763608) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410953375891) (lf 16913072252) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 882810542673657912) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282175639) (lf 837759151358033948) (lf 1098986069003108388) (lf 12282175639)) (node (lf 1405189058732695576) (lf 102265050841116) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 139103322218715) (lf 8855446079352376918102) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056891) (lf 1044957722653294666) (lf 1056891) (lf 1056891))) (node (node (lf 121506840682645) (lf 16107724912) (lf 7305793459875714990136) (lf 121506840682645)) (node (lf 516151) (lf 1008901980485681198) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 891817738975625228) (lf 1892455) (lf 1892455)) (node (lf 3408145) (lf 801715507710803976) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 990866692060708872) (lf 1597573)) (node (lf 188431) (lf 8264825971336519286800) (lf 909830486070214716) (lf 188431)) (node (lf 614467) (lf 9150422830154240180278) (lf 614467) (lf 614467)) (node (lf 13282196226605860044900) (lf 81370236092436) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 7379382255801213173892) (lf 3408207) (lf 7748515293456293724172) (lf 7379382255801213173892)) (node (lf 1515657) (lf 8043744265628499492880) (lf 1515657) (lf 1515657)) (node (lf 59929625469003) (lf 927847081589702720) (lf 59929625469003) (lf 59929625469003)) (node (lf 17248952553) (lf 134148203995172) (lf 17248952553) (lf 17248952553))) (node (node (lf 10805715085) (lf 3375485) (lf 990873289130475540) (lf 10805715085)) (node (lf 8929061901273685835922) (lf 927825091357147160) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120967255) (lf 15033172044) (lf 8120967255) (lf 8120967255)) (node (lf 1121531563521933496) (lf 105015977803836) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6789122479188201341064) (lf 1135007172595253302) (lf 765703203366191142) (lf 6789122479188201341064)) (node (lf 16711622809) (lf 1135017067730141212) (lf 16711622809) (lf 16711622809)) (node (lf 8657838173) (lf 1004393985495842824) (lf 8657838173) (lf 8657838173)) (node (lf 1958111) (lf 127558314983528) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 801717702841630732) (lf 4630618117)) (node (lf 8191210140627507527822) (lf 783705505100316688) (lf 990899677409542212) (lf 8191210140627507527822)) (node (lf 1026930679425286276) (lf 1135007169977614390) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16712016073) (lf 909808494965243924) (lf 16712016073) (lf 16712016073))) (node (node (lf 1155085) (lf 3293529) (lf 945832894810177548) (lf 1155085)) (node (lf 1053944578863022218) (lf 85772107743256) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16040714443) (lf 136352327729216) (lf 16040714443) (lf 16040714443)) (node (lf 16846315731) (lf 801734198536060970) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 864780748316999696) (lf 945849385739436068) (lf 14161191059)) (node (lf 134153036562580) (lf 131951596797976) (lf 134153036562580) (lf 134153036562580)) (node (lf 121510733439179) (lf 117661569302606) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 1044957722250641476) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698127515) (lf 1080969474624847936) (lf 6936804527508742930474) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 9298122869240100470812) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 945830694914506760) (lf 1876163) (lf 1876163)) (node (lf 17249050849) (lf 8559919828922833928200) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2617368583) (lf 3473723) (lf 7453232280287582666764) (lf 2617368583)) (node (lf 12953329817) (lf 9297996761853464100880) (lf 1044956067077619804) (lf 12953329817)) (node (lf 13490512069) (lf 9150449853951027707962) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930637) (lf 93464864047140) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 79174300680324) (lf 3539297) (lf 1098959680723779604) (lf 79174300680324)) (node (lf 1433647) (lf 900819991233216536) (lf 1433647) (lf 1433647)) (node (lf 131956429406352) (lf 123158724870220) (lf 131956429406352) (lf 131956429406352)) (node (lf 16980549861) (lf 882810542271004722) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537312403) (lf 109961363611672) (lf 882808885621522468) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 7084333436405832597532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605901) (lf 123159932829786) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067245757) (lf 1044957722384859206) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736280084) (lf 13825761358) (lf 8560280135584721895466) (lf 85837127663781805736280084)) (node (lf 139101174472891) (lf 9150449847353957941294) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047258181) (lf 860278797688422412) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 990866690986508296) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9739988966106397196292) (lf 3162439) (lf 6936804511016068513804) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 1008885487811264528) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385855918146) (lf 138550948364346) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943791) (lf 111063492804644) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706443) (lf 3441009) (lf 9002839851673342902292) (lf 13892706443)) (node (lf 1581201) (lf 7600923333064909127704) (lf 1581201) (lf 1581201)) (node (lf 1089990970752647314) (lf 1008926176720978010) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147497) (lf 909828286174543928) (lf 8121147497) (lf 8121147497))) (node (node (lf 12282159239) (lf 10940022812) (lf 1098987168514752548) (lf 12282159239)) (node (lf 16711622839) (lf 9150422815860589019164) (lf 16711622839) (lf 16711622839)) (node (lf 138553499295962) (lf 9298276023513268551766) (lf 138553499295962) (lf 138553499295962)) (node (lf 1007711) (lf 1099000918181838922) (lf 1007711) (lf 1007711))) (node (node (lf 103914386137229) (lf 1008923975214694486) (lf 891813888537444408) (lf 103914386137229)) (node (lf 1564855) (lf 9150512897748741242926) (lf 1564855) (lf 1564855)) (node (lf 7449927751) (lf 909804096918732812) (lf 7449927751) (lf 7449927751)) (node (lf 3522833) (lf 8117396129536604045320) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 155653) (lf 3293461) (lf 8560136001704948105224) (lf 155653)) (node (lf 8117288054694580748428) (lf 1117015863829921888) (lf 990893080339775544) (lf 8117288054694580748428)) (node (lf 96718788228421268288241696) (lf 131953073193006) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257863) (lf 990868890211549196) (lf 15638257863) (lf 15638257863))) (node (node (lf 84122371432583) (lf 3342663) (lf 8117396131735627300876) (lf 84122371432583)) (node (lf 15503581351) (lf 8043708236831480463376) (lf 15503581351) (lf 15503581351)) (node (lf 129207314800843) (lf 9298239979323086733370) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 122609640030244) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 3424627) (lf 846758101054357524) (lf 1187857)) (node (lf 1466419) (lf 8855301930079440338968) (lf 1466419) (lf 1466419)) (node (lf 5839052823) (lf 1117024662405972080) (lf 5839052823) (lf 5839052823)) (node (lf 8658034793) (lf 101162318291000) (lf 8658034793) (lf 8658034793))) (node (node (lf 13745439023113) (lf 1080953531236483100) (lf 1044950569250865188) (lf 13745439023113)) (node (lf 16711622839) (lf 8265006121918684200988) (lf 16711622839) (lf 16711622839)) (node (lf 138553499295900) (lf 9298240000213807661152) (lf 138553499295900) (lf 138553499295900)) (node (lf 2105591) (lf 1044957723190165586) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1335435) (lf 3326245) (lf 6272559594774731063308) (lf 1335435)) (node (lf 1319063) (lf 7084252365015470014480) (lf 1044938474891575356) (lf 1319063)) (node (lf 1728707) (lf 8265006136212335362102) (lf 1728707) (lf 1728707)) (node (lf 1621361844068098148) (lf 801722103908155412) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 5033517067) (lf 3227987) (lf 7453376395475658784780) (lf 5033517067)) (node (lf 1400875) (lf 8855446040869469945872) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 1116998268757835840) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679219) (lf 882796790993641510) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 3539325) (lf 765703198936973348) (lf 1204243)) (node (lf 16443220147) (lf 1080947480969445400) (lf 16443220147) (lf 16443220147)) (node (lf 189122443132952) (lf 1080981565829988428) (lf 189122443132952) (lf 189122443132952)) (node (lf 8389615707) (lf 891820484734795844) (lf 8389615707) (lf 8389615707))) (node (node (lf 828750302635262088) (lf 1080966176089964602) (lf 846767996659007526) (lf 828750302635262088)) (node (lf 94905178124558541550665770) (lf 1134992876326453276) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 843877) (lf 1004403881100640264) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 5460866824533992112136) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10000343173) (lf 3522863) (lf 909804095509135372) (lf 10000343173)) (node (lf 2214797329) (lf 9150368766067990708240) (lf 909835983628353606) (lf 2214797329)) (node (lf 12027736546106338197510) (lf 138550679928886) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449960523) (lf 990873288258060308) (lf 7449960523) (lf 7449960523))) (node (node (lf 1140957189) (lf 3178845) (lf 1098955282677858316) (lf 1140957189)) (node (lf 4093992973) (lf 7084333434206809341976) (lf 4093992973) (lf 4093992973)) (node (lf 15101190345) (lf 9298140903429819285568) (lf 15101190345) (lf 15101190345)) (node (lf 13724936103172250681444) (lf 891806191083634730) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161436819) (lf 13087408144) (lf 1044932977064558628) (lf 14161436819)) (node (lf 30239992635415) (lf 8855401009271242670104) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407855819) (lf 138552290541646) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084845) (lf 1098986069003329604) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698373275) (lf 1638563) (lf 828755797172748330) (lf 14698373275)) (node (lf 35738222026781) (lf 9298167905236374257692) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 1044957718224109576) (lf 1892515) (lf 1892515)) (node (lf 17248952545) (lf 6936642379230459625480) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 6936741460621285212172) (lf 13355786375)) (node (lf 8265006124671490523280) (lf 9298023783451228373008) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 128106595147913) (lf 1117002671233892410) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 101161445556260) (lf 1957999) (lf 1957999))) (node (node (lf 1140973579) (lf 3309923) (lf 6789167512429386874900) (lf 1140973579)) (node (lf 11745452199) (lf 8855256894083166552088) (lf 11745452199) (lf 11745452199)) (node (lf 63228026183699) (lf 1008919579651211342) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130803) (lf 1004423675128807474) (lf 16712130803) (lf 16712130803))) (node (node (lf 702645114753925252) (lf 927825091357073432) (lf 1044938474622779428) (lf 702645114753925252)) (node (lf 35737953558553) (lf 9297942725255005323292) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057693) (lf 136354475212896) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664395965) (lf 1099000917913403462) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386186389) (lf 1135020366734786638) (lf 7748515314347014651954) (lf 103914386186389)) (node (lf 16980123837) (lf 963880283097710638) (lf 16980123837) (lf 16980123837)) (node (lf 7852564549) (lf 860288693293219852) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 7231871349203642138632) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155655) (lf 3473693) (lf 7453367386077380771848) (lf 155655)) (node (lf 8117414157133615890572) (lf 6420151563962208682000) (lf 8117450201319434911804) (lf 8117414157133615890572)) (node (lf 12953559201) (lf 9150548926545760272430) (lf 12953559201) (lf 12953559201)) (node (lf 16577781959) (lf 1044957718492545036) (lf 16577781959) (lf 16577781959))) (node (node (lf 10268778629) (lf 3260747) (lf 7231970430594467725324) (lf 10268778629)) (node (lf 8486322024707295297670) (lf 9298086833846011674640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982089117834) (lf 13423345728) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132323242088) (lf 127556167467044) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1224996691971784716) (lf 3309941) (lf 8560172037099036901396) (lf 1224996691971784716)) (node (lf 11289920813158002606098) (lf 13423018008) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804116164759) (lf 963883575726948428) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775554745) (lf 882808887433527356) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3825410057) (lf 13087653934) (lf 127550597431332) (lf 3825410057)) (node (lf 16711688377) (lf 109961632383004) (lf 16711688377) (lf 16711688377)) (node (lf 778327) (lf 134155384815679) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 1044956066809110620) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1089541) (lf 3326247) (lf 7305577262904345001996) (lf 1089541)) (node (lf 1269911) (lf 85771570872336) (lf 7748542345840383574084) (lf 1269911)) (node (lf 11953940561512599404548) (lf 13423263798) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257865) (lf 1004403881905946644) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624254603) (lf 3359063) (lf 9002902897670079692812) (lf 13624254603)) (node (lf 102816082649227) (lf 9298239956233342550032) (lf 102816082649227) (lf 102816082649227)) (node (lf 12249124504285601153036) (lf 8265069192104676802624) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 111830139851395719213236274) (lf 1004413778718703654) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3422740499) (lf 3539327) (lf 909818389160312868) (lf 3422740499)) (node (lf 16443187349) (lf 7896134288639582126104) (lf 16443187349) (lf 16443187349)) (node (lf 189124053827608) (lf 1135026961187029068) (lf 189124053827608) (lf 189124053827608)) (node (lf 8255135803) (lf 945863686705791044) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 105564055633984) (lf 8117459196424061763622) (lf 6107144219)) (node (lf 103916399583387) (lf 117658213859356) (lf 103916399583387) (lf 103916399583387)) (node (lf 942183) (lf 891817738707189768) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 6567671468958578475016) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 76973061996556) (lf 13221666949)) (node (lf 6509830161) (lf 8264961079325340647440) (lf 1098987168515063878) (lf 6509830161)) (node (lf 127008023060679) (lf 9150666024534118629430) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943787) (lf 105013293449236) (lf 16040943787) (lf 16040943787))) (node (node (lf 1946263557) (lf 3318163) (lf 846758097832935444) (lf 1946263557)) (node (lf 7315365925) (lf 95667712540696) (lf 7315365925) (lf 7315365925)) (node (lf 15101190289) (lf 9150666030031676768320) (lf 15101190289) (lf 15101190289)) (node (lf 1675407239156768868) (lf 1044940128319766570) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 10182728842672787832836) (lf 1080953530431176720) (lf 891813885987192868) (lf 10182728842672787832836)) (node (lf 93696104730989123407757334) (lf 9298140881439586730008) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 8265123242996786741326) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 1004413780866187334) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129237069837) (lf 131954818441328) (lf 8560136020396645777450) (lf 51129237069837)) (node (lf 68723570860061) (lf 7084369475098456277038) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 1098983321566609416) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 747672307484622856) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 8560054939110678544396) (lf 13355901063)) (node (lf 352291) (lf 963880281084444688) (lf 352291) (lf 352291)) (node (lf 15638012041) (lf 1135009369000869946) (lf 15638012041) (lf 15638012041)) (node (lf 7584210991) (lf 122608163455012) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154239499) (lf 3260777) (lf 765693307761541140) (lf 3154239499)) (node (lf 16040452263) (lf 102264782405656) (lf 16040452263) (lf 16040452263)) (node (lf 12470512453668770955282) (lf 15034024032) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880279) (lf 97863783407666) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838921751) (lf 1008889885857701912) (lf 990899676335603748) (lf 5838921751)) (node (lf 1405189058732695606) (lf 7084387479601361141788) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 12839492374438441861148) (lf 138555109113976) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153060609606779068) (lf 1004423676739420234) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121508719730843) (lf 15033720928) (lf 1098976173398786098) (lf 121508719730843)) (node (lf 1564735) (lf 927837185985052718) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 882810539720867852) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 6936777487219280986120) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 8560199052099731406856) (lf 1138821)) (node (lf 778273) (lf 7600743184681767469072) (lf 891816087560699964) (lf 778273)) (node (lf 9445602264933595545760) (lf 9298276001523035996206) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1908841) (lf 1098983321835044876) (lf 1908841) (lf 1908841))) (node (node (lf 110511187435657) (lf 3457357) (lf 9002857861673805905932) (lf 110511187435657)) (node (lf 12416508041) (lf 131951059927056) (lf 12416508041) (lf 12416508041)) (node (lf 51132458688581) (lf 1080973874617516096) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200706664) (lf 7248535588) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1187983) (lf 3539321) (lf 8560199058696801173524) (lf 1187983)) (node (lf 16308953267) (lf 1080973871933161496) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553951382) (lf 1135020364117164108) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315284712) (lf 1044940129527726140) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88520954912905) (lf 963870386754863158) (lf 6789167522324991524902) (lf 88520954912905)) (node (lf 12953526425) (lf 1008916278163537948) (lf 12953526425) (lf 12953526425)) (node (lf 1827031) (lf 105012487553032) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 1099000919389798492) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630585349) (lf 3391789) (lf 9002677717688710758412) (lf 4630585349)) (node (lf 1237135) (lf 9297861653864642740240) (lf 9002920942854914785348) (lf 1237135)) (node (lf 125357748953282) (lf 12214435894) (lf 125357748953282) (lf 125357748953282)) (node (lf 15638241481) (lf 891817739512496148) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624369291) (lf 3178841) (lf 909804097791148044) (lf 13624369291)) (node (lf 837765199679471754) (lf 7084252369413516525592) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12322920488879339945998) (lf 119859653066816) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662515) (lf 105014501408806) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 734172510832263184) (lf 882798990016725028) (lf 10134659219)) (node (lf 1098981675520901268) (lf 117657945423896) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 51133398212635) (lf 1117024657037197388) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980598971) (lf 1004423676336767044) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361555) (lf 963875884313002048) (lf 6789203553321033809962) (lf 10537361555)) (node (lf 138001260044443) (lf 136349911810076) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 909801897895477256) (lf 1892581) (lf 1892581)) (node (lf 8657838145) (lf 7305541231908302716936) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1543577607) (lf 3326265) (lf 6936723446222775697420) (lf 1543577607)) (node (lf 12953329821) (lf 102264245534736) (lf 1044946171472969802) (lf 12953329821)) (node (lf 8486430125394151096454) (lf 7600923351756606799930) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1126030764498567338) (lf 105014500835364) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 86321394720901) (lf 3473761) (lf 990873288056274964) (lf 86321394720901)) (node (lf 1351139264657915916) (lf 9297942723055982067736) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 131956429406408) (lf 1638476) (lf 131956429406408) (lf 131956429406408)) (node (lf 139104933028069) (lf 122606955888682) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1243008891927830532) (lf 783709902542848024) (lf 1044936275599491108) (lf 1243008891927830532)) (node (lf 135801968418967) (lf 9150666008041444212760) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332555817037) (lf 131955757547606) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852565098911132447113276) (lf 1004423676470984774) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51131384569869) (lf 123156241842252) (lf 9002893906963499352106) (lf 51131384569869)) (node (lf 8389107741) (lf 900825490267832366) (lf 8389107741) (lf 8389107741)) (node (lf 1876069) (lf 1004384090159480844) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 846751500763168776) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13745036271623) (lf 3260741) (lf 7231925394598193938444) (lf 13745036271623)) (node (lf 1466531) (lf 1135017066924834832) (lf 1466531) (lf 1466531)) (node (lf 58829174317131) (lf 123157785346106) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175194319) (lf 108864469516324) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 3285391) (lf 8117396136133673811988) (lf 9731956871)) (node (lf 1581231) (lf 9297996766251510611992) (lf 1581231) (lf 1581231)) (node (lf 1089990970954113218) (lf 1008923977697722454) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577650871) (lf 882806688410271800) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429659287) (lf 864780749122306076) (lf 990900775847247908) (lf 14429659287)) (node (lf 12953526455) (lf 7896044218846057807900) (lf 12953526455) (lf 12953526455)) (node (lf 123709890977949) (lf 9298167937122211463254) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056879) (lf 111063493083210) (lf 1056879) (lf 1056879))) (node (node (lf 103914654638221) (lf 16644595832) (lf 7453367412465659838520) (lf 103914654638221)) (node (lf 516143) (lf 1116988373153185838) (lf 516143) (lf 516143)) (node (lf 7449944167) (lf 891789698409218060) (lf 7449944167) (lf 7449944167)) (node (lf 3440913) (lf 6936804508817045258248) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 1044909887589253128) (lf 1138823)) (node (lf 516111) (lf 8855121781696298680336) (lf 8560235109484052758588) (lf 516111)) (node (lf 680003) (lf 900825490804703286) (lf 680003) (lf 680003)) (node (lf 13282196226605860044900) (lf 122605478903828) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1138699) (lf 3490127) (lf 8117450174931155845132) (lf 1138699)) (node (lf 1908921) (lf 8265105194513416765456) (lf 1908921) (lf 1908921)) (node (lf 51132458688525) (lf 12885524544) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974505) (lf 134155384815652) (lf 1974505) (lf 1974505))) (node (node (lf 10805715085) (lf 3391869) (lf 9003001981259928535060) (lf 10805715085)) (node (lf 12685090995) (lf 10201169944) (lf 12685090995) (lf 12685090995)) (node (lf 6510272537) (lf 16107044940) (lf 6510272537) (lf 6510272537)) (node (lf 1153058410315186360) (lf 103361341546556) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 720660063086346376) (lf 864793393975787578) (lf 7231952430489609371686) (lf 720660063086346376)) (node (lf 1531963) (lf 10469605404) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695200) (lf 860280996443275272) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 1099005865245966440) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483200005) (lf 3408175) (lf 828739301008506892) (lf 2483200005)) (node (lf 2214830105) (lf 95667175669776) (lf 1044942872938086468) (lf 2214830105)) (node (lf 125357547602052) (lf 9150512902146787754038) (lf 125357547602052) (lf 125357547602052)) (node (lf 9150666052579048063176) (lf 1004413777510744084) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 15944059559947) (lf 3342681) (lf 8560280119092047478796) (lf 15944059559947)) (node (lf 8633913991695749628042) (lf 8264843990133075312664) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893197967) (lf 138551351017536) (lf 13893197967) (lf 13893197967)) (node (lf 16846315699) (lf 828755796300333098) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 109962102702096) (lf 990885382684229668) (lf 12013723795)) (node (lf 1499191) (lf 136349643374616) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 119860592590926) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 107764958199876) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 1116998271643877440) (lf 7231952432688632627242) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 8265123215508996046876) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 990866691188293640) (lf 1876131) (lf 1876131)) (node (lf 17249050817) (lf 630578721870413832) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4765048839) (lf 3506491) (lf 747674511205515276) (lf 4765048839)) (node (lf 15100813465) (lf 900825488254566416) (lf 1099005860212736104) (lf 15100813465)) (node (lf 128106595147973) (lf 9298023806540972556346) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389533805) (lf 122606955348004) (lf 8389533805) (lf 8389533805))) (node (node (lf 85771571798154) (lf 3162467) (lf 6936723450620822208532) (lf 85771571798154)) (node (lf 11142112669538808283150) (lf 819738700165857304) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1080987069697294480) (lf 131954818023500) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1135043461982863588) (lf 882803389875388466) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 86321931657349) (lf 109962102767640) (lf 891816085010481188) (lf 86321931657349)) (node (lf 9076653869361651925142) (lf 900815593455075356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398229021) (lf 131956025983066) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067049149) (lf 108864469827654) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85837127663781805736280076) (lf 13826023502) (lf 990885383758381098) (lf 85837127663781805736280076)) (node (lf 12685107357) (lf 9298023799943902789678) (lf 12685107357) (lf 12685107357)) (node (lf 7047258149) (lf 1004393985764278284) (lf 7047258149) (lf 7047258149)) (node (lf 3326211) (lf 1044909887320260616) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1188959098322862084) (lf 3211591) (lf 7231952416195958210572) (lf 1188959098322862084)) (node (lf 10847144907794593103878) (lf 1116971880478769168) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 9298122885732774887482) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911055) (lf 111057050353700) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 3457393) (lf 7231970434992514236436) (lf 11745222791)) (node (lf 1974465) (lf 105563317338136) (lf 1974465) (lf 1974465)) (node (lf 8929206034056095482002) (lf 1117012567778066522) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8658034805) (lf 1004418177973239864) (lf 8658034805) (lf 8658034805))) (node (node (lf 14429642887) (lf 13087506460) (lf 990902974870536228) (lf 14429642887)) (node (lf 12953526455) (lf 9297996768450533867548) (lf 12953526455) (lf 12953526455)) (node (lf 123160135155868) (lf 9150593986731289870426) (lf 123160135155868) (lf 123160135155868)) (node (lf 974959) (lf 990907373118521426) (lf 974959) (lf 974959))) (node (node (lf 121506572181645) (lf 1008926174237950042) (lf 8117477220718175928376) (lf 121506572181645)) (node (lf 1564847) (lf 9298086850338686091310) (lf 1564847) (lf 1564847)) (node (lf 7986798631) (lf 1004413776973873164) (lf 7986798631) (lf 7986798631)) (node (lf 3522835) (lf 828737105475076104) (lf 3522835) (lf 3522835)))))) (node (node (node (node (node (lf 286725) (lf 3326229) (lf 846751503984590856) (lf 286725)) (node (lf 8117414157133615939732) (lf 1135030262339436640) (lf 1044936275868319800) (lf 8117414157133615939732)) (node (lf 11806492703664705601568) (lf 136351119769646) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638257831) (lf 1004423672578670604) (lf 15638257831) (lf 15638257831))) (node (node (lf 10268778631) (lf 3162443) (lf 8560117989505461846028) (lf 10268778631)) (node (lf 12282290311) (lf 8265069165716397735952) (lf 12282290311) (lf 12282290311)) (node (lf 120410416439435) (lf 9298276008120105762874) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129856946281) (lf 120959097602084) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035172900632860393480) (lf 3178869) (lf 9002857866071852417044) (lf 10035172900632860393480)) (node (lf 32439284424723) (lf 9298023787849274884120) (lf 32439284424723) (lf 32439284424723)) (node (lf 103367511432038389123694614) (lf 1135039060915486832) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121032761) (lf 122607895412792) (lf 8121032761) (lf 8121032761))) (node (node (lf 31337759285257) (lf 1116982328255512604) (lf 115455969345572) (lf 31337759285257)) (node (lf 136901614297241) (lf 8855301932278463594524) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826911) (lf 9298276029010826690656) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 115455969452114) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1597579) (lf 3162407) (lf 6789068428839538032652) (lf 1597579)) (node (lf 1319055) (lf 900805697044971536) (lf 1098981670956924988) (lf 1319055)) (node (lf 1613893) (lf 8855301946572114755638) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 1004400583371014164) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9597722763) (lf 3277139) (lf 8117459182130410602508) (lf 9597722763)) (node (lf 3959808043) (lf 9150593946049359642640) (lf 3959808043) (lf 3959808043)) (node (lf 59929625468941) (lf 1135012667535753280) (lf 59929625468941) (lf 59929625468941)) (node (lf 7986896947) (lf 882796792805621798) (lf 7986896947) (lf 7986896947))) (node (node (lf 1812111379) (lf 3359103) (lf 828753594659684388) (lf 1812111379)) (node (lf 16443138197) (lf 1116976278525280280) (lf 16443138197) (lf 16443138197)) (node (lf 1549304248956272664) (lf 1117010363385823308) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8389615675) (lf 1004411581708681284) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 1116994973108994106) (lf 7305793449980110340134) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 7896134290838605381660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876645) (lf 860290892048072712) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 630578717038575624) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221568645) (lf 3162419) (lf 945832893064970252) (lf 13221568645)) (node (lf 4362346521) (lf 9297942718657935556624) (lf 945864780647383110) (lf 4362346521)) (node (lf 12027736550504384708614) (lf 8855446061760190873654) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255266891) (lf 1004423673115541524) (lf 8255266891) (lf 8255266891))) (node (node (lf 1946296333) (lf 3244381) (lf 747678904554389524) (lf 1946296333)) (node (lf 7315365931) (lf 900815593186639896) (lf 7315365931) (lf 7315365931)) (node (lf 16174932169) (lf 8855446067257749012544) (lf 16174932169) (lf 16174932169)) (node (lf 1675407239156768882) (lf 909832139498405930) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 7748434236364146507923) (lf 963859940119330832) (lf 97863783039012) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 9298122867041077215256) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410684874907) (lf 8043744299713359953998) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366109) (lf 1099000917779185732) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8043618171440365453450) (lf 1638595) (lf 7231970447087142141994) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 9150666010240467468316) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 105012488142856) (lf 1990891) (lf 1990891)) (node (lf 17248952513) (lf 7231790284410349322248) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11208351879) (lf 3473729) (lf 7231889365801174908940) (lf 11208351879)) (node (lf 1335331) (lf 109960827076624) (lf 1335331) (lf 1335331)) (node (lf 15638012101) (lf 12482871354) (lf 15638012101) (lf 15638012101)) (node (lf 7584211051) (lf 122607894986788) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140973575) (lf 3342691) (lf 6936741465019331723284) (lf 1140973575)) (node (lf 11745452175) (lf 9297978751853001097240) (lf 11745452175) (lf 11745452175)) (node (lf 12470512453668972421186) (lf 1117005970708299854) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130791) (lf 1044940128856637490) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 13087473688) (lf 103361341259812) (lf 1237015)) (node (lf 66524816023607) (lf 7084369465202851627036) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718491165) (lf 138553498501216) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153060609606975708) (lf 945866978798223434) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506572230805) (lf 14362894422) (lf 8560172053591711318066) (lf 121506572230805)) (node (lf 139101174472861) (lf 1008916279371497518) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852564517) (lf 828739303625916428) (lf 7852564517) (lf 7852564517)) (node (lf 3260681) (lf 6789167505832317108232) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 155659) (lf 3490077) (lf 8117450172732132589576) (lf 155659)) (node (lf 270363) (lf 6715299469142098378768) (lf 8560172059089269456956) (lf 270363)) (node (lf 17248559293) (lf 8855446057362144362542) (lf 17248559293) (lf 17248559293)) (node (lf 16577781927) (lf 105012756578316) (lf 16577781927) (lf 16577781927))) (node (node (lf 110511187370117) (lf 3293515) (lf 7453331359479384997900) (lf 110511187370117)) (node (lf 1515687) (lf 117657408552976) (lf 1515687) (lf 1515687)) (node (lf 1053955576127045770) (lf 963880284305670208) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657386792662171752) (lf 127550328922148) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224996691971784712) (lf 3342709) (lf 882786898073387028) (lf 1224996691971784712)) (node (lf 11289920815357025861650) (lf 963880281621315608) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135804116066455) (lf 981897974504865868) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956283625) (lf 1004410481660166204) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 84122774184073) (lf 864791194952532022) (lf 1099005860212703268) (lf 84122774184073)) (node (lf 1515673) (lf 927851484870721564) (lf 1515673) (lf 1515673)) (node (lf 778319) (lf 860264503768612872) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 1044957723861254236) (lf 2056431) (lf 2056431)))) (node (node (node (lf 872488965) (lf 3162411) (lf 7453151215494289850380) (lf 872488965)) (node (lf 1269903) (lf 8264843985735028801552) (lf 8117477227315245695044) (lf 1269903)) (node (lf 1459221259480481796) (lf 1080973873946427446) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136905372803301) (lf 882810540257738772) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476787339) (lf 3408215) (lf 7748542315054057996300) (lf 11476787339)) (node (lf 129205167055019) (lf 9298275985030361579536) (lf 129205167055019) (lf 129205167055019)) (node (lf 12249124504285601103884) (lf 9150512907644345892928) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577896691) (lf 1004418176765280294) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422773267) (lf 89619861889040) (lf 91266713174052) (lf 3422773267)) (node (lf 16443220117) (lf 8265069170114444247064) (lf 16443220117) (lf 16443220117)) (node (lf 1794139) (lf 1080987063388209228) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 945863680263340100) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644179) (lf 107215269232704) (lf 891803992932794406) (lf 3959644179)) (node (lf 138001394393259) (lf 119857237147676) (lf 138001394393259) (lf 138001394393259)) (node (lf 942187) (lf 891787499385962504) (lf 942187) (lf 942187)) (node (lf 8658034753) (lf 6789032397843495747592) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 882786900221427845) (lf 3522871) (lf 1098955282677268492) (lf 882786900221427845)) (node (lf 6510092321) (lf 9150404794865009737744) (lf 945866979670638666) (lf 6510092321)) (node (lf 127008023109831) (lf 9298276005921082507318) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 81371108990996) (lf 16846250187) (lf 16846250187))) (node (node (lf 5167620109) (lf 3375457) (lf 882786895388770324) (lf 5167620109)) (node (lf 7315169293) (lf 7895990173451506008088) (lf 7315169293) (lf 7315169293)) (node (lf 16175079625) (lf 9298239982621621616704) (lf 16175079625) (lf 16175079625)) (node (lf 139104933028083) (lf 1044957720505810986) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1243008891927830546) (lf 1134996725959720976) (lf 909828284765110308) (lf 1243008891927830546)) (node (lf 101717107957911) (lf 8855446045267516456984) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 9150593980134220103758) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419772) (lf 945864786217418822) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537050976269) (lf 113260637044812) (lf 846770195682263082) (lf 33537050976269)) (node (lf 4362575901) (lf 100067235512366) (lf 4362575901) (lf 4362575901)) (node (lf 1990819) (lf 1099000913752653832) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 765686706262540296) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3178821) (lf 765688909715030028) (lf 13356032135)) (node (lf 417827) (lf 981894679593959440) (lf 417827) (lf 417827)) (node (lf 1044945627757707400) (lf 113262180548666) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449731119) (lf 107764957872164) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154239495) (lf 3309929) (lf 9002776801278559600660) (lf 3154239495)) (node (lf 96218744414351) (lf 8043618169236979400728) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020456222074355730) (lf 16107765872) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880247) (lf 1099000916571226162) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893331) (lf 1134996726496591896) (lf 1044942872669356068) (lf 10268893331)) (node (lf 1405189058262908952) (lf 900822190524940316) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 12839492372788972978204) (lf 8265123247394833252438) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1139548161054572732) (lf 1044946177043005514) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88521223348365) (lf 15033983072) (lf 8560136028093227171896) (lf 88521223348365)) (node (lf 532543) (lf 11677564974) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 882782499154460684) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 7231925392399170682888) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 909801898767892488) (lf 1204357)) (node (lf 221207) (lf 83572547584016) (lf 8117477222917199183932) (lf 221207)) (node (lf 565315) (lf 7084387493895012302902) (lf 565315) (lf 565315)) (node (lf 66528037642343) (lf 1098955282677751820) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13490069641) (lf 3490125) (lf 7305793435686459179020) (lf 13490069641)) (node (lf 15637880999) (lf 136349106503696) (lf 15637880999) (lf 15637880999)) (node (lf 59928551710789) (lf 1117002671636545600) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194345) (lf 14966161444) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731940489) (lf 3187075) (lf 909808495837659156) (lf 9731940489)) (node (lf 12550824083) (lf 1117002668952191000) (lf 12550824083) (lf 12550824083)) (node (lf 1108007568553853078) (lf 14362001484) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445854497302812360888) (lf 1044938474623066172) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101715631349909) (lf 1008906383028650038) (lf 6936741474914936373286) (lf 101715631349909)) (node (lf 16711688377) (lf 1080973872201596956) (lf 16711688377) (lf 16711688377)) (node (lf 1827023) (lf 74773166325768) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 127556167499880) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409392645) (lf 3457325) (lf 747674506507878412) (lf 1409392645)) (node (lf 1564823) (lf 7084333429808762830864) (lf 945863681135755332) (lf 1564823)) (node (lf 109964384813188) (lf 1008906378532192310) (lf 109964384813188) (lf 109964384813188)) (node (lf 136905372803273) (lf 891794096455729172) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624500363) (lf 3211609) (lf 9002920912068589207564) (lf 13624500363)) (node (lf 1053944579064422562) (lf 900805697581842456) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12322920488879339913230) (lf 123158187999296) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880275) (lf 1099000915765919782) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 819744752043212816) (lf 891806189405683748) (lf 10403094675)) (node (lf 134152768077972) (lf 119856968712216) (lf 134152768077972) (lf 134152768077972)) (node (lf 104576584825608357357961242) (lf 1135039055815114828) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 1044942878508122180) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361547) (lf 981890282822516800) (lf 6936777505910978658346) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 138548935098396) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 1004413776705437704) (lf 1925349) (lf 1925349)) (node (lf 17249050873) (lf 7453115184498247565320) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 7231871351402665394188) (lf 2617319431)) (node (lf 15100813469) (lf 8264979093723850162192) (lf 1098989367538319434) (lf 15100813469)) (node (lf 8486466154191170060422) (lf 105565599039546) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792478797) (lf 122606686879780) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 702640716170477700) (lf 3490145) (lf 1044916484390027284) (lf 702640716170477700)) (node (lf 1351139265865924620) (lf 6863008534118911098904) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 123159128375440) (lf 117661166649420) (lf 123159128375440) (lf 123159128375440)) (node (lf 16980582645) (lf 1098983323848310826) (lf 16980582645) (lf 16980582645))) (node (node (lf 86321931657363) (lf 837759151089598488) (lf 101162317971492) (lf 86321931657363)) (node (lf 135801968320663) (lf 9298239960631389061144) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057755) (lf 136353804124246) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792886373586534460) (lf 1044943978019749958) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85835946946058649289785356) (lf 131952334995532) (lf 891806191956049962) (lf 85835946946058649289785356)) (node (lf 12953559227) (lf 105564793733166) (lf 12953559227) (lf 12953559227)) (node (lf 7315726437) (lf 105012755988492) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 882780298319003656) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13745036271621) (lf 3293509) (lf 8560090967907697573900) (lf 13745036271621)) (node (lf 1315106069256880132) (lf 927820693310636048) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 43435877294091) (lf 131953878499386) (lf 43435877294091) (lf 43435877294091)) (node (lf 16175194287) (lf 108858027065380) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892722831) (lf 3375473) (lf 8560117993903508357140) (lf 13892722831)) (node (lf 1433745) (lf 900825488791437336) (lf 1433745) (lf 1433745)) (node (lf 981902380672499858) (lf 1117010368754810966) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9150697582724241866934) (lf 891813887665029176) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159251) (lf 89620667269148) (lf 1044943972181000228) (lf 12282159251)) (node (lf 1515703) (lf 8264979100320919928860) (lf 1515703) (lf 1515703)) (node (lf 139103053766813) (lf 9150666042126304673878) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 111057922941002) (lf 1056863) (lf 1056863))) (node (node (lf 121506840682637) (lf 16912769148) (lf 8117450199120411656248) (lf 121506840682637)) (node (lf 1581247) (lf 113261375242286) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 1004411577950584844) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 7231952413996934955016) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1098953083654602760) (lf 1204359)) (node (lf 778255) (lf 9150269686876188377104) (lf 945859283089244220) (lf 778255)) (node (lf 1614019) (lf 864791189114060854) (lf 1614019) (lf 1614019)) (node (lf 1621357445551800420) (lf 1004393986301149204) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 2885787659) (lf 3539279) (lf 8560172032700990390284) (lf 2885787659)) (node (lf 1908873) (lf 9150548910053085855760) (lf 1908873) (lf 1908873)) (node (lf 59928551710733) (lf 963875879145537600) (lf 59928551710733) (lf 59928551710733)) (node (lf 2105585) (lf 860280998456541222) (lf 2105585) (lf 2105585))) (node (node (lf 1187981) (lf 3416479) (lf 1044916484659019796) (lf 1187981)) (node (lf 12416606357) (lf 963853888912982040) (lf 12416606357) (lf 12416606357)) (node (lf 8120885273) (lf 16643981388) (lf 8120885273) (lf 8120885273)) (node (lf 1153058410180968632) (lf 122608163848252) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 828750302635278484) (lf 102265520750650) (lf 7231970444888118886438) (lf 828750302635278484)) (node (lf 33539064487979) (lf 963856087936237596) (lf 33539064487979) (lf 33539064487979)) (node (lf 17248821469) (lf 860285394489851912) (lf 17248821469) (lf 17248821469)) (node (lf 9445859000902036996286) (lf 1099005867393450088) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630683653) (lf 3440943) (lf 846753699786424332) (lf 4630683653)) (node (lf 2214830097) (lf 7895990169053459496976) (lf 9003056050843736145988) (lf 2214830097)) (node (lf 1630279) (lf 123157516910646) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 945860935041040404) (lf 1925227) (lf 1925227))) (node (node (lf 1140957195) (lf 3359067) (lf 990868891083964428) (lf 1140957195)) (node (lf 4093992997) (lf 9150287705672744402968) (lf 4093992997) (lf 4093992997)) (node (lf 16040714439) (lf 8265105220901695832128) (lf 16040714439) (lf 16040714439)) (node (lf 16309182643) (lf 882810541734133802) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 89619861962768) (lf 1044928579017981988) (lf 14161207443)) (node (lf 31339772796967) (lf 138548666662936) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 123159127523406) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846119099) (lf 107759388057668) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 1135012670153392192) (lf 7305739408983605051434) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 9298140883638609985564) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 1004423672310235144) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 9002641686692668473352) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9002758782482003574796) (lf 9597689991)) (node (lf 12953329809) (lf 105562780467216) (lf 12953329809) (lf 12953329809)) (node (lf 110514274869385) (lf 109963645648954) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584194637) (lf 105015306240036) (lf 7584194637) (lf 7584194637))) (node (node (lf 85771370446980) (lf 3195235) (lf 7231871355800711905300) (lf 85771370446980)) (node (lf 11142328850567594852390) (lf 7600878297068635340824) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 131956429357200) (lf 136352864600140) (lf 131956429357200) (lf 131956429357200)) (node (lf 2023543) (lf 1004410480989077554) (lf 2023543) (lf 2023543))) (node (node (lf 10537345173) (lf 109961363873816) (lf 909830483788398628) (lf 10537345173)) (node (lf 9076653869361651826838) (lf 7600842270470639566876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 136354072559706) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719069) (lf 108858899685446) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663780156267462668) (lf 981897979403911246) (lf 1044928579286925354) (lf 85837127663780156267462668)) (node (lf 16980091067) (lf 109962840342574) (lf 16980091067) (lf 16980091067)) (node (lf 7852630117) (lf 860280996711710732) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 74774038741000) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188963496369373188) (lf 3227975) (lf 7305739392490930634764) (lf 1188963496369373188)) (node (lf 10847144912192639614982) (lf 1134986279256686608) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291179273090748661770) (lf 8855446063959214129210) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911023) (lf 122609103093796) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 3482023) (lf 7305757411287486660628) (lf 13892706439)) (node (lf 1974417) (lf 7896071238244798824472) (lf 1974417) (lf 1974417)) (node (lf 1761367) (lf 1080987069293920352) (lf 1761367) (lf 1761367)) (node (lf 8121131113) (lf 1044936275599810616) (lf 8121131113) (lf 8121131113))) (node (node (lf 14429905047) (lf 981874339434151964) (lf 1044946171204288548) (lf 14429905047)) (node (lf 106115288719513) (lf 900825489059872796) (lf 106115288719513) (lf 106115288719513)) (node (lf 1135030266232520860) (lf 9298167939321234718810) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 909407) (lf 1004423677276291154) (lf 909407) (lf 909407))) (node (node (lf 121508719730837) (lf 1080983768276009050) (lf 909828287046959160) (lf 121508719730837)) (node (lf 1581121) (lf 117659421818926) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 945860934504169484) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 7231970428395444469768) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p37730 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13d2305c60f0c161e7a186c26f06194da6128819aa6cf2ed463c83c519754d96212813b09f14d8e39a83baa5bf1ee496f53618f7a10529afc42509f14d762fb80590c424d6e03f935991de1fa646687e8a6af0b1c16891430156413a95fc3f704b60f9420a483b8d261a9e95f883a8bfb03a417143478bfa1a9c1a385b304fe1f7c47343bd87f20ef29aac3f90e6a0ef29a9c1b904114d4632980b705754d3e2bc84dea69b176c310534b8cfe19ec2e9534988de12fc22c534794ce031c5c650b18a3e1474680509d831a06248135099a13242c484e8497217d42c684c90b1092a42829a2c5db085d42c624d9099a16a42c42509098a6873f9c0c490e4a6831e343c1871ca67f127424c923aa67b00ec99c533b844608b40ce53398bc210c243bc8cd10ed2016111822d03451a6e46688048d2f1a6c34b879ea66f21e4403c85f100d4cd625084a31f794cce2df85c10e814cc61fb87c904c61052997c7bd0ed94cb633683f501d20b82995c7a50e4a196c2ad87530d224ca648e891f11f1101e3d383ef049e0f4420353278cda197434844058f521012992c5890f621672991c6a50252054418688470ffd4c8697c87b70f3d4c7e21085970b2a116298ec18d031243ca98dc18902a1211e48b8846a633197432f8d32834b06942f385e3248106968b885df22e506860d0822503494c5e0a284fc86970fcc1a553158fc621c2989c51d16394b9e1f792e6885b00d421653118a3a2cfa987c0ad09194c360dd81b709194c2e4309309925220ea983c5890b3a0764982c8d11017247c405530384b64c060ba81a2a5ff1ec42c4866b096e4bf634992fba57e226297cc7310e5e174a070c64b0d05037606e801501c14bde056848ea5eb193c247848b004a1cdc2e952f384320432978c7330aee1db2977c1ad0a714bb60568490a5d7162412792e70b3a4ba643488d791b2235a973c24f08114b96024800900554b8e0b9825b06fe068a970c3f90e7a4b7e338879e8873164c1fc873f0f3d083602684388417082c111820ca5bb177413b52db8bfe017422352d984b2068a96bc07d25ab207c3f1c9190fc54b4e021811901b14b4608f80daa59f09a440e82768e3f1cd43cf471b8e3e1e1438d52cd820a01f2965d2bb10dd4b263a386caa583010c08b80daa57309440cf48f3922223ca95ac7490d951f5e3eb890b0d954abe37a817f06b9221e443891710dd4aae443891710394aa60ca818f04754a562f2803f086110f62e685b908794a3e0958152a2731bd40bf851490f72084401c8f510052146385870f0f3d20be02584388fb71ccc2a647d38156035a3e7c4230ca602dc247474b8bb21f8c3f487d30fb6242447786c90b5a1882004c137026a08ea003c10500ee03a4004887b0f9e00cc20f802d01c2036c05580ad105e10f401980310baa17bc86c9141230246440fd81fd0c92459c8c586ff0e96001c43e9157051e44ba417d29b0bda46323e7c035006645c2003c701000e000c36692ab12121f3c3e9882f10a20aac1e1837290fb17e495c8621104f4ad4413487b806600bc826400981d6041494792c1255e44e42eb8033006200b406d80ad21a64a5486885f7255221ec43e87cf0fa623a4444861f0cbe002294ac41f252944e696092af006600b407080db03fa07ec05580ad005a4a4c21b845b259244e2963c5970d02130a89cd139258e0022964c5d7110e22243e787d311d2241c43e92a922ea45ec3a386ff0d894b1e89c849b22c64b16163913ca27344e4163915ea58744941639128886f107c21b52c1806600c401692af25824a5c86b52c1a55e00cc016841f01c2036c0fd80ab0ee217b421e4771a2ca0b1c89f476f8ede1e0c3b852af806a00cc01890cf005a038406d81fb01564a868ad82c7226900260048003254120b60b9837903351f7e3ef882ca52320ac441c8cd11054a3e0758035006600bc0169041083e4a3c948904ea51f4a3c2eb8033005e00d49579040a57f24a447b52bd922e221a95dc7cf10f54ae600380010bf209f295bc87b256b245c474489591fe2252959c917105d4ac69518888a55f00b495787cf0dfe4ac2957c033005e00d4820841f005a21ec95492aea56323a420f86210bee4abe21b845b20854ab60ba823a90ab1f7c42a52ab91d2241c36248a78fae229a954c00900024a9e2fb8444a54b1884475c7d311d51b1631085ad0d894a8e3e9887ca543190423f529f91162444452529d883e10ea94dc41f08794a5622d8436a51f00d4019802f005a4a3c820929520954a663d286929053246441452978bda4a5620f846708714a4e20f92918bde10f2447c7db111d4a3e82085ed20954a3648b8826a51717e4310528982224a1e46a87f791fe1fda942c17902fa00aa941c17b02ee00aa940c17102de00aa93fc0e9021d087610e82190e4e0ea43a988571252246a93ec3ef080d49ee05782e70579041e0638106a4f309c417782b4a4ef2a5c549851b151d49d6112822d041149ce93991f7093247f2939c49d094647d2693cb271a621474693527184a205cc0d1526fa4de47fc25291f4a4df127c24c91f8a4db1294905526b8e0e063459352698f161e0c0dc83baa4cf019c035823aa4cb0e0c0b981a0a4c7012c21e442b882e10aa930d26124c600bc0199020a4c749847e080391f4949860188037007a3e9a92fc24f0809) (ReplayFast.packedGroup 6 0x4f4429c53ef838a153a9f6c7531023204449253eb83661cb41d453e9844e08d40ce53e782e60d7a9f2c2a505c14f8e3d385610cc24d5e9ab859ca5e74bcc0ee53e1a79649f29efc7a924f94f760dd854ea7b719ac25a53d98c22115a9ebc7250a714f4642f8922a60b090c98253b18f4a4f449ce491b8e4e24ac33682a711ee4c2442b93b105c108763938753043a246c9ead30905c11a560e2873f0a9d1a3e34a87750d1d4f4e12093cea7a3234446a88e711ea4f329e7c7b324f94f363a987790d214f2e3fc8868a79349f416c883710cd4f1e3da927ca60b4e7498281dca78b1ed493e92e9a5d216729e1c0eb09694f0647a8692a77f06ac0ee53bd815a037a9ddc7330a9d4ee63b9927ca76f21ac48153b5819e197c16c53b3906a1fca9d8c21907514ebe2ce93ad91ae24029d5d323021d4ea644c87f0a74f19bc17153a5821e4e8e9918692a74304449cfc7f710194e4e4538874a7034ca43a9536d846a068a9abc75311ce23429a2d39d250e043a99fc877102d4a2612680cb2512167299ec05f00c208ea99cc22111c54c9e086869126471fec48153078bca4e4a97ac44b0a2d4bbe3928904a5d703ac08752df854a0ea296ec27526d91b162ec86c4868f09ac1a352c984de4c8a953c243260d497e1669356925b00c498d492b8f4a4c9a494c5df2591249e2f392b4923f0fbc9754107847e041a339c3fd0ce5247624f933e9233129499e4917806a4d12489c73125bd244613893808bfb0fd42fe440587de1012485c417267110b620b842c920b162c97748ff88324a9a47ec26925b9236621192f488130fbc20442e187ea0b82155c26d0555120e20d8482919b092c93f459d8b121672220c4190881111e20c8446869b0fcc1a6427f84d609fa13ec26b04f909ee135827a85c70fd417142dd87ea0b7223fc41b08fd0e961f883a485bf0fd416f427784d209da187c26f061d0c2e137830a91870fbc92f440387de100a200c3ef080121b601f842a8853105c2144431882e10c2275c41d09d5110e20c8442888b1064222444988321122273c41d09cd13be20e84ee89d3107427445398b1614e225ac58f09691ff643687fc826721b4099486b90da21aa427c86d109d211643688448ff721b43fd422191b20882407c8d9101d225e46c8896913b236444e485f91b2230a3fcc8d90ff1004642f8010904b217c41247ef90be1fba3f5c85f0fd5212e42f884a8fb323343ec48cb919a232a45dc8cd117522a646688a891eb23fc47e484191fe210241bc8ff106d1ab648986ac9163244c45848e7923e2472460c91f1181224e48f889290b3247c42c4835923e20d2470c92911c11f7649487dc917f24a445f48ad925222b244cc9291131215e494885691cb23d448548c991ea232245cc8f51171214e47a8852918f2444463488b9222222a3f6c9110fd922de48c88b69037245c40d47cd922e1f32450c91711411e06496878091c724ac3c048e1924e1e02356c9050d5916ce47185b291bf23842d948dd91be16ca40dc8dd0b65206647385b2902f23942d9422190320882409c81704411ff640d82208fbb204c11041338ffa04ca008c7dd00211f663ec80108fab1f5400847d18fa200423e6c7cd00214e16026929a87470fc41d143a787e20e9a1d4c3f1075114de2c585368a0f163428344b38b1e12ca25bc58f096d11f620d847c8903106c240447b883611ea276c41d09d94dee1fc93848877107c21d47db8b261f6a9b0c3f726c14dce2c89372a4c7107c931536f84e64dea9b1c3f926c54afe212936e87170e2c95f539d849a4c92973c7b525cd4c36211930ca61f108c98753178d7e4c5a976c42325d94a5620b9294a5ef108c97b52db88324b6a21ec04b0879083620f820c905f107c41742f387fa0bca261c59709850ad613982b4857309cc15c42b784e60ada2a4c5930a9110d620f84348927108c249448d88461232245c42309150d6e1fd835a86bf0fec1af436187f60d8227ac42509e90efe1fc83be87730fe41dc43b787f20eda146c27105190aee13982baa4f302bc93c527b84e649ea27ec42509f913de21284f688af108422b45198b2a146228bc5950a2d14562ca851486b30fec1ac435d87f60d7218dc27506350af613982bc88b3108422c445588421152228c42108a1114e2108452891f108c24744918846124227dc42509f514462ca85108a271654289441587ee10522d1c5910b4515462c985508a9b164c2a6454b8b26152a2a7c5930a9d4e2e210938aa70f0e1c9c3536b884a4daa9a8c27326a144e62ca9138a55f0fec957529780964a5a9cdc04d2525205640a8220a73300fc217539782a64e5699b842e909b244c42653938d9210bc43b890ca7231a6c48646078c1e181c38b538f84ba068a9c6c06300de11ba9c5c06f0c2211629c4c2750e6a1cbc18d40fd81fa03e4015442f882e10ba9c3c3fb0dd605cc1ae44f9884a13e2408c86d10214e1639a83b88ce70abc1dc443b808e10ea338c6730ce2174a9c1c3fb02e60d629c0c2e5056d42de24b84a5216d4dfe3c2878d0ecd4df620b803f02a24cdc21744f98d7e051427c537b8846194c2e9537980921f4a9bbc59104ba1eec2d143bb87f20eea9bac223045a066a9b9c25d0b4520c642f8830a6e34da4128822d040d4dbe09d84faa6db0c6c01582ad03820ef29b5c5930b2a)) (q (ReplayFast.packedGroup 6 0x37fc6f98d8f0312140459a409f8f3208dc28b956d1c421064764809f1dc60b046ca4ec988324d7c6ce8ec91dc614040608a8eaad322a44114ec787f20fec18d95691d8e106c0508e212ad63b8cab6cec3058239d2ab5cd9505823672710ce1905823882771c05907f20fec18d8ee31cb2397c13681290f9a06243f0807e9dc701641fc83fb063609a4ab592bb0f9a111c095812909fe4d7c771556b8fc2032c03e4ec79d8e0b0473d55699c1237446f98de31bf2363c6eb8ddf083209bc0948059014a23f43ec8822aacf0fec1fe95658c2201bc1465563807a061ca9755618b7e0074146555f8136007406c555d808217a4aadd41508615566412827683b751c40ed5557831a01faaaac5ed2709554e25c87ceaaa314046ab554f8bee110275ac53b25d93a7e03284569cab029432484809bb739546ed8e9f05863ad2aa6c20107d5552e2f7954988d210eaaa3c6ff0d9133360e48cccaa8b17bc9314bcd979a0da45624ddb9caa54cc6ed554388ce10d2aa0c6b30db954fe2f68434aa7b0fe41fd953b828a1afc18d4ccd8e860faa613cccd06d2309aa9cc3fd07ee54de34e8302aa6b2ba41538ac4aa670fe41fe953181560ad2a97c15110f623f2a96c5f700b2111aa95c5ef087554a604c81a2aa4f00f4a92c1512a4721ec13b55218bee4d32a8fc3fd07ee0c0aa8ec60508ad546e355813109d55466090809aaa2f23944104ddb9d6a0b3c6ed446b88d617b421d55158d664afaa89c66d0d2154463d993f584964fd2874c041007a43a235cc6bd0d71543e064823f03b9543612e81750b46542e3c28516a9371854a4d846ea89703c4a25550982ea0672a83c0330bce541603f9503a5aa09daa80c057006a01fc98a842aa9ff071439f854c81eb1f0438c40f381e603d401541a9a7961022061c0c303520772a7ec1ab0e4e0e9aa7dc7a70aae1672a7cc2570b4553de126946ea9eb1b8c0b6834ca85b0f54153942ca9e7209440c54f18bd210ba9f6c3cd27d935ee290851d1af553be941802b06260d72a76c66b0d214b96055827325c953ae370834ca6334c646c286611a5d53a6a7492070e064972a74c6ff0e0e4822a73c51f1aa52c4e58990b1a16233d2a72c65d0ead538e0bf8518a9c31c949ab4cf7a9c233dc2908b0ea9c3146c28e8b16a4a706d4101522fa132247491784a524a5537e2908d26a9bb050c09f823a977f15842b18555177d536e32f8b569573536c2b085651571536e5948563158153662349488a9af15842b18bb6a9ab06e41ee8202a8531ea4392855b2851534e1fc81b9047553460dc83bca99f0954a66c38926c1532e14082f2a78f093c43093c6a9930f0c9f5c2a727d5531e0f88008a98b0ea4a5f927ca987093c15383c30e5a06cc9e394c1875252fe42c8862a923524421848338cda0f0c15382d7106620dc984886705c2084c9e7535587c24d52a5ec24f278d52ee39681b310ae0ea2a5cc1b926c552de11f87a5019251aaa2ec8e128b94bce11f87f9101e4bcaa18d431250f4a1c086546d8f620934a36481390260432a5ac04301ad4e869d081d6a967015c13f54b18ca20aeaa57c243286152b63928752a957011404d53ab81d24eac49554a982fe145aa53c1750a2d213e427878097f703ac0748bfa843b0a9c10e53578f4e4d5aa4bc2a7265a525c1d454a5854e4cb2a51c1b9040d52860e1854ea93f1e9411f865d293b031c99347fd8ffa227aa4dc073021d526640881dca92f216441e53ed83561c9c9f681dca76319749d8543f896e12d42fb943f090106be0d783a6a92b1fbc43c54938ef21d4aa48c621291f23ac438548d88e2130aa45c045267a00aaa44c047086d521e1e79474a90b183422b548390160772a40c173033d51fe0dd857504114fbe15c82b50ca64fbaa3ed381125551ee9d484b4a8f31cc415d48c191822342a3bc85f0a7151d693e947383ba51c64078868a8df03ac0865413a82610baa36c66b01d64c9aa35c65b286d51a646b859ca8cf1a9c3485465836a06dc015546383760822a30c6b326c9517e11d835105e5204e3fb88129137230444d545d91ee1a42a2dc395266151163e485a2a6ab06e49aa47fb8cda03a444f88990ff6211447b9444a8b319b407488cf11aa4c243fb88f5288b4cb4a22810ca8af1e143c6876ca8ab1ea41e89424a8a71ea41e393f4a8a3226425a544f8dda1e7aa26c473289719bc25a46b98d721e7aa24c66f05c1511e12a9352a88b0b2434854438c425106475881ea87f223c40b543d8e7a0ef2a1dc7330ae61db2a1cc3d5212550de074866d264d50d60d583c503b94f7e1e993dea7534ea4086543381d20432a18c5650f4e1672a17c2a5265950b60d5872707514ab62ca92aca8571ea4a14d27d0ea6509e4738862a84b092c06593f4a84705740ab802aa8430a9c1d453c5849e4f12a0fc24f07824f12a0ec66d27e5506e0639410a833012c21b53f38f664fcaa0bc21927e9505613b9413904a21e2a08c0e9054e0434a07d32d281b4c243f8540b846a066aa04c72d08e614e2a03c0f1096d501611f80c701d219b43d294038cba4c9aa00d32302194ffe2b29304a7fb1cfc2a853058486031c9ce930511aa08643fb810ca7f716142a753c38cd64f0a9fcc0e927e94fde02480d8a7eb49f49e5810ca7e74f4c9f8d3b70d214f4632d87a50ace06b439284730ea6) (q (ReplayFast.packedGroup 6 0x15c0c38078a56b1a8c95a4dc19b72171c1918d9d1bda3c2cab08dc0aacf55644874ac386ce0dac561556187f20ff4a8b55218d3a18f2a83c05700fd51ee38086c88c3b3bac30e4dcd802e008c493c11f01b118766f6861d11fa00f471795330646373230ecded07fa0fdc40f88eb0c3a36a4a3d8685124d51ee04f94158bf2187a493c1170605187679e809f0bf201cc40f88eb104223946f689270c3a1a14a09c11f2a3d249e30a809f04f2249c7a183210545249ea9e8f2d0e021a8c779831d124e3c2a99fc53109013e76011831a9edf01f49ac861e9ec71c1c3104f5d8bee187a7abc6b326bd376e0c69506813f376c149809e983b30741b48c969e9f171c15e4f23825204ac72f953d1d013b9e98a842e9dc300d4217931500f93b361fc83fb07fa3b0e15b95610569195e3f48d9e813f027c32b8e759cea17742ed8e6e9ceb3cdc2f48e8c8caf027c32b8dda9c7f0afc7664dcd9d7e0afc7854dc1857e3afa6dcc3f907f636ce09c831a9b5b544c35385fc9b3f016403f4687807a061ca8246578d0e559c32b8f231e6e39bc2fb82911b5200cc13b881f11d61884380828f1de5195e34395670cae37047618dc11b3e3a4c0208dad1b8e0a5478182770e02207c47595209b5b01047ab842e9b3f37043528d9d052236542fb826f082e36e473d8ed71cb2190ca3d88168caf1a1c32b8d9d1d19195e20b95671b3e39d47708f5d04d20104a9e8f4f0d4609dc40e8823104221dc472891712161b2c6d686571035367e6cf8db31b3a3a4a6d9d53d0bee105c1fc83fb07fa367474086a31b660a342df85c10636008c09c82bd1c32396401f826d0c864cfc2174db3882e0fe41fd83fd00a2007400f8063063636542e38917057a21bc72c826d2ae53676020941304ed1a1eab383f907f636cc71f8d9f1b3a007c031831b0d6a3d0c7b18dcd1d323e8401a868704ed36766cf8d9d1dcd3d2602c818700fd3676ab38f491b3a3bac73a4f499d263bae020941311f936761fc83fb07fa0a342e0831b027204942df8d9d1d323864190937d1cc6061c7a44d9d808223f43438d9c9b3f559c76d8ee11cbe3bac02088fd0d0e0a446cf4ee79e8639bc79e8edb059a0c947854e3f9d1a3e747cb8ee7064a0b3478a4db39b663cdc6e0ce8d1f2e0a446e080411c7e3dbc24b94150859545e05582bc9c7f3b5c1618ecc9b6738fcabe8db30522371a6d9d5812a2e0a446d955179dae0a44a8b558188e256026d6d56707f60ff42f985f7051a018c6d655818f260fe43ce83fb07fa36742df8655051a007415a4d9d87f20ff416182b705223672abece3f1e930a446ca4e3faace38fc7918ec39cea3d740208ec31e92125c218957790f255be41288fc9d87559c76b82c31d8538fe71f8e6f1d2636e4ab78e7a9b7300d42fb8059092e10c4437887910e24aec3f58db8aadf00d42fb8059083209bc76b8e590c8651ec47788170c421a843558e812ade10c4437887925761fac223851f00fd55be1fd83fd094212947438dd70a7602b427d8491003e55a62df828ca8f700d47c0c877085d1a1e01a882310ee10b425284970d0d38fe2fb8059006638fc47e4f57806617dc02c83fd07ee21e443887eb11d601f430f81050d0a0c0a343c5f700b22074411881f25761fa447588ff00fe01f430f824501d61a1ca3d4ed787f20ff475cc653016e0af271fc81d1046207c95d87e91b7323ac223807f0a3e188204fcddb2ace0fe41fd83fd013e16d42ea85b70b7217b42f7828d00a2007400f8063057a55bc6dc8e991f420b0c76b4db987f20fec18d83fd057a36e472f8eb905863baa6dcc3f907f60c6c11b879904de1a9428b935f1eae36e437f83f907fa0af42fb8e3f0c423964ab988e89eaf1a947ab8e8d1f0200cc280813104ee55a427555738bee106495d881b11fe192432184b1091e3dd2ab7cdc71b2a545e1618d9ca883510430f54df8c86206a71fc5f70c4223c471ac8251c5300cc47e4db99eae39d47708f6300661a944b0c6ff0d92545c47e409f9bb6027c4b087992ace08dc28b83fb07fa4a6c0098017008e0a346d685c126be36e42808d169bff55ec69194df163d258604f8ddb12c255ba575cb27159355dc61c4961a70a01cc21a84672ae6559c56489612a7a2bac0c48e2903121e2c3cc8f571cea37fc35a87151ec61bfc5934e29aa7a0164280807f1f023a043f1881f11f92bae71f85011c6925864b08ac9806600c470c4961aace10d423380732ae655f428084ff12c22c740c6828f1c51258602c841907f20ff40c48aeb1592258403f87e3103e560477381290fa20a9c04e82b51d99560676388fd1d323a04359935f2aff005c94d557d9eae38d473a8ee1006237ce0c48df2aaf713fc693851b0a3e2c8aabcc5bf091d55de1b28369194955d61468013253555ce11b82292ae34e140ce556f813e1e646ed9567046e145c68b409f813e376aab6d391125937462ec8dd0aad7111c2d684eaaa5f229c44054438bba510c47e4ee3a5aa01fa764c51f0a422a7254fca9f143e14745534ec78bb21bfc9ae4e218b1e03c41104a0f941e0d9c5084dff87f20fec0c48df31dc20c6c092952e9be704a4a974dd18d4a551a04fd567046e0fe411483fb0f320ff494d84350026005400b802d009a011c025828d0b7e17042f9862d057a3b1c24784c90a2e06749af809f1ba2) (ReplayFast.packedGroup 6 0x286674885950b222d0c2cb8b2d06c656bc5a2866b0f621a4c48089030ff221ac9738aff08160bec78c8a19059653daad7c2fd05fe0be457f8a19159e1ed4127840901d621a443087f9261250cc1609448a1631be42c885950a4242c2701d5ab1c0556b609d84fcab5716542c995a4ab531acc9b555a7840615f2ad2c13b09ed37de21293169bbb37dc9c58ddcab47019422954758f7615e4a7c54178ace032411f87a507a6505ca3a55a1976e155c5d7559f8e7e07141de559d87a60f34574559b8b4a10ba9ecc06f27b156661ef9362ab2f1efc38e471f8f721c7aacac38306bd564e2148ec9a91e187a54fcec9153d551e2ec9546ab230e7415d558f80ba09f299fc0a1093a4cfaac6c2c11fd5562e3028454ab130eac9a8558789c2154c2a48531093a3462abecb1d2adf148468d552f8dfe186a2d9c653092110ce0258047009a17bc21985ed0b6538be717830ea63715ec0dd858492c315ec2c288ff837615422d9c5b7005a0054abe85b311fe2584819902111fa207494682c3204a0ae416d82e52046404e2fc805704f925862ea9013224643643518960a02716dc16790db202643447c08fb521a5404e3518cd5093e434c248848f0a5e12c4ab18881114e1404273447f8142190423f48ff9f923f041678fa48b6716dc2ea85b5005a0054009812b11fe1a8c98d85b31fbe3e9c80988a1120e54ba809c4ed0a5e12447ec8fb5893e33522d9c6a30256107413490131f7a55bc27584ed09fe14bc22b84911f6a3edc2fb86410a6216cc7dc88e510061b2c94787430392160a809d0132adf55bc4555013859e1a8c09584eb09fe115c2809012a637175498d55638bee0164222531b8d464c6c4869546a63704ac98d552f8d46551a98dc69b1259460e39a876891ff175401688ff23063efa8f6c5f70c41460e095904f04ee208c34d931a9be7133422a48ff825623fc8c8901f2ac648246f991ed23220c7416592269be700b46f948ff91fe45ee1678fe091ff0054167812b0b6e335424f91830922123c7c0852f096245ec280805911fe54bc274447f893e11faac2c65b19dd55f62da802d002655f4ac1d11f21ae0b3c818557daafa115c27f95872b0a4074ac1925cab0f430c7dd95838312560aac2d58503120b3c7ee5585ab060b3c8c7558382561a8c27588ab2b03201c0a8557daafa42a48bb82cf249555f628084e119d2144c0ba8b0d0312558680e8fdd2a9b0b3c7dd553d894a10c2a91c78d0f0a538e36d8768a8a71bd4a714f818b6e16d425c8455003a123a6f4c03900663eca48ac915065e37a27a1c6b31de714ec95f4edb8bd2010413b4ccd80b622a47858ccc9d0f179c3528277061a38be423881c999b187476d8e2f02523bcc7438ccd06563d0a666c03d0bce3332779c6a51e860cac743ce2f013e08dc11483fb1d0e3bca785c3ed00b53a1e19f819f03162b82666cccd04ed3a0624b8e0e8fbb4f7c3ee88609cbf0904a3a4d9d823e0372666c3f907ee208c410869b11ca054c66686ca9b1717a47754c23aa46054a60cc1310d5613b2454c05b11520fb47854915859a383a454c05b07da22a21b7c33f06dd22a61668f3c9093062403f43ed8bd23672092c86b1229016e6eb805b024a39a21d0c7af08110496a998e59058e3a4a02dc61d1cde0494731805b1cbd04be250890a80b7375c1fc83f706520cac70c8e99025200fc352812f121a1a6c0a981c900b60faa097c5e507f20fdc365874307d6080474389291d25028e25c80ad0a76123202dce990d4a179401f81290782105c6eb8d8b013e1e4c3c583ed0e861b2ca998907121a243c72c88470d360c34187815302a205a41d0823d00b61f7440481dd0aa61d9a02dc26b0146016c008412d8b6e171c36e4125aafa397c04f833f1bae0fe41fd83f7109238640968183184630641b58c43024a0cbc36b8e69078e3112092ce5f013e0cfc02483631d320ccc35286c903f6241c0b28847024a0c32096c09f067e375c6c588a9025e04b408f83ed07f60ff41fb8bcf1846292c074824b102522a670c8dd7023e027c19f83f907f60ff41fb88a91d321a941868847120e1b2c5e78a4b184630640748e7b8496514a454c3f907f60fdc6118ae118320cbc0af8e69078a2da2424ce5f013e0cfc1b18dd7029204a401f88491d02047c0c581510ffe200c4238875061a10c43508e930942125c7438e7b0a7613ec79682010661212601f8129013e0cfc355830d1f02212230ec3f907f618746eb88a91d321ad418d8f23802e008c96848a98c3a3a4c30e953d1d021a8cac08dd71cde22a46dc8e1907f20fec18d8017024a008c79186cb0e860fdc95a89292a993c8e01f890d0d36054c0e480de91533a4c2e395611cb222a479195829153171cab08e591152560e70c8323058e39a2454c5c72a7a3a0435188a9121a1b2c3a1958291531a8c454558387f20fdc3a487472a9b39a4aa68e86a52b118431e48a9915221dc27692950a5e125c9768e7aab031874737957d8bc23a4a30ec61d0bd2178c79e461d9b3a1872ab9c01d01b5557e0e480dc9e6f010caaf4f2d802e008c06c4dc18046005c06d4da986d20dac611461d9b821874a9e8f371bda3cb4717803d2a7236a413b86a302562074411882111421a6c47284eb02a2147c3644da9820a00f404f8f4306423bcc13b88230fd255cc08b8da8aae7)))) (q (q (ReplayFast.packedGroup 6 0x16542c98f9b0e0a1bec3838f091f164cfc2e08587084a4c5c21f8eef04de206c23c8eb70c8a42c414a8d9f1b9d191614a846e88f310fc2c8859325b62e9c28d851f08f22d2467d819908dd161e6c6928d041216542c3859729ce3d94135881b0c9219143238781108a114498f846300a2373c30f807d265a09f27c5c5910b2a164c6a8cf8b0a62356c28d8d50a9cf16542cb8eb727163d927cdcf9b1ef656ac2c98f8b0a62357a99fc5950b2656b27cfc5950b2616bc350933f2b5a3e2a7cdc03b0bb616442c98f0110ea23946af8d650aae1b327c2ce7f1f093e3e082868509b53e167b68f93093e3e5410487890f2e1c5437f8d1e9e7716542cb85f90bee3ac49c58f549cff082479d939b1cfe3a2c774c2cf1f2539fe73f87911f0a176cac395a91dd23e227c2cf411ee70b3c7394e7f9cfe3de27adc2e505193cee71e8e472b52390c3c895869e3323ac30d4ee9894e00ec218886f257a3ba273fc2cf1cfd3ba6320933f059e3a12725c5930b2e4c3a706d2bb114213ac27485ad08e611026b8ce0d0b2216546b88d569c1b16442ca87e49b8b55142c8822b0466164c9cd95a699571d942bd4ba780ba17fc222420999562e9cad48f85041216442ca8e0d1aa614047ad8ee91c9606242318dc49dd31e5c3c48e0d0b22165410494e71aca1c741968ba69c1b08242c885950b2614746a88e0d1ab2155c2bd8f8e9c1b082428e85950a42355c36b8ba6995708242c88595183333a428e8cec974f30645d38c190b26165c7748e0d261e3dcc7cd849b19563e3a774d5b71ee6127c7cd4ecf823e135a6b8c51d1ac934ee6a1851f1a751f5645387d4983308240c1859529f6345a577c4d705fe13523f2c52129cd08267678f731f3619043f28f3b092e08247c78d711f0a14c478c8aef1f3e1a8c276800f000a1204443890a95df35c47c282091f1e3b3c7b985310fca3cec7cd8f1918323ba457783271c953c6624b8641114a229c44588750902000c4854aef8fca3cec6b88f851d9e3dcc7cd8497007e04ac5774d719f363b3c7b987e51e76125c2ca8593084a4c5c77495ab1c9600fc0948aefab02242a271c5b7057508267cd8ecf1ee61f9479d849704121e443c485910b2615ec2be81c915de38340fe82011c961da401f95a9121634647c2887909c6201c0a64aef8b2616442be857b0aa63e6c3f28f3b1d9e3dcc24b82d11e320f9c68d93c519391f962c885930fca15ec2be8d7115dd32ae3c887890b22164c2bd857d04021da23f2ccab1f0a1f947cf8f9b1d9e3dcc3c887890b263e3c3b385310e8e3582577ccab1f0a2bbc10482390456067428095c51eb532aead58aef04721654115859309ee4dac00b85b9253a11a40ce47e58fca17bc5778209047208ac2808f5b2b8a06740268caaab8b16542cb95c48faf1f5c43a55c580ca117c22955c3893210c2ac0d58110f13b3e2c985971d9e4c3c7064ecfab7e3b3c1648f9aab8307fc2be55bf8b26165c05b8653092556f63b2857eab7716442c9857c9957116c94e4aef95de32ac58e55b987d21da2655c5910b2615ec2be8f9b0f221e246558f3b2b6e3dcc24f8e0d040255143b455b78b26165c246848b2b6700542db929a995732ac24b8f72aaf712dc3ba859ca9f71e242c887970e2a55ea577caef1f1e164cad994faab6b239c3a75427a84e1d3aad9c557166d2bbe5778b3eaae316542c98df69e03128c2184aef9e022bba97fc15127221b2a780c7910f121db4195876695df3e3c3c887890f2e164c577871725fe1dac1f494fb1e022d2c2ac8abe9e033c0457787031f3d53ee2c88b38a7830d741af83150512174a97fcf8f0b224bfc2c98b3695df3e3c57785910b262cdc59c855915752bbe7c787910f1208ac11994fb1e321054103832707761db42c993c116022bbc1e38b4ca9f7164c1f48b372783164497fcb390aae2cfa748c0f1289135c63c8878903fe4e6c3b447ed8b6e4e12104c209047216541158b350fda3ceca6c81a28fdb1fb47b985951956345a3f6c5930b2a35442cb87ed1a75352e9e0859c9a534cdc0a64b9f8a4a286645b88708413082417f85910b2a164c2cb8a191a9235bc69184731ee6122c2468cab0b6e005494d8f3a943328642ca85971a75286650c85951a2e165c2c884d7173e11a45d3cf3b19563dcc24b8f9a973f08e4115819d174e3e3c2aa8b9e974f2e9c79d8cab1ee612647068d2583fa0372655c5930b2e4c3c70684a51f352e9e2c98597173e4e1423985b709163dca104c5910b2e136c1048b9f8b2a164c6a84209943208e42c885950456164c2cb82091a92348c2398f732ae21352104ca1904721644115859709aa0254104819c8fcb56a47c24209943234943d885950b26165c104930f1ee61f943f6c4731a2d1f9605d81490b2a165c68685551f1e07f45d381ad254d082650c85910b2e135404a8dc51a4a1ec408283630b2a38341048d0d0aaa247c1ca8caa84131ec42ca822b046619ac34989011206235c43587e50b3a53ec2a985550ab234a47488b9f07ce08223f2c7b10cd61a4c480889d005e084c12192ff096a016423980a100f603443f687e49a4b08e42c885950456164c2cb8d4b1a4a35c42398f7309aa136cab8d30f0916025470685b71f361294ab88f3aab631ecc335824b2b5f2d0c20453c1a75a1a4a748c59525ce32ca5a1d3c110cd) (q (ReplayFast.packedGroup 6 0x28762908a1cabbf015cae355dd8bf2404c413861eabb72cec2908d62a89b513458655d9892e10b2aebc82b11064b6aaeac4971fb1574e24f84b4ab5b0054ad655d18f0e1e5436c86330e2d573e0188fd6ab9b080406e55cba6b201f2ae4c28106bd45f61409550a2d745f48b6849b22d545f624b84a122f9571e01a95c688cb1194032958aab8f01f4ae2d3150859570e43b9504a11f423c24b908ca08b41148b5849f2081411625284972089570624c9092ab7b02ac06d55ad803a026aad5d24124ae126486255a7806a015c8098e2700f9568e1298202ab4312ec97b559580ca1152764cec908610bc617882b6828f06d40a34f018f523c02a48c5db292153862ab94e09b5b19b46d654e58f4a539248dc3cb12354fe612593f8a8f71784a3d4f8b849a3e2a777c5591ddd564601d95c2ab0f176c9cc471f87f21c7a710c3f51c4151362908cf0a81303c4a2641b383665022abfc24b28654ffe1ea93feaa4b17a4a92531f82f64c7aaadc3cf27a555460b995949bd301046f454fd879a53f2a67c3e3299d4f7e12093dea8ff095ca3f552984ba4c02339c73d0ce5246620b8918922f105c48b48c38f6a230a1c5c7bd071554960208430aa3706e41df55058bb610b2a7dc5e5085d539e29d8490a9531bd4a5454df8c02180c3cf54878dc20d2a08ec023002e04740fb80d8a8f7125c214547783761532a22c06d08a551061168225040950d63048454a67f1e743ca859502fa145c99cc06904754c7e143835e896703ac25953178252308a952c31f063a081a90bc59701ee08ea906c2710842184497c520b849e091c5a850b1a162128424b9216a163483424d920a9f3f30440748aa69f37194c05b857709213e3e33c85d29f1703a4943939c9f0b090c3da9486923f1ed448f4f7b8cba1e9434844b781d619ac25b4f6584c651127a9c6b50db93d2605a854309213cee05582ba9e3f1e1c3c787669e331edc38a4f098aaa4e72780c55b0e4a52b4a148923041e51da77cc25508293bbe0d6824303b93bae12094349dab0d9c1b28b509d6f13dc2dc957e88eb4aec40d84752ac53abe2ab8b289d5b1404a8d4eab86fe067a754c12b2a4d308e01e8c229d4707ec9bc4e7fab422ec272ec0ab1caf0b9415a4e518a0233a271ec001085d37de44188229bbb00c47a44db183122c326cdc81b259d3636a2082769ae3118c6fb4d5f807a09da6a8c84704de206c187863f2b210a566a885f70bf20a54a7386ff0f2e18543c487151b1a0e3c59e4d518f2e18543c482950e2a35c214ac5f70bf20a54ad48e3c90031f8c4004645807a054214acd5f1b1a17dc2fc85a5065a19146a8803d025654940c48d9b2b8a0a547554d5f9abe169477586449b1b17e42fb8e571c7a38e430a8e510c8a124c1808ddd00921c1c3cb87890e3a16942d685910b263bac6af8e4b1b1a3974a738db1120e243c450882504ee001427685311e7639b60fe857c9cbb08e411585ef253a35c4a948b3c9caf18547288e53ab56124a728c239045605240cf85f70bf238e40c587970c2a1e2438e8707167938f62ca85971d5e4e2c7a94db18b4a16b4a3d4d9b8b2a165c6d8938b1b3538e62ca85971df24e2c7514ddd8b2a165c6ee4e27a51a1f82711c0570c42209c13e46458b2a165c3224e1d81560ae26fbc5950b2e568a6eac7eb1109186e01980572a09124e72883011baa389c70e82691c46124c7298df7041235442ee841b11ba23ac1808dd5023e082470e85dd1aa216442cb84db0dfe1a1430d44939c3a0c046ea8209092638e42ee85930b2e010447e882310ee10c424b930f1c79124e2ee85b70bde124c7198e3d0082390e24b955a8927164c2cb80ad0925388e32086431c7a56fc7114e39a4c638ca713ce4b1c79387e08f84da9bef16542c986a30d4a390c6fb8e269b9f387c21447ef84da175ca6f43019b9e1fbc18095bf0592397270fd48f2699373e3f78e969b8b21bc21747ef860256fc3f748f386060a3c17947ef859e0b0476a44799e3221c2180c47906021fbc4798f1f05963a5a693c1ff0b22164cade47ef85a20b3c18084790b22164c3f748f38b22164cae047efab8239b2331c12109ad19162fc85f71cae4e2c73c430188f238f41808e33007608242ed8499086221cc47988790fde02842c885930b2e15f42bd81c90e86394406886411f1e198a180c55319560c0424f8e50860308e4115830108d206743224cab8b22164c6558dc48c8b08243c485910b2a1e5c72987150dfe349a180c5910b2e135426b8cdb1ca20c0464482d1278913963e684e5103511e605d822b046639fc23c8e47040a19126a8c5950b2e17e42fb8e1f271638e2322ce5304121e242c887970e2a1bfc3228d650ab22ed223cce7f1f0a11e46e78d51093a1e243cb87151a3d35467c28e7f08f2373cad585910b2a164c6a886ff0411373e1048f7b1d521bfc6e74ea98f121e5c38a4dcfab563da4678859508b655447a64d8d8b2a165c2fc85f71d5a4e2c7a647fd8ffa12d26afc5950b2e17e42fb8ea927163c9a323d2a5121111e67c28e7f04121e243cb871508f23cac7a386ff0c8a14c4ad58f308c8b164c6af45878a6a14cc99c44798f2e39fc3c487151f0a082423c86ff1f3511e610484790bf217dca734479841200ec2ed8f0110de4af47bd8f9f10e223ac43c87eb2576105c3cb87890e2a) (ReplayFast.packedGroup 6 0x197c6958c691a222fcca6482a71083216c4208e90920723dc481885710d62d24123836b2d913baeb258327297120ceb6782fb106659925e3d6972d1520ce17b82ff0f1e1e1c3b494e30eda5b3c2be96c30aa60bec3ca8833178e21a45da880f1dd6033c68f483385f65b3c5b582f705fe1e3c3c3876929c61db42be96c30aa619943d795db10661a4cb6087070cbe247c68d48339202240c46b886b0b3a4f3caad8832ada342441679164a39f424c8e782c122cd033632f80ccad871b4c3ce878f0f361e1c3ca959f2d860714acc82732cee19341908f8f003a1a0cb3994df05455b3e2688ed4ad9b0f246294ab186d62ac2b4ac019004a037a76aced52d4557de1538e909dab0bfc17b87870f2a098426696532d1a15ccafb8ed52c265956586969519e158ee3c787872ca93b563ca86092c765a3a624cb6b178e1ebc93e4ae39daa31241b58ae2abef1e743cd95f6ad97091c1208ab6abbf17a4aef56c98f66102256ec36706d62b72b63c3cf08014eb69d6868e988f311c1b28b4ead4b04e40b2565187be5944b5282751f1d5a961ef83192ca15136b52944d1605599665d8d57acca2bf2419c3c316ed0b7e0c490f085a7355c28e8b3c819b30446c18bc319021ecc34682a710660b7c16980cd2d8b17e4a21564d8dae1c6259ad3b7279d1f963f28b3516712d265688b4929922bc29e0c3772c9a4f02b28d37b2ca24d8ab61c3772cdd2f1e5b58bc706c65b0cb379367297a4f3c6c156c3957e31241e794bcad831ecc3484bc7880210243d98bc6ad7f14845844bc7879e2f1ab5ec421083e11ba5b5d697048e090455e4abf96d60d9455f4eeb9dd631e2b5dc4ad11262342624ced51891306e579836518355ae65e18eeb19015adeb5b83c707a62deab5bcbcb078a321a627cb5906ca313ab53c7952d4d48ce2b0859ca45f08b411a80b925010e9e32584bb0915085e10b83a6a133159c53d491da13248bc48e84a7094648cab5ac05d04fd5ace25a84712d5d5ac611285a2ad5f15d49ee56ad81d603a45fc56abac6a2c4ab54c5670aba3582b4cc8e70e9904269cf8108acdb051427d56098ae61d9a9b4c1732d31298e0af9368949f0c44b3683ba94930174b044a1f8086026a507ca1f141e0dac1b48a48943f298c50f8365149d5a9e25f94a6ad4b060cb51d44d19d9303628e8c0c9817148428f8c0a953f060c54f56a1844a0d7ab14c78f0f2a58a2558cab506ce2ac256bcae906ce2b5ab4fc5c50b961a0a6bbc13b02c92d166bb969f168a2d3ab4fc5210a3e35ca5a2c51b16895a7624c910e989b1eb43d78cc695cb2b941b38b04984f3134613569b8bc61a1ab4cc06b2ce55a5e127824304922ad2a77d31f29dd5a5628f8ce8ad2715646755691a9522c4ab24c5eb2c915a3e3048450ad1b09842d156838b6a5a0a67bc36b19cd2c4e67b8b12ac6b58e4b1a568b960608f45c256898f5e5a1e3d98d04a6934d24304846e97cb146c5f256858f3a1e3c3cd878729be5924b41c5b70d055a063d48d86acff173c9af567d8ace157c69545c98bc2571a2e1c5c30b9159ce3ce878f0f361e1cb39567b8152029c11d567987d60cc2b3bc64d057159d6059823aace7182c146567184a2057c1c79371040e023404381b5036e00ac13a8330966b146c59a566f86225664b36c22d06b959ae009801d01bd59a602480df2ccf008c0b256658a4232dab31c27304ea26dcaf1899cacc3007422a565f82ce0d82b2ec64d056d596e0308180acb3008422a5657871e0682b2ac57907d21db2b29c5c10b8e1a0ab25c1b92c9559460e082b88b931724341564b8f1e0f74a68964b0405593e0dc83dd06220eeab26c27104ea0d6ab25c64d1c3956e63c787872b715926300863c9f1f19f47c7564786320eeaae0d21b2b824842b22c3910da203d2b21d4a72b2a54a2b1fc377050258fab20c04902c958fe18a835aac7b1e1c3ca83910da21c5ab1dc5150a2205f422a5639884a108428856378c761c72b1ad2850a2d58ce0678eeaac63040c11d562f84862892b09c5172c261442b16c0af057106ce0d9962b91365022b14c551045a146240ac85910290e9639383a4ac4f158c0ef55d187225742b12c57727b9588e1d582b6902319842b381df10221d5ab10c7f910b9587e18892aeac3b05fc1b0561b87021c5ab0cc0592a5a585e6ea807cac2b575cac7484f87e61b8c42794f4989b0dac1b28c4ca42f094c90b561382f213ea974c0cf0ac64ba2a43c169290d1f463f187d0a77f0c14a4352e984860f249df48c38f6a4ba446155038ae6153a1a6c84d069901e6a818078ac2317dca21560f8a3a3552ae5c0592b963d72b06c009030149be937908920fa125c840560ba03a405424f8fbaac1317fc2245607892e242ab02c04100724282b01c17f06bd580600f809aabff00cc01c8fbcabfb0f843b6558f8bfe563aafdd2552182126491e55f984820f4c20255f7a9ba13eaa4cc1ad293252b2afad00703124412717c6a51c5d07861d5833683bf077c10781e0a9c71e3c3c394e2abe704a449655f1800210c26bbcd8316aa14746bb55ef961232241b58cdeabdb0eac1f54c2f992a30bc1b28b14abd735a465c8367188146068b8904d09324602af4cd1d0cba3482af3c65d194d5796aed8d68abc707141df516ba2d646048b884952315578698a808299ff2c54682852119fd))) (q (ReplayFast.packedGroup 6 0x230e12788c2ae971b3c36a8f8eae930fec375879e8b6702dc2d9574380de5d0aba3c3e90edd5d1600c802501b5499e933828cae87184422a54b1875e52c2ba0d11b221e125488b46bb8d761adc3cf573f8d621abc3cf573d847e0f5406381dcae77092cb9cc3d124f9527611f949cae6f056c0b180fcae6b092c1e1927ca74f03c49d357338dce1b942e957318ef21d3ab97c57526e55cb63e1838d2e4d06a612581a8870f05cc12e86eb270e0e1c0cf832701e94e9612580eb0f6619ac9d2572b870e4f9ab94c553123d06a60d4810eae4f0f8c77c571f8c525c7ab92c7330e5e1e3478c86d52c26113497c5723890e130ab90c29f0e355c7e31892f8ae3b1edc3b3571b8d9e3c62b8cc50b00da115a041c6e90a2d0206041800101015c5e1ee94d0ae2b1144b4797138c1a1e7ab88c0f10d4d5c3ea6f863cae1b4cec102570b8cda2f82b84c7c10b455c1e13882f2ae0b4d44179462f851e18bab81c24b2d71114e0348452a4e30e0c9385701849649f2353c66d0d221a9c17156ff854e5b92b7ec66f28964fc417156fb83520432b7cc173033521ee01e827710f6052ab7bc5c10c7959662e29658adeb19acb5c53e1a7c20442b79c66b1d515bc60759510addf1c9c10756ed8d6a0c6ab75c23f07aa031ca4c56e9809a10da1a5c64f0915085e4328861109a215c10b834aadcf0f94a62c389266118be148819a8c4f18bc31392f8841f0f0c15387b30cda083c170821304325312107c83d2612216443083a9041e4f3ab72ce9128964fc644e88429d531ecc9f8840282ab17a4754414f82aa00140a756e388e619ac3d2865b0ab61c94345890110be227429c95a3843212d28f2c12b0252479298dd31b2b461612b70c7b10f4e333ab6fc031085d56462ed9590aca317a4b28563b83fa58ea481c735120531363d58c4caa071ccca81563f8dde58faa43c369290d501e337940685e3193417856dd806a53eab12c7332c49580e37a9602ab43192cad054b987c252e22c3c58b0b0d139620e84e48ffb163c3fe545f87fa517aa1ac4bf28691f963f28d34adb70b3c89847e59a5e148459242d38fca0b4c6b251cfac1e473ab5fcced226b33c428d8ce8a0cf419c16782c92269419e83382c32081583eb5f960eadb3192c2455577a31a55dc86056bf85a20b1c1669038ac1f583c81f82c320c9583e16796be918f583c6b14873918e21cab6bc55d0ac6356ab6acc9d079e2e72b69c2412d55583eb078b3aa75f1ec49d78690ad575aacb6451c3a2aa0b0c8e156cf859641bab61c5dd00b24b5ab60d15721120b048e256bf85920b448994fab9f560b241678fcead734f3cb55d3b72d815a9612f83e526c15a7e2f2918ea257015c02c912aad2f04ac9be568b86765a94199567f83123b1ab36c5dd24b959462f085db2319592e2ee85e30bd248f27f8c12902563fc2b1dc0491aed58ce47296298d461b2aaf0c1c52b31352e3d88d4aabb75afc66f55b98dae3c627d5cfab05863e9aac6c36715bd55de16091dea9c73ef4ac68fdea6d3015c96b530780ae4c1a9a4c7870f2a5932983c5e325af00cc96b8276a45f45c48e982bf242146be94081a2885b10b401a95e09fcf016402b90589dd7016402b91ae9dab00fc9834d578d7e59b263cc03d1f8d31462f1827698930cc43b28336978f17840d24b6fa00e48948b3921116d700d4abb950496933f9c1618fd2968746f4161914a8ba31b6c2f845c396de2dfc1e48c5081ef2dac5e340cd824203dcadc86d705ee58ec17f8795168603342e885c296870fa4129838f02be4dd408f820281ef1e1c3ca80f70722593255fc7b316864f4a07bc2ff05ee1e3c3c380f70b860334049838f157e0bdc17f80f70b86033412c8093071e2d2408f84d52d0615f4624965d26025a7cb4185c3034606840b88161270a4d24917860101c131263c7878707be5b0c3b44c218ab234625a4c2f705fe03dc2e180cd071e024c12c878f0f0e1344b428b490eda1d9c19782a326d2066a5a4c2592d3e170c2b98b492cba047c1d381a3034205849174b6f879e0f0c5b74b498f1e1e1c1ef8769100a0684193959881ef1e3c3c38b4901260e3c07b8abf8eda1d9c3cec32f034103de17b84cd157e59745a4838f0126096407b811f097612fc610879d084a1e3c2be88050aa1308605c81c30af91e761c7878f0afa06840ac81610f3a20140d185512cfe4a023cec79d255a14fcb144abf8cf20f7c55f94e32cee009cb284b49899a1324b5145d1803610842e8802709925aaa55fc78f0f0e0f7cacf857d0ed9033608a80cc957b355c6524ab186d23082481c3df0779033609080cc90672ac455f40cd85fe0bdc17d96cf10660f041ef83e912061d9419596650cca1e54624886711ea033455e8b491a3e148458e4b498ac62ed42908aba957b358c42d8d1a819b4f143ca8c4910ce23d4431883510c24c24434880f0cca346c55e80cd1ad12af6aed8c750cbe58cc80d9205031a2af2481c3e907be0f0417d96650f0e1e3c3b3855305fe0bec3ca8c4910d2219c40788f5278a240c5da8d31019e5ae2481d5db1a36199442dc65f2d8120ceb678ed505fe0bdc17d878f0f0e19943b4876d0aa620cc12992f11dd613241d3966510b635a448193c5078631e242dd5db10b64f1429083c315d9240e6be8d4f190234c423983c30cbe486a42dc9032d82) (q (ReplayFast.packedGroup 6 0x59448b885d722dd1b3e36786d50ba50e063e18380a3071ef48c157e18ca20eeabefc60d0dd2116264fcca10a36327a552cf530661287650e8aa4afbb176c2fc8ec8afb7455437f9158afb305fc22c4afd84222bf2219c437086610d2bebc1752fab1ba428a557b8cbe158c9d7532981d655ea3a6c74d26521a3258fc6a5163d4e569ca814eac3b1bd4b0e57d38a76355ab7cc25b2df13d8e2fc8f62afa306346cf555780ae555abe7c611051e4abc1465519803a0054a8c57cdaac64a4480957cb89725d0abe4c0b70ca60ae2be3c6bb09f55d66bac8880af8b02c425e848caf8337546cf4f818b6e54822d8c5c10b7218f22a0c5eb2a4113ae2a0834a883b150c0f3857c829b3e0425c929d00260054abc8454817b0624095841d006e016428084eb0b6216b42238885100e1fac008814d017a01ea275c189025600dc02c850109d65f0445557c389721152be0c8070fd60534064807a8caf195c41157bf8d665ef629d84faae571bacb9553e184960f3c06393e0af734f2c085483b8cda20ec99657b7878a4f4abdac3652d5552662af9498af371f0cbcd55438bda550abc8d5450405513e2ca944eae0f15849ab569f8d720c6ab3ac0cf1cbd2d5628784588223309c5aa410b8216084c0885647845208dc0ce560d845a0eeaadfc7a9035a157c72f48c18b3a230429c48fb906a20f2108c8fb05f6285c1088abb018e0bd456695bf16723e2c2b18b1cab7f0bd456682fb142e084455d80c72b7e2cf411f8397266226bca198aed0ff20f6c480892b167d56fe58e82fb142e0bf459d821115761eac063823f0cbe50dc17a8acca92b1ce4b23532f8e6a4cba9dfc0cf0cc20b62770c5db1dc14eb69d6939c84230bd410848fb85fa2cea108cb1d159a525459f82fb05fa285c59d80cb0cba1e9448d951328d62bb447d88f7042209340dc83d9109a4c2459c932d26620a941b1837d072e0edc57093bf16795256a4a82fb142d525617e9494a8d31ec4a34549587ce09549b08b3b292a0e5c59e54958f560bd4566866d292a4cb498488f70d22197c58e5495854a0a9c9aa8aeca8370ad40579674a59f1b5c38d43818702419e375871c935f08fca0d49ad935e26b40154f9d8522580a7cac62b0c66174a48ac9151bad3e4eb06823a9eff413415f906e81a352540684f6d85a240f27aac3d1078631b279ec5db2d3d3cd66ac851f167d3c062398f009e27197c3308d6a9dd3197c3308d889dcb2c7468b851f1a3d3b2e2df85b70c793afe13997069d6318e43df83850e393a2e375835c9cdf0c4c1ac4e57a8ca080a725c0990341391e83391d322e20b048504ded9cde391c6f695331d7e0b0c79e4e479cde0b3c79e4e4389721192703c5c71f3936fe123824b1435366e36b97909aa32e7469085651a352cb605692c0963f17e419f862111d24a34423827f001a0c32187c30f1d1518fe280952c861f18fc7b6830f1e6a3e4c24b955c8c7f56fc31f445d81564b02187c45d061e56a47bf85ef0472165411585931c96012c7b6929d2a924e6c22d8dbf1c8e06747aa8189165a14045a08473163d2cb66df95a91efe052411c85950456165c0c48501033a2cb2187c30f0c7f5ee4765430f861e11767748e06861f3e54bde97b51e2656fc7b6841b2f6e179c0558e430c7e3b946cd88471aa20c3c2f9845d073a395c7584d9b807a179c967463f815600f4adf8f6d08365edc2f3826907560aec15a863f0b7e0b947588d9b08bb16542cb82950bfe08247aa845d08a1390e7ca97bd007a56fc7b685e71e6a390c7c955678bce559cb1457bd9e26391c7c982cf1c0e5eee05581fb023e4fda789cf13059a3e4abdcc2c31f255ed609581292f695ede35286a32f6b3b94ab88f7eae631ea432e97311d5113b609586a309d95ece0dd82570aea081abd8c0e910255ebe3748510af170e34bc557ad87fa19fc3cf57ab864a4aba3edc5730fb506fe0e181beaec7010cbb157a982ea5e9e128819c924b24943a757a5a55e355c89c57a38e6e174c242854eaf431ac43599476af3b07149fe84f92f395e7e0e2979d8e7e0eeabcdc39904b61052492c92510d649f2623cc47198d5e662de85cf0db95e5e2f586dcaf2b17bc21a558599e6561466a41bf837e00aabc9c39303415e463db83930e315e3e984942eaf1b08bc2a853fd838a4ff2bc5c3e508295e26b1d8f668e6f1cdc39d85d2aecf1794bb35787803200a40b25667802a599a376c6030dda174abc2c2ff01b95e0e2c785891a7d000e2c7858b00055e06aa78daeaeff209445e577d80765d5c4438430aef71b2445b89088c93163c2c580a50c92120aba8d75b2ea215a2bbcc7bf0dd21c52bbbc01f02c95dd67c3963b1c9d5dce22f8436aee34aac24145ab8b561882bb7c0ad2edb012406d447d815a036a001c87f2576222c437847d000610c2babc58f0b165d5abb5c1fd27ed15a62c585890ad15da69c9842eaecf10bc9c997658b16163435184e6aec702b4015576185423bd2485c58b0b1a1a8cbb0890a8ad31d1c2b45761a726139abafc58d0b1206242929753114222d2baec01525355d6e2c7858b0c8211eaaa7c58f0b1a553abacc8b90a495d5e050847caeab00fc21593932ea7162c2c6812b09d15d4695e88c4ae9f0164221574d8e0e189296cc53f09f613dc37694a6810b021496c44818c821202b7ec0f12df9) (ReplayFast.packedGroup 6 0x23743ec8829060e52ca4a8c9f7004a006406b984720ca25d44c1838b130e2542a71c2732d9e4502a33c66d0f62519c996506584ea09c413983c9232e46dc83280c7127660e449b833f29c5611e00c802501ae09d413989f726f66116c0491ceb077033c49f49f793ee09ccb7ad1cf023e5d124fbc9f7307609d413983d107aa5bd4c168974b0871c8439287272cc56106430930910d20fd4074824b0bfa0d24110583f8f525c049ef8934b07b09d41388385305d597e36f965eb0770e2413a8333130e5e62c1cc27504e20df41ad83590f0a60de1128414a8c70954a31498b84b64d824acc98b05ee25624c3d72d04ea0e34bcd9787066125464a88521130d60d60ba8082a7471ec433593a329ed604e30a82a2aceb1974b5c4959931659d44ac82f909b5603e1bb8358afff0fa4bff573b8f525ceaa8dc27504e6546a4f6c9ed12f615644f4580987860f3c4b9580584e63eaac00c24b2d915bd64df83cb133956fe4dd83c313494fce4f4897b136627dc06395be92b3262c4e882f912b142d611a82f29d7f1e0ca7c49df84965bd24acc2f70b9659d4012848f2e8a25644f896bd28ea3afc06589de9d7f24d406789df8cbe59d413990b520de413415f89df08e6250475f82f513613afe1258ebf2a21277e826827320de0afcb3a89df12925bc49f956bd8b7a00642b9929b12394fce17a89b692b359d44ac82f52d792566b3a82730cbe0bd49f980cb216a41bc82682bf12b22794b7889be92b3032cb3a87a5300226c433580eb12b2527c4ba5801a8aa092c75fc0e32d72199475f49598cd603ac23996f1264e26dc12296af0aea60044ac53f3928224ec4a7866b07a24fcc99596b9126a252412396af0aea24ccc00c78326e55ff61e39700ad7b25344f189bb14125a660759454aceb04043408ebeac731e1ca7c489b88e6226ab1bc66b049e5ae2ad7c63b054556ae2b193c4ab47057c1c78330a9c709cc1c494a3a29246ec16191f08e9f1e9432e874ea177071485d546984ea09cc1ef937a8eaf19ec17941a98f5e06a23aac7570ee61d529ebc78d0f0a0f5cc0983ba861709fc2d6830aa4af0eec1db924f8ca23872858c24f0cd642c2922c1fd246f02b49fb523587c2081a694c03f1a5148b637386129a5334a4217522981b24fdc0219508a437090c120823f14c142ee13a82730e7e0efa3a9c5650ea542de2a8854b0e661612858c7b32b5d42be1cc9810a14b0934a1b4b4996923ff27d5cfab29c5426e3e187bf0605425e3e096368fbb0fbc0d687dc93eb1bac1af49f387b23be24f7c0352b8927ae1ed830293cf032ca7b49dda4e642124e9c1ad0aba0f3cb3a49c7ab5642dc91a849f2145264e858921b2422125491147d18fa201fa4c6d2b723d925f607596bc92cf0f64c1649458816473a42fc7c72e4d1ff644e885f08e6568c9eb45bb87ba528a212d69911a1108ea34890087e703ac9fa401b80360fca210c2510406107e116819e87e70fcc20f842113ce603cc0089668843146c4fa441f87e6602420f924f138d107e2cc924513cd0fce4f783f3083e274a1f9c3f3301e279a1f9c3f33012279a1f9c421084610944f3896713ea58e428989932ffa1e343ca822d046a0fcc4e384d10aa2133c261894513d627cc4ee89d3048a2634c0284730b761ff40d6897c93f30e6c72545cd8f661a4a20fc41f084210944fc85cd214a127c84b909a93f3108421289f9245a126485d85012155425e2809096a14b107c2108423084a48a22e6c4a5092e17324fcc41f0842109491b8501245517362108423084a429428090ae8b771084b1c8795084610942898235098608b43c68551301217342dd89eb13ba27cc4fc86dd08e65b8c32d86ff24ad25f6a3a897cad7b11cc9ed524f81325af2922c9ef0a3a259a916c421084610949278501248948a691685012451076e0ed9700a8a703247c552ef88e64bba4c9c421084a514c4c9583381d2527aa7ed4bf29f960c60638e5eb05f1bac1ad582d83720eda277c58d0b1613ba084c1df047e0422c15c0111122120ac14c7f92afd5836188835b06b21e34b064eb18dd63ac2aecc5e12bb1609e965842eab8b571403f58258f1a1e0c38c564d8f6e5932b5ac5ff2d69608e3c68768b04315540d9581f81d26076126810cb0370934943d2870b3908761e5821cb03319b49d758178fee23542ce5815849a4eba777d39f1ddd604e1118414b02309541f39360920b0e34998489ba7b6226c48256bd8c765af2c07c421084a60360ba8512a937526c349580b84ba5c22c04c6e92c71601e1168225040d472e962922323960b0c8b152c5b00e4b148c55807857e0b348ee58058842108c332866b09862772013d4f7281a3a4200dc11f004e006c06d498d8842108c07480eb1319600e3e294f8b003148428e980113ea1ba44f357fd884210940b4816b2ff9600628e963913cd4b1e08092c6afff09440af8206affb264ca2989e6931b2774963898caff70be415c4e8b870a3a2abfcc1b502b6081abbcc6372ef15fdea0c96e904095fd632d93ae83c3078419d518184a2534a822d04523015fce3cf85452f8d5fc636c871aafdf15f448e57ed8aaa158c5d74f75894a12647ba53578aca090c9ab57eb8c1a1ba474f5631acf658c2bf4c7b70e395f9e36c85f0afcb1acc27d57e3815e02c432a56518f2a1e1c38e564bac96))))) (q (q (q (ReplayFast.packedGroup 6 0x26da239c5cb11121f7c239898e8fbf083c1e094bd278a21a443085610aae227498489db12b2512ca038e91274e395444887df2d69222610783c112b226e44f087a927f25c0443488610ff2227498488cd280e4e9c017827104ea265cb0e89fb2d6a60f44158a050fd2147c6cf45cb841e0f044ac83f50b9626e44f087a90b1e19bc9fc970110d22184431889d2612239ca258e911112268ca8d90bb0e4227f416488e1295a14d4c204889854e25622e5c959041e0f043d389b3297a4f149fc886910c215842ab87f9113a4c24466802f13b616f6a2594071d224e9c72a889111121fac9518d9f0a3a4b6a239c27504e25874c1e89b50a3626f2010c93d0042278c2398a09129a261411f89590cde163c10783c10b7a27fc85d89a50e4e06ac06394212c4250ca2dec94d130a08fc4ac80e9041e0f041fa85bd0b9606b4392855f12fe26ec3d4983f0fba21840b388e10dbe61049e0899892ff083c1e0895907ae2694063942125e62172239c021129a24f44c2823f13c6083c4ac82db018e50cc3f893091d220a9c4f589a4804324f40108019099e009406b82fd1382172c012848f041e0f04b5e89db128626cc23989e8804324f417e8021041e0fac85d89aa804324f410783c105fa0fac85d89ad12fe272423989d912ee00844e149c992b203a44f29455139d270e3d496ea935b25640748975137e26dc11f80c7035a157c086939f2e7925fe4ac80e9041e0f04500897f0f525d2a4d5c959127e24d44a0894f129258ac977493d841e0f8cba285cb004a123c4ac82db0b7a006418184cf253a270410783c1123a15d449e89ab139211cc4e14021841e0f044ac80290042009400c89ad139e24fc4ec973b0f5221849fc930905923a424ebc95904e6275c4d28a090cc2032c153906eaefb246c49c54119236268a99cc959286650443fc89a9120224aa318c06d267118a631886290ba55bae2af96eaaec7032497953258ac24c92ba5c0c727e95146a328204a46b06e491a447381d6092c065942508e604343ba94510fe15cde248864f0ed94dd6128937504055206335865f2d7103fe07f802a86f30de4a405733879e4f129a2c24d26895c96000800d02a13b8e0208ee31db55c4e39987688ffb156c33587fcaaf7090cabd55d78ac25fd2312d5d72d69188e31285a50c45212601888488c131824b89571fa522563a367c29305e5006e00d86ce9f2b006c7ca571b80365d8ab7cc01b2f451cde00d87368ddb006c37641bf803606fa72bc01b1cad519600d9464adeb006cb8f56e180365c92313c01b0c4d5b3e00d9732ad4b006cb9b569580365d2a8d7c01b235d4f0600d93c0a9df006ca775671803659c27c7c01b1f1d03ce00d80f2a847006ca1152e580364b929a5c01b2695522e00d948a8ce3006c33852dd80364b72990c01b26414be600d92f8a507006c941528180364a02942c01b250900ae00d802a8ba7006c2e9565f8aea3d92b22c2c3059e4142892d037224a44baadfd037224b0b248924f858ab23e12ad1d19b05824172a71c63729671ba4acb481187aa2042a35c7a528d550ee1258408a6f71ea4bfe52ef8ab64bba2e6c66d0b9946de03797cea2671264bbe4b558c1a2d5279ec5e91e790dfe1bf96f89cdf17746af408582e202126dfc7c32f1527de1278dbe82ef05dc73749a78dca5c6a4cfc7b52dc1261e05594b0829b116c0a640fd80360b6c4ac80fc9023033c408483387fe20ca427c58d109d255e37296448e57406c0c4911a841f09ccb7a820f12b21cac153811f04e6583ca71495189f644ea395c72b041e09d413989f726f6267c32f811f29c60afc162904c8e57083c13a827313ee4dec39582fb2b7d1cae17f820f841e0f0c4c389b2841f09d413989f726f6083c4a889a6841f09d413989f726f6083c3958956930f0bf44c3420f841e09d413989f726f61484a3a89a2a14b032c32f9326930f27dc10794cf105125c63d890a492a327dc13a86d707220cca395c20f04ea568a107c20f04e65a548e7420f84ea09cc4fb937b0e56083cc0489748e5727dcb4a895104ea09cc9bd872b308a26724a8c3ff05f6254413a827313ee4dec4ac80250032261c49c495192e20414139802500322542832c7bb2875261e06b82a720c925c61e4827504e627dc9bd820f30122672107d4c5041d24c64ce81ab12e9249e33696b891bb16244ac83f504ea09c43da94bd10d22184110965f11c1083e107827504e627dc9bd8959004a006415389a311ba249c161893112a3035c8e7493185fe09d413989f726f625cc13a827313ee4dec4a8895904ea09cc4fb937b283a2692493c8dd12b20a9c0128019124e24c24a8c2fb133924c613a827313ee4dec4b9903f019e267a46ec27504e627dc9bd8959054e25cc1e7899d0716261c4ab8521134d20a64ac87d985b60c0a107c27504e627dc9bd820f12e6268c3ec899d301256ac4cf47d984ea09cc4fb937b12b2009400c82fb01ae24e4b07946705fa2692107c20f12a2047c395c2730792473a107c95113ee260c10783c312ea0e24b52420f905209cc4ac82ff130a09c48cb866d12620bec14d89751fd252f4107805710c21cac39487d9261203b4170482984e609d48db8271232e00a400c91bb067e25c4198938302c91f66139913304ea46dc138919704ce0a7414d91cd1fd217e42ee8033102e) (ReplayFast.packedGroup 6 0x253c1f4893528d224e40d583e50a6a24ec120895907ea09d4138961d06b2251c0b3858d044100864ac80e90042083c1e0802500320e8c1f2946907d2035c312856f11ba083c1f487b30f6a261426589828b9f0a9c074884310d2173a2b7c20f07460f94a3483e9004a006406b86250ade008432186df0d5221a236fc20f078252f49e789a309962692354c0c730522562321c0c7041e0e8c1f2946907d2009400c80d70c4a256407481ab305214d2312c56f12b203a41fa827504e209cc4988975133a031c15385351bc241848288221068a059cc07898e8adf092c11f89748747029410783a3049608fc4df83e313110e8e052820f074626a485d83dd07ae083c1e093f2874702944ac80e90042083c15383a3035626241f189bf0ade1fc43fb930910ce173e17087752e6915be4ac9433019627621d1c959054e03a410783c10a6a0e8c2c4877b140e525c2658a08874725641fa827504e208840b383a3301e266a1d1c27104e60e8c0b48341068a25bc1c791948a6b2564153820f0782210c42e853185c21de4a1043a3841e0f044ac83f504ea09c413983a3232621741108169068625bc1c791b489bb0e3c239c0990693057c0d040a580420d2426384c508e61d0c10789590a6a19b4052853110520934aeb83e312ed0d26010847309ba132c17e89c1041e0f041a489b93086198412697068693083c1e089590f524fe41b0834889bb1d0c26e853592b20b6c107974506060f5c4eb44dd841e14c426e83e310511376107882907ae1372298d40512b113764ac891b12e511ce10783c112b224fc239894d0cda4cac4a490bb2ef911ce49f8021041e0f04265894b0ac24f1417e893a8753031ca1843618ac24f121a4c0cb13a9029605289d4868f1ba438c41cd859246420d8c7b10d2502964ac866d041e0f04503865b296e5c0c23989b88053102c181402781360a8a010c20f07822564010866d004e06c407480a500525c0ca8894bd10c24c24164932c814b09343d887fa805300841d481b109ba4f0c25b80a50a5e009c0d8824d00421ec42c489590b9e00a413994590b3a14cc29a8531039a0d1c16782c912a10d1e21f89590cda0fd413a82711b5a1a44a2e89010dbe140c710816706920d8428b8994839b09344ac80e90f62162433683f529ee204c3f885052612238417183490c4902960d88021075213749e18027049a25643d881cd108624049969513014a0d1c72a888d28b223242b7859c868f126c24f8f8a814b2564074866d10860b8c25b805d265a4f0c05287b11202544c20d83468b7b158ca2943478392256433687b112021a4c2eb864310860b8c2c483f504ea009413380192af60b2416180d7287e40ec354834711c51376107895913ca26c41f383db12f226bc4d041cd849a2564074820f0ff204340e689e513620f9c0638978839b093407487f9021a043c3d888d70b3a16241fa93c3096e028424e84dd0a0a08840e6856f118a4af42408e5528cd1376074866d09ba23dc984932d05c6395495892da89bb19b4a89869309024ac4a9641b18752083c4a781b107ca24ea0d8c3a91282009c4ac8021041e0f04a5e886126123a440d882a712710ea64a18021004e1ec44ac866d041e0f04074824d2bae0ea432e8691286e538448088f70ff22274984810f005e13744ac85bd13611376013824d00421ec44ac865d286e03a4336869112021fe408780730176083c1e08dad2bae1664342827104e6251426e82a32d82119c0c695011c8d0ea64ac80210cda083c1e0865d2e05009e01383a888e7083c4ac8a0713060f64a084027804e083c1f1897a8753256401086850fb1009e010802708e625044a589390356256410783c112360a9c4a78e91107a4c2442c886107525edc396893b129215cc7b24473804e008411f8473018e4ce2239c021004e11cc11f895901d2031c08687f126124cb43c082a713391e061f2820e88e72564074820f07821eccba540278042009c0d8895901d21a1410783c1018e544423983d7137d11ce107895905b627aa0d8c685041e256416d89eb129d009e85d8021004e2564a028020804f1e9410783c112b22524392855f0cba51f2010c9590f0203a401381b10042083c1e0847311121f7c4ba87b511bb50944bb47df849a083c1e089590fbe031ca1987f711aa219ca5794bd137e267439a96629113256410783c11346260c06390bb047e50cc4fe87f3035a202c4f681dc9083202cb9e47df849a083c1e08959018e3bbca194781804e06c4010820f126a252c49c90bb129215641eb820f07824f1449d4027804e250a2e5c2a7108250b2013c1b10042256401389e113060a9c11f80c71d225034a19402792b203a40d889f1041e0f0417e802712f226c43da974a804f083c1e08959054e009c74880c726124f1c4ba41b1836211ce17e89f0836300844a1820f12b211cc2e581b1140e27841f089a3054e5b947488471107a589442c94c913f906c64ac80e9041e0f043da81b1284a273a0d8c959041e0f043da93f9297a21a43fc88cd005e2184984889d278a19bca2594071d224e9c24e80a1036214cc2de41b180b2106c10783c1297a21ac3da824d0b12256407483f504ce1e0428192db110a21fc008888b1caa06c446e98411321172e10783c112b226c44df83e1133a0a9cb728e9108e220f4b12885927d6)) (q (ReplayFast.packedGroup 6 0x586a4c7c25503720f64101498986ee53ba4c2c48f091a193c2a649838dd21c724bfc97f031a0624865497f9fa6062c7e046978dba18c435786b10d2d18c6b7b86dc812b02543184609812a18224bdc0952c6125e604a97f292ef0254be34975812a46024b9c0951f2525be04a941a92a30254b4f4949812a5eb24a2c0952e1d24d604a967a8d77025435d4931812a5cfa48cc0952e29244e04a926692130254ba44851812a4aa23cfc09529bd1a5e04a86968e3f025438f46b9812a1ae23cdc095298d1e5e04a94d28f1302549724781812a5372331c0952915191e04a945e8c17025499e4597812a244a2cac0950c15164e04a93208b230254428457f812a4b82004c0950011124e04a879e8477025411d447584a251040cf430f872a6042180d6cf0e3108e604a863108a908ce2ec86470d9108ae5df87808413566436e4151af921a5204ac239012a054423685910b2a5afc676822b08e90256180809502a216542c981191b8213da04ac301012a08242ed859704721404119830f0f1216442ca87971d0a01042bf81c903fa124c9ca8663030625222bfc2332b760c3a180c597047214042bf84930602380a2bfc0950b2e08e42808663041215fc74e86ff1269198ead4857f1d09165e2cb857f1cf1165e6b881508aff0fb404a4239847216442ca8d52847316442ca823905a608e42c885952d7e02640a8423982a21e242ca879704721c742368ce888cb4aec437891884730d8c1198595071a247c659422b84660c3c11c859104561e5c2c98d9b072615fc14ac15f033d025604a81510b22165c2348662812b11947a3879b02a201cc11987890b2216543cb85971262082438a85d90dfe0b4c3648d651a865afc484809511d649dc14a80eb268924c6232815108da1e242c885950f2e24c438c96be8c8b17fc40d446584660c3c11c85910456164c4a289511be225cc2328e6d033d11964b981832b5225147988151033239cc719812b007a1914401882112de25140a88973033238cc73981832b523cc409586450ffe22842cb84651e4e3ab41908ede92e716442ca82d3128a25446f88233061e16442c986d70afe3d041008f0f059a39ca4b7c8fd041125464a28f41128a3dca0a8c15106c608e411581a304660c3c2c885950f2e164c169964d0af524d649a8ed48e5b0e44169415182a20e44396494f871e0b4a4a6c033288524c62c885952d7e33b4674839308eb14745864151845608e44a681490336369473389310066253c3f3880308ea3bf4095815088eb1e242c885950f2e56a423a494f806625046cf8e38929b38b4119830f1cce08e43c485910b2a08ac3cb81a305a61c646938ef1059a3c1a4a5c62d0ba5252638a82d2928f375449b49438066250ca784945846632ac1874943a62a25060199506927f008c15d493d867e5ad249dc03f2b0221b249cc18b26f924ce681893316310a5614a952e926f140496d49358d461a9474295711cc124ce28e8cf8926306240c58da4925f06249ae48e3975a146c5da48dd81d619aca0147919ace4c446ac472d871e16442ca82d288eb1c6416942338aa608cc23a872d2ffe1e42444c365186d205640a942088eb11d42c8859310531d4c68d47fba626345a3c8c4750aa61e443c485910b2a0fa43b586d71bfd1f667578b208f0315645d2855717411d4e69085571a3115662ac85651a591cb623a85930e5a135e6108b9c88eb1d4c23a44d38fd2212223ac4750b22165c70f878088eb16442c985970d0a134c24584750d3a08243c08f79023e1f642eb84d708b611a47a68db700b2082414a861f11d223bc95d87e90c7e21247298f6888eb11d42cb859309a6122c2c88ecf0f0111d624d84951e82116c7b084691b961a7434282091d2e0a542ee84750c3e1a8447492bb0c7e4dac7c44475883609a42ee861f08ea23a23efc0132ae50d0602c83408f371a8c3528f312ae23b7a269c79b0f221d4c32a878109a61f647bc84951e811f66250849b1e55134e02585b7105e134cade47818f02384c24e8f788f03129c24d8dfc8ea7164c2cb930f2b6e1d4c7a084a71be11d4e25084a31c251cb62c88bb10b22164cb6b8d1a8dbf10dc21a80130b6a1152362c561123d1aa607594488cfb1e543c3867d0cf20d1438c43c7ab3a2acc1e38ab48c870cacbd546258f4a0f5432e87528adf0dd49eb8a4f06ba1e0cc1b4535a3220e8e86282c123c10d1636c86d10ba50d0e5668521180d0d0628081890256149445a92bb114255aa133c98d2a5903be18d83252b3d03b618d831d2b3d029637f842910ea21c447288eb0d89008610783c112b20294010894f07ca51a41f4893b127224d412081ab01da217443493b9284103b64ac834101da03bc010820f014a253c1f4893528d224e40d582a707ca24ec12080250032035c49783c104ea099c139880f068640e483081d7007a04a43e6906f103a31421a1c021014a253c10783e9307624d21a0c021041e02944a783e507d224d4a34893903562564153893b04820f041fa853506820d8c1c78377080224cc49b886102d24c24110877f05c10d06010820f014a253c1f4893528d224e40d583e50a6a2564153893b04820fd413a827104e60e8c49b834123263aec8da834304410d064ac83f504e209cc2b78221068a0d048ca456f84e209cc750833f1d790e8e010820f014a) (q (ReplayFast.packedGroup 6 0x4fce0f481129e634c347984c5798ae0f245c14973a8ca25ca5b8c3c3079e2dc248ac91519994f5e2b28b90a79300240b253b99a36135ebf684d699af335c9dc8cdea78f00fc8104c258de230929e1c0b928ca07041f553b98a36336a9cfc715065659423b8c771059a1dc416191cca6fb3fac7ef4079806601e27bfc1fb1efd4b0e036817508b1466e8cd912ea32f4b0c16182cd232d3fae9be8feaa733568c89751cfaafa347a8a0c0412fb941b616182cf20d93fa61e893c89f1317747c44fcf9fd23f3c1638fd49fd30b0c1668fe89f1300ccae54f7f86463e22162d1cf1efe0b14165914093af275c1f55063a0c60b1c83d53958b6a170436e537d857e401a0e2c1c50af94dae1f5831d0e7d47168e282bf23e1466e8cd82bf23494d1628e8cd6a67b4a040158009033d2df632882b696db499c5be8b6d07962e2a99cc65109254caebae82b49f5f3ebc7e982cf1ff94c861659088a6270b34167907aa4db0b3c8fc508fa4da423a89fd04b059244fa988c2b5184225ba936c49f24d946ee8dd82d1058a47128ddd1f1059246ea977c57d2e261612972d6c125ca0b24b6d52e5a07a0b0c83152e18ac6247a89bc2b7056a16dc89b52b999b633845c685652563336c9e28c88a55305d437b43ad9f26495c1fc860924ae0eb411c529d8c061bda5bec3c307a22df2945c3c71581314e7aa8c530796329a933c3cf07aa0f2462e5257856e0ad42df9660a36b1ee43b44c1d904e5ad256dcc1d162e2b6c1b38af6a32b24c435c83389f871af41994d7d8dd2060267bcd7d1a9e32040d98c10986333645ef8cdb1912530c62f4c1d983a0d941b58c3095d733dc5854add9a36247c64e4ac995d6270c56e8af89387270c5644ecf831606347e14ebb9d9e3aea8c9c023056946062848492a27b19542e94eef95a2302c6084bc7abb6336a3d1c7ad0f4636124a2c5e50bd22f1c8c847398bd61d6c4a243bf877e1ce47774155830e055289bc0152539445e374964ca1771e543c38718a0df1ce439e8f948ddb195437650698e720efa716c78d20d11c5e716896e8c0f181c38b86eb05193e4e3288f92a0d3195473c473f8e7e578a830c6e70519394e0fa8e52a0a31f0c4c14c21803a3082817c09508b13e4e1d782b69f171aec9af4f89877e0faa7bcc3e901b93dce2da891293231f0c4c84f6f812a115a7b4c25304091d763ae8733069624727b0c59512253d360c48ffc9d7b1d7475e4ecd9d9a089cb1685bf12250dee1bd83450e2d3d1e06683ea9e831fec68d44e3802a138a798c1ed12393cae375837b2fd13c9e3db89089e0f340c7838d089e1f513c37885d29e0f148458c4efd8f465baa710cafd1966147465b4c2998523342612c44d0c25292e52f8a9706ce292a548cc251c4233222abca910aae2a62508c24914213bc62ec870104cd3bbe39e85d281a302840684edf85761c462df87109dab06340c58fc89d9f42740c58fa49d931e049af4ebd8ec6124a75dd09d1f5d307e37f90869387270c60f4eafad3a445a756d02b2066125c8174c1f86d2307a750c66129b53a7665c8b3b06ca310274bca970a422a4a742c60908a939e637986ef0ba539ce16d895907fa0ab41d69281047539b62fc90589ccf06fc2a74e61857639562e3831a9ca7370406d81811269193e32784929c734a4c38d47118b8e1bda386c70d0e22124a719d0112d8648aa610c02303011e6e3cd81f103ca3082716c3ad047538861b48b029c3f0f545834e13844e08d44dd819a9b4b06346d249c980da2722701c25104052f465e8836515a537f601a85db2b9526764ce91f09be333b4b498b909bab033c0658a269b97031c5bf4a5194a20f2c5324b1f8e02176458f4d2d9a5a1e34bf44db78e6a34b26d6c0ab24ae0ad2119c6a50dfe08ca614cc2906d22c1a6d2c18b1f890b7e16f8ff4933b26749124d71a16e15f2696c6d70f6e1da2694c22f044e081a693c78d0f061c5a5d2ccf9174a2dfa67cc3d1079e2e6a655c1f703d608ea61ecc3d07a20f3c5db4c3d997a0f545c14c3983125b7c6948879001a1fac4244c27809656f2610c18104752e862fb8ba0939f5b7437f89cf10e12efe26184da974b0f5464c4ba18bb63b22590c0570bf23dba572cbd5158e0dac5f44ab3926a036a31cc6390f7e4d0475885950519293ea32823a823704e401541138236044c11d4a09941241342eb904a941317742f190c0940f094c0dc8204940b4be43b34a01a5024ae24ffd5ed066d164e066859293fb04f40c04111984e2b9408849fb995e0d9461e49eda10a0b3c90249eb8bce357a4f4d2850a25279645c8522816302d4058885093c327844f290ab0582475a4f2c2c3059e41a21dac3b50575278e81e915303a2432a4f0d04322f20b2489b49dba27a4124164918a93b30b0c8a649d7838206f60de802a939f23ac31149c98a1e52124dbc049031e065449a89b701b2078c30549c386ca0dac61c49c187b65f24acf49bf844e502a4dec3fb02e608ea4ddc15902c203f24dcc4850e765e34261456f86220f5c2b749b7804224d4024942301b126d63dd85730b4526c62498095286926b612e89ab82ea067a4d4c3d728b5269607e82f293470b94be449a189724e2a035c06b00ce08ea4ced105200e48546ee87e3103e39bc8b3499b8bb24a2a4ccc5e52731265e0f1823a932b02cc11d49918dd6) (ReplayFast.packedGroup 6 0xf3c70f4c1786d2305a0e3c4571ede00740e350b5a16a27d280bc71b0db2405abbec4cf19a9394e34e82a29887310c1b28cba9b97037406d801d1ca530ee6e58a5c9653329c61d8365165122264448ca0ae8b326458c8365186524963d48924ae3f332c1e18c8295830f4456056b787665d129bed79f0af5405e37390169f9f3f3c9be4fc39f8636ca807c4a5201d50eeb8f8ba6a67354cc99c8f3a942729cc1b58a12a797031c5b3c83316ce2ad41b48b88a387470c90351fda8764f2cabf5085ad6e299653284a3094a4812532d089094242121a5d4d12b3e0d2a528ca5107a229941e18a5a98ab0f2c1e88c54a3eb5df48fa84a123f95df68fc9205092a47faa51c0352fb944c601a80411fa52d0e5a191f89edb3db489894a2aeef2d1c5a9851b16b15d76acb86e918315a7eb4f8b0707962ba23eccb230fb2247aa1fd43f06754d6e0ff83b8a3ef4d6c30f51f5a3ee126c8fa40d9926a0362b5bd1f923ee129c83e528b92625e5a6d9c3331b660cea57ac10300110f1e1e3928b160e0f1457a43cdad6e0f32ba5d6e903415d26ba480cf019628b2ba4cb9d018e29e2ba2c6510e815cfe2868ec8ae7b147c5d657319eca5c5608f95cc88a35d0c2285713843252eab87d2c308dd5c3602691ae8f8f096c3e38414ae0f272426157058bde5502b7bc27322855bae11482370345405e3c686e5202d5b962078f9309254db6113936cadc318147b756dba70a068289dd13b208e0b248c342b185620bcab6bc681258e0404b8255c38f3e174aa22c1fb01b91146b018451288a18341af55a7a026569c41580cb2b85209e809882713355b06340810105e556ce15b95b305695af653880c71729578615795e0ad3f0f441e18af4ad3b124c30486f6ad27004cbbb53219cf20d6a8a1d1bb0689073682781cd228501ee01a807aa2630b1c1669130a38b047c6134b25964a197459451bb8c9a19442c85063a376418c8444f6da38a455a1dccf6d07724c848ab55e7abce328a93cc40f081a3e4c761965d24f2124c1ab8716a9db49cc18d54938cba231a989c0ab01bd4bee08f95bc93cb21d437f89e49edb0ee49898f6c8d9b361c28f8d748d1b0f543d2865d019e159c0ef880d101e23d449194930d191b1e36685a90d8d2006400814e896f53b497d84b6acf7219c47a962a983f307c8455663a71611ba9d4c4b701d64ea2b30c2e92ced108e211868eab6b1de4ada5631a5ce218c47394b6ac4358847bd562b8cba1a3ab10c7790e9d097e12f80dd20f71f0c77c43b9a0f6452416791f084bf097c3e18414837b0ee41dd82ad0379568e6268d82879b568c62d83cd19a1587643e96c4ac370b2c860560fada24892af6d09f22de0b3c91e55e399c232241e98b8cab3b567422b4a8f951e285c28f8a969b1b17742fc8d8cabc303f43ab55db8dd203343db94db0925330eb6b8bb0995f32bc5ed8cc30366316a659ccb31976147c57e4b018802247c5808860ab77179c92e42c5ac1e0b12adbd2bb174d2d7e336866b16bd56a692e82cf2185568eb5b8b88ab3b4ccc30454df845a537a0fcc1f903da08eaac0c1bf0aa155f610781fb2f0d55c63cc878b0e29540e0fa81e9047538b63ca8e2ca72f00fc9cb5497805649ce09e9496984b309497c50678f82419a4eed27313ba55c424a90809d5f088ca814ead9d5a3abc24f84a522111fbe35287eeaaf3192c24554e7a9ce171cbde5573a64653b2327d6531261192e325864e983330645864bf197e214745f95345a68a336a9cfc7950f0e4e7aab8d27320f900e60208038aad71de4a15552f99de2c345f18c2d1d9a3232a8dc4b92af256523b5c7b70ed5544e11384c2aa230c44af05507ac260b4a6fbcdf725b53d3e1d88f4f063554061a290baa78f00ec9e34039807200f481554f78b665e7c75c54f18a2e14440bc97be8e231c4424954ef97622eb428e8abaa9c32fbc68e8c9d186a3b3458e44fd8b8213f2377c35b0dde1b7223cc5db08f210baa6fc225040553760198276a9770f3cba547dd84821f72766c2472975395e1078e5685df0bbc76645598ac61562077c6b501dd1b3e34086cea77f0f549df54dbadea5b823d1c7ab0f4526e633c89b8a9af0104a784b5580da2d52a69c53b0b6e124401185b909f55326048808b012e0084015459584f21652a63c41b3055076e11f81daa9871e943a647dd8b161f72a5dc66d2f6952de1e89730a6530f3cc1852d9849a4ca20a1c14325b152b6128970ca8fb51a4a3e8bb0a02f0bfc0109016993f327c6524c69994e15945c04b019a5652ec6344ae796022ba45818ac530422bea571c36b06ce2b9a548cae3152122264448b22a3fb125c8fe5497828208eaa45c51b1a3508ae11588c2a90b05640cf547d8ace359aa13d47103bd10163d49427080946d62e38651253a124a89ed2850a29405e338913c95f3092457c46278c4e46d27dbd0171f6e125c7de5017894a126480b54698b32535c6a854678f0225da5c5c5610ac62e2a212c7a7084a1672a2fc56119794d169a28b08a8a71ba4bf4544f81a649d2787cf0f092507163dc83df0e6a46d43b68321038a5662a24c7b90ed950fe19b83df063502d605a848c81a7034c06a802aa863057cbc954218e6a46d2a0dc78f0ed950460ad81630055502e3d784028ddb1e34376540382c2056401549d7a8ca275a2cac09f0b29)))) (q (q (ReplayFast.packedGroup 6 0x832730c763277514d61688fd4885b10b47d580351c8d10b679e92e51f56391c8368e6113c2572c21687010cbe14d2b87ccd52d1f197c67756539d92594c7c5568797c63184677891b19e50efe19283be9cc341b47d589e10e765a3c8f643b1ad8644ea059c0b324e60ec47304519abc61462626cc4d2d0d474e15f82cd23a55a3e9ac8080abab170c9b18ba480f701ec01a8ee6993f57547ef4a11a11e327c5084611ae1e184415155c18a8602d2508cba31a5e32845088bf2a4074f6417996c12d1d423e84795c08faf17943eb50b1a162427c86084a1217942c6858923d0946496a858c4a7094a48e24ebd0b11a2501c603889d6a1ef480c87b81d1210d3dce7b982a2adc35b84b11d3d905454f461e883cf179539561d58e552c453d3e39d93d11e9e53fe77592d69a0f1cec8c685df231d1cee2ee85d90bae46422a4d4ff26a20aec39d8548957f2afc5cc4b97972e159c6835895972a324c4e98cfaaaef0b44825513fac1e1bfcb319227059e4252836d577227e41b4abb58938cda55eaaddc27718a256ea9e8c6ff203d3d3e37f919099fb08ec9398f4e957f33f46848d0527a2339a4f6c9ed22a528463368abe93ef27dc508588b93ee622c1228a60b1230adc162588f89461284826588daf920b12838c2c320e1622e4fb8a111605471e16191c6993f4f1464f56339c8e10bc1f68875227658cc0e651138942125c889500da022403424f8fb2b11303740fb8ab2ae7b5cf4827545f996e517c64e4efd997632f452f8cb51dfa2e0a508c24d1421621e1e8942ab10b359c2ad8d5aad9b037402496ccb1071a0426d5641814e040a4a4cf2d2c811bce3798948ab1b563457d5849900a4db405c5575aaea61226a4c5890b1a163c6a458818aca158c53f4a29945e28a42b08a34b0ff1654146587d8e0e5242308c61108dd61ee9ca95412d3139fe2ac8e7e9243065c024819102be036244ac895124126ee11382351376067a552caa5067561e63d587a5179561de3e0871cb0eb1fa4006807e981718ec38d4af5acce2bd40b24ab18aaa15846b0437bb07a0dea4fdcab113f523763d288dc8ab31564605434b8f9e0d2a7a7c0b31e9d546e231951aa9bb179ca6e58438de2610aa23c3d9288d5ffe2cc97feae731f044c142b18f525ce207cc0f90561460e1ed918285df08bc17746cf82021b3ac39c5531239046e13a811a9407008417f8a02939b008417f89cc93e3008417f89f0a78700749e146ed8f2a1bb28dac64d23693cc60f48f308e731d8439c437b8dd60dea34bc5eb0d2d5cde05697369ef30bfc7bc58718cce19a440d46c791ca1b1ac37cb2b1a7e14846a1586db0a60b4ac35c46100e12ac61b58ab097a32f445ed58698cd62fe2c33c91b16ed61961e18b72b0c70a141795861ab9208d4a65585f85022692c2ec28f2d820c0ab23d661092540beb23902ea81f503ca19585b819e032c51740a58bb20292287c50f047561666e080dd26aa0c6aa3ec303051e51f2a84c395131540be99d846f2a1240bac2bc2810605615626d844b258d614e1409602b0a3023c044802aabc71e14af1584f89b6613623084c2a723053c9c886c6ac5f0934b17584b96d22ed41b38b82b0934e34146584786b60d64b58c7852d61611650780c916cd5c3eb8781a28d171eac34556db88d25b6ab3ec4670545302eb3e8c0ab08711342885327847e03249935601ac02137ac20c25d24e560fe0c48800b0771bfc2ec91ecb07309740ce583784ba5422b64c45b2951155e2ab8a92ac03116c5df41f1827627a20f2c1f103ca182a8b9c0172c013cf6b648f3d22e617648b754358dfe266a6e7c5db1b9d06fe0df9698a27b019423194349ddf599c6bb913c9aff0c5ca644c9184ae080a2b8c8c90ae130365bf855d1921302e699855d1afd2b3e7778c0b159e2b4a605ceef18163032c18c0af00d2040ac15c163250a079a400c80100fd60863bc93ae92e7058c4b94c25984a3c3a567c51b0a422b3a95fccd519d615745c846bb8d764afaa45c31f2f3d50765c88c8d17c650746774fc1806a00fc7e04c699a3e522c68b4b8b971631a2c07c22f044e080ac04d1652cc71bfc8b44caf898a598a573c91f195e148457357ff8f461e9c3d88d8881ff03ec07f57fda4e625425c6ccdd19122e34a0e8bdeafeb578c28a41e783e6079c11d52bfa57e14f48c093b8afe71bfcb6257ed8dfe3c52be3c1cf21795b2679e85e70bba48fa612c78f18494ee635d936499875f1cb6444d789ae330c9dc57b18f0a5ec22a5c1bb0a9551f6b6084da9aa351f46a857b18f1a1e5478743f587ea5ec2be7c0c902155f1e9db868eae7b1bfc82556b5ae7a2ed2948d2912d69578e3c687950f323c3a95cd5e325715b360f78ab292f707dc0f5897aa66b4cd480884a71f650ed605983b4927f19441d9893f12a15a6639b8550ab8b00d402b95c49703323466a8a6b19e65a646714b7196e25b345c051f780ae17e48fb57bd85b65772bdbca7b018e2e8ab5ec7030e0e430a6b2cd6519960f545c24d6587a20f3c5e243a9849a0ea261dcc3b278a5af261fccb7187e0d9c6b257b581d25152bd6c6610d955eae97c8768af4730ac644836719bd5e5e1f583230e7d5e361fc8f8b27f95e2e0af9374932b02bc4ca4e139c260bca9a3c93527ed387e39f97c927f937566ea93469583387c5608ab49c3f) (q (ReplayFast.packedGroup 6 0x473a2adc55b2d522eba3a5d3d119a20f545c447059fba062486b46dfa3b6496a2a8c2ff2bd10eb678995e883db197c6674151822a0bdc08f812302a207b41d68391058a024c2a8845b0be208acbe4820f06ee0ce467e80b300da27f4226850b2d325fbc8e743ad8722133426881ed02a2048c08f82f7022a0bec1629257075a1eec36f43ad86ee0ce40598cfd07660eb236fc2c504565f245d2913f0e0a1b7c84741ed87220bec0f6874b09921f641e0809307d203dc04982ff2cca473c7b995e48fb313241e0836301260bfcb3291cf2bca3c4cb79986e8e970e440f68550875b27244d84239a6fe3c620f6c39102a2133426896590246047c17b8115051e0bec082823929aa0fa492b81ed20da3da439d86df1f56013c7988e4728ca0144ae34239899a134493082390e860f7c06687bb136a495c36f94671e7a58ca11cc4cd09a20f0417f82390e0a0eb49b58abe875b0eb42cf874a8e0b024c17f8b27194a2fd469a8d39048e19b4b3a4239899a134417f81050472230c2cf83ad20da3eac9b5873b0dfe1c143ec48c385fe0414b4687a10e9641b47d5936b0e761bfc3eccd81039a4da48d9474baf921b7c48e423989a20f0417f8a1083db167c0fc81ed0aea2d5411c415187220542115d4df12de537c3cb415182a2047c09182f7022a0bec1b1809305fe0ddc19c822b058a33f4a6f80f70aa21324b3291cf2bca197cb55866b0cda0d0c5fc455181265a8a115c123022a0ce4939811f09a20b1467e94df03461eec9c4876882a30ddc17b828f05f60e440a8855108de024c17f810504562f1c32f8cfe8aa30f041b182ff09a213344a2422b9dc238ca0a8c363022a047c091855124c208ac264874b02a21c461ef95b28a1b34447488bf282a34984082874b0e2e5f247c982a504e60f041b1809305fe1f2c0a894d50e220adc15a965d092605f4a2085bf0b6e005428681bf0aa61f645738cf726323d3ca0e47d9957a1f641238b008e9704144f0906d1f56449402e96c300fa073437f874a82a30bfc18e83c106c6024c1f585852bca230c73f81510e7d230e17f81052b96197c461422b8782048c08f811501260bfc082944d162613fc5c68f932f921c5c89b822d07ba0f7c9fd822b25723134c4a4b8d93c241b4b0c8faa8aa30f04091811f022a0d8c04982ff020a134426685510f76167c89d97c90e2e44dca2086952b0a572c5c68b97181a5b2ca40970b1d513606330865f199e2f244e98d80a277498417f810520da3eacac2924d257e3d3c3a5455189a2047c09181152d1a4df42a88781086a10dc2db85b9002a13ec15c85750ae64daa2a8d261020a144c288913b045a1e34be491370aa20f741ef8582a83b430480e924b24b202f488f4ea19dd234e432e8d34964b024c17f8ea101260bfc592537d81265952388cf930e221c5a89dc9e120da3eacb6196190a0244ea388cc212cc21c4415c512593c241b47d596c3224937ce2688df29dc30fb48c691791fbe01647704e33a47a38cc8b853338dd23c626a7cd4f1d22304235cc6b92d6e124a461d3191186579a95fceeb00f9450e7db81891d5942de82e85f921813dcea40986e9cc3142430686b70ded2846ac28b8c93db508c0cf4093812601ec308c15f2cad183ea5c937c885b1e1c3c78768847308e499989b084e30e3c725425982de52120ecd47103b1082616d8959245a03e41a241a385fe0414ac28ba53132459a042d62d2fc225ba03dc12104b201ec11b838f034501ee090811f071e0684042955504b24c04402807b08c25b8203dc07b010a0e3c17d880503420824193832f2baa068412c832f034605cc17d82f7041e0ee416297c9211e5e8c3159142841301ec1c782fb04e210b410485c3174a135639a87bb0ed110b617f84d504b20bdc980936d2d7e42ecc4e82c484e301ec1e0820985f60bdc17f970f283901ee042838f05f6096417b8615034605bc980880503420bfc26884c90c6a18ec03d83271eae0cbc13897c9216e135c2be891d14222dc4a4a820884e354340d0407b85f6096417b81a302e64c04402807b066613e416297c9085901ee0d082fb04b20bdc0d1817302de4c04402936d05fe01ecbe48271085b42dc26b857d123a625c4f64271ab4a594c73087ca80f706940c181051c8e3eac4f0805900f5021608f838f034209640d181732602201417b861104e25b84042427184b23dcc1064085871e096417b81a302e620140d098a10546244c2da85c10c1e0214197832730ee0a8c1048ec30589021612c838f034605cc17d86110e36021461683b8810b0e3c12c930126da201417b81a302e60bfc30898a10546244c2e08ec90b7e09c40d08161010a060c082842d2f923e4c15b95811ec20f7c95f859f2b0a572ac50c611071e068412c82a3010a0bdc0d181732ce64db40c182ff020a135426197c9085a543619782c48c230e3c12c82f7034205840d18173100a132430882591ee64a6a0a1d50d02866032c4fc7bb2d19115e3048456928b33bc646970f12896276be484c2a01b015c03d4fb79f6e4032c4dc0a10901626680392252d864852622ccbd188a0d9c6b65897986a347c1b38c9c985b3234616836719e12516b798ce2834b25140d2520584e201bc01551c1a382454c1619204a3b7462416191daa49b464480f96c32499572e80d918b24925b0c92d53bb8bde) (ReplayFast.packedGroup 6 0x43be23190ee828f05bc0a34d81853e360288ec795224944661ed932e981b109c60649f781f65c8a33dd88b0b3227da07cc67b01f1035e02480d7132f07bc1188996a223093c2cc80f7012658ba883c01527853bbebc38eee87ef0fdcb72407b80f648a287dc231268d24fe3c7893e837b083c0de4ba7a5222e9a871c7332c11436e3758988a0c31f0438e906720c13f2e1cd871a929718d44a54f7f8126473a79bc09309bd115628a85130c1a1152680c3c1041630f20d8c10f264606c23d6cd010f5a1ebc6494d019a021ed464b4f2197de3474690891b18cd3ad6a0194aa8f034d04b288654823b3ad429d85c72f8a13ec08e878096d7448c86d8f37220e448c7bf9111223244845b58fcb022e010c14d829121f6438c2fc8f2130f92dae5b59119a1b63dfc888829f05260a747e590e321f6015c771c18d1dc5441e7bf91110082436a877c4b92b293dfe87784671efd43be5b594d91f9540d6383818d26b92dae5b591209eff448c86d94191e6f0b3c81a4f21894a125c81a847d22313c56021847c96d7436c5b58f1520692dae7909123023e0b0c8778c2716d64442790cf15206a047c89182c3059a43bc8838c272b9a4444250911c9e2b0b3c8914f0b943e3cdc02f8061195538fe00a80ad037d36e611782270409114e9ec96c108a6480a6d3d191057e47823c9d38b06b51e2e0158095250a4cfc7b4471583fa1dba1e6c1fd1b3908c6a09809f04f208c414e829f1ca508c617f83cd0462027c13c80bb05461c546dc861d0b72552238acf0b066508c6a998f0b0f261e2c11883f71efe57343b343cd85363c2c04f838f06520f347348f151b4e3c8401996c4879b1e2c3c98f0b0ed21e6438a953307f208a41fb8e3f079a07f42d1966507860f446434e3fa66e1bfc71f8e8ca66f3a641668fa09e435fb47904f0b817655147858dec8e534b0406e815f2b590af6ab482bc835f1ca418481ae82a7074c01f8153266e10c273fc2611cfe5a320c9c251012600840478089032607e4a28533b84a2024c0108e0324a6614499d47138e26057c1ee839306751c4eae1815f0e26572e14f81a0ab8709440af839b03424d04b8b94d501265132ad9ca93278a297aad2c0930042198c8d7558b81264db405789fcaaf70c0c939c2e50545143e11682310e2d0d46287849282af49cca76815706a224d2a4bd7f5046e3c3a4b9c97327914156a4b82cf059a4152a4bd1a50596417276bc2751dae02dca4b4e79aa4639e2aacc5d3269603e2a97c7950f1a1e140098017121130866108994a9fb3edc0c6926ea27f1a8c3644627841e1b5c3134f279e5644fc79353e9846a5b34559804327d125ee3ef897b01b95386bd8851094db089c11a819e90f729cc536851b14e101d6006807510f552c60118015055a26922e4c4a50b91522e8db93d8a5ab39bc0c392d501015216181840b054551c622d9418a89b010cade541d80b22122a0dd87510454fee04980dca7a307ec6ce53c7aab222129dbd7b930014e86bd282d2a58b12e423752bf841e1edc31586332f554766086981d3115055e01582870635051e0ab8146a3a71e14c1151bf8ebe1d6449895c28e131ebc384514fa29e125c8ab49d9a37e27648fd5113a3a6264a885c7352bf94426ba091132216126c88451d3a2d6474c96282bf059a12548ec526d85060c0a92bc303249b0bac15151db8ece44fc693487390e610c209ac1350225349e6938766a27f1cc43978f94a2770c0c1cb9810a24b08d4b8350258a2a59527b9c39506053da628b85130f0a1e342a789769e9f01140cf4f3dae7e08ea798c23f018e4e8278ccd87293e2f0a789d7db0e0e1c0c8c74ee19942033c5c24aab8e365a8a50eca1d15553aa6b6b83029d03144c1694d81853a36026bed8772fe25b3a484c9091af939fe29e94669c67168c3e284d89bf3602c3b2871a9b030a4c7294d398dd2366a1bdd06f06f534d6375909699ff1144a544cfdad5621a43fc889d2ba6043267bc4612b1533468a5926d20f9119623292da989b52c4b234c47a04a40cc1619020981b00e49e34b35a9fa4f7a2e6cb350b992c8e2e693b729792be657c8ca1048e2c8a57cc24f15f12fe604982ff188d2ebe7ba8e811bf118c62f58630972f1e1ca0d481587e203a440a4b8983420974b864b278c0a1184be14b018f025efa573c57529f12afe9fe87cf0e7d04fe9af9365027e067a508c329291527f602f8102900300c440049b1a8ea137a461d3f72ed653e20f6d5e70cc207b23ecc66b2af5183e15282c48af301f49ac91ec82a30e440a84551914213a20a8c29d02a1068e32882b882a30e240a8831f06520ddc08f836301260bfc08a82f70246068c0b182c529ee1f642a981e70aa2183c15b965d16fa16dc2e3929b0af215dcb5184c9239e59948478ae7078631d22bcc7cb12c25cfc249455181260bfc26896e90af215448479045059a54ba2a8c09305fe1544a7047d9a4ea4d4c4b741a385ee0544194811f063e024c0d184d10fb21dbcb33857d058a5e7c15a47d9834613440a881150246002417b8329023e0c7c0498165009a0b14a7b87d883470bdc0a88329023e0c7c04996672d265ba42f881a30ede0b1415c82b50b7e5e7c461857c83470e2416294f705720ad42df979f0b0626c46f981a29363247495c48c3841e1eecbd54151853a05423ecc585123a))) (q (ReplayFast.packedGroup 6 0x1e66a968d9f0a3e47b23a4c05b02a10ece1d98b7c8e5b37540498ab7019e2c2233bc6770e5a45a416792268e5b0b2c16891908cef413c86282cd21291876043819a8abb157444d447780b661048b943fd88ee463206cc05b009603621fcc583123908de236986a84630cfc5d34229845236a4570836715f908a66218b3c813f19dcc41405b813e09e430e82290546016c118948884531cb41148231086e016a114c2371d2608dc114805b009a1a1430e809f1f2e39347d0873b13d6207c4759414846f016c02582370462016c1fc83fd1bae0b2489b8e58846f016c025801507f20ff416782c3056a377a114c38f0452016c11884350b6a004c30e82370f3255c4b2a85171be6547a114c05b009a011c30e8231046e08a40ce95712d451cb6118979500b5187602d82312a7d17264fd958d16610fee2f1861a8463016c04f827907fa11a4233823107f61344267948487f70fec2e4879900b6116c11b85170e590fee02d846908ce027c13c82a28463016c1fc83fd0c3a0fec11882c50fda0ada1fdc05b07f208a41fd83fd0e920ce415b8e070569187602d83f904520ff42f7939b26561d222e4c05b08d20e3cb75407d810e0234015405b8b92016c03e8ccd0462382203ec5c91cd2016e02d829b0c3a01f46ca82cf1b8d187602d807d199a08c414d8d8e80b7016c707805b1cc60b3c781405b80b637b41fc83fd0c3a1f342528f751d720b0476847cd8076027c2fc987c8c3b00ec04f85f91d261294c3e405b813e17e46f6861d122a016c666804111fa08c440e8e151bc64a3419f87cc80fb22a42e4809f00fa187448a8ccd0462382470a8de3163e0ca46f2407d8b9239d404f80571bda00d403988a904f22c84082807d0fd621e4151832906564b5c70c89991d312c866f685c91cea22a47348b2100e6027c13c83fd29092c8604f80350d0a5f740658b209cd33a341678f969c1f33341188de4975f048415148a99152383c5d78e929c1f0b441678e68922b3b1c48a414b8252052a5d7c2cb1e3517268618ded053e54e40828baf1bae365404f80570b923a4a5d7d539020a0a7c8618ded013e0fe41fe8e0f059e0b046e38ed11d722ebcaef4e0f813e383c9838d8ea18702ec763c2311999369e3ac875f0b291e7e3cf871c907f1c048f642c7858e0b3415f90ec858f436416390c88e930b1408f80dd08d24a5c22d8fcf041e1f7c025946501b60724bc88da7107e3b1c3b882c724be432437f874903124e42763cfcf21b246448c69179006259fa6d3c20f058a047c3ef80dd00965194bc884691f9e116c94b8da70066430cafa9225242a3b1c91350c380661dc416190e7239259fc8e84da7841e0b1408f87df01ba012ca32979108d24a5c22d8fcf1a0e43348b2915d00620624b31935c907f00cc16682bf1b4e475c8ef86ff2c21075641f922e839f073c882903303aa446a4cdc05710921bfc9ac899a8923171c24850bd89724bda859c53b0b65074e217887111d621d447286c90b5a4d320b2c189006205920e7d0b303a6073c85f50b3a126074491150a9a152074c0e89090a1535f1c910501584820e823ebc7d729f515e602c85788c8b10643224fdd80ae00d4590865f2b8d3eee16690d68457603c115483fa5420b348e3434d869a20fa743c65f2e211d4e55887529c1b59741fb4d579ef619743d293808a6b3e9c29a8fde91f73a4447d82d6909f5f244b78b7d2cba447424947ff8cda0b8a2e7c0cb3052173a3e6ce87001a09fa3a2c3910e351bf697c876c89c7138c82546cba9a64a6c00a801729cd13e62f188a1120e13e22fdc9a320d914063e7906c81db405424b849f01da11dc84f84e38cc20b3483690910bc653647dd80330a0240c4271832b063a430c83b818902c9138e81894d91f7600cc8438c5110461fa42fd9795086e10d40f084e28bf7116c6ee90a88a0353647dd96e92736116c86190a900b2376c194908688ef03b480a849708ee14041669715241d037e055820101bd14a601e89eb2836549a280c0ed08ee0b0c166811f2b9a309c8e644f98cc258a223bd0150936125c91c849f217a047c61386de84df549c006807881db405424d80ed2311059609486a525fd03b680a849722de03b4a6c8fdc81db405424f904b009603b4118816481db405486b849f209603b4a38917681db127c82595452166463c03985b90baa14048c2826f0d4a03b48a2426f80e61c148c78e0d06c601640188641083614a437e80ed228a09bc09492c9125a1ffc34d92bb10361f3448685ff0bf611dc36584430e8a213a076c7051c1a5064746814509f2355cb6480ed02a2309a294d17f09f213fcbbd8528a2ff451436481292ad938360d0871b1e262cf2280c031025601cc38285011c1a1f846cf50b3893e498c8255015a02a42cc167917e80f7480c0498f2d2fca3d5c29e807b044e168426f8aef0cea4604261407b82ea24d403d52038b3e1d7c2c251158d32137a80ac11f01ba405491884a124a2080490c82cd22fd05960fe911502ca04d609b81351e5944560fe93faa02b5064a6c917f08b640549218059023e445406e8033039260fa88ad11501ba07ec1669218a3c3177c35184ed1142241cbd650dbb07a436a892c0252ab1143e117850ea24700d4aab512184625b3249fc783127d26de11889b68f1308c43c441a383464fba871c7bb21c5) (q (ReplayFast.packedGroup 6 0xd947588bce96c32d841a18bef17c52d861a182fd2e5a2d846048c050f4a2f4c8618c0297a710249ff8a3c8ed72f8c5e98c0306861dac5eb87c30ffa2b3431d851d17fe0e5c4c14bf7872e41ea5f7c38d0dae302a5e9c76b17ae0d0c1318bd31b7e30225e9cbd317c6102451e80eb0ffa2b3412284cf17de301433587a521492f4e5fb84c517c51dae5f1876b098a133c5fb8c0718091dae6018409147a1dac3da8bd317ee03aca128bee97a72f8c20483ff098e0c0a3b5c3c106860f441e190c918122f4c60186d70e6a5ca43b54c07881228f45848bee8ffb1ff45f14c0182ea09444fd8f4f26012cc61818399013256ba3fecc07180a0d0c2048a3d1662300c3e0825d098a2fbc5fb80eb0cd64334604949f1ef62d84480972f0ffa3002866c66b081228f4075865f28ea26d45b08c010abb52743b9855c96630d0c8668c0921ba18ec59850dda19a30241a1863b06861b9c31780991f960e6c36a9575054543366038c05081228f4126834327fe2d843898bd307961c9c9f18bee980f133c6018409147a131c5f78bf701d60bf45eb87b50686102451e942529760f0c5b0871317a50d9e931846e868743748668be321ba0d0c2678c0286870d0c5f78c0716c20d9c9704c0789ba2f8a1b3d0dd180e0d9c8738acc86cf2fbc86e8be3180e133c60190fd17ae0d9c5e7809924e22d8487fc5632e6543f617e90dca1cf0dac86650dda1ba102418150dd980a437456690e70686300a873cbe321ce13145fb50e7881228f41228c070f5603ac33590a517dd43766028c070f562f8c2048a3d21ba1f245f784c526e62fdc075866b072a4cc472581ff16c208fc85250dd9806096c5f18c0701320e54980851b17fd433617e8bd6a1930f441e78c0928ea2d82861c7c9081228f41c49727298a2d841f283d7047e30245e980c70cba4fb42b38beea12b093c1238b3888130bdc2044fc5abca197c8e74f97879e6192204c40917de3f145f144099f2e0f442048c089f8b0bfc6028f9701262b34123948109922fda204cfc508120f04814c3911a593f165f1902901260d0a6f9c4930e6637ca204cf9701262b3412382ff180a18542048c092cf60ac2204cfc50c2a3e5c17f8c050f66024c56682470812219c47a8bef209f197c347502989a2300a7e2c093159a3e5c4ac8fc49fbb0f44b5c4fc586d60d946038bcf0c5618cc37585929f4319749d74f9785f60bdc5eb4979aac60164b0b41798dd21a0497a844b258e05e44bc97ae9f17415481b4613a8ae184c37e4f8585364982176c2ed06053dd69e58a0e9edf311c16482cf21913da647e95ba8cff19fc181445388a60c0a33fc67f30c5195e181837730c101ee71480330cad016e02d807a8f3f016c3cf484f80b6213a08ec05b023904d602d81349ec3016ca764e7f80b639fa3c5c05b0f153cf602d921686a3016c1a8497380b625ca78dc05b27913c3e02d95a49843016c610419380b6064a0abc05b02ad3c2e02d8f0a8163016c05841e580b60792781c05b1e7925ee02d897a932b016c4ca4ed180b64fa2764c05b237d3b1e02d8f689d7b016ca704eb980b649e2626c05b189908ae02d822a88af016c22b4b0180b62c02490c05b1241021602d80848167016c05946b980b61ae274cc05b31113a4e02d93109b97016c6e54af580b62bd2746c05b30553a1602d93b88d77016c35d41e780b6079a73ac05b2ff9309602d8c249cd3016c94541c780b6071a655c05b19552ace02d8ab2927f016c49f4e6380b6567272cc05b2d39393602d8f8a9c33016cb7b4e1580b646ea0fcc05b03f1383e02d95da9c13016c7644e0780b6540a2c9c05b0b25192e02d864a9be7016cabc464f80b6193a6f6c05b28cd379602d91b49bc7016c787471780b61c5a6efc05b2329375e02d933c9b8f016c9f94da980b63af239cc05b0e71365602d8f6e8f37016c3cd4d8f80b63a1267ec05b1ec11c3602d870c8c73016c31c406b80b601aa089c05b02251a5e02d8696812b016c04a460980b618224bcc05b12f125de02d897692df016c4b7495180b6254249ac05b126924c602d89309233016c48c491380b6244a666c05b2559214602d88508cc7016c331460b80b6182a2cbc05b0b2d164602d85908013016c004449380b6124a11dc05b047532c60d68f8498e3016c0f1941103de025262acc5518e20f0c65842b984e60ae4142834498c329ac6778c61172226bc5f14c439472031c5ae4b3187365fa2317c1732e564e1c598825b2f360c8c3174b319d622cc25d3c2510c5d2cc6b95809330ad2c8602d8251126a226a584c24b0cd603ac67e980082a3016c04b815095c31b4c36d85d2949f016c4ca933c93f7016c1288a4e922b016c0d0808d267922a6a3297909137094472b47edaaca44e49c543bf877e0faa3e6d0cd06e243f43f691050f9a40a41618c2721cd21c6025847c8d131bfc5b5437186e23f143f69105219a0b3c81480432b7a0b0c8734371a19a00d488285e11136440c16782c321ce22a4a82886f10f221c495d928d10aa1fac475879921fe0dc486e91411fba404c4a080e9265a0914a06810c86e344141729565051e0cf4878818d0e0e5d341b8807f01021a2407393f49153441416190e71136440c2f084970cbe44044d197c92f7a437244dc29d220a43c40c6829307f643723f6c11f20521f3688282cf2199) (ReplayFast.packedGroup 6 0x4912095cbcf01463cbcbb288a1120e22ac40386a31e7e177c095913f2a8e24b43818f392ec236aa150c00101463cfc1008f0d059a39c214bcd931c9e38ec5ff84970005028e1508001179e028c0498bd3052e01240fe963b277a36d47b380352ecd0a5e0498bd3179e242c14b8db50d9238ea485c035007e364a14bcbcf0b1a1624a7d88751172148c38182970d921d2471540a3854200044858bd3014636d49228297852e364a4f4c4b9164e570457785a101290a5e5e7803f13ca370c2c6858913325d9c43788751b764aec45c853b0a464c3c38184b91b4636bc52482971b31028e5e780352dba1b24437976725762ffc4f48c051c76028c7204c05a48a5e225e9cbcf17a600d436485ab2ece5dd25e9cc051b91242e5e782a103062f4c6e4890b180b16ac0208d9692172f3c2f2818312160a845e98daf0002163c2c48db5248a12e485e85bf258660e469f4bd38b1a16245cf96dc93d33d2c9228e369217163c2c685890a4a22d445c92bb10ea3132150c001023234941508e4f121638ec5f1888728f5242e5e780010232008402180ad2a36047471b8e4113d2385c728846d1c910a865e78001023216342c4803f13325d9c4f28875117214940c18f0b08da3e647c185ab023a3dc2000c0a11c2237bc1508dd3007e16ac6fd8001216637841618dd88d9316342c496dd03122e7a000c0a1179e37bc6e98e110b16000470091e119a916ae5f188872c0d0a860508dd901422f3c1508d9109f35b74270c879104a5372150c0a1179e01044f28e0b09c2380470885df0542379c38194d710de21d495e88e517c61b246028dfa89c301040508e11179e242c27c976488ff16342c48c0885934aaca6e40a185920284252847f19a90b260508eb71dbe16ac5e984e11c1a02845e785890e8e129c16782c91cb616cc69090e31a3516ae75b80a10b562f4e1678e7c8b573b7c75b80a108fe2f3c0a68bd30b1a54fca4484331f0616ac6dd4bd39102229c464976517a638361678e0c9de7162468d4edf9ce20b3c0504eb7814211fc7da4a498b1e163452445abaa5a3d42050ceb71e7e2f3c0508f5f1dbe372470b8f990bda16aa76fceb71e7e02847af8bcf0b1e16342c480590886220445c85230a4a1bfc0c48f992aaa393a050ceb71e7e05340508f768b573adcaa48f3e81433adc79f847f01422f3c2c7858b0b1a162421a85d50bda3e6437f8523116a22e495e88ed0b56120a75bc47f179e179401d91331eee3b6475b8f5e9db32f3c4f28f990b1a1624a7d886f10ea4aec45c8bff0a46372438182a11e093ade2c784b919c53a6e14f8dc897a7129c2b4447f97a62f3c23f8f3f08b6119c7af8f991c2f553c2ec86ff131911fe5e98bcf0b1e163470b8e331cc6119c2348f591b860164221888110fe229c445847f1ee2119cbb28f830d96380c2538f8c9cc70b3c7384e3388b6118479c4e179c2e116c5e78bd30dfe163c2c685890a4622d495e847f1e52554c1648ec09c2f2f3c70b82cf1ced385e37f85df131a553a706ce7d1d121b2c7414bd3979e00ec4f28bd300762f3ca7d886f2576380c2528f991ebe11b45ff8dc89c07162468784c51a35343e2c78d0a97a72f4c5e785e5226600ec2c7858b08c253ec70188751f323dc446484a50ad212e46878f8c9c072f3c01d89e49a1f14ec6874bd3979e00ecbb38f8717a621bc95d8e031ea211844f28f829c07553c5ff8f8308da36ea000c58f0b1a3804bb39765000200d44518d912546118c2218df49b7f3b043248f2885333a9c14c8daa993704846c84c03980639c2626ce3d088527962c6858913c9302637f852283a717940e94c07a596553a4f2c9e529f530163508ef298073b0415f8f0c97af1f041a34bcf979e3e8a3ead75302561f525e7cbcf1d352f4e2f0953c979f2f4c5eb8f45179e208c43b94d697ff163c2c6974e97c7125cbad4bcf823e178c5e780491abe2daa5ebc2cf1c2e012c08f8bce97a70b3c70b4bcf858656f476c430b867e0c2a4bbcdc101ba2b9c4bb4b618b1e326c2c48ca1098a32221a6c34d0bf92b3615b8e0d12de16fc2e38173255127ee7d38fd7094a3f7a4f6d14b094a455a4e4ceb709e91ff612596fa83cf057c0f342959c0606dc99d41e784e2184414d825103ce08d414a44538f020d120f3c1e7012613640f3947501260bf45c043359dbe3132156ccd31912338453380eb0f520f449fa41e78c22023422981e70c2209440ae819f02de024c010802b099605cc2cf9727066a0a44181868105e60ab44a8433588a6167cb9381e70c22132c128815d033e1ff42ba947501260a7c1488331066a0f7475443359392398c74f871d07ba4e5419a41e781260084009801d02e2079c50044538c22021c3088251012638cc56689ed0b461e1cc018f65004230040ae819f08ea05bc021971b0056130c055845282bb024c010815d031e27ea4f6c2510126008411a805f01f627b2566c29b0c2128f60498021011a021c4fd49ad9dd601fa3fec15f13591dae262846108c640ba1a1c7fd159a0d0c3b5836316c22f5c1b28bcf0dd628f4b268c08947b2f8c30a8bd3180a102451e8b6117ae2fbeb3d973a97c72d845eb8bd3180a1ecc3b587fd159a0d945e78409147a09141a18f2b18120f44b9d865d17c6218cb5c86c12b692f8e1a1876b06c61c6a5e9cb6117ae0d0c3fe8acd0ed6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16246914873912a21cc26288bb013a11fc462c4a519a922ee000809d1d2a0cbc1658f1c90e716342c48d53112a12e40008f430fb611fc04e94f12f5e60343c2878d065e083c43984a5239d21ce25d80010b16162443985eb292e12146ad489580021f3ca864873813a11fc01d8f871dda3e6424a939302551f6e19380008e8f570424787cf064a50f22a1c47f013a12942518f908a570194a5544ef81922a8a254c5750376095c102447f88fe150c04e447f89de00042c7858b0b1a16242f7847f0952154c3ed87470a5633ec6728cf513965e840dd96f91f1e081422795128a57154ca20820b0002116c295474788fe51042c7858b0b1a095c10281bb0e8e116c26294f92a16351a3edc47f0aa600043ed8257040a4c3426297948fb711fc00085ef086a05342a9944104160004295c5ef0a56144c04183e92a8114ae2a9820b078202743bf858b0b1a16246b78d231a9206ec25384c7099208146b98a9d04aa5c0c65f44a989de11fc00085ef10e65e54aa192932a96116c00a8017003214ac45d87db08e2231432d84a90ea313142ba848c895313bc00086c10ef61ddc2c68589119635d41e08751112a12a232dcebd2f5e04b2254c58d0b12348c6a484a9098e196c6b948cb813a16342c494df2636144c54e80cb1a45231600087651f360b123edc0010b1616342c487db0eca5894a3a94df0a2635ba3edc0010b1e162c2c688c50dba04b43588ebd12c223fc3ed48c58b1e162c2c697af118a1f6c2bd48c591fe0e449a048bb80024a4c00c80172f2a116caa585ef2a8602742c785892fca3d5c365853f0aea15dcbd4987b010608d4a6f939f0656130c59782cf1daa3c12295c0010bde16342c48e1b1cee365c0c48bff0682220474188b92fca1b2c29f852b0aee1be4c3d4873813a3a241678f9088ff02743a3846708b600042f795490b1e498423f8d931c6e39244bc81052e9111fe22d809d10e622ec23f844905963c4223fc45b1cee11fc5ff48bb88b622ec2248e769177119c22d80010b1a162445d8885117a2ffc7ac81890a561c1c1958ef69177119c22d87eb1c6a50747ac48a588923d7a439c46708b600042f795491b86365c6d7954f110a209473747db898a351a3a3d795000113be277809c8d9300042c68589065a3bd47388707031a38a42efd77f0a5515b622d93ba8ad34e6c792429994922ffc14c44ef89de150e7318f3e89df4e6c00044e1aa9e2ffc6e1409d800202746e984e1273637ba270c3ed1bb11256355813109dd04ae2ed842e8143176cbb49752813b04ac702858f0b1a16240508def007e027470585db085e149c43a8df5117214940c48d9108c633546718495097237ea04ec4e108da118404e44e1853e05242c685891b2206246768ce9306e2c3223fc1892f8104ae0508def007e04ac6c8847f1bea13847084527980e561a270c5e10b5637ec270846d085e301c70544e18b1e162c2c48ce319d633b429d854309961f6cac2447f9bde44f42c785891c2216ac6fd90ef0972183469f84eb0b3e124a095c0a11bde16342c481890a4a22e443a94d71bb1028600097952a96116c04ecd91089237d2000cbcf0142000404e954329b237647058d911c52208c45d847e814711a4b74409d813a000494b804b179e536421b845b09c204ac05144e19c92385c71b412b889206247ac8e7702565dfc71444498b1a16240c4975917fd04ae2c685890dfe149a04ec11f0002536494b812b25765ba422d809d2f02370a04ec00102564aecb74845b252e2f3c5ff8f5f1eb216342c4954f1cee1bfc04e88231176148a150c45b2dd104ae474881d0002536494b804b179e5ba494d845b0baa028c150809d1f3204ac7af42a18002012c94d85d52dd2116c94b8bcf1d1e39dc095c6ff23d9028e6e18e171b5d027616694451c523c5a000c2a1025600045e784490bca00d405185690ada177c04e976f1eee125427084308bbf000422482a1006a028c095856900923e442d5847d1ed515a60008449054200d45e786c90ad115b65e78e89013a3a522b4cbcf1c8a02747274449825600040508bcf0b1616246f78f3f1e661d1c22488c50ad111260508def179e3cfc0008f330e8e04ac2c58589089215a6aaf856c8893232c4868bcf25763cfc0008f330ad23ca43a382a10b1e162c2c484491e4a12e469f8d3d21c63512224c58f0b1a016422485ad12510a86095800101422f3c1508def1e7e3ccc6d585691e2a3ca22b4c49b2ea10b26030805f132d0a86150812b004200041648f911b7a15a47228e89008216ac7b580ad246e078c0f7815b0cc515a60008f91025600fc2d58f151ed50b265e782c91b923a5402089e51f323b647af8e432aba12547bb42c9979e179425082c9119221d421442a18002028405180411bb104ae095811f0142326a095c001014204ac150409d8bca0272095c03502550b2625085688543047c6f7412b823e028e5e785e501423844702809d894221cc2b440018b120004051809d1c6204ac04981191b56062459c80930b1e1334595412b8542037400040df815a02ac6df409d81be0a840518f3f00022f3c2c7858b2c76024c4db811d27ee36ac7388f29013a1904164848281bf2f3c0518f3f0bbe3cbcbb288a1120e037c95a8f0c81bf0004051812b1c6201245e78f2f2eca229444580df1d82192479486a3823e) (ReplayFast.packedGroup 6 0x138495d886f000636ec48b8f828007000c14b82151216030427092bb10de04ac14b80c11c9211246e1400380021acc04e804926ca016cabe963b1aee0cbc0f18003250a044cbb64003813a030414b80a109c2085405680ab2226000a02dc43f00021acc9b294a70f1a024ca8a80c101420a5c237809d02be0cb491b805b100a153a14bc0c105320a5c06082991d1e105c10a4299aa9e220445c8299085210ac2c685891cca1c1c291442b80020cb470d4429842a553c20bd2bb10de535a14cc2150182149c74782150a4e0304a6b886f25760a5e52482911d65085605080c11e7208546d584490d9238c210ac0a101823ce4aa7809d10fe222c06f92c080074aec437821510fe222c2c7858b0006169c23d42159eee178421440c18182087c10a8e9a843f047c04e421581423cfc5ff92bb10de21fc445809d042a3ddc3248ed32b7a012474a8e4f0bd25b7a10ac43f013a11f402488a51c9d030614f80c083a3027471d811d1c8903060508063013a07440608f2f1b5601645ff888510fe1fac44580df042a3ccc10f963b01265daa10ac0a1013a2ffc43f888b01be018c79785531c06112424d8e311e52568400086b30bd610fc04e804926ca54542a285912a820cbc10794572c6903060e880630182085414c84a11c0508562f08035304e2ffa0e8c61503a2085424b84a10bc2018c14b8299813a36ec6de811d1b690a5e01a8bff00b222143f592cd17fe4aec4378063013a0a5c7b38f7d2dbe4914720429797fe4aec437809d2dbe0a5c7b5976f1c890a5e04e8001023a0a5cb1d81fd00b5087e4248e30842b027434e811f0042028400080631e5e1acc2f5809d09be13647c795850f7625da0e8c09d01761dfc2c78215043e1ddc2c48cdb19a6132c2668cdd14ce500434940c18b1e16342f0849717c6000c95e844310de57c2050c0010bde498c04e4063814202742c685890182228c95188b71492074414c8e311d4e11246d585252a9e010c08c806303063ce4236809a8533030445192a3013a00042f792972a9213820e8c8a325460284000939b2a9e0a6479c40c181425d4c24a800101820c9c9cd8edc8183027400095451c6102862c7858b0b1a028427484e7000a105a050c58f0b1a228c45392a310ea110422185a51c79027606084990142027423f803b0b1e162c2c681d109d2139c20bc00d0b52609c22141d188fe1264050809d0076163c2c688a3114e4a8c43a959b0881030624c80a10002074420b80c10b4213bc2a3847f1c8211242938dbb1f0611b42f5842a893300040e8841701821684277859f0a8e11fc213809d0b1e12e4ae084eb012a18246c790ef0ed612647208dbb1f0e06242528b1a8933074425c854708fe02742c784991c9e129468544998182074425c841709d6167c30490ef08fe0274baa975f094a3722050c00103a2105c06085a109de151c04e847f007638dc24c8f5101423d62277c53b2f8a2c0224cc47f0182027400085eb085613147af84a51a1d10ae2c58ceb0182105c0e880010b1a15cc29d89c50cb633a220bc09d08fe151c20b8e45094610ac66a4417813a11fc21588c5082d10ae060858f098a150c685441788fe162c2c485431f221f6c24c41d1813a105c45d81d12eae4af4437847f007610aa0e8c4171176151c23f809d0b1616247b58e3b03a212662b588c910ea21b220bc0c1082e15cc2a9847f013a13bc24c9757257a21bcac8809d08fe1264060803b00021b043bf877b0b1e16ac6858d212986132c68e44ef8182105c2b9847f013a163c7bb84a51a16132c2629584882f11fc04e88730b163462060c5890b16030467d858b0b121d340608bbd0b1e353404e84c909de34aa060c74d013a163c2c480c11a22105c26497b6882f162466d80c1813a033c3a6858f0b122ea40608a2f09922e52060c09d08fe16243a68ba3094a163c5d489810b1a2ee449485470076105c08280c1125a137c44a844b0a76393c7c38f5f0faa149c02c8f9908da3722496c74d0b12163c5d484c7172924a62c785890a8634442c48543013a1d34bdb84c919b51f6e2a3809d1c9e07447c8474daf06151c23f84270efe162c10a821f0eee16342c4874d041651041e085431a56348c0dd8f3d040a29ec12a8b6124fa21a443387f911ea336c263844b293634ba3a6c74d0fb5243634f84928fb71624676474d8b1616246ad9783098e154c23f809d00021b043bf877b0b1215dc3a688951a5e34cc32e8f772986176c899474d8aee5e0c26385530b1212e498c854708fe0004360877f0ef61ddc2c48e4f1ebe149c6b1874d1acd151e23f809d0a8e21cc3ed8ef291ff4a7c24a48bb88fe027424c84a31ed51f6e2a387db098a343c44ac47f10e602723edc54708fe02743ed8873893212947bb47db813a163c2c58cd319b213343ed85751ba91f6e2c78cd3099a162c66c8547013a375475f96ae8a8f162c43985430a8e22542628cd90a8e00043ed832f28fd1f6e43985430a8e1f6c04e8001065a0cbc998979f16e239ac1678f1c8a8f21cc2a1858f0b12344425c84bd097621cc2a188bb08fe109c000858911fe54542a2854713ee12144ea8929239e1ba42c89635008a2432494c58913aa22ec00094a710a2578c2f5890da58a336a47fc4b910e6150c45d858b0b121444289878d045a15346ad48cb8a225ac428948bb8b1a)) (q (ReplayFast.packedGroup 6 0x4f02013c6b504ea007c33887b90eb207dc1908493004e0d541898353195624d4729805f008600aa013c7b905f236043ef985930fe5134151401f804e1d7c00f4027804e080e193820a804f1ad413a802726aa446405592c106060b9415785d328ea0c84151862d09bd009ea2b86b5064e601c01380ab2b7a0ad400b82e506360c841af4027972e515c35a83213022195cc2c401fa5e20c343ac83210926604418183f50406094420b82c50dae0c84c08830328ea3e6c17293a10d6a0c6c00b8023003e0aec2df86f730aa3b2c01344178dae0c9cc0786b50eb2124c13a947526aa593c1578f9b2bc639645df43f58d6a0c843ac830d04ea37043ef83f530b20c6c96e82af00863b2493943f584ea39e41a9835501f232ac1738101091a38b2101c32130220c0c186832728ea080cc0794d524a606dc73a94cb1f364d3ca64984f24e50c3635a8787061a0a5c18183211df10dc6049830f06050c3617f80210ce10a6694980171ead0a5e16d895926950886174965c843f3f3c10ac1d518720b1c1b84001800220520e8c00107e906fe000945c833b000440941438002088209ac00111c104c63b0875b09250466a6f87652881044e36986db1f1d037e3db91da81af5104128819d040a08bc51e406180c252aa069c1fb0e29030690d8c3b2e66326452e94af0752234410c9482813b340c5388b9519261ea4034d4bb04324ca2007cced27ae33ca005c2ff01561f7c9608f5b1ca500162f589310ba5000e40387eb2e4a2122000c00b000a00fc001858d0b12062429288b910ea10bc2f080011d29000e000800f1b2d0006034800f0006001400580010b1a16242f480c11b8602746d1818b0d3a016c37c85df1abd027604e80c1800a002c0c48112813b01a4007829d1b8501a600280c10312003c0058d8b1b2d003e007829f013a000c08c806903063a3c060c005001600fc2c68589173e04aa007c09d0006002c08c80690306044a001c003001e36bc002800b1cee044c0c5829b1ded003e0018005001606240898e768017000c04e800100165514792400b801e02740058dab023200840348043000a052414d829f1ce23ce4737881d257a037c50094b48017003c00280311ce23cfc628800f000a062401880c10b1e162c40e8823257a1fa44a0807f1d4e002cbe58f290906190479f40c1801e118c6d58e330182034c79495531d823cfc1618e708183224441280c081a73cfc002858f0b161904241800b10921f8c40f80c19c5239c2007c09d01820002002c003013a0004002800f1c6238dc060c5ef00db116c417400f800a027403681ef001e4fecb33400f813a07bc0078001018202740f7809327ed01b6002800f013a01b4049802101a6035c0f180952845035e002806d0126008404e804901a64a0487d40d3813a000405380a9199a0c9ca30954501be3cbc47f8edc80db0274000806d0156599c0fd939b180501b6007800100da03062b68001013a01246bb8f2f064e0cb476e8ef5001e027402481310d561254455884b061a0cfc09a92051d4d01b6007809d00c707ec1078c70801f000c2b48000800b000c04e8001000a1acc007804926ca01b40608063126a034c0ba850b1e2207ec6bb4063813a012400080c10d664d940318021027600ac19680d726023c3c032814281af018c0108049018258ec6bb85a318e21e14b1a40d3813a00043599365000602ac49a850b1cee0afc76240c184ba095c6bb406d813a0004359936500c6030403682252241030604e80010d664d9403180210276012407f978280db027400086b326ca018c036822d0152035a036c09d00021acc9b28049000608ec7818ccd02fa142c77787891cee07ec76282bf1e21018e09d8049012635dcabe81e303de034c079817d0475003e04e811f000a003c6c98e4f00da154c03181d080db01b40608e4f098a39142508d0e818301b47279783000638dc2c685890972112c71d84971a4501b60078d930b1e338c0018e37097238ec7278063abb2221c5f1400f813a000c71b80690306044c70d4005800602742c5858d0b12003c7208e37043e018c03481830182149400285511169018e0078e411216364c0318e490182063414e8e2a80c7003c6c9890b1c820304031818d1c5501a62318065143d018e000891710de228424a83211c49016e2f5805a801f027408f800e80b7181494a400f8042000403185eb042a01b40c6805b013a0124001858b0b1a1624a6b886f10ea4af445088b90a461be40078f510c0a1184034863d164e33dc0df84cb19f5003e001809d0b1e162c2c684e909ce003c2d78483052e3bdc77d8069164d0a5e196800080c70854036818d00c600041968efe80db018c001821f053201b47ac8463052d01b614c806300b6087c236806c8533018c02d821f0006370c6d7846100db0104001809d052e370c6d78069164e36d42d58dc880d30074036806901ad0a5e394809c842b016c089c58d0b122e7ca6b40c18b1a1624060852480b7018c2c685891d1e3a0c14f8d97006a0304292818d00b503062c5858d116a22e4450887509ce16a42174063813a018c1f68119136e000c04e81191cee118c29540a1812626da031c00100c636ec6cb94d710de228424a83271b41018e2ed858d0b1200d42178875117214940c683ed00b700041968e648007018c0608215052e) (q (ReplayFast.packedGroup 6 0x1dde2628d408ed7159c9df976310711d360208fc08e6f00fc01e95ce8e2b197c47d40b591b202d424696d92fc608ea37ed085261e47d2379c5bf1f011bb63d787a91b111b267b78c4721b20b0487646ab80ba251c4244205a8220812354c0ed24b51a1e6e381f51565152605b85490b651a0e3a482a28c9310ec2da8e9e88ff40647e4901f08fe406a31ecf9718ad189e2b48b670222624c548460fb0d25ae2304c0991009142618182930ead0d769c585090fd90d6e1ae835a8c0343ac86a82c32235177ea4a943d1295144637685108b5f3cb43e989a48a2b158459c417d8a2a14440be8cf68b572d64569891b15e506c612681b08b5359149cc415d82ba226a269d52710460034269458d8b1a409c86582cf21f116362d490f321f2163486545a9a1f2047c02595bd21ca0b0c86545a7815a169602592d08b1b109c166858d21e1163eade8f6c8b1b43e487982cf204e1634865955d21e51636250971521e9162e17a987e8b13263431f457f87be36da2b5c567284e4f7a22cc03b006a01047d341c196da0704a4a85d3056650f21afd2af08b218343c9435d95ae0dac60b435b9836316a0bdc3e90c4e34b200fc3e9003e1b5c1b1871b003e1b5c95f401f87d2007a06ac4692cf9007ea3a836302f60d8cc08856b01aa0d7418187b928ae0084ba3801f0db60d6c14486fc86bb515c98f8b972b926184112823524ea1e24c03417b82f615aa06ac56b06c651d406a817b8aee4e820abc7590ebe124a06ac3e9041e094cbfc974728ae1b4cb37817b06be0d74193820b1a5203540ab417b841e05eca27456b86c66044114456997a22b0c5e6453183560a9c2984551a6165cea2a3d06f2681151604980990c762cc4402934119f9150e1cd809309b2026484b89f90c76302c9c7939b16aa11ba294c65d310d11ee1eb933088a7183c748441f8446107a226c25b02e63aaa21ac5d90a510e4e37f803d13d6510c41085ad11ca551a139c43f258d038613984cd01c109ce14e82fb023e2bbc25d84bf2a7e0a7c2668679012609cc21a8f9521760e4c359891d2f5e3d0221ad691178e2b6c93743938cf21e3c85d8f952d2a1acc4b0427384e66014972818d12b9038617b811f05fe5a0c14e86010d06193417d80e1053e2bbc21a8393089a2bbc3c782ff28ea1a0c3268cdd2e2e33845ef8c5f2dde3222226c78f2d5e51d40498fb724de0634b8b8b2516222bdc5858b192d3e3c021c9c11f05fe1804341864d058a2bbc09182ff053a1804341864d2d0a0bec7a3970921761d942c183250e7d0d9ebd786b32c25002e17c869d05fe0e443ef863905460bfc34e83911d62565c373800b0e36008478a845286a311bc2f78366843f012c94b8e3883ef0e4c229406780ce59020f5c7af0ff9040e17f80dd0d3e040c17f87df098e42f4056930d0a8e16fc5aa84590a12261417c897a82070be422d82ff0ad61184b2587df0aa2133c26384630a86087c08181eb2b9a381c0f485892f52142c2c541eb8a86118c230845b098e133c2a8856b0d321a7c10f82fd05fe1f7c08181c9089a11ec0fb81eb06a2493c2a2447baf520bfc1b180bb0ad20a94a988e1d249e442c2bf8509068611ec56e916b13260fb4166923a88f7517c23d986f2afe15b6a0686a8889b0bfc3ef81c908b216fcbfd8544843f15ac22d82ff0aa2133c2318543043e11342b685898b1249c4169456d8156029c00a97a71d32381c2b6458985fe37043ef838f0301087e05480ab0ad6116c17f84612c961f7c0e48551099e131c231854308b25ea42c4850b0b16573410f458b844a072495291cf221245ac61183ed23c9162605580a7002a0bfc2c4456b8aa2133c263845b08c6150c17f8e5303424e2c2b58015014e02ac056978505f21fb428585899d32381c2b4456b85fe0374263845b08c6394c9c58461271a15440d084cf0a860bfc34c869f05f21fb408185090a16381c65585470926493c2b44551898e118c17f80490aa2394c06d82ff01ba4e2c0f789350a160be43f64551899e116c2a1856b0aa115b68898dfe8ad70bfc0fd81fd0042248463880ab015a15a688991ce8aa30bfc49096688a8b592c10f45438d3a1efc2a885430aa2118426397df0a89154617f87de8a8f192c85e45438a8615161c895968a871e3437484568a571a743a24527aa561c6a291cfbd1f4e0b347d8405f80be130a278cbe723fa29c2276c015003a02c404d44e9a042436424f90d289cf453c8a544e183163d3224cc03318f1125619b83dd12a111fe01e89eb10461a6c40e88a12ace13b42af928e88f7155ca3b84499452620484c8aa888870d5c11d44418e6e153427896f8885709744de4429815652d220bc6cf26a24b1a1fad19723350d5659d8b091655025e04b846f0246045426480952fb208ea1a9c7950d320bb49f34313a40247ec7fe834121f10c36379912484eb0fa400f420385ce0ad200fc6db003d009e34c8492803f1b5ca3a801f0f72009c1018759064e0c84c0794df302209d49aa897506223e6c2a982f9061a3604151987f00260144949964b07722b247db90450d0e3ab2186c0730772283c5648a9125121ed4b3242758dae1ad400f87b9004e0c8419394df301e09d433892f128ea0be418693a112a2008c15a82c4861b28f45314027803e009ca24830d1b824e22186c027003e0c9cc0394570b2e) (ReplayFast.packedGroup 6 0xfb49204adb8bc659b216fcda505bd156eb54855a95af34141b58c949587024c17f862715912a76ab78d1e89c7138c860473d819a3c9a1bdc3dd2c1a0c44b27828924d21cf41bd4a498ace5d8a51ed8172f9d28a6206830293cb0b649d9810a93c70bd41a149db93e63c824ead6cf0e39272e1f29330938b09540dd946301a6081a215d0650656438a0cbc80526da10aa0c8c093032e064487d461183ce184404c8c929387057c4fc49b782be11d206bc15f01ad1e2e2b395f907a651ca06dd335136d034e1478389023e012423e81fb041e07f40f181ef02be02ec1b1832d063e056c1c880d301b619ecb51966505a61e2c055982d28fa0be426389c325ce0ac46b349c390c24c2443487f9068661bca1995f714a9036e08f81fd03de01242d198030f0e0c0c2e280da937b17e443e9490936f3ee4807901a83e3008c0f849978bee17e48d6448189361202071c0e304324b7c179497b8d6a3d82160c9db05820b0c167906a910317bcb6d464b8b8e4a74325452f8a5e626a41fc39b1815187644096d082e305c430e479f8bb220fa322c6e70f3d09ae135864492ef00944bd4929812625da376c2e51d71171600a892883b70f840ed4037981a00da145c5c5051519263d986ec88bf117c32446bd89a20382101c0af0405126602084988a1f088c28740b3845e02ca1dbd4d103721af41db4993ad262bd24c6c025220d26162ed9592921324242494085810a08ea4c0c0211d6925ee00e8e3e92ef089c76849758bd63b224b0c7b71a4d1ade35b8f028167088c059495d86220d620f2c1e52d25251e7b08338925b15945ce48899d3e4f6472948418196033c519455d8cd603ac2ae4747aad65ae21d4c3a9295e086442088d08db30ba415d873109251b563368971302a02ec2a994468ce31e9c919455b8ab62eda2afcb9d0abe34822f9c3d50486159432e8fa10ef24d5a2dac0c725e5162e7078f4088830f9448243678f7a460ca3c876883b752e417f8275284105d637497790f7e536c4d386d50ce2124a09dc1890b19011e10280472efa473a023d77d05fa0be402382ff040a110404c8e4b0c12394c0a4939b270a1a6434f84c70b6a16dc2c58b9d06ce31a453c8c9d295260340ba87af051a04ec00e848f1d8e154c97783c12e26076a2c5c25124e2244a220d4d92e950a860268f1a808f011c150820508b65d0c2658bc685430a4415081a086cf29f46528d3117ea031c3da83cf27f1011e72980472ee5081610f9543125a1c6c2f7929b002a004c10297390532134401098772d9e419c3e084c5268211a42c583672e12088c4c2878124e61b621b3d543125a1c6c9cd9651040a13143e0973920ce4b3c2f7929b002a005c2d08367066211a40d098772a5e1344267844124ae07e2220d543125a1c6c9cd9651040a13143e0973920ce4b3c2f7929b002a005c2d08367066261dc26880210dce160c22087cf2b820efa220d6512f1a0faa1b3c9510e8e535415cd78d0b05081649683670572538c10242b9aa8624b41b3845b2d9213fc38d85ef253600549cd88bb08d2041415184410b7e0ae45c6444185460bdcaba4367aa8624b438d939b08d206847a04205aa8624b438d939b08d206847a09543125a4b3c26d871b0bde4a6c00c8015002611a49cd81a12ca2116c37c96c90dd2020c4c18367045a089411a87a10f86580457c94f1088208142f98b9d1aa2251c4448b290b3a236c43593df1939251e87b89e3129a3fea4a0cfab25ca061c364492daa7e5e5438d458b8b160a8a1a6c5f9069914d6205936a8a47148c29a82cf0596401a494c02301562692490c0e92afe4fd448bc7f10eea4f52485d1a924564044ac78e27135923fe25c8aef2b8213ac2d0859f012a363a470c0cd02610b2602184291d460b2445047ff8e063db2095c5db02551a4e33687f10ff24c2448086930ffd236613c98128d2709e415186150d25232693e93cf0dd9231693e93cf2b45157e2af8d188db3418415142c1a17e0b048ee428b8b6a16fc145932086031f043198591060111660c88197047507de22c8de91fae00bc820409b85365c8414f829101360a6c9a088bb064e1b64368832f0242008433e922d0ba607dc11780fb097a04041dd82b50ca907de36c812100421b4404d829b0cfa48b42e988bb065e130c32982c4813722ec14d8121004219f401680650972130423197eb01361c740ca818f149e07dcc31909a80c3063c03048bb981a00dc930846b11763e1460680370a4e498245dcc0d006e11a493040378072410401b90ce8a634c2442b85309173005c009838f06ee060245bd7a92d7d22d65a4811f184e3fdcaae8ff7116a3fec2508ffc916b3ebc7fe82cd2e2a3fd238cc4932682386438c48ab806a1784415928d10ee23a4218865f2829229e36b92bf205122962538b9c914761144e148a1841e4de405581e303de046c0158dad05ce002244dc0991679205640a96dc912b1e5473084c2910f583c440961b23192206166957690ff1f347dd911e90f3021c6eb47c7a6621f1c79b405f80ca017a439c24d109719b4074927f281a0b82417c1a1041e10840218a00886b062421a481590f21fac89148139b4e4e52095cf63291e04aa403c0931ee51fb6888921b17091f6e081846e8fab178c8fc4793942e2cec57e95b116551e266ae81ad26511dfe075877b99de)))) (q (q (ReplayFast.packedGroup 6 0x32e426f8cb70c76599430a829d1c96057c5c185630cbe4eb2187cc8d02ea32e430a84c5195219ac075830f28ea2e0c064823f021a1fc444c84b512fa11c465a8eaf13690c3e0758cb90cd605d465e81ed0f4a5b8c94c9327196a24045c18ae7113a1e0cb59430182be1082121c9b1038f1b5c29541a78f6e041434281e704ba26d426c84411706069c5d698352fae5a9c2608dec834f13fc082868509b209744da81e70042069c1a1838716d21b8c0b681c730022194458884d29ea09e4b6085b31b3a4b1c21f850708660e6c93741c783ce1a0412e89b506c61b5c9678259304a1b3c180862b055e071c20b41a782ea092c33687b302f303a4852417599aa27440ba8d1d061e2e7436a8d1b0be634840bc8093163a162c54e417982ea34741878b9d0daa346c0d38a7901ba5d240bc8243193a0e2497282f5054a0d0c996940d303d090e8e7838f106d05e65ce85f31a42090c3d88cd50f6e0d3464e96d52ab652ecb7893f910d208646858343101e075c0bc814913f21fea1a6ccd50c761be41cb8a89040a260c8438c3520fa345c17a86e31b9e05b41a185f506991b5666a84d1061e05d436a96e72daa327468e8cd514f25d24b7889da8dab1b5464e8175298a0f5c52146d5861e2e740ba8d1d075a069c66a8a4b2da50c3e0ba8d1d19aa0c3c64e86d5109e51d41238d21075a0f44b5c8a4b8cd6276e2628d0a8dab0c3c64e81751a3a069c66a89d11a362b742a986d50c76270c3fd89031a4258c436087449207536c36b971c8dab473c63480990a810c3e0ba8d1d1206276c8e7830f05ea1b524edc17528ea1f244ed8a4385ea3c824edc38913e5240e0ba83970f860bd4c0889da82eb069c48182fd19aa290c58e84cf02ea002c54e4a4399aa0264267815f2f5227e4634417585f20d0c64e869d19aa274426784c71a362b7468592e70aa621a443080d7113a4c248e787fb289657dc0ba847118ce1a54414490385fe29e40d38b9d2e9208fc17e8c9d2daa100443487f92afe290a0d3ca4b193a069c17e8d1c834f292c64e81a7012629e417a83430daa0c3ca848b9d07b626bc63346d5868619b40498a7901d21a1469083ad1e42527c5ce86d503ce346a0d3ca4b193a0d8c66a8b1d05f629e41228a591a3e18ec3e189831a2e05acb968b9d2e92278c074866d135e50cc0e8949f18ce1fc40d38d21261250bc4814a8999aa18ec1c04a5986c6292c64e82fb14f22c743428369186a0bd42b7834318ce3c844d798111739292e66a8a5914f20bfc04984091a3a2c74336824706ca0dac61a8d1f0dd618ecadc8a4a94b30ffc1b18cd5020a2a2468e8a59173a5d24b6a8b11163a0d941b58c351a3e1baca7190971e812c461258cd5099e346c3da94bd297621a47258219101e05240eb4a5987fe335452c8b1d06ca0dac61a8eb11a3d2a261ff836319aa27443428a89173a2c4458e801f06ca0dac61a8d1f0dd60dec84b8f211a36614c3fd4b1199aa296604c89c302be094452c4a898f66092c1b18cd527c2556c06394bb079e21a410c880f03ae05240c38e4b163929664169896949734841d68fdc82bb057ca56408f8112023c0ae454182be5ea2002c0050e1e1502057c0af016e130a060cba5001e0274060891f16fd28c674f88051b2927563e189d4921b137c88a890c8853045c214493795223dd40888a0f2746172242dc9410582391c58e84a109460fb48264809af8224da269c5e30312134c628477381ba1f7c0f38a1e875315941d44539835a0324a878e5f10121dcc45f85388abb0dac654447588ea216c61f44758452024c52583630aba01cc043808d146229643da93e13096057c12884751cae154ca0f4a598452157404c8c8c94870be41a14a318452157404c80bb148632322aec2290126292c2ae95eb06c60be41a1869d054609e4518824d14b2612c06394330fe24c249d38ca9098e323252cc363069208a2518ca430452024c5258363018e28c2521c55d2bd61ed411480931496093417c834328664fe43fb83c1079e2354c25859d0aa659c2518c3493095216e42d95eb099e30b22aec2290126292c01083630aba216c41b984b02be09440b88a6d1c963004b5f48378f66092c41b485b8aba1ecc11480931496092c1b181e7309620de063955b079e21a440787f9021a4f8410c807303ae05240d047ffaab6219c47a8863106a21a444b87f9079e031cb7887b30cbe274c42d9425276a5f3c347866701ca0fb47149771095515761148093149632ec3d587ff03ce1574c258343047e03a433690a5312d1ffe1148093149630fc65d87ff3096625c32f85630e0e4eb23ffc22902be0d8c7258c8c8abb1ffc616822903ce612c12e8093149613144da9897195232d432f855c8fff311441b87ff187d20de114809314964ffc5c184dd18591ffe11481e7185a3114c2582290126292c1b180c71462392c26795eb0ffe159cc4b47ff8cba052461e81df101a202c407883710c6248c16b955b29ca0a9465d8efd2f2e1ffa518c2290126292cc258c45187e4ffc17c95ea93ff5e3c47b484f83ce2c72305caad1512290c51885cb14b111364ff833a876b19441da40b984b611347b287c905fa0bd44d480931c9613640d0841f0c160084536891503ce067c0b7884f0172121c25d89511892160a580c1cd059e41c257ad7c92cee017a579d4d92322) (q (ReplayFast.packedGroup 6 0x5d20c2c16b020e06140d981a683af55cc97541b380022fdc1ec83e707fe2bf417a84b5068614743c8891b18e5069e0b580010f860e5c17a89f330220d0c63a891b1acd061612187c3072e0bd44f9968682d711040b5818513c61f0c67984c51eca05d4b2f8d450aa635840d981a718f506160c28001020e05d41ff8afd048a032ca3589e2830b05ac3e1818514aa069e1cb89f2830b075c000416b8882000448283d702d62a640eb8a5482d700041ff810715fa05ac48283d70882061463d89af13c5061611e87a5018e1974a1b89e282d724141eb844100022edc0eb8b72820f00041cc979b020e06140f38a2d02d637e40ba863b034d05ae083818503ce5e6c1cc825b0f860bd40b58bb6830b061485787132f360f0400081dd18f631d452a93b10ac205d20eec185215e0bd40008343054e246c1a180011532359c43980732861075e48d89e2830b041c17a8a2d1762093400087b1068619b407490a502e9041e0838001030a0e2c0e4979b0782359c54c9469260906164f1979b301657342a98399020e07241e09749017205240ef880d0fee0e2c54c823f2865041e0e4979b0732096c3e1810705ea05ae1a180010cba602c2a9862f07820b6c336892b0a8a355c47c872511ce1d5436083470e3603d414f86e503424db41918e0918c2387c675410780020bd41a1866d020e60cc54941078be600061038bb3000205ac1c881851676075c65c8cef0c76302c69a92cf0d823a746b587a9020e0624408817483af05ac00082071766531422082f507ae35ac1a18c770b961dea0c2c00102d6081c5d98387152a031cc058553030a32e44d4842118ee06ac0ee418582d60004c05855304ba0e441038bb3070e2a541e780690f5235ac69c85731b361b5c967934902ea150c6ae86e7107e0a7c29c8a3126da52320b5c58b1ad6081c5d98387152a031c6b1816b197232c46ae87330f6a0f3cb808869101e00043db86d70ed20f7c63b92e902e905ae17a858b1ad600040b584b519dd05ae1c58b3b1aaa05ac1038bb3070e2a54063823f068607440d581ad18ee35744e083db2f3900061038bb3070e2a541be84330b6a2cec1038bb306fa0f546b48387152a031c0008cb906d6041c0c2856b02e9041e1c38a9519725cec43487f9040e2ecc11f810704320e940ba41858b6a062459d400186fa16d459d820717660f541c38a95018e08fca6283d705ea31dc1a181ab0e4e50b4074800110ba203c3fc81d7030a041a2dac20717660df41ea8387152a031c11f858b0b6a32e417a834301d250cc3f88531135231da2dac37d040e2ecc2da856702e916d61be8387152a5cec434820717660f542da458b840e2ecc1c38a9508670ea46b1437d9ad2081c5d98387152a35ac219838b19720f3c3d7970110d2235c1be8d630b16164e2b181748b17358c1c38a95040e2ecc11f859c86fb0df49bb44339ad635a4af284332dce32e2219c20717660e1c54a80c7047e0f3c3d7970110d21fe43bf810c86fb081c5d98387152a154c2b98788860b18ccbf8420799de0e1c1828b3b03ce358c219837d070e2a541828b3b03ce358c12682070aa61e9c2ce88db10d60ac2182c3051972162c6b194751ad60e1c54a817528aa03ac3bb458b8b1616640c195e5096a231a2c5c599030614846b488c70722162a219c4331ad50a560af8294840f081c1bec3051971081e1c38a9503ce358c126815f04a21ed40ba82071aba15542ce88db10d60df42038d6a86fb0e1c54a92352e6a31da103c17503ce358c0af82510376081c2c9837d1ad5164e1e0836088430f541c58d6a83bb0e1c54a823f03ba20343fb943313c50df60ba837d26ee358a1bec38706fa10845d9437d8ac60e2cb998cb886e315849444305870e2a540ba80cb05ea0d0c07483711ad60c1459d81e71ac60934295430582ea0bd41c38a950686032c122943302ea0bd41b88d6b070e2a54065834301d209142958d630b261f241d687f50fe6213441a82d7054a0a9c63b89f312ce0df41cb83051882521c6b4459387825312295c7a70ac24a1a1b8c38728ea0dc489d95e4870f0bec2c98cb90c860e1c0498d630a5635ac1f488a72bc90e1e04985f505f60e1a2fac5f5176605d432192e11ac5190e2688cee8beb0bec65c459381260e1e1c38e9c8b17270c59d863b28a635ac38d8cb90b163a740c592af0c860f4419387cc8b1718eca2997391ac635ac295c6c502e912d631d839720a110ce2cc84212bca231c67786d70c764cca210c9f102be108414d8087013229b46008243226910860af97932f5235a428d8d54874b03243c5438796760d8c4f8840905f632e4123836b1ad210841d28bb3070e3504219873d1ad510ce15885cb10c231dc9848311274e09e4c1743a596760dac6b4824706c627c41bd801f18ee35ac1e182a705622184984885705ba0e9413c8305305d108659d82fb19720dac6b4824708120d8c4f8821901e235041c38bb306f6007c63b8d6b07860a9c39394c105610e1e37582fb197227c41c382930c6618acc178593060a0c446b58b3518ed0e1e59d824708123cac6b582b110c2215ca168c772c3e1334463434daba20a5a187c69d0c2a32e41878a5f069a32320bec7c10dd205f473f8492869b1024336809315fa26cc2688cb70492352c71096650aa6240ca2f430f8d3a0c3c0ba81050d3a) (ReplayFast.packedGroup 6 0x83c070869d00b600142f58185023e13442108b1d0b8e41149b782c4830b00ac0388185024a119c002835b2cce0c3a0c2c07108ce00ac07e8005053e038434e805b1582061411b435b824a01c4015820f01c21a7402d842101c21a7414980fd2a6e03e49fb802b00b6001414e8615064e0b4c33996030772105c49b430fa0ca1eec262848d1186411458e4237824a0384193807108ce00ac07e8005053e1a7402d8293053a06cc8a59127229a452401a8809078e4544bcf9514830b456c8ae91671faa00d42f0855f085d0496038846700560a7c070869d00b60a4c0c281251faa44ac8ad91670f9a212401a85e11dcd0616038846701fa0a7c070869d00b60a4c14e8615036616340c480312296449c8ab914d0bc210bc8068001061e21bcad895b6824b0a7c14e897f000a0a7401580e10bd62a9400f80fd052608a4b06818480e301c4070869d0bd6548430185b10056016c00286972caa4194b09407181c20014b51402b81c21a74038829d01c21a7414982372c0600ac1e080fd000a1b0430a83bb05ee048c08f8125077e04442b48ac3065e2c8c1f494d5185210cc1ad43bf824a0eec264802b01fa1a7407080050c2a0efc58e8abd0fca14844eb43bf853a001409283bb023e119c01580e1078203f48428553278a5992092c3bb023e0a742f580e10d3a0a4c11b960308ce00ac07e8005053e016c360861515220494842832f0eca550498c8312824b2a4457c8abd1a62049461b43bb800a038401591cf0056001407e80e12cca1a7401580e1000a5794015800501fa19ec1e08615279e219c47a904e846f15ac015c32f000a0a7c070869d00b617ac149829d0056580c2c583bb08ce1344262802101ba08dc58e83bf123a1f3c42d458b8bd6038434e802b00b651d434b8415a8ea134401083a4877f1d941d2423781fa001414f80e1053a3aec45182368777038434e80708057038434e802b08ce01c639c869680570eec1ef841507be0f7407085eb064a03f4002829f0d3a016c149829d0c2a134426280212a6e03740278071077e0abc990802a80e308b41178070877703842f5832501fa1a74149829d07760084a9b858b0e721d943b0875b0da6252cc238de50c960a5c32a458b8bd6038434e829300b603f41dd9537082e001414f829d0c2a081c015c3ad045200ac7fe43bb8d3a03842f584d12a421ce49ca40fd85ea0eec2c587c901f9162e2b582fb0d3a0eec01080e100b617ac1d245179b821f7c0c0912087770a7400280e10d3a016c17d82f50776604406e83e526c24cc4112822709b60b4c28b8513311a22522b5c0e1000a0b4a2afd3152fa10eee2af83e5053a157cc0882fb01ba15ac070869d05ea008402d93612662089c26d8421311a0eea2b5c29d0bd6038434e829305f6008402d80050de64c8419293312d21157e2f580e105260a741034545831a148a210c0e1000a17ac4a586b31d7a0b4a1dfc5eb0c5a0efa20ac69d01c218c207ec69d01c217ac36e8631098a193a070c69d0c561c3c002829d01c200842a28345082a0cbc210972702b6058ca9b80fd0a1110864a482c4882b18ec07084df08420a7c14e80e10a8a105499897311281105631d84148a8b03840108e15053a18ac387870b2a021c62070c62b01c2151419783c48ab73eac0c692e481c318ec385870f053a038438c4545884218ac14f829d023e38644a045398ac22c72219d62b0e4e23e4473874e884318ec0028b0c882b0c0c36784d8878b047c16241b18cda03a40d843bb8cf2613211bc13b0365088608f926e82b30404c26402b8b1a06243c94005853a572c015829d000a1a740ac93492c910566015800502b21bcc398859082b3001434e802b012600844ba937709bd001614f829d26da201401580930d3a0a4c3188159044200120acc29d02b108863c7862b064e008419783bb2a6e08843ab8344800b0a7414f869d0c6218ac9b680930042001470c8509053a06840acc32f0f8d00ae2338159078a0a74015863b053e4c0ca30825b0c1218b417a815f012600842f593792f925a6411b84151eca31a220ac15f065e262c2c14237923a0cbc6b8859f082905661e2802b0c760a7430485eb02b2057c219832f28b616148e54159871600ae21086d3078a05840ac829d053e4db4049802112960a4ca9b80f9250208dc01541258dc20492210c3c5065e0a742f583c50c7618240af84210867154c36e95410d6215342ad855e88430f1431d842105260a7c0c18433053a0f1431d829f02be024c01085eb02c255042c2825d235e160c14e86090c5a024c01085eb2d3225dc24384418f9e0b12219d0032342488c1fd916288430a74304815f0bd61b74a4a8b6c878b0a7472543a18f8a4dca092c709024a0e821d2d5410cb50e665108aa90a422aba1c6c0dd0a450e1e107804b115108c67f2900b04623fba1becc5110461fa41fd8d9f234d0b1e16387cc86eb19ac97e93da868f1cdc86742079ea61bba0eed4570b2d06ce7e988b51f5d069e2f487d4830b2bf457683c5157505ae1ba8946820f278c0b58185020e2ec40d38001036650146b341b387ca229a083c1a7000205ac0838185036607744f183ff15fa4ffc4d787910a3a31cc36b918283bb0004083816b030a069c0d9838d0dd212d4b2693ff19e506cea7784b51721069e4f18185145a05ac54980013126))) (q (ReplayFast.packedGroup 6 0xaf45c64019a526006400a811f05f64e6c2f7807908b61324aa1802b0242024c32d804f0aa615ec98d83c1064a38849e28abf020a0df417b82b4809f047c9cd820b07824a4c5038325288201e42f7801908b6196c01682fb2a8600ac090809305fe04147a08e21118e0cac745865f2cfa0bdc761804f2c6e0df203cc07902425e543a44079aa8600ac04997951555013e4f08fab12f241b2015c2fb09a2047c02782f700562f7c2668cd30cde03c403c82ff19ba3224049958528ea2e74aad83cf10c24c242988e9118be0a94972857f2bdd01e617f8cdd19121ecc0498b1d048e3b3435396ab2d7230ac13c95ef078258344538f5480570bdc04984d104562b1c2668b0b01e201e417f82fb15ee5a2458a804f024200ac23896fd11b20dd2015c4d100f208ac17d817d05ee047c2668121208a3edc015861b016908ae0be804f023e0484a7e8121099a047c02787cf0ab505f603c804f05ee047c26882fb099a048417f9543054609e4ba180b502fa2b5c32f96e91da905f617f81052d1e481c7fe91fb2112455c2ee802f2c32147c2bc40b581260bfc57b8b0b162a2b1cb448e8680f3013c03c811f099a048405a8fb70f9e3eaa05ac0b50f82047c13084d105f6133404982ff02fa41143e7822b185e197c723904d0946033c16083bb0aea063455b422b809e08aa015c1a50056592a0bec0b50f82013c17b84d105f6024c17f8105045630bc32f817d2682592c5d7864525ae0144146417d822a1f0402784d1099a0414002817d052660940d2891929fd08ae83386eb000a03d205ac04f023e133405a80fda4de03ce3e792e4816b013c03cd54305921c6a027c4d1009e0e449be404f89a204843a4829d023e0bec2668105065a0cac0278079313e232c105974301fa2e949129167200e46942ee936880f3013c08f81210e920cac19684d1053a0bdc13082fb2f2a01e405a851311fe03cc0e7c22b058903ce17f80f2816b048408f874906560cb4268807905ee0bfc19094df016903ce5d29585211e2dba05ac5832f3e5a1a03cc4d102421d24bca859f0656083c190836304c20bec26682ff28ea1d644da86db019a124c6f186f100f208b4acc85c3128901e626881210e920a74b25804f023e0cb413084cd020a115405a805119aa3edc8a180792089013e08f81210e920cac196839109a20a7417b826105f61334bca964b009e073c2cf80f3136a033408a8dec81e7083c17f95412d0603ccbf292530b0503ce29e853f09e6124c07986b6839f627c10580fd174a073c908900718721f321dfd47529aa1d021ddc4eb2b8212341d397c5047600740118908876303b4afd437d93c241b43648fab06820ec21add3990b5256fa164c4d12f2905f635e84cd02f908de0fd80d3266108c60af801e820f0bec0834117822e0b22103cb452cca173456741a7a72a0a320c2c2ff17920f3c66740038312149400188bc825f1a743ed412587721c1c44340fd85fe5612070d7190a1613f2058c0930042040452796c080ef065402281990126008405884bd1bad01c6329875680b708040fe8330800b0a7400280e1052603f403b9603045204941f6807709fe04940388467053e038434e805b05260a740d981a7233a47cc0198df704ed01de097800501fa0384659802b0d3a000403b8a8e825f01c400280e105a6131407e8cb300561a7430a812f0002285c9d28b2a825f00ac092807108ce03f414f80e10d3a016c1498033030a0fb4097418580660fec30d85e92a6e0b6c485412f86fa46a203bc12500e2119c14f80e10d3a016c149861500ee062c0c693a507da08c41938fc680ef04940388467053e038434e805b05260a7430a81b3034e56c403b827707da20748ce95b723e500ae038800501c21344169829d0bd6038434e82932c0601c4268811f05ee00ac10780fd00b600141d283b9003e2b0a092c07108ce03f40708293000a0a74103835b2c060eec09282f709a22b0c81e89ed239d04961df83bb06b60614092807108ce00ac107829f01c21a7402d829d0bd60e9436983c71e8608dc09743c7877e0d6c038802b041e03f4070869d00b617acc218ebd0a264dbc11a8508825f0efc14e80e105260d6cb0184ff024a03f40028f43159204ba1dfc3bb00e2119c822817487770d6c10381250056083c070869d00b600142f5811f00921f4c91b8d770a210d6e1038185024a01c42338005053e038414e96691dca27ec0c6830f93da40f211bc9fb031a4212103c12500e2119c015800501c21a7402d85eb05260a7410382d3061e01c423380e10d3a016c149829d09fe08dc8a5912722ae4534232903c846f17ac070869d0056083c02d8005046d0c3e2f5829d000a038434e829300b600ac0388467024a081c10781fd05a613fc0978237803e0e92097c07108ce0a7c070869d00b60a4c14e81b32296449c8ab914d22a600d496d92cb025d081e26884c5082a0c9c10381fd308e145a103d47528fe04b4772848b20890616092807108ce00ac10780fd01c21a7402d85eb0526001414e8185046e54dc1879475098a095c20a8b1d02c65a94096820712e600743ef848f20890c3e07e8005005601c42338125030a08dca9b830f03fa012423e916b16390c3e01580fd01c21a74002829d058a0ee4174801f0f9639a211bc11f09922c742209044830b01c431684670056) (q (ReplayFast.packedGroup 6 0x64015809305f6047c08a812305ee025c1478079016a1f3c061822107720f7c38b8ec302fe37fa061c4c90f9e048400c804f004a00ac04981051586473c48e83b11f6e411496a8ead0afa599ca8882b4816b025c147807905ee048c08a811f05f600940158093016a2b0c14391cf0056009403c8ac30992013c0668019024204141628fab1c8e41b4061904501a2623c0da40d1ab82110c6d440c3858a4b54b6186c913c20c8c1af40b5812e0a3c05a409785ee047c17d812105461a0c1c8832b06420b142648025003200ac3e78097123a06ec2be979f0c79025e0158f7e80f34b3c027c2fb004a024c01580f705fe01e404b804f1b0a2f0466382b110d2218c44b88351a5e033c2b380d0809f00ac01280971aca01e404980f7009e12c406d8b8519963b8465087a52932159c0c286911aae240447c8723101e225c41a88e70186077c25682d90eaa5dc44f541858cda0bdc5ec40db80565ae4493877905ee2fcc6098b630ace14a2027c02b004a025c6b28079012603dc0278b85199632b47708ca10f4a19ac2b38691120223e444b883501a1013e17b804e812f009403c809701b6024c01580f7030a073c01583cf2c6e56ac95c84c91a29073e0128093005603dc03c809701b60614a3493af0cda0bdc5b24185830a2e741e885610e8d06162b283d30e8d036e17f899f012600ac07b8b8b0b3a4ebc46887790cda239c06d862505ee2d6a06dc2f717b9025e03c82ff004a025c5c38ccf295e15944688ca3106a224c06780d1895e0fb49df4097812e0f449e285650ac22e7204bc2ff030901e601282ff00f2025c06880db030b2f240c295ab1a6d036e33083d1125a4f12068c2ff03d9025e03c802505fe197c0f68b9d28d25cca03cc02b05fe4c62012c2f7004a094c090811f0e920cb419581ce804b00940498097003e0bfc1d6402580f2154c068802504920bfc00098190811034617b80790aa6009406882fb005632da068c2fb0126025c00f802b048e0dac1b280db0782034410783d11b0e0dec62540db85f6024c04b801f0056036c49387471825036e049801f05fe280c5fc8c0f1b0636141bd87a9285631fc3bc821c81a30f44b8f4079804a047c04b80190242063480880db2aba3f7a012c11f05f6024c04b801f04a6034401280790aa6081411582f703c101e617b8093012e007c17d82c100f200ac17f82bd160a2b14583866d12563e8447b82132cca4c242a38260857b024c17f82bc8583024c04b801f05f600ac17f8b4f16a62c0c11582f707a22b443a3866d1256084c6ab88f70e424c24130d3e52e2d03460498097003e0bec01582ff01a2154c1308b4f16a62c0c1e890950e8d09862a98093012e007c08f811504a601e41ee94d5041e3a3417b809305fe098415ec24f278a0f445ab981915a9098617d802b0126388203cc2fb01260bfcb4f93c505ee01e458240d18126025c00f82fb023e094c068820504560bdc0f082b5278a54d48ee422b8056024c17f8b4f16a62c0c57882f72dde2b42102c3dd26a5078617f80010126094c04b801f05f6047c06881e10a722c1a0f0c093049e249c29c8ad481a30f049a9969e812f025c05ac11f25c9025e17b80192f92088408f812101262c7404b858d1d7625fc16784e0812f00ac17d811f012e0064be482210772143c7c983dd000a024c0ff91cf1816153c618409783920064082811f05ee5f24937809723f2481c84491ff0076176c0688430812f047c1dc82f7022a094c1f483dd0e2e0bdc15b85bf0a1e0064015812105463b0c0bf8097016906eea7b908e836b462c82484a522d905f619b81e1232639520a8c7410d720ebc19c40b581260bfca49893280f32b14583891b15d1013e493860e80330484082954300f2116c00c80b50e9253a402792071ffa47ec90485d90af200cc8ab404f80f2550c00c80b502421d24a74871b099200ac04982ff05f60bdc02796c90b920444548856901e21ec435382792cf9013e015809305fe37fc5a29665159e482c49383c107a2013c00f91d30c4e59bc9b340b5816a0466015809305fe3f1205ac01900f2550c0a8871a809f5ddc6bd86cc805b2fc42868e910a3a343200cc02d0246045408f939b0032046411d81bb036a01e404986d708b600acbf28e80805b006436b802d009e0bec049802b01ee01e426482ff2cca0b4caf283cf2d92197c41996ab05ee2d7a027c02d0782006417d8b710e6a00ac04991cf2526005400c85ef2a86081438689a7052e59dc1e2402d82424e6c08f804f005a020e3e681890a45013e17d8093005603dc03c84c905fe2c74041804f0aa64f145828ab50fb22bea027c02d00f20064a2b802b0126116c94980150dae1b4ca8383c505ee068a016c32b003200ac2f780792a86048417b967d0ec21d6c2ca80930dae238416986f52ae9006617d939b00f2116c264954300560484049801901ee161401683c1009e2c7459280831572462c924925b00f6406a041c09305fe2c0c5a79481165d013e090802b05fe35441d6872a805b00ac00c8585023e0bec9cd807908b6550c090802d1a02267416f8b24805b17bc03c845b041e00ac1c883a5129d00662f780192a8200ac03c845b01260b4c09697991d790066091811f273601e422d9543024204149498013002a005c01680191eae13fc04196c929aa537c195967d05ee) (ReplayFast.packedGroup 6 0x1a7407d806105fe008404482912c0602dc42f822900c2024417f868501b656f478a8f6d03f608042c6846308d227648fa8b43007e55745d0915481b70be417f802100c203ec04480b701de4b941dc97c907ba0adc2db80db05f24b941dc83dd056e0fa414880fb2c0602dc09680f281b705f49c289dd239d02260af808901b503ee0308099016e03bc16940d18cc20a9c06588fa816f217c07782ff0f7e05ec0308637098e260c00584690e361b0426e867b0f2238847a080b707a20f741a5908e816f1e447108f410cc20f441b089250e4e31d204dd14520ee0b3c8f540618d3a0bf4030801b024101de81882cf223d019612d8acc80c30bfc030809b01de021c03280771e2a573406894d923ea335a032c06105fe010c2c74061813601dc030825b00c901860778aef0cea026c17f8021016e018404692e5015e4a040cf406180ee018205bc07700c2026c0468077013603bc17f802125ca051c22f88890b7e06541168235250203ec05b926e832b2654bfd41479356026a07dcccd19ad019604d808700c229b407782ff00425afc60092e50136023404380ef05fe0084a6c80c11f3a0be407983b92f921d6c3b283df24de399c618406181360bfc03081950e5203ec03292e5132a260207dc2ff0e52026c0ca82ff00c20114077802125ca265403e81f12d7d026e07796a30d3a03bcbae40778d3a006ea6c8077013603bc3df82ff222a2bbcacb871b0dd65fac00d8a6d098606ec38982511cea13bc0a382ff048603bc010857b13ee01f200dc71b2966057ca30801a80ef026c07782ff222a2bbc01095972fd607840438077098603eca0141e1ab2e5fac07782ff0f7e4454577809b14da130c20f800b136e4d04322871b296600840f08205090a0d12102d5970e361abca5984f483c3153426b97492172394485341bb8afa14ec00dd3410f7e191438d82ff004215f44dc801b0b09026e077800b15de0a4404d81bb039e4b920ddc2ff01de002cad682f929664d14acb97eb0e361abc8b9911515de5f2415a8af5123a130ca55822f044e53549af8d7082fb0bfc692935a81df536407740f382fa0cea077c69d05f203bc0dd82ff099e1dcc34c80f309960bf43e2802102423ac438e94b30e364d0432286e503c20814046825d0742562c04381b5149e008c0c7820706364b3cb3c420780460acc00d82b8840b0bfc6ea81212b5a45cc15a86d72f1a0fe415641e183ce095cad68e9322e6596c4fe8796837703cc26782fd0f8a048480b871c81df0bfc26787730d3a0a4417c80f309961f3c0dd80ef09da22ec0e7ce4720da04ac1ad40ef8e363ac417f87c5099e132c3e7877305fa00844fe848d036a2b9c8b980ef0e7e0b1496783ea8377133c07982fd024106d6046825d10f103ce26784cb05fa0bfc03982f90ee60bfc079926f14ce334c6448bdf25ca2334152856c8357045c9bc80d3054506460698185832259a20bfc8ab202505de064946e8287006409181210605048e09182db12b211d41b1814330a659520a1c28102ee05cc8be825d0f2a050c00a899530bd050e8be8795050205cc4ae817700fa384c15d86f30545048e23a836330a65afa090c1210246050c17c8be517d1050e091814305f22f9a091c17f02861eb423a812302e6048434289cd06c603a40c2824b297606d40398087011a49fc3fb886724fa0f040d5815f164228020dac17f02861eb407483630242048c23a8173030a52ec53181ab97322e4c28d8b94830b325c647851b192505fe0a1812105fe21ea0a1c475024605cc17f836303ce132c17c817f028629745398a2714d21ebc12083cf01e219bc93e8861261214c41718a5304f225720a1c1e703061cb40f3869d0996061408c80e908a20bfc342833d021a1fc498481ab05c20a9413c80dd13c230740a1418581d21dd43378184835703a417193a70eea061664594bb171d05fe51c8bd517d22d745f08c430f5e0f3c1f941238242048c0908b1305fe284c12595ef08ea0be4572833d06c6132c575866f01d21a7417f8685019650cc3f89309113217f4170940704f201742ff827f054a4a34474814385461dcc5048f5d20d9048e64b8af70a3e323a090c1210246132cb51412388ea0d8c67f412188ea0d8cb0182890dea04842659642813b4f1404e41218286048c1b1847505fe048437a96030d3a4994a54913919fe12fc25c96e90d3e243435d891d25721744906414386c611d4090978482470d8c7ce84748243580c0bf815f174d047e1e88360823308fc1258b7e822b17dc2fc91a6820b1584b5d867081ef03a40758be081b729b460040d18042037450f89291801033617c9564818746dc9c540b5a4e66122049c5e715b501e61cd80930c7601e2049c07911021c6a03cc0790e364eec2f7843b034101e62f6820d034211ac293404f8356050a015d8210849009601a842e8033006401580932d460e4402780930032445c0158c1880330094049802b05f603dc17f80790c2a18ec2308019023e0bdc14e92e5018652a416283c1040d006626487cf00f2118431d861505f60094015809305fe02d406191cf29522d1432f80190242041408f8293000a3edc8228eeb034a4b5a061c093005603dc17f8a9102222d9c5648563012d02d617d80790c761854012802b01260bfc07b81192cca330caf240978cbe108a03cc4c9009e))))) (q (q (q (ReplayFast.packedGroup 6 0x97e00c8a3284a70064517425180322ab2115c01914c108a600c8a2a8443006451a421d80321362109c01909b5083e00c8aa8841b0064550420b803229fa103c0191545008600c8020840b06247d341f180925a2a0f0cf3b0c9a4ce20eed5ff04ed071e6a1855d165506ae32f817482d305a43ee41a39e6a35b2027c3f1009d03ee0d58bd6802b0b4cb2a801901f613145478ee5002a03f66598001161234ec5954015802a0b4cb2a8ee5098a4cc4b9880fc802b59541698ee500322a3c26280fb0b3211a42f7926308b64a6c9cd8299002a0c4c0e382110345071e2c68ebb0312129c24f80c91ff63fe43a896b483470d54659412b9562621208ec019008a264a01fc03f0255037629180dd0d0a06ec0e380db1faa177400c80dd0d0a040c80085f70c3e23c44128edb03e23ffa06ec01901ba3704803811d03fa1f340ee900903460eb20eecfd5038e0e4c06d41a38aee07f43e681c9038e036c7ea85dd0032551413a97e51ffe3fc49cb411d803203740e481c701b63f542ee81dd023a068c13a8ff51fda034c98b87cc823b006406e967120060724803811d038e036c75087071fea034c3e682051ffe401c25081c701b61c1c7fa828f1fc617e40f08984840b00640f8cc271f9d0786250886d0cba2c7443a85210ae10776803811d038e036c804876f0dfe3a8208ec1dd003207843e6811d1f9d07867ea81dd200e1be40e380db003200f41478fcf1fc6309c2fc8fff2922197c23c41dd80163f3c12f81c7039b0064abd41c7838e550c7ff41c79faa109c1f68ffe8377003c000419b8cc20f44202415382ae37cc48e4121839a2c041d140fb85a6133cb2a406daf0a03ec03687b90402048408b869d00164bc4a3a87db2a8a51c421e91d32a0d03ee1c780fa8243045c036800b28ea07f445b94752d4503ee08b81db05f254c4036820103fa068400f8f6c80db3de4a24873303ba4bb439a876f0f722e5c17f80210d3a0be4a8b80dd04ea048414d828f065a03ec2f7806d0c2503ee34e86852c9607547e783f52396444ca5180fb10fe1dc40a9812923d5048617f8f7901ba0774a24873505f2545c04481a31ed903de0b9808914c5030682d912d059e46c200dd40b0802092c539400f801e006c34281ba801f003c00d83ff02420bfc06084cb05f2066c0e38dd501ee299c5398a691472289c3d780f1079e40544e9886114de14c483283df14a503de12580f70ffa04343d787f71732219cb6341c78182066c17c800f00360bfc67c8a751a122e6c5f580c70f5e4fe20cdc2f90996003c00d83ff02420bfca3a8a751a12338407b87af01961ff2060c00f00360ffc09082ff038e1e143c682f90182066c0ed81e118c629c45f385cf19b5030617c800f00360ffc3d6812105fe03040f881e1923e154ca24876706560cbcb5180610341071e007801b07fe048417f81c701820be4007801b07fe1eb409082ff03c207c65ca8a71018e13c20f0c01b0f72003c1ff8121123e1a6424987331be1071e17c800f00360ffc090819b0b2e076c1f482b72d460e3c7b6419b801e006c1ff81210d3a34246818f0725ce0e3c0af825110ca0184416819b109a0a8c619816704f253aa08cc24d048a046464981e715ed006e17e8c8c801f0bf4646839105fe0bf40f8869d038e003c005801b03c20f04bc58eb107720f44ba241e185fe0bf40f8869d038e003c00581e1040a154c4db975c840b4ac49e28a712f6a340a04ec0cb0a55003e007809c83e3071c26582fd05fe2e0204ecba50139078617c81e1038e2faa0f0c2ff05f228e417e8bd504965cec1e888690ff22f7c065836128de2f9c2658be0837700041e882ff05f206ec66a836114e25ed45f341bb80020bfc1ff874309962e020d5c0052e71068e1b1801f04624dc20cad4b907c209d43b7417d8032137a0bdc0050545051e16682cb21410216042831112dd02a68b380a92f2a02a4b749543028d02a6a6c8fd508ce036c2eb80a9207e00bc22d915d206a45240be88ef032a05ec8b04195851e036ca6c8fd5225260ec355916927361f320bdc0a9207e05ec365915f093e05d20bec17b29b2119c22d915d015240fc06d8fd51106223ca96863f09fe4584365915f1392127c297417b815240fc8b184a702e902a623380db0bae006422d915d0152458c0ba849b10e2457a054d5453012036ca6c8fd501521f34018892e815310f4aa2980922d2006406d94d91faa07f4bb596690152029c22c91491de2162427f936522c1051e8b480db29b23f543e6833b13360a3c894411b8d2a068c5be94a081b7036c05d960e81f71f3406d80bb244a4884854820b1149036e00c9091023621c4848801901b647bc08d81470f9a483c8b280fb200a06244a1828f234503ee06d80fa828f034c91b411d81a64de208dd22501da05d206dc0db00a21f3408d920f244a129484880ed094248842f0818b023a5a5c90e40db8236036c907411b823601441b197950675046e91294d9200a116c909805900a21f34b4d916480a3221c1b180510ee2489208bc29b0111003600689ee81f70a6c8f740f383121f3206dd55d22c901468b28117200a00cc00c9379016e48940f781e300a201ac8d191650bc647bc13b80db103a478c9468847067e09ec18582db073a54c206dc61d003202ac024811b26f207bc0f1806b035502de02488a08113) (q (ReplayFast.packedGroup 6 0x90406481ad03b102be10e80af004209740b0843103ce16d4a9485832c46065c4fb8499054502be010825d02c210c405080b103ce16d4a9485b12a3a04fc057858313ee121c3c784c8815f079c2da95292a3a09740b08431071602bc3408302815f02bc29f40b1a6da54a412e87c10b961c6c85d80f50dca1a7410e84c3091210f2050c25d0042058421881e70b6a54a405087c10b961b5c2c180b1043a163c72940b188aa27da050c32f0042079c6ce8005032e201412e82a31026244c17282c4804309740cc804501de0084428825901fe0872010c199010e0084077821d031e011412e829101620c0a010c19901424dcc11781e70042070c1c58582814304dc11781990f0e173405084c309da01f2050c1990b9a12e42cf80a12dd2174648e81748b9b03bc10e45cb94621814306871c8a871314267854282bb057c07081a0811f057c4db8db9011e05722e1c0cb1e8116d6009801d2d26097421845af8dae1d1206fc6d701bd16a600093d310d21fe4235810a89e7032c242443b8dae1edc3b3843b12c106d627a81b48327031c3d884f2820f0bf4083417194da05c2047c193011d07160ed81c48b23057c3cd458f85f218e22c5cecf268505de11f81768ae31794b144385870a34d21b8c7a706e1090e2b8824286f70e141bd457f82be20ba095c12b1051157623089e88a63057c9b84119849604620acc68102b1149e579901e892b125419d41c1878207020b8c1710a4d064e0cc8192888717749e343c9879214c2013c69f004d0c4e2219111062615722bdcdcf0bee39b229fc6cf0a7d07960f285088aef1f1cb51455fa6ea007a2a7d6bd183d0b062af8b9d018e0b0229cccdf01960aca288c0cf090913ce9538219303513361d7820727d60fe2254c40904751266340967288ff02a48ad44678db20ad208dd7c90235105e33082c8877f582c23483b080f301e423743478aee0fea020c4a90ca20efa01dc03b0082413212dc25b072a026498043138496094a171cb970a71049e09394751b39049e1c786d7024e0b4a0e8c74d09320d1a093c12702cf059c13a8d9c82cf52e46ce4127853a01b46ce94750536049caa28213082e112c2374127824e03845cb8d9d01a634a4a3a806d02ce130c225817c82cf367403680e126a2136420989c52e6d049e0368d9d28ea084a070cd9d07d203840938029051e0a7414d840b1b3a080405d816708de10fc1d681d104261364080844b25f622e470341d180020f041b184c529f21e843c383dd03a20bdcb79831283a312dc6a28c6f19521c9c73d937b01c752fc07140fd81fa119a0b3c12700520a3c2058d9d0402012c2d292fb0b8a13643c394f90425038609380291e460a6c2058d9d03d20804069817d043a51d40f384d90202261c8e28e0702ce12e42a780e1065605d41d6916b221236c423f41679b3a049c014821d051e0f74b6b4127824e0a6c097800e824f36740f4820103ea5fdc1bb804b071e133427f840b1b3a0804c0183dd098e040c3438167238a002c17c806d0d0a0a3c14e829b01a607241e080bb24c6175426883630686049ca2f840130de21a443080f10ff24c2427995f705c5049e36f86010a22265c0e8861f024e23a461192bb1fb654b48ba40198032616a00dc0190035065600c8194816f006405b41b5803219fa010c021036915e600c8a1c871b00641c6439980320e622bbc0191d2d145e00c85168aeb00844ea407d804201f22b8c021120515b600c877284870064121437b80420dea2b5c0190c1515a60108ae08acb00645144029803200a22afc0191081157600c87ec8aaf00642d745478042177a29fc0192a6d13b600c84ec80cf006403341c18042070213ac01904e90d4e00c83528a7b00647ba42ed80320bb229cc0210c2514be00c86568227008408940df8042037a294c019306111de00c84768a4f008448a409f8032027a292c0212821036600c80d88a3300844a545138032615a288c0192b65142600c94aa89fb0064a4244f58032495a279c01923b113c6010940289df008428c44eb803249b2270c0211af9137e00c8ea889bb00845c444db803223ca26cc01930b9135e0108a0489a3006433d44cd8032372a224c0190891132e00c899289930084ac044a78032155a251c0192c0103fe01080fe891f0084612448d80323752242c0192f6d11f600c8ab288f300643ef446b80325d22233c019151d11960108dd688bf0064528434580420d1222ac0210cf9114601086288887006490d4441803229e221ec0211f2910ee01096f488670084b524431804246ba217c019153d109600c8a0e884700844c4442180323e7a20fc0210cc5105e00c934e882b008497c440980424a0a202c02125090c0e00c830284cb006413243fb8032285a1fcc01914ad0fce00c8a5a87c300842e943d38032288a1e3c019148d0f1600c8a3a8777006451b43af803229021d2c01915190e8e00c8a8286fb0064545437580322a1a1b2c01915090d5600c8a1486970064553433f803229aa18dc01914e10c4e00c8a808617006451642ff80322a6217dc019152d0bde00c8a5e85c7006452a42df803249da16cc01914ed0b2600c8a7a8583006453e42bd8032293215cc01915350ace00c8a72855b006451f429980322832144c01914890a1e00c8a1a84ff0064557427b80322892130c0191415) (ReplayFast.packedGroup 6 0xdd415881e7048e0d52114c3af078e079c1588247053106de342801901ba05dc06680f1280e09ec44f82a5108a0b149d382791ca60d8c201940b0f5209820bbcdfd1f1211fa0a7c0f5019a0f4409ac2bf041d03d6066819905f203d446788db261221ac20394bd25ce0f041e78363026a045c7298279029e0e949d383c6829f01b40db4135844208a41e9806d08a503d607a830b019a093c3da85930b3903d607a80cd049e1ed42ce85530b320664577813505b20d54338808f00da0e9209ac59903322bbc08b80f5019a0be400c8685026a146c31188ef0fd20204115814f080e05dca5e422b8532270c144414f90c24c24434889d0d0a0064066851b0c4623a495e824f0f6a16741f7866f01e2501ca2593a71d221414281858704f20a9415484811ca6053c7ef41358b320664577811701ea033412787b50b3a154c1f782f90d321a7c00c869d0d0a08c4337822b110a4aec3f588e90102188c37d870725ce06cc4348861051e22749848135280e512c74887210a663d7423882a527ba19542ea84a7091e0ae2115c2f901ea045c11880cd003208ac076870725cd08c614c8541055908ae08b80f5019a093c3da859d0aa60be400c86850c4608ac47780ed0fd2101ca5e808102ef09841e0852281eb033412787b50b3a154c0cc82f900321a14290851d0c4623a495d80f5022e05dc11580ed080e52f4973826107821512115c3c505120ab43388243078d05de16c837d074619c412183a481eb166422480f5297a05dc07682d90ac608a20bbc3c50ac60f4a07ac3c1079e229c12f40ed90d2218444e9309280e4b6c9d340cd819a066417e8ca8819b0bf417c822b019a0afc5ec40cd85f20bf411583bb01d605d406581770fee23543f9880b0fe222640cc8599049a14ac5778bdd00da033496c84b30aa611c424d80f51239033634e82f905fa0eec065824d01d614ac5ee806d141200643428f5d11d223bc94687e92b1e08c4be480ed1f1641740608497019a415a076c06d05f20bf400c828f01da0ee4453870717b503b614883e905fa03b2118c3bb01960b141ad83c105220a3c7d592e51bba1b24118962716b508ae0bb87f111324c240ba866f01e257dc17093a72812501ca2582a508e209ac0cc8279057e2bbc17e81750d3a032c115824d0a5609bc0368d9d18ba331408b82a301c2567a137c0190d3a1a145048f5d11de21dc137904529ae391a137c05d003217e4342869d14123d7447492bb088e0b1413c846901aa3eac28e91f706524982115c05d003217e434c869f05fa1a743428c5919821a54acf93fd0e7e5c540a28a091eba23a495d844709fe39320bbc2fd02ea1a14137822b019605dca3782450376133c5818611170909ee337827b280d08ae17e822b057f133c007427ba7e20b82137c17513ce09ae17e82f684c301b4005827e839f051c82041b786c608c42af4199898e003a0a7cfeb01c23eaa076c69d019211bc066c2f90e21032622d8463098e1f3c6ce84cf05f23e4c2878529004e0d745aa8e53047609941cd83831cc235c42e840af9f7e45ec29340899a660b242a8850c80c30a6c030402f8252022200cc0af0032003c017810308d206da057c0190d3a00bc14d87db001d006600c8174811338bca6e40198032003c263802f0d3a06643e780ed077e0ec4057888703fe447c1958088803305d4064800f099e00bc1b1869d01da4954860849d01960064067891f05fa09ea064c00f098e0d42044c1890d3a463492e809313d609bc411869b029e07240649785218100be34281bb019a05d434e826b09c600bc06581cf01120afc903901d031a033c13042bf82ea1a7413584c706bd00be06681750d3a09ac26382bf005e0d7e07683518f9e0662017c1c902ea1a742718089240e4074925802f00b20634be887e7231a200c6ed925d2736447c0a58887064a47aa15fc45b0199073e26380891ca605d415f8d9d039e15049c542bf819a05d434e84e3057e392c9cd8fcb058253a42fd80ec857f02241a440cd819a09ae0ba8103039d03360ba869d076242c404480cc83331a7483640cd9ca61a742378199019902260ba869d00e602246ce8061098e14041df424188de06ea0e7c68503761a746ce808908de169c07683fd2496481c80e80591bb60d4492e41b78d3a038406d846f238a169c0db83fd01da0afc8ef41b781c2367417e85a5036e4714005806d099e314c1db83bd2b3e1e34b098c68806f4b9401b81ce83b30b1c0c58f6c838702ac6bf9530835b1bfca5b41998972268489c8461271a5f4c1af4197854649cc181800f098e065c23786990d3e0ee41ae8f930925065e15181b324e60c0c00789a3207a00cc134845b0d0a42248408641083606cc84385d720fe17dc7ae88e911de4aec40d87e92a5a18fc3508d9f09fe420c9b2909c831f550c93792e5207a001484585e71346414c84483b90cb2562483986a5031e550c83e418f94ca3b6c2ae881d04d641fa09fc13f031e06ca077c0ef0439063e668845d168503be0778aee827f53640d94137859a0372035c06b0a4903d622d90aa81631bfcb6e8a190a5902be07684e30d52127492a40a1871e00860f3802107424ddc7b28c8d000233546798b91282e0cfa010c00f004209740b08431014202c42a981970292079c057838b136a11d40ba8cf1191a2e4419f8ceb202a))) (q (ReplayFast.packedGroup 6 0x1c410984bd097205f4002806b018a1d9406683032dae0bcc9b18f9b06420a8c04c80910116099476b40cd8712002c3b29361044a1d7c77c898b042612e436b857d0a763a02038c00b0eca088c1098f4900d612f4038800b299a0c0a035c00b0ebe1d642ca8569019a09d4a3a8213091201ac1478c4880d710740f9806a819b1d943af87590b2a031449881572a464dbc064cd9d0589031600584bb074e15cc10940c180ae212205ec4150caa0f82052c00b16ae14846c440898016084a036c40906b100f601e87072885018673983ea808f1b5c11c402180420682018d179017a461a016c5631479009e6ef816a80333e9c24f8fd8801f35449ee812a80170afc013800f019a03c4125819905f20064342802d00e6011c005828f00620b141ad89e10782100443487f900c21be41cd862311d24aec94692db202613fc2e1957e80c30334078824b008e009c01882c50782100443487f905f20664016807300160e3c12580f7021a032c8e7403185f2066406680f1004e00b4039804700160a3c342800f0d3a090400c8d9d01c2034c1fa82c7031200c48fb95450e75002e9728f6d0176002c6ce971502ba03dc8e080610b361ff2023c685001e1a7401680730482009c07880cd03320be434c869f00320d8c383818d008e032c03689e1141240d413385890066498427f8e85208d01b6036800b1b3a2feca2a834916b100b6013800f01e203340cc82f900321a74342802d06c61c1c04482411f9e3eac02383c1017601b40058bfb27ea51543da8d86811302240168363004e066417c82fd0d3a11a408b82910132367401b8265023900b6013802d0536045c041cd9d25c900b67e78fab01c206ca013c08901e203340cc82f90032009c0398099005a1be438380f7035100b601381170852022414d846900e60be4be482a501e203340cc80190d3a1a1431188f1104a00b41e083cf173a411476d8134805b00b43da93c527c261cc5ce402d84965ab401684f3021e5cec49087f12612020a013c089004e4714097402dad5a21a443087f926120434065850c804f0be4be482a5019a03c4125819905fa006434e8685004e282401683c1124202940cb8401051e21a443187f9106a043408582d701d65ab4aee8bed123e126c06040a585f200b415280cd01e2009c1e089210d0a003c34e8241033200641b187071ca6011c13c80a501d65ab45fd8361259e2ff2016c69d004e282434282a501e2033417c80190a4600b41b1974d031a394c47782790fd20294073800700fd0296152824b021a1fc498482dd0685020e6a792cf182500b634e8a0901e2033400c868507720a3c7c595dd01d255fc48b87fc804f1a14007869d0482022406680f103320be400c80cb018e03140238b9d06c60a3c0528027052a2c740c4802d07a20b2c16890d922f24e6c2fb873b0cee187c37f86c711d900b604180a927364154bf98676804f0a9406680f10496066417c80190d0a0f047c98401004e2184984850d123e154c06b8b1d0a4200b428e86230dd223a46898bf5257603b2052c24b0a460f0420088690ff24bac4668bec811306645774061817601b400581eb2d021ff2007c00f00c2029407880cd03320be417e8019099e040c22d81f701ea5f2429481311ca605a45aa8089123a053c0fc80c881130d8c1528089123e154c08d875282d3018417c819901ea04c472983632f920a94081845b03ee133c05280f1019a1a6434f8019004e3e4c5be8439029e02243a9891e829f1a1406590451b1a3e2a09ad045028e423a098c35d01860ecc01340f58206018422d81f703320be400c8685058a3eac72389cf024203d41b18e53064a030a07ac2c507821a74b2580cd01e2092c00c868525ca1004147886902620d6c3fc80cb2afe5772030c46300c10296052845b001d029600782f9033203d4052835d1ca60d8c03681f7087e03c406684cf02620a940a7891f0aa604d4a2b414fad5a2fcc13d8d10826b0bf41f480c8826300643428e472fba0d6a052c06d0e860be434c80190b2e1c7c15b82c51c8e04c4052812081eb01b40cc82f90d321a140dd845b01ea009c2cb871f0eba624207ac6850d3a0be40cc80f10376133c066835d1ca60d8c07a838f019616bc07b87fd03d61ed464085cf182103de07580e917f65ab42908aca81eb394c34281bb099e0712078c2bf01ee03d4066819905f20bf434e8375075e094c078814f1d220a940b7820f27be21a444e8177053604d41c783770a6a0a1c15e8169040d05de07a819906ea0be41d780f704a603340b7820f27be21a4407869d05fa053c9d382791d220a941e78e5300c202646ce84490a220a1c972818b03bd05be07a819906ea0be41d7869d05fa033407b814f1d220a94afb83f900da0f7c162414f84a60f3c189930910c24f7c93e8401041e1ebc1b192cf069503de07a80cd03320be407b81db28ea0fe41ba83af07865bfcafb8471107a589442c84cc81ef0afc0b78117029e03dc434889d026a218498480f505f20ebcafb83dd07f105be0a780f5019a066434f83a506ea079c16c83550cc2091ca148ae706c904d60a780f50332006434280dd02ee04d4a0382bf06e904d607a82f9057e0eba07bc199019a03d411582f9045204d408b81b7019a1a6434f87a90562100c1b182bf212a057c53180f702de1e7424a422b874a) (q (ReplayFast.packedGroup 6 0x1c60388483257a371203dc26904da0b52038c4e51b8900462ed841b00e220940278e2905aa09b41cf801100f6120c44692bd11ca21bc2b88999026501ee29b84e5120e15c2038c891121e120c2b88536809f20c441282ab1c520b5201dc15d011d00c609f81b2805308fc0274023ae5a0cbcb498606802f3f0c3b440038052000c1e694750356008c3b28017006200ec14f846b00d7431482690a109f23ef201dd2cf29d20b0482690a11b164302018c0230652000a011c00300460cb40148003079a008c00288872736229c0d59475024a0b048268d8b2141008e0148003079a0b143dd947509aa474c3b4820308ce1cc41da966712221164aa88fc2803300ecb029170802f51d401485a100065364aa1801705420ca41f281f8802f00a42b980032dd213149c285b70916550ca6c83cd07ca0ca40b480b509b9005616687cc800705d400a80030052049c14e832b00d6005c847829b07623ab4822964b22863edc71488230fd221dc42480812dbe039c02a8075019608fc0e58deb0339005e00a80290006049c14e832b00d615cca3a859929b24a4c0419261002e5f9400c80230f9a0b2c06f4023871a06242698023068211ac8554023a4b201ec9234019815213a401182d10032410c1a0904680473f7c018904c800701c4aa1801528ea00040ba96e70046038423584e302d2000c17480c480070054b738023005205d4038838f06ee0e44aa180e128ea11ac27183df000253642d085991b5202f4001927b018b197c364812107264132001c0e102ea00040f582bb0006308205ed47508d605d400094d90b3216fc2e386f7000713fc32f903300063ef2011c02900e200542d087bb28ea0ce426a842d0046373406c834f12a1008e00a83770f761da439884d506724e2401182bb058901c600a838928ea00a42b98015017a031426a81751b3a18f4038908e818b05d407e80e10536450c038d7c500e102f61c78015805216843dd89cb002a02f4089825906f2068414f833b18924b3c1ef895102ea11d4b8a80c524dd044e00a833b005205d400a89cb28ea0f04b8a846b01fa3aec84e829f259e153c5da82fb04be32ea07ec00107f62aec3ff8afc817b5364aa1833b18920f7c15181f90446084c73a4015939600a400a9543017900560898e4b01fa1b5c4e5801508ea00a44e58c49062251d4014806b0eca05d46ce863d211d03f64e580290ae651d40ba80fd2f4a0a5a07ec06b01f9044e014806b0dae272c2d09475022e044c0ab911d033e05d4b2a86f508ea03f66ce926e817b536436986db00d60a8c05e816881bf0b34819408388b65e52014c7bb26e600a404188a72caa020c08b80290ede1b6c3dd876d082a1b4ca2b9065089e584a041c08300521dbc3dd9457172e51d42628d9d02a605d2041c0290ede1b6c3dd876d082a5314aa1979508b60a1c171402981060a3c04183630f7651d421583e506564dfc3b3872f071e0e4401484c51b3a03f422d961301bd03f63b3875d02e900a6041838f072200a43dd832b26fe3c7c3b3872f0e620f7c21587bb0b46089411382f30576008c27d902481bf03f40ba408381060a04141808328ea0f941ef8d9d01be11d4144937f1e3e05d448e935104390a2619298468507020ca3a81751b3a4214140d54329b20a8a041c281010610ec1f28475027e51d46ce8293052a49cc97240838502020c3dd87670e5e0a0c1f28293050e0a22141c4372dd2005ca1f408385060a0414c87bb0eb61654a3a828d05ca020a14cc7bb0eb616541408283051a0bd414bc6d708e90a0e141829587ca05a2144c7bb0be2135a140c2811eca05a2143c28502d1070e524890112464f32049cc2915c6313a01cc0391e261c6c19d83c100e60bec0ba81ab0196279201cc13f007211a4381870707da48fa01cc469050e0cdc049803907da443201ccd8b221e0a4486f96c5007221f416182db038643a2143c13f03161c6c44d427b884e0c3c27384a10d46454a09fc1ab00e604fc1f69156825304a449c4207aaca081a0cad475032a533c13d85a7165a022429f92c484f70fa4a67819528ea09ec04481df20c506567cd819526a109ee1b18301003d02f614b8da705ca02f20dbc22b06d606da13cc65d000106ae0d5800084eb06840b084308027004c00e8087086109be07380070fa109ae1bb960284cf0b6c0b440bf817e03943fe42618b32043a0e6c45109c1002e00581cc836b002c0da425f801616a207ec00b01f9094600585788003002c000424f80160eb2123c00b0ad5090e00585648053002c01442418016231211cc00b119108c600586488457002c75042298016201a111c00b05d90876005852e8427002c2894207801613f20fcc00b09e907ce00584ea83db002c26f41eb8016136a0efc00b09b1076e00584a2838b002cbff41b7801607b20d4c00b0f45044600581108333002cac2419780163ba20bec00b133d05de00595e482df002c463416b80164c620b4c00b0605053e0058b78826b002c5e041318016331a097c00b04a104ae0058baa823b002c6c1411b80162f2208bc00b0439043e005817c8207002c69740f7801631aa07ac00b199d03c60058d7881db002c69b40eb8016361206bc00b190903360058d8880e3002c2d984d92db2136a035c76500e2531400580c500d601c42b997c50b660bcc18140718016) (ReplayFast.packedGroup 6 0x19c19d800f02d20b947b68fcf031a36740af801a80cf0a44149828f00b205a41728d9d03f6068400d897f0b160b0c76a92090b1a0e4c8e1405987c63672013c33b0826104401340238046016419780671b3a0a4414789a3128202560d0801a80ff00147d5906d2ac622143f58ddd065e1b22033c05905220a3c4d18067015a169c0fd81f502e2006c4bf858b05863b541f68b4280cf019c148828f134626dc2ad801a80cf0164148828f134608040ff89410692006a02cc291004600144d18fcf058a02b49688d9d0b4e01240e4964b0429008e02c89a3058a0484031836300ce0a4c8368701004605a40f98213052249347d5832300fe278420c85f70f3e3bc44a688e909fe164404a848d18160b0204ad04d20721fbc81d407f93460a4c148806320da04843808121029a07dc0e98e4680f74adc3cf402393460a4c14883ff0242018c83687010e760b141f183e500460cf44c8836d058208ac429904d10420772011c9a3058a0f941f1829305223eac17a812100c641b4380956513c217dc4a68023058208ac82640239346019c14982f520da55944f0812100c61e7c1b1870107fe23c442a837303060b14207802280cf0a4c14889a320da018c1b18fab12821c6c0d0800724d5018e14792e480b302b45968f2325a23674ad0806300b2012407081f503d20f8c0b482130526493424a87830b760cdca9d8f610a9a124202cc0ad25a2012402c4063815a4b44024971500b30a3c19d404f8cba0942007cd9d009200ac12a80d307c641ec77c815f046e078c0ad93610f0a1e0c17a800f046a029c07f841f0846018c033817b1b6602f42e385b90d7e13bc169400faa62078c0af80490476003c20282d2801f07f4056800f239500ae01583d91b39011e206893480570e246ce81b913e61e0c1de80ab0afe0bd470e85c72f921e149988bf704aa00ac0fe80b727ba0254a83402b9b3a0bd40dc89f30f060ef470e8bf7005604b419d402b8f7a0f6c39a81670ed1006e58e8007800e0002008c7a50ace0f540e1400781fa0fec00880cb0cbe00ac108801b008e2bf41ce816905b61eac37c83fb009e219c47a86910d1e199c003404fae025cecc0083c106c603140494007849621a443187f9106a042c086800701ca039c03f87e10fc64acc40f82ab11fa0b52023c0031671006e108802b0f56197c1fd80cb0022006c001801f12d625b42688b0315e202fc9db98012d56330c3fe83c3000e218430c80e700fe1f4442b87e1035e61c200dcaed002200ac108969f008e1eac32f83fb01961c9c00d896b12da134458188dd28aa0ac45f78fe928525ae449280e510d2185c30c83ed0cce1b0c44b84ab11be222c241401b80560844b4f86f90cbe006c02783fb038e277c57e404f8df213140a1401b842201641098011005605a4b4f80470e4e1be41fd804f0d02131457b801b01c65152027c11706ee013a02cc011005608440b4969f008e1c9c02c807b0f56197c1fd80cb12b62bdc4af811917de3fa4b5c93b70336185c30c8e290cce1b0ca79407b8df2048a02cc65f00560844b4f83f10022011c393807b0df20164040c4c50b91016632f802b04225a7c1f88011008e1c9c03d84c500b101ee3d583fb0cd6277c05a81be80b31c9c3d583fb01962bec4b1896515be092ca2a82b1017e4edc3708217060e09ba027c02b04225a7c3d5865f07f6032c0e491f1211200c426293d10b1a20040738059284a12dc57d404787f62c1c5a9824b29022ccc2628cf2805700440158047009e0fa45a9404f808e000c59f4047967a00ac02783c100e2011c57e40718f822b9a027c011005601c41e0865f009d01c617a83e707b2041c2d5402b802200ac5fb94c516a1011e32f83fb049650a459b402b802200ac02388a7167d011e5ac800316a100ae59e865f07f6032c008802b2126011c027c4d1160614543a34047872247c40b482570f8203ec10f9211008e0dec10986eb2c7e27d4c1781e1069a08b411a8646808f095c23c8f230a2e0604bd987cd08fa13dc021921f22ce055406e402b87a22bf2008c3fb01960fec32f8971008e00440b4802b299e2b52015c3fb0cbe25c44aa8953049a19c42b0809d1f420dc401588d1012e4ec407286690cce176441a83cb2e5a013c56986c31031011e2cc80890cbe00441fd824d008e098422592c708e206540828b3e808f011c03d8b47161e25a432f83fb28da004412687b101022d042aa8f09012e4a24c0d9815119e234410c80e501ce001c3bc86690cce22fc44988c10a6e12bc2ed807080f7047c17a8afe808f197c00883fb049a098403d88af116622b444987f711ea233c085868f273a3c2499280730c2a154c02392c508e2109c255407b87f6004403d85530ac215540238195167d036659685a72589011e2cc81590a36011cb128790808f2d340238b4a80f7197ca36824d0f624e7404b928930366054468821b01ca039c003877d0cd2199c41a889300f612bc25685db00e211c413985068023197c1fd8abb0ac64ffc00840c58426583205ec0d303f60cca05ac6e115b1023e9a08005304902060ca962480231ec4126939d302a4eb4065928911a6233c46888db28b21df43bc866b0cd2199cc0d8857117e20d44498219043603940738007095a12bc20d85db00f601c429b8483298e2244447804f102e0c240d780110d59)))) (q (q (ReplayFast.packedGroup 6 0x3c16282f516f9032614d833a804f0f9403687bd021e002c0e487690e621cbc08280c90f7a1da43978731085a474c8c1836704060ed401384592ccd041628c82a280f33aec00d406d80f20cac03c875b064a1d841e086d7000a043c063800b054601cc09f810502d20264048810b0fee219c00d810d152258fc03686db0619043629094bd197504161f280798392367403c40fd9f9e0624163407f8016010c214829b0aae0764007816880f3043c03c827101320cb40314079818e0014504800b1f1601e407e903f02d20b6c443807f2c3a148c14d812481fb1b5c1e7966481df278c056c0c7047e03a4a1983c90fe101e6002800b00f20e241514079847e0bd403982c5054a1b5c1a1884b02ed01960e48d9c809b004c1c5801a8053031ca1c40138036004c03c979a8027000400383430cda004c014804d00ca2f141078d8701d208fc0d490a51a650196026802b068619b404c83950cba392c0a4806300ca02b41a584211e3102b632e94e90c2a550c346848500d501963368253178653a430a868b13fe02b2026c15f009900a6003802904b60e5416f847327fe238a014c25b1ada146c6ac40138686001c01480650686096c077839508e603f428d801281fb2eec4d7820c81df321c28d8c7c80cb0d0c003802900ca096c1ca84730be62dec28d8b7480cb246c1a1402981324b8c04c825b072a00a403283f9190219747258473001e018c5bb94e9018e550c0354065923600a61078d751896320c074816d294a210c23980291789001e07e8107001603bc0038d9d0452026499880d502f6019407f40fd801603bc6ce8b1d0452026406a817b01fa03fe00592e502420d6c7d588151c8d03f61149331020e019603283d7298903ee0c4803080f318ec3178099040e01e2077c1e70035009e013918308720542073c18d027503960d48231038a3322050c0a1021d038e02f816881bf037c19d402d849a00b206fd6ed0661034e0db801a80f7036c0bf807a818b088408d9879173a19b407482452149030e11f823d07f502feb1e834c816f3f5c1679010816b0a2c036963f224902c61c7801a815b048438192e4814f044400f809d8cba024a04bc32924e50216ad4918e80bf0bd4646808500be33ca042c0850376010437c812307a2502c43388f510c6239c0d6868e810b017c0cc402fa09a431483c8fbd005e40ca03fc07b20264a3440e8e2908fe569c81f407b801641548944071a056443c16790ce80df105c1074067828e0074168917080c7002c0bd405f8006043a02cc47f211a0b3c908404d8056263a020c1bb021e000c67980590082041c3e4804d13e6319417a891b17d101360878041020e0acc0018cf3033206ec5cc801119bd010602c810f00c60134033816900165b0434080030ada0ee4037825703ce51fc0a185b301f61f04963805f1d3e115c28485c1008101be0cc8ba5091a424a033c06300b203ba026c117021e0f040268063053e05a416d805900060664005868102025b042b698770dca1b9cbf584c30b664dbc03885d5091a4304826961d20b901360b4810f000606640dd800b0566325c08c823913be218c6738835009a5b02031c10f00c618540018cf3037632345f7833e80c7016402dc00b054501661c880590816531408740598566043c0018cf3033206ec64b811907a208e44ef886319ce20d40ef804d854a14e416b403b801641b4010835a8047010c2e292d0804305a416d85f91c45004e60a800d9796321c4d7827e80170a3c006805b05220164147800d000616640058023058a3eac009816905260bac836898d0ab602c472384dd0035004e006826300420a44147800b0046156c149803b003601bc009936d3092013423240218522002c03180590d820a3c006829320da1c0438d855b00422c5a02cc28f00160164033950d024101be006800b195e156ca94801a8077002c1488e4b00750166033800b02420164192806700160b12033c00d00b70b9402d933102d1016e172816907ae1bb202cc3310522002c0d0805902d20b9401d40598342002c1eb86ed0077250400d401d839e4232006c00d003a00ec17281690dda0eac06195650486130425f871706ae0fda01dc00d021e008c231806f0016018c1b1855b00360684c2484f0803b002c162800d00160b9414781692aca0a441dc852325c60272006c00b0046022425892c702d20a3c1498291007600341eb8023258e007402c84c2803b008c963800d02d2598400e856f2ce501661178227046a0214177403b9f562784972906d058a01fcab1807b0241003601182f10406130a005c05b012e019c002802300164e340068169051e084c14882eb05ca11bc6ce97151c0e07ec01d8f23003606044bf858b0896142c161854b1daa1bf40ba400d80b2016a005c067000a0a44147800d05ca002c0159530801b0a441478067000a008c0068781060a0d142ba81b4801b016c1478067065e029c00681430b1900361488067000a016c14780a7065e025cb2581a102862d245a18189000e003449d40a780b60a441478067065e0684192973105ea0f941f1948b2cd65a440d3806680b70a3c053802b1cba029c03382911b3a095400782c71eda00ac7e78187003626fc298837f12f6016a053c291014e0d246ce40a7852205a41728fcf1eda02760c6801a812f5514033c28f0522) (q (ReplayFast.packedGroup 6 0x46cc0608b6a803310d400c403d8656550c194800924c23da440e928d051e0e240b482cf05b600f42698076807b404c82f8393204500ee1339012803350d487040138026006401e803b063e0e3c025800900364bec07e403d8032004caa1800900760c7c190828f071249840b48f6905b620749468009110e148c80990548077004c01bd543004500be07980dc8033004caa1831d0045004e017829d002600bc002801900be00dc004833b0c763674007862d0c6a0d24009801900be0cec09c800b001200ec01e816300860c64af081048087004c6d985c7006e3cec23a8f6c807b00246ce83b90a7a007201dc01300320cec0058315224a00dc0f8804903de078c21984a8806f0fb4015402f8012004c00c802306ee0fb402f802b03aa11bc17382e9127e02cc01784c51b3a095c952823b0b3e2d54249402f8012006402f846f087e008c00982f5071e0e441f6802b01761344000894f089661bc9d48346803300641c48168803300641938013001205a40078de9034a09dc4118877005b002433b85232dba00ae033805880534d848e996a08047002402d401980260cec004806280270c8c00980e10012008c1f680188047002404a4019a63a06cc0c58fc680270c741f680090342004c98e801a8027002405b8fb28013002404c80130142002600980a300120a6c00980450032008c17a826326620f8c26284ca80470024148801302d200a46ce8023079a58e2014c16905b600ac14f829b00e600c400480030522034c1f6964b2bda46a4014961c80570a7c00c964b053601cc018808b0012000c1488013008a1be460584e12e720e1408397e72682255c19783270b7e145c0b481bd224a0b6c2928b6d00a2587482a401980120a6c00980e303ca4cc2004c02b05220a6c14f801300e6043c0188009001e041c23191cf07da57b40bb81150e0e197c00c94428013043c0458291002605a42318089013e04040f694b1299214941328008805711a408740279816594410440138536009c2348012804f004c04c802680531c1c91e40278026024400d829f00e600c4148846307da009c08a803d0e0e443ca2182c300e24bec874402783164432009d489021e009c009856d0171004e087802704ba079c0018169011a0a4408b81012d82113403083310d6a11dc0094027aa320a7c087856d0522038c23d82f5056a00da009c3310522021c046816900fa004c06f92dd0f1e52c2009c16902e60d4c4ca89a480230224008810f018e0194009802b004e002c11f80290546102c16282a505ea503c1a140298c760bd40029543068603a4a19829d0d2601ac0e2816a8023031c032802b004e043c00581c902d20b6c008926707d65b5c84980dd08c2116c03d908c8023009c0e4858500220a741ce81690d02040416d810f018e0194009802b004e00a40a4802d03b61742016c29d001605a4b608549258a0e44b82801d00760c7432e802e805312c401580c700521a5425c8a1100163e94ac190232f9a40b2008c02703923544013810f0056031c032807900c6302c07281490026064c034816b199600446504029804e031c0e485590b02064c0b590be802707246ce802b004e043c06381c900520ea40768563002616147dc40138752031c07690ff01ea00b402182f5002614840cb805d80c6302a021c3a901da43fc07a8397072a0292016c2f5002606342909089072e0332014c02b004e031c00581c901d605ac08183d51f7a41740148a490ed6159c02b8839124642fc3aa82d70b02376c1528535211100ae013810f018e002c023802d005611a4236816b20ba413486080191b1900b60448073018e042c3fc8901008e009c08781c91b3a12c4005846908c611b40b5868f20ba413485b801921560174221844480570004023802d00e6009c015804300da03bc641406d818e042c3fc8901001608fc0e493ab1ef60d0c3328556808f00b4013810f0752011c17a80130a4235b2023c10f013200b408780270c760e0437c81c9096a0bd414d8343002659440368dcd25a601fcb2d804680db01cc063810b0fe24c241d4846908c601b428e80f080db01cc063800b0b7a4cb40d882a50af6391a016c073004e01b40be83a9005a4f84653406d821e0a6c039809900da302c360802703923594063810b0fe61fdc3fc88e710ce2404042955b2e7603aa042cccb2c4204c2036c02701ca4f84b324027821e031c005823f039201b4013816901920f04042807305360264048829f181600e40a48f31021608643fb810910ce154c78f85570a9e006c0868241199101e60d08078810b0324013816900da1d0c08780c700ca044c78f803b010a0b9c1ef9351309a0222042c29d2a8603fa01dca090076002c1518169012e0c7405780852096026cab0816500ed02be930800b02323e9c05797f31f510466504816905b6002c08c8021204640dc269905c82335cf47b4881d251a404c37f905e82270324013810f02260464044403b9f56048483686ff0075046600582a30ec605a40e496c1071e0f7c1bb839104ca5b5c2258c210669044e064802702d2043c00580892d8205641ef93508193009c036810f018e07240648d9d003b002c33b85231f16007414e8a09110e1bfc010401d80163e2c29182a30772550c40a801c81930a6c04c80912d15009e03687bd2306009c1f287690192) (ReplayFast.packedGroup 6 0x4e071829f003204fc048808b0522099c37c8c0b011e4b3c3688013039a01dca648027064e1494234807925a62db4b2580db0092009401189bc804f0cc401f831702822db49688c908027099c148829f01c6024409f801918160224045801300c6118c013406384ce14949698265058a018c78d401389a21b44967808f003204fc0398267066200fc0368145062e04f4bea969f08be07649a8801318aa4bac3fc890102de19ac7bd879081134b3c04490db305e27d4046960d01560c9ca6f8b6d007d005614e8014801300c4029806700960024ae2403381ba00cc0128815009100fe3e680db004a00fc024403d83161c1c01e401380260d0a046d0b50685022605f8342800f0b6c003404d85b60132013c02706850026004827a80c301841a14087801202a2042c2db048d020e004876a80ff0024789407db0a60d0a03dc9bb068501e60de834280ef03e41a14075801225fa038c009208901b696e834280d70abc1a1406980124532033c00922950196142834280c70b9c1a1405f8012436202cc00923190156004917080a700248ab4051801244ba025c009224d01260049128808f00248ac4045801245e2021c0091fbd00f600490d680770024826403980124642019c00922d100b60049166804b002423f4019802a00640128745064a11a409f832f2c9600b4967824e804b00640488291013205a400a813f004a00cc01c8323065e17c401a80b5006d00e6019964b027e00e4192802d30da00de5488425008e029c5b34033801204fc001803306460cbc789822b006b00248c68af3228e2c7c89740338006592c09f8039064a034c016402f813a0442016c009228e45c409490d8804b11a400c4021884a00445b3401d81f6163200cc05b002b0e2414d8015065a0ca400c819100120a3c1968d070652148c443801d0cee0b4437f8021225d006600480db08fe0374c049169006a074a00ac16900be00240588705003205a416d838f07220a3c0168015004a002404f80890b8a03642d292c71fae112c64f8dfe804b00240b482db0312436486385d70bf2404c415928d10ee23a4310851f004a5854867845b21a1005600480b1051e00547ef8003049d0056004870502d20b6c0c4801521b2431c2eb9013105621dc6ce8479004a095c1c390ce803302c400c816905b60a3c016802f0a4600240c482d121b100b60048705063a0cac00a8fcd1fa23f842fc8232802b00243828189002a431c4138b6a8033002400c4023801211fc8b384a5207d00661029020802b002438281890d11004e23192c680130054004806300320054009833327a20cda00cc0090046550c6f48293000a069413b881d251a00641f684610059006600a80230012006408780e305ea11ec0228faa805b005400480190366004c7f28fef127a402a00cc009002a018c00c8013005a008c0198037034a09dc41188770092010c01d8461022e12e4b6e89c68077005401b803d004600cc0d282771042214c0098293007501260118005004600f401b8033002a069413b88230fd221dc0248293031a26b2024d1f92dba4822021c03d00660054009803700460a4c00281a504ee208c410887710a6549401dd1f923d246a401d9240807b010c01b803318a220844298019002a004c004800b00c60b3c32f82a3066606ec9e8803d031e11847f38ee28087557401b803318a220844298019002a004c0118293000a0ccc16782c3007a5eec0214023802a008a022c2b7020e1bca021c01323aa46648dc803b237900f600990a320ae41f483a803b8e0606341b74037802a00da016c0bd1b39006600a80090342039c00d401587da00640048015202200cc1c4829d051e592c91e91a9008a09da00ac0150652002409b8015065a0e3c009803d006631444118877002a0cb41948019005900561f68009003200540218fc700263fbc2f18d9d03924c5a00ac03b001200640e88c51104621dc2f196df0086038400a403b853a00ec02180090032074462888230d36004c0c4804923ce01940a54049871e00ec0c483fb001200640e88c5110461fa42f18849086a014c02a805700ea0e3c061803b008602ec00c828f23563a94195919f0396067201dc019053a443400481d118a220749468389051e00ec86f40438012010c2918043001200640e88c51104621dc2f180492dbe0052024c043003200aa021c32b00320a7414783ed00120744628881f11d60b3c84f90a3286a415a01ec0bd2cd1006601e8019065a004c05e8184803300f400980192a8a0ce201ec0190012148c00c9543110e00641478e29103e23ac024832d008601241968e29103e23ac41187e9103a0a3cb7482cf25761774019845b0f3200f2024c1751c52208c3f485dd00320a3c00983390092012c0418eeb01964b5a024c2cf0026006419c8e29103e23ac41187e9103a4aec2ee8033051e020c7f38799109240b2021c04305960122025d05d018240ca024d1a5286a489a021d0c5286a417201ed0ad286a416200cc0e12a860cac194800924c23da441088e5003200f400980090a4e40746e88ff2807b0064aa180092a9a00641959543065200249308f6910422394167801300123efc6e88fac80330cacaa18329001249847b4881f11d6208c3f4869b002600f4021832906560a3c00c4045903a4a3401d4043a3d657cc88f40198032))) (q (ReplayFast.packedGroup 5 0xf0402081bb000b24ac32e88f900a6239c38194e4800300244f180010c2a550c002829f0526002c0098015002207140cc804d0306003c027839880230054005801100dd00560138052801f00240c18075001e156c1528016802300240088015009a006a00ac0090022002c0c18075001e156c15280150352005e41d8176802b0024005811d1786361c1f1865d004e0ee2009c6f90c760102005c00907ca1ef40149183002d00060048013003200244f18013002a0004290804d067d000600480150082013412480010cda0bfc32e95d70012010400582a3027e062c028805900be00742fc800f1b9e0354015401d80be0cbc1918034802b002400a8019a59e0e2c1a340158012002c037801906960c6c026842f04d60af41b48052802700244f180110032043c02680130a420054a678bb4802b002402680130a4209140c1800b054601cc0bb93ab1ad9004e00480110026533c5d8401380120134122801100160a8c0398013003a00540078124803b04749d58d86803715dc00483e5002700241f183d700262f1200cc1070011005601e801c8027619c09a4009802600640f3825d00060054aa1838f0306099c002829f052601ec0d281a1100a09d40b0807701c6002428c801b06460fac030906880330054aa18013071e060c002829f052606940d080190012007c01091d32aa211d2010c01f00260e3c00a829f0342550c0b0834907be008c008802126264d44038844080470054aa18013071e0a7c0d0801f07be05841a4802126264d440388b9c8043004c1c78015053e0d24aa180051b3a03fa00fc013071e060c00a8293053e0684aa18005034a038c004801904ce006c191938308e9006e009838f0692201400a803316da151c03594950a31006600a863b01c5005600d8013002a079c12e800304ce0e3c071809900324c0413a82a300ca32bc043874b038217bc03f401b802600542a180e2802b004c1c7810f0132016a009c01504ce004c005801b00620094aa1800500ce014c025804722625b7402b886f251a09f42d682790fad006e005801f0006006c0098025000a00b200fc0e3003e00c4009826700160a8c0bd804b2a86011c03396dd10de4a34ac7846100d1007e00d801304ce002c0128005005a007c0118020805b550c069802780a2010c02a88150071009600580130545006e071805d002701cc071813f002600940018027084a044401780930f4a006c12281d70101009e01280030026038c14f8019027e099c03e81a319660f44069802c804b004c071813f052201cc13384d1004a2a442128111006e1ec402881d72876118c02240258026099c011c07d05a5) (q (ReplayFast.packedGroup 2 0x1eac00384c5018a060c061801107e605e46364011854e26bc10583a5019e1c52007c12f01ae02b408d400b8002000c6798005801200047b2855326625cc44f183e3078211ec0838003001613140078005010a0044056808301ed00460a78b9d01a204aa007c22b058200ea005c00900023d942a9933113c6) (ReplayFast.packedGroup 0 0x241c4800900024cc41f183c108f6041c00189e3000a003c336800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37730 : (runProg 6 (evenMask 217) (s37730,get4 s37730 0) p37730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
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
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h42 h44 h82 h84 h86 h88 h90 h102 h104 h106 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37730 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,Z6830,(R u1 Z3 1)⟩,⟨Z717,Z4706,(R Z7676 u118 118),Z717⟩,⟨(R Z1627 u24 24),(R (R Z5489 u42 42) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2621 113),Z6079,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3647,Z6974,(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z948 84),(R (R Z4876 u42 42) u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1896,Z5703,Z1896,Z1896⟩,⟨(R u127 Z2852 127),(R Z6210 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3831,Z7120,(R u79 Z346 79)⟩,⟨(R u88 Z1228 88),Z5007,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u44 Z2191 44),(R Z5784 u36 36),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3086,Z6484,Z3086,Z3086⟩⟩,⟨⟨Z562,Z4173,(R (R Z7270 u82 82) u118 118),Z562⟩,⟨Z1427,(R Z5139 u102 102),Z1427,Z1427⟩,⟨(R Z2398 u102 102),Z5867,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3247 63),Z6662,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3493,(R Z6884 u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z741 15),Z4750,Z7727,(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5600,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6110,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z201 1),Z3697,(R Z6999 u118 118),(R u1 Z201 1)⟩,⟨(R u84 Z1016 84),Z4893,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1941,(R Z5721 u102 102),Z1941,Z1941⟩,⟨Z2912,Z6235,Z2912,Z2912⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3877,Z7171,(R u104 (R u88 Z398 88) 104)⟩,⟨(R u90 Z1318 90),(R Z5024 u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u44 Z2261 44),(R (R (R Z5801 u42 42) u102 102) u106 106),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3124,Z6530,Z3124,Z3124⟩⟩,⟨⟨(R Z615 u108 108),Z4482,Z7349,(R Z615 u108 108)⟩,⟨Z1464,(R Z5160 u102 102),Z1464,Z1464⟩,⟨(R u104 Z2495 104),Z5979,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3264,(R Z6710 u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3540,(R Z6907 u82 82),(R u1 Z45 1)⟩,⟨(R u15 Z761 15),Z4809,(R Z7768 u118 118),(R u15 Z761 15)⟩,⟨(R Z1786 u36 36),(R (R Z5635 u42 42) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2706 49),Z6147,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z251,Z3735,(R Z7034 u118 118),Z251⟩,⟨(R u22 Z1082 22),Z4920,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u104 Z2010 104),Z5743,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2965,Z6311,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),Z4018,(R (R Z7200 u82 82) u118 118),(R u65 Z449 65)⟩,⟨Z1344,Z5042,Z1344,Z1344⟩,⟨Z2329,(R (R Z5820 u42 42) u106 106),Z2329,Z2329⟩,⟨Z3175,(R Z6564 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4554 u36 36) u102 102),Z7430,(R u79 Z658 79)⟩,⟨Z1500,Z5187,Z1500,Z1500⟩,⟨(R u113 Z2531 113),Z6018,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3296 127),(R Z6731 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,Z6933,(R u65 Z116 65)⟩,⟨(R u79 Z793 79),Z4855,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z1850 104),(R (R (R Z5665 u36 36) u42 42) u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u22 Z2773 22),(R Z6184 u82 82),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3769,(R Z7066 u118 118),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1153 u24 24),(R (R Z4984 u42 42) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2083,(R (R Z5760 u36 36) u102 102),Z2083,Z2083⟩,⟨(R u63 Z3025 63),Z6414,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4085 u102 102),(R Z7242 u82 82),(R u90 Z499 90)⟩,⟨Z1393,(R (R Z5095 u42 42) u106 106),Z1393,Z1393⟩,⟨Z2362,(R (R Z5846 u42 42) u106 106),Z2362,Z2362⟩,⟨Z3216,(R Z6596 u118 118),Z3216,Z3216⟩⟩,⟨⟨Z697,Z4634,(R Z7488 u118 118),Z697⟩,⟨Z1536,(R Z5465 u36 36),Z1536,Z1536⟩,⟨(R u49 Z2547 49),Z6043,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,(R Z6763 u82 82),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3451,Z6838,(R u1 Z7 1)⟩,⟨Z721,Z4726,(R Z7687 u118 118),Z721⟩,⟨(R Z1631 u24 24),(R (R Z5493 u42 42) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2632 113),Z6090,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z176,Z3663,(R Z6980 u118 118),Z176⟩,⟨(R u84 Z952 84),Z4880,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1913,(R (R Z5708 u36 36) u102 102),Z1913,Z1913⟩,⟨Z2870,(R Z6219 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R Z375 u40 40),Z3843,Z7129,(R Z375 u40 40)⟩,⟨Z1254,(R (R Z5012 u36 36) u102 102),Z1254,Z1254⟩,⟨Z2229,(R Z5788 u36 36),Z2229,Z2229⟩,⟨Z3093,Z6492,Z3093,Z3093⟩⟩,⟨⟨(R u44 Z580 44),Z4186,(R Z7287 u82 82),(R u44 Z580 44)⟩,⟨(R u90 (R u84 Z1431 84) 90),Z5146,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5872,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6668 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,Z6890,(R u65 Z31 65)⟩,⟨(R u79 Z745 79),(R Z4759 u102 102),Z7733,(R u79 Z745 79)⟩,⟨(R (R Z1733 u36 36) u42 42),Z5607,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2681,Z6122,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z225 65),Z3704,Z7006,(R u65 Z225 65)⟩,⟨(R u22 Z1026 22),Z4900,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R Z1945 u40 40),(R (R Z5725 u42 42) u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2930 49),Z6256,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3881,(R Z7177 u82 82),(R u1 Z414 1)⟩,⟨(R u90 Z1326 90),(R Z5028 u102 102),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 (R (R Z2266 u36 36) u42 42) 44),(R Z5806 u102 102),(R u44 (R (R Z2266 u36 36) u42 42) 44),(R u44 (R (R Z2266 u36 36) u42 42) 44)⟩,⟨(R u63 Z3137 63),Z6539,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4510,(R Z7360 u118 118),(R u15 Z620 15)⟩,⟨Z1471,Z5168,Z1471,Z1471⟩,⟨(R u49 Z2511 49),Z5990,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3268 63),Z6715,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3560,(R Z6913 u82 82),(R u65 Z66 65)⟩,⟨(R u15 Z765 15),Z4827,(R Z7792 u118 118),(R u15 Z765 15)⟩,⟨Z1791,Z5648,Z1791,Z1791⟩,⟨(R u49 Z2719 49),Z6159,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z262,Z3746,(R Z7038 u82 82),Z262⟩,⟨(R u22 Z1086 22),(R Z4957 u102 102),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u104 Z2063 104),Z5748,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6326,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z459,Z4030,(R Z7227 u82 82),Z459⟩,⟨Z1361,Z5047,Z1361,Z1361⟩,⟨Z2342,Z5824,Z2342,Z2342⟩,⟨Z3195,Z6570,Z3195,Z3195⟩⟩,⟨⟨Z671,(R Z4570 u36 36),Z7435,Z671⟩,⟨(R u22 Z1508 22),Z5191,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2535 113),(R Z6023 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3300 127),(R Z6746 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3618,Z6937,(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4860 u36 36),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1857 104),(R Z5676 u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2811 63),(R Z6190 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3793,Z7072,(R u15 Z308 15)⟩,⟨(R u88 Z1159 88),Z4991,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2105 u42 42),(R (R (R Z5768 u36 36) u42 42) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3050 127),Z6440,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4097,(R Z7247 u82 82),(R u15 Z518 15)⟩,⟨Z1404,(R (R Z5120 u42 42) u106 106),Z1404,Z1404⟩,⟨(R Z2369 u42 42),(R (R Z5850 u42 42) u106 106),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R Z3225 u118 118),Z6608,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z705,(R (R Z4654 u42 42) u106 106),(R Z7595 u118 118),Z705⟩,⟨(R u90 Z1545 90),(R Z5471 u36 36),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2551 49),Z6058,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3357,Z6782,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,(R Z6846 u118 118),(R u1 Z18 1)⟩,⟨(R u15 Z727 15),Z4740,(R Z7695 u118 118),(R u15 Z727 15)⟩,⟨(R u88 Z1649 88),Z5504,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2636 113),(R Z6095 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3670,Z6989,(R u84 Z183 84)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4884 u42 42) u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z1922 u102 102),(R Z5712 u36 36),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6224 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3854,Z7136,(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1262 90),(R Z5016 u36 36),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2236 u108 108),(R Z5792 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3110,Z6499,Z3110,Z3110⟩⟩,⟨⟨Z594,(R (R Z4442 u42 42) u106 106),(R (R Z7292 u82 82) u118 118),Z594⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R (R Z5150 u36 36) u42 42) u106 106),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5955,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6695 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3525,Z6898,(R u1 Z37 1)⟩,⟨(R u79 Z749 79),Z4765,Z7745,(R u79 Z749 79)⟩,⟨(R Z1737 u42 42),(R Z5615 u36 36),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2687,Z6131,Z2687,Z2687⟩⟩,⟨⟨(R u65 Z233 65),Z3719,Z7012,(R u65 Z233 65)⟩,⟨Z1065,Z4908,Z1065,Z1065⟩,⟨Z1977,Z5731,Z1977,Z1977⟩,⟨(R u113 Z2943 113),Z6280,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3903,(R Z7190 u82 82),(R u1 Z426 1)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5034,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2300,(R Z5812 u102 102),Z2300,Z2300⟩,⟨(R u127 Z3152 127),Z6548,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4522,(R Z7375 u118 118),(R u15 Z631 15)⟩,⟨Z1490,(R (R Z5174 u42 42) u106 106),Z1490,Z1490⟩,⟨(R u49 Z2522 49),Z5996,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3272 63),Z6720,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z88,Z3582,Z6917,Z88⟩,⟨(R u79 Z785 79),Z4838,Z7812,(R u79 Z785 79)⟩,⟨Z1812,(R Z5653 u36 36),Z1812,Z1812⟩,⟨(R u113 Z2744 113),(R Z6164 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z269,Z3759,(R Z7044 u82 82),Z269⟩,⟨(R u22 Z1096 22),Z4962,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u104 Z2074 104),Z5752,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u90 Z2995 90),(R Z6342 u118 118),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4050,(R Z7232 u82 82),(R (R Z483 u26 26) u42 42)⟩,⟨Z1381,Z5052,Z1381,Z1381⟩,⟨Z2347,(R (R Z5838 u42 42) u106 106),Z2347,Z2347⟩,⟨Z3200,Z6579,Z3200,Z3200⟩⟩,⟨⟨Z689,(R (R (R Z4594 u42 42) u102 102) u106 106),Z7443,Z689⟩,⟨(R u22 Z1515 22),Z5441,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2539 113),Z6030,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3319,(R Z6751 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z139,Z3633,Z6945,Z139⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4864 u36 36),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,Z5686,Z1871,Z1871⟩,⟨(R u127 Z2834 127),(R Z6195 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3800,Z7107,(R u15 Z320 15)⟩,⟨Z1168,Z4998,Z1168,Z1168⟩,⟨Z2121,(R (R (R Z5772 u36 36) u42 42) u106 106),Z2121,Z2121⟩,⟨(R u127 Z3061 127),Z6452,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4138,(R (R Z7255 u82 82) u118 118),(R u79 Z543 79)⟩,⟨(R Z1419 u20 20),(R Z5129 u102 102),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R Z2374 u42 42),Z5854,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R Z3229 u118 118),Z6619,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z709,(R (R Z4662 u42 42) u106 106),(R Z7641 u118 118),Z709⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5475 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6064,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3392,Z6812,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R Z6872 u118 118),(R u65 Z22 65)⟩,⟨(R u15 Z732 15),Z4745,Z7709,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5591 u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2658,(R Z6102 u82 82),Z2658,Z2658⟩⟩,⟨⟨(R u84 Z187 84),Z3680,Z6993,(R u84 Z187 84)⟩,⟨(R u84 Z1006 84),(R (R Z4888 u42 42) u106 106),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1931,(R Z5716 u36 36),Z1931,Z1931⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6230 u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u104 Z392 104),Z3868,Z7151,(R u104 Z392 104)⟩,⟨(R u90 Z1268 90),(R Z5020 u36 36),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2241,(R (R (R Z5797 u42 42) u102 102) u106 106),Z2241,Z2241⟩,⟨(R Z3120 u108 108),Z6524,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z605,Z4458,Z7297,Z605⟩,⟨Z1439,(R Z5155 u36 36),Z1439,Z1439⟩,⟨Z2454,Z5967,Z2454,Z2454⟩,⟨(R u127 Z3259 127),(R Z6703 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3533,(R Z6902 u82 82),(R u1 Z41 1)⟩,⟨(R u79 Z753 79),(R Z4803 u36 36),Z7763,(R u79 Z753 79)⟩,⟨(R Z1761 u102 102),(R Z5623 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u84 Z2691 84),Z6136,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨Z244,Z3729,Z7023,Z244⟩,⟨(R Z1072 u86 86),(R Z4912 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2004 104),(R (R Z5735 u42 42) u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2953 113),Z6298,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4002,(R Z7194 u82 82),(R u65 Z440 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z5038 u42 42) u106 106),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2319,(R Z5816 u102 102),Z2319,Z2319⟩,⟨(R u127 Z3163 127),Z6559,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4538,Z7413,(R u79 Z647 79)⟩,⟨Z1495,Z5179,Z1495,Z1495⟩,⟨(R u113 Z2527 113),Z6006,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3292 127),Z6727,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,Z6923,(R u1 Z92 1)⟩,⟨(R u79 Z789 79),Z4846,(R Z7840 u118 118),(R u79 Z789 79)⟩,⟨Z1817,Z5659,Z1817,Z1817⟩,⟨(R u22 Z2763 22),(R Z6174 u82 82),(R u22 Z2763 22),(R u22 Z2763 22)⟩⟩,⟨⟨(R Z295 u102 102),Z3763,(R (R Z7051 u82 82) u118 118),(R Z295 u102 102)⟩,⟨(R (R u22 Z1102 22) u24 24),Z4980,(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z5756 u36 36) u102 102),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u90 Z3006 90),Z6347,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u90 Z488 90),Z4078,(R Z7237 u82 82),(R u90 Z488 90)⟩,⟨Z1388,Z5056,Z1388,Z1388⟩,⟨Z2352,(R (R Z5842 u42 42) u106 106),Z2352,Z2352⟩,⟨Z3209,Z6591,Z3209,Z3209⟩⟩,⟨⟨Z693,(R Z4618 u102 102),(R Z7466 u118 118),Z693⟩,⟨Z1529,Z5460,Z1529,Z1529⟩,⟨(R u49 Z2543 49),(R Z6035 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,(R Z6756 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3641,(R Z6969 u118 118),(R Z162 u20 20)⟩,⟨Z917,(R (R (R Z4869 u42 42) u102 102) u106 106),Z917,Z917⟩,⟨Z1885,(R (R Z5691 u42 42) u106 106),Z1885,Z1885⟩,⟨(R u127 Z2846 127),(R Z6200 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3827,(R Z7116 u118 118),(R u79 Z340 79)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5003 u102 102),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2133 u106 106),(R Z5778 u36 36),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3071,Z6460,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z551 79),Z4158,(R (R Z7263 u82 82) u118 118),(R u79 Z551 79)⟩,⟨(R u90 Z1423 90),Z5135,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2390,Z5861,Z2390,Z2390⟩,⟨(R u63 Z3238 63),(R Z6624 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z713,(R (R Z4672 u42 42) u106 106),(R Z7650 u118 118),Z713⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5484,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),Z6070,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3397,Z6821,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,Z6835,(R u1 Z4 1)⟩,⟨Z718,Z4710,Z7682,Z718⟩,⟨(R Z1628 u24 24),(R (R Z5490 u42 42) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2622 113),Z6080,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3649,Z6976,(R (R Z167 u20 20) u36 36)⟩,⟨(R u84 Z949 84),Z4877,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1897,Z5704,Z1897,Z1897⟩,⟨Z2855,(R Z6211 u82 82),Z2855,Z2855⟩⟩,⟨⟨Z349,Z3832,Z7125,Z349⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5008,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u44 Z2197 44),(R Z5785 u36 36),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u44 Z3087 44),(R Z6486 u118 118),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z565,Z4174,(R Z7271 u82 82),Z565⟩,⟨(R u84 Z1428 84),(R (R Z5141 u42 42) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2399 u102 102) u106 106),Z5869,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3248 127),Z6663,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,Z6885,(R u65 Z28 65)⟩,⟨(R u79 Z742 79),Z4753,(R Z7728 u118 118),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5601 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6112,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z206 1),Z3699,Z7000,(R u1 Z206 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4894,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1942,(R Z5722 u102 102),Z1942,Z1942⟩,⟨(R u49 Z2920 49),Z6248,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3878,(R Z7172 u118 118),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u90 Z1320 90),(R Z5025 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u44 (R (R Z2263 u36 36) u42 42) 44),(R Z5803 u102 102),(R u44 (R (R Z2263 u36 36) u42 42) 44),(R u44 (R (R Z2263 u36 36) u42 42) 44)⟩,⟨(R u63 Z3126 63),Z6534,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z616 u108 108),Z4498,Z7350,(R Z616 u108 108)⟩,⟨Z1468,(R Z5161 u102 102),Z1468,Z1468⟩,⟨(R Z2503 u108 108),Z5983,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3265 63),(R Z6711 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3542,(R Z6908 u82 82),(R u65 Z62 65)⟩,⟨(R u15 Z762 15),Z4810,Z7773,(R u15 Z762 15)⟩,⟨(R Z1787 u36 36),(R (R Z5636 u42 42) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2707 49),Z6148,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z256,Z3739,Z7035,Z256⟩,⟨(R u22 Z1083 22),Z4953,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2029,Z5745,Z2029,Z2029⟩,⟨Z2966,Z6314,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4022 u42 42) u106 106),(R Z7201 u82 82),(R u65 Z450 65)⟩,⟨Z1349,Z5043,Z1349,Z1349⟩,⟨Z2330,(R (R Z5821 u42 42) u106 106),Z2330,Z2330⟩,⟨Z3177,Z6566,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),(R Z4558 u36 36),Z7431,(R u79 Z659 79)⟩,⟨(R u22 Z1502 22),Z5188,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2532 113),Z6019,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3297 127),Z6733,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,Z6934,(R u65 Z117 65)⟩,⟨(R u79 Z794 79),Z4857,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z1851 104),(R Z5668 u36 36),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2774,(R Z6186 u82 82),Z2774,Z2774⟩⟩,⟨⟨Z300,Z3771,Z7067,Z300⟩,⟨(R Z1154 u24 24),Z4987,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2096,(R (R (R Z5761 u36 36) u42 42) u106 106),Z2096,Z2096⟩,⟨(R u63 Z3037 63),Z6426,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4089,(R Z7244 u82 82),(R u90 Z502 90)⟩,⟨Z1394,Z5098,Z1394,Z1394⟩,⟨Z2363,(R (R Z5847 u42 42) u106 106),Z2363,Z2363⟩,⟨Z3219,Z6598,Z3219,Z3219⟩⟩,⟨⟨Z702,Z4638,Z7585,Z702⟩,⟨(R u90 Z1538 90),(R (R (R Z5466 u36 36) u42 42) u106 106),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2548 49),Z6050,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3352,Z6768,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3452,Z6839,(R u1 Z8 1)⟩,⟨Z722,Z4733,Z7689,Z722⟩,⟨(R u88 Z1643 88),Z5495,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2633 113),Z6091,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3665,Z6981,(R u84 Z177 84)⟩,⟨Z961,Z4881,Z961,Z961⟩,⟨(R Z1918 u102 102),(R Z5709 u36 36),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2880 u40 40),(R Z6220 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3847,Z7133,(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1257 u26 26),(R Z5013 u36 36),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2230,(R (R (R Z5789 u42 42) u102 102) u106 106),Z2230,Z2230⟩,⟨Z3099,Z6494,Z3099,Z3099⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4342 u42 42) u106 106),(R (R Z7288 u82 82) u118 118),(R u44 Z581 44)⟩,⟨(R u90 Z1432 90),Z5147,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5887 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3252 127),Z6672,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,Z6891,(R u65 Z34 65)⟩,⟨(R u79 Z746 79),Z4760,(R Z7739 u118 118),(R u79 Z746 79)⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R Z5608 u36 36) u102 102),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u84 Z2682 84),Z6123,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3706,(R Z7007 u118 118),(R u65 Z226 65)⟩,⟨Z1049,Z4901,Z1049,Z1049⟩,⟨(R Z1947 u40 40),Z5726,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u49 Z2932 49),Z6260,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3885,(R Z7179 u82 82),(R u1 Z415 1)⟩,⟨(R u90 Z1327 90),(R (R Z5029 u42 42) u106 106),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z5807 u102 102),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u63 Z3139 63),Z6540,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4514 u36 36),Z7361,(R u15 Z621 15)⟩,⟨Z1478,Z5169,Z1478,Z1478⟩,⟨(R u49 Z2514 49),Z5991,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),Z6716,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3561,(R Z6914 u82 82),(R u65 Z68 65)⟩,⟨(R u15 Z766 15),(R (R Z4831 u42 42) u106 106),(R Z7794 u118 118),(R u15 Z766 15)⟩,⟨Z1796,Z5649,Z1796,Z1796⟩,⟨(R u113 Z2738 113),Z6160,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3747,(R Z7041 u82 82),(R u22 Z263 22)⟩,⟨(R u22 Z1093 22),Z4958,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u104 Z2064 104),Z5749,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6336,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R Z480 u26 26),Z4034,(R Z7228 u82 82),(R Z480 u26 26)⟩,⟨Z1364,Z5049,Z1364,Z1364⟩,⟨Z2343,Z5825,Z2343,Z2343⟩,⟨Z3196,Z6571,Z3196,Z3196⟩⟩,⟨⟨Z677,(R Z4574 u36 36),Z7440,Z677⟩,⟨(R u22 Z1509 22),Z5192,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2536 113),(R Z6024 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3316,Z6747,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,Z6942,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4861 u36 36) u42 42) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1860,(R Z5677 u102 102),Z1860,Z1860⟩,⟨(R u63 Z2814 63),(R Z6191 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3794,Z7078,(R u15 Z309 15)⟩,⟨(R u88 Z1161 88),(R Z4993 u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2107 u42 42),(R (R (R Z5769 u36 36) u42 42) u106 106),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3051 127),(R Z6442 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4105,(R Z7249 u82 82),(R u15 Z519 15)⟩,⟨Z1413,Z5125,Z1413,Z1413⟩,⟨(R Z2370 u42 42),(R (R Z5851 u42 42) u106 106),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3226,Z6615,Z3226,Z3226⟩⟩,⟨⟨Z706,(R (R Z4656 u42 42) u106 106),(R Z7630 u118 118),Z706⟩,⟨(R Z1550 u86 86),(R Z5472 u36 36),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2569 113),Z6061,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3359,(R Z6791 u118 118),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R Z6854 u118 118),(R u65 Z19 65)⟩,⟨(R u15 Z728 15),(R Z4741 u36 36),Z7702,(R u15 Z728 15)⟩,⟨(R u88 Z1650 88),Z5505,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2645,(R Z6096 u118 118),Z2645,Z2645⟩⟩,⟨⟨(R u84 Z184 84),Z3672,(R Z6990 u118 118),(R u84 Z184 84)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4885 u42 42) u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1923,(R Z5713 u36 36),Z1923,Z1923⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6226 u82 82) u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z382 88),Z3861,Z7148,(R u88 Z382 88)⟩,⟨(R u90 Z1264 90),(R Z5017 u36 36),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2237 u108 108),(R Z5794 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3112,Z6520,Z3112,Z3112⟩⟩,⟨⟨Z599,(R (R Z4444 u42 42) u106 106),Z7294,Z599⟩,⟨(R u90 Z1436 90),(R Z5151 u36 36),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5959,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6696 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3527,(R Z6899 u118 118),(R u1 Z38 1)⟩,⟨(R u79 Z750 79),Z4766,(R Z7746 u118 118),(R u79 Z750 79)⟩,⟨Z1754,(R Z5616 u36 36),Z1754,Z1754⟩,⟨(R u84 Z2688 84),Z6132,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u65 Z237 65),Z3721,Z7013,(R u65 Z237 65)⟩,⟨Z1069,Z4909,Z1069,Z1069⟩,⟨(R Z1999 u40 40),(R (R Z5732 u42 42) u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2946 113),Z6283,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z429,Z3974,(R Z7191 u82 82),Z429⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5035,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2303,(R Z5813 u102 102),Z2303,Z2303⟩,⟨(R u127 Z3153 127),Z6555,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4526 u42 42) u106 106),(R Z7397 u118 118),(R u15 Z634 15)⟩,⟨Z1491,(R (R Z5175 u42 42) u106 106),Z1491,Z1491⟩,⟨(R u49 Z2524 49),Z5998,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3273 63),Z6721,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3585,Z6920,(R u1 Z89 1)⟩,⟨(R u79 Z786 79),(R Z4839 u36 36),(R Z7813 u118 118),(R u79 Z786 79)⟩,⟨Z1813,(R Z5654 u102 102),Z1813,Z1813⟩,⟨(R u113 Z2745 113),Z6168,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z275,Z3760,(R Z7045 u82 82),Z275⟩,⟨(R (R u22 Z1098 22) u24 24),Z4964,(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨(R u104 Z2075 104),(R (R Z5753 u36 36) u102 102),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u90 Z2998 90),(R Z6343 u118 118),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4061,(R Z7234 u82 82),(R (R Z484 u26 26) u42 42)⟩,⟨Z1382,Z5053,Z1382,Z1382⟩,⟨Z2348,(R (R Z5839 u42 42) u106 106),Z2348,Z2348⟩,⟨Z3201,Z6580,Z3201,Z3201⟩⟩,⟨⟨Z690,(R (R (R Z4596 u42 42) u102 102) u106 106),(R Z7451 u118 118),Z690⟩,⟨Z1516,(R (R Z5447 u42 42) u106 106),Z1516,Z1516⟩,⟨(R u113 Z2540 113),Z6031,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,(R Z6752 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3635,Z6959,Z141⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4866 u36 36),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1873,(R (R Z5687 u42 42) u106 106),Z1873,Z1873⟩,⟨(R u127 Z2837 127),(R Z6196 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3813,Z7108,(R u79 Z328 79)⟩,⟨Z1181,Z5000,Z1181,Z1181⟩,⟨Z2122,(R (R (R Z5773 u36 36) u42 42) u106 106),Z2122,Z2122⟩,⟨(R u127 Z3062 127),Z6454,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4142,(R Z7256 u82 82),(R u79 Z544 79)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5131 u42 42) u106 106),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2377,Z5857,Z2377,Z2377⟩,⟨(R u63 Z3232 63),Z6620,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z710,(R (R Z4664 u42 42) u106 106),Z7643,Z710⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5477 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,Z6066,Z2594,Z2594⟩,⟨Z3393,(R Z6816 u118 118),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,(R Z6879 u118 118),(R u65 Z23 65)⟩,⟨(R u15 Z735 15),Z4747,(R Z7710 u118 118),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5596,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2668 u36 36),(R Z6103 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z189,Z3682,Z6995,Z189⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4889,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1932,(R Z5717 u102 102),Z1932,Z1932⟩,⟨(R u88 Z2903 88),(R Z6231 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u88 Z393 88),Z3873,(R Z7168 u118 118),(R u88 Z393 88)⟩,⟨Z1287,(R Z5021 u102 102),Z1287,Z1287⟩,⟨(R u44 Z2248 44),(R (R (R Z5798 u42 42) u102 102) u106 106),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3121 u108 108),(R Z6526 u118 118),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z612,Z4466,(R Z7305 u118 118),Z612⟩,⟨(R u84 Z1440 84),(R Z5156 u36 36),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u44 Z2466 44),Z5968,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u127 Z3260 127),(R Z6704 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,(R Z6904 u82 82),(R u1 Z42 1)⟩,⟨(R u79 Z757 79),(R Z4804 u102 102),(R Z7764 u118 118),(R u79 Z757 79)⟩,⟨(R Z1762 u106 106),(R Z5624 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u84 Z2693 84),Z6139,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨Z247,Z3730,(R Z7025 u118 118),Z247⟩,⟨(R Z1074 u86 86),(R (R Z4914 u42 42) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2006 104),(R (R Z5736 u42 42) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2955 113),Z6299,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4006,(R Z7196 u82 82),(R u65 Z441 65)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R (R Z5039 u42 42) u106 106),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2326,(R (R Z5817 u42 42) u106 106),Z2326,Z2326⟩,⟨(R u127 Z3164 127),Z6560,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4542,Z7423,(R u79 Z648 79)⟩,⟨Z1496,Z5182,Z1496,Z1496⟩,⟨(R u113 Z2528 113),Z6007,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3293 127),Z6728,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3594,Z6924,(R u1 Z100 1)⟩,⟨(R u79 Z790 79),Z4848,(R Z7849 u118 118),(R u79 Z790 79)⟩,⟨(R u104 Z1845 104),Z5661,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2767,(R Z6175 u82 82),Z2767,Z2767⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3764,(R Z7052 u82 82),(R (R Z296 u86 86) u102 102)⟩,⟨Z1129,(R Z4981 u36 36),Z1129,Z1129⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5757 u36 36) u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u90 Z3009 90),Z6410,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4081 u36 36),(R Z7238 u82 82),(R u90 Z491 90)⟩,⟨Z1389,Z5091,Z1389,Z1389⟩,⟨Z2356,(R (R Z5843 u42 42) u106 106),Z2356,Z2356⟩,⟨Z3210,Z6592,Z3210,Z3210⟩⟩,⟨⟨Z694,(R (R Z4622 u42 42) u106 106),Z7483,Z694⟩,⟨Z1530,Z5462,Z1530,Z1530⟩,⟨(R u49 Z2544 49),Z6038,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3326,(R Z6760 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3642,Z6971,(R Z163 u36 36)⟩,⟨(R Z938 u20 20),(R Z4872 u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1892,(R (R Z5692 u42 42) u106 106),Z1892,Z1892⟩,⟨(R u127 Z2847 127),(R Z6202 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3828,Z7117,(R u79 Z341 79)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5004,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2134 u106 106),(R Z5779 u36 36),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u44 Z3079 44),Z6463,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4162 u42 42) u106 106),(R Z7264 u82 82),(R u79 Z555 79)⟩,⟨(R u90 Z1424 90),Z5136,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2395 u102 102) u106 106),Z5862,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3239 63),Z6628,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z714,Z4678,(R Z7658 u118 118),Z714⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5486,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2606 49),Z6071,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3399,Z6825,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3418,Z6836,(R u1 Z5 1)⟩,⟨Z719,Z4714,(R Z7683 u118 118),Z719⟩,⟨Z1629,(R (R Z5491 u42 42) u106 106),Z1629,Z1629⟩,⟨(R u113 Z2623 113),Z6087,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z172,Z3651,Z6978,Z172⟩,⟨(R u84 Z950 84),Z4878,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1911,Z5706,Z1911,Z1911⟩,⟨Z2859,(R Z6212 u82 82),Z2859,Z2859⟩⟩,⟨⟨Z353,Z3837,(R Z7126 u118 118),Z353⟩,⟨Z1235,Z5009,Z1235,Z1235⟩,⟨(R u44 Z2198 44),(R Z5786 u36 36),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u44 Z3088 44),(R Z6487 u118 118),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z567,Z4178,(R Z7280 u82 82),Z567⟩,⟨(R u84 Z1429 84),Z5144,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2400 u102 102) u106 106),Z5870,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3249 127),Z6664,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,Z6886,(R u65 Z29 65)⟩,⟨(R u79 Z743 79),Z4757,(R Z7730 u118 118),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5604,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6119,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3701,Z7001,(R u1 Z213 1)⟩,⟨Z1023,Z4898,Z1023,Z1023⟩,⟨Z1943,(R Z5723 u102 102),Z1943,Z1943⟩,⟨(R u49 Z2921 49),Z6253,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z406,Z3879,(R Z7173 u82 82),Z406⟩,⟨(R u90 Z1321 90),(R Z5026 u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u44 (R (R Z2264 u36 36) u42 42) 44),(R Z5804 u102 102),(R u44 (R (R Z2264 u36 36) u42 42) 44),(R u44 (R (R Z2264 u36 36) u42 42) 44)⟩,⟨(R u63 Z3127 63),Z6535,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z617 u108 108),Z4502,(R Z7351 u118 118),(R Z617 u108 108)⟩,⟨Z1469,(R Z5164 u102 102),Z1469,Z1469⟩,⟨(R u49 Z2509 49),Z5984,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),Z6713,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3543,(R Z6909 u82 82),(R u65 Z63 65)⟩,⟨(R u15 Z763 15),Z4811,(R Z7774 u118 118),(R u15 Z763 15)⟩,⟨(R Z1788 u36 36),(R (R Z5637 u42 42) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2712 49),Z6155,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u22 Z259 22),Z3742,(R Z7036 u118 118),(R u22 Z259 22)⟩,⟨(R u22 Z1084 22),Z4955,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u104 Z2061 104),Z5746,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z2986 u42 42),Z6315,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4024 u42 42) u106 106),(R Z7224 u82 82),(R u65 Z452 65)⟩,⟨Z1355,Z5044,Z1355,Z1355⟩,⟨Z2338,(R (R Z5822 u42 42) u106 106),Z2338,Z2338⟩,⟨Z3182,Z6567,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4562 u36 36) u42 42) u106 106),(R Z7432 u118 118),(R u79 Z660 79)⟩,⟨Z1503,Z5189,Z1503,Z1503⟩,⟨(R u113 Z2533 113),Z6020,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3298 127),Z6737,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,Z6935,(R u65 Z118 65)⟩,⟨Z810,Z4858,Z810,Z810⟩,⟨Z1854,(R Z5670 u36 36),Z1854,Z1854⟩,⟨Z2806,(R Z6187 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z302 15),Z3773,Z7070,(R u15 Z302 15)⟩,⟨(R u88 Z1156 88),Z4988,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2102,(R Z5764 u36 36),Z2102,Z2102⟩,⟨(R u127 Z3045 127),Z6436,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4091,(R Z7245 u82 82),(R Z507 u106 106)⟩,⟨Z1400,Z5101,Z1400,Z1400⟩,⟨Z2364,(R (R Z5848 u42 42) u106 106),Z2364,Z2364⟩,⟨Z3222,Z6600,Z3222,Z3222⟩⟩,⟨⟨Z703,Z4646,Z7591,Z703⟩,⟨(R u90 Z1539 90),(R Z5467 u36 36),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2549 49),Z6054,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3353,Z6769,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3455,Z6840,(R u1 Z9 1)⟩,⟨Z723,Z4736,Z7693,Z723⟩,⟨(R u88 Z1646 88),Z5497,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2634 113),Z6092,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3666,Z6982,(R u84 Z181 84)⟩,⟨Z969,Z4882,Z969,Z969⟩,⟨(R Z1919 u102 102),(R (R (R Z5710 u36 36) u42 42) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2881 u24 24),(R Z6222 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3848,Z7134,(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1259 u26 26),(R (R (R Z5014 u36 36) u42 42) u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2231,(R Z5790 u102 102),Z2231,Z2231⟩,⟨Z3101,Z6495,Z3101,Z3101⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4344 u42 42) u106 106),(R (R Z7290 u82 82) u118 118),(R u44 Z585 44)⟩,⟨(R u90 Z1433 90),(R (R Z5148 u36 36) u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5950,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),Z6691,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z35,Z3506,Z6892,Z35⟩,⟨(R u79 Z747 79),(R (R Z4761 u42 42) u106 106),Z7742,(R u79 Z747 79)⟩,⟨(R Z1735 u36 36),(R (R (R Z5610 u36 36) u42 42) u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u84 Z2683 84),Z6124,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3716,Z7008,(R u65 Z227 65)⟩,⟨Z1063,Z4902,Z1063,Z1063⟩,⟨(R Z1948 u40 40),Z5728,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2935,Z6264,Z2935,Z2935⟩⟩,⟨⟨(R u1 Z420 1),Z3886,(R Z7180 u82 82),(R u1 Z420 1)⟩,⟨(R u90 Z1330 90),Z5030,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u44 (R (R Z2268 u36 36) u42 42) 44),(R Z5810 u102 102),(R u44 (R (R Z2268 u36 36) u42 42) 44),(R u44 (R (R Z2268 u36 36) u42 42) 44)⟩,⟨(R u63 Z3140 63),Z6546,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4518 u102 102),Z7366,(R u15 Z622 15)⟩,⟨Z1481,(R (R Z5172 u42 42) u106 106),Z1481,Z1481⟩,⟨(R u49 Z2515 49),Z5994,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),Z6718,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,(R (R Z6915 u82 82) u118 118),(R u65 Z70 65)⟩,⟨(R u15 Z767 15),Z4834,(R Z7796 u118 118),(R u15 Z767 15)⟩,⟨Z1799,Z5650,Z1799,Z1799⟩,⟨(R u113 Z2739 113),(R Z6162 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u22 Z264 22),Z3756,(R Z7042 u82 82),(R u22 Z264 22)⟩,⟨(R u22 Z1094 22),(R (R Z4959 u42 42) u106 106),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u104 Z2065 104),Z5750,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6338,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R Z481 u42 42),Z4038,(R Z7229 u82 82),(R Z481 u42 42)⟩,⟨Z1366,Z5050,Z1366,Z1366⟩,⟨Z2344,Z5828,Z2344,Z2344⟩,⟨Z3198,Z6572,Z3198,Z3198⟩⟩,⟨⟨Z680,(R Z4578 u36 36),Z7441,Z680⟩,⟨Z1510,Z5432,Z1510,Z1510⟩,⟨(R u113 Z2537 113),Z6026,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,(R Z6748 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,Z6943,(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4862 u36 36),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1863 104),(R Z5679 u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2815 63),(R Z6192 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3797,(R Z7080 u118 118),(R u15 Z314 15)⟩,⟨(R u88 Z1162 88),(R (R Z4995 u42 42) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2108 u42 42),(R (R (R Z5770 u36 36) u42 42) u106 106),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3056 127),(R Z6443 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4107,(R Z7253 u82 82),(R u15 Z531 15)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5127,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R Z2371 u42 42),(R (R Z5852 u42 42) u106 106),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R Z3227 u118 118),Z6616,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z707,(R (R Z4658 u42 42) u106 106),(R Z7632 u118 118),Z707⟩,⟨Z1553,(R Z5473 u102 102),Z1553,Z1553⟩,⟨(R u113 Z2570 113),Z6062,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3375,Z6807,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,Z6860,(R u65 Z20 65)⟩,⟨(R u15 Z730 15),Z4743,(R Z7703 u118 118),(R u15 Z730 15)⟩,⟨Z1655,Z5508,Z1655,Z1655⟩,⟨Z2647,Z6098,Z2647,Z2647⟩⟩,⟨⟨Z185,Z3675,Z6991,Z185⟩,⟨(R u84 Z1004 84),(R (R Z4886 u42 42) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1929,(R Z5714 u36 36),Z1929,Z1929⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6227 u82 82) u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3864,Z7149,(R u104 (R u88 Z389 88) 104)⟩,⟨(R u90 Z1265 90),(R Z5018 u36 36),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2238 u108 108),(R Z5795 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3118 u108 108),Z6522,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z602,Z4446,Z7295,Z602⟩,⟨(R u84 Z1437 84),(R Z5153 u36 36),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5962 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),Z6700,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3528,Z6900,(R u1 Z39 1)⟩,⟨(R u79 Z751 79),Z4767,Z7747,(R u79 Z751 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R (R Z5618 u42 42) u102 102) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u84 Z2689 84),Z6134,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u65 Z238 65),Z3725,(R Z7014 u118 118),(R u65 Z238 65)⟩,⟨(R Z1070 u86 86),Z4910,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2001 u40 40),(R (R Z5733 u42 42) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2947 113),(R Z6286 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3978,(R Z7192 u82 82),(R u65 Z434 65)⟩,⟨(R u90 Z1337 90),(R (R Z5036 u42 42) u106 106),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2304,(R Z5814 u102 102),Z2304,Z2304⟩,⟨(R u127 Z3154 127),Z6556,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4530,Z7411,(R u79 Z645 79)⟩,⟨Z1493,(R (R Z5176 u42 42) u106 106),Z1493,Z1493⟩,⟨(R u113 Z2525 113),Z5999,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3274 63),Z6722,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3587,Z6921,(R u1 Z90 1)⟩,⟨(R u79 Z787 79),(R (R Z4842 u42 42) u106 106),(R Z7815 u118 118),(R u79 Z787 79)⟩,⟨Z1814,Z5655,Z1814,Z1814⟩,⟨(R Z2750 u118 118),(R Z6170 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z284,Z3761,(R Z7049 u82 82),Z284⟩,⟨(R (R u22 Z1099 22) u24 24),Z4965,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R (R (R Z5754 u36 36) u42 42) u102 102) u106 106),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z3002,(R Z6344 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4063,(R Z7235 u82 82),(R (R Z485 u26 26) u42 42)⟩,⟨Z1383,Z5054,Z1383,Z1383⟩,⟨Z2350,(R (R Z5840 u42 42) u106 106),Z2350,Z2350⟩,⟨Z3202,Z6588,Z3202,Z3202⟩⟩,⟨⟨Z691,(R Z4606 u102 102),Z7452,Z691⟩,⟨(R u22 Z1520 22),(R Z5454 u36 36),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2541,Z6032,Z2541,Z2541⟩,⟨Z3323,(R Z6753 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z146,Z3637,Z6961,Z146⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4867 u36 36),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1874,(R (R Z5689 u42 42) u106 106),Z1874,Z1874⟩,⟨(R u127 Z2840 127),(R Z6198 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3823,Z7114,(R u79 Z331 79)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5001,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2130 u106 106),(R Z5775 u36 36),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3063 127),Z6455,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4146,(R Z7261 u82 82),(R u79 Z545 79)⟩,⟨(R u90 Z1421 90),Z5132,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2378,Z5859,Z2378,Z2378⟩,⟨(R u63 Z3234 63),(R Z6622 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z711,(R (R Z4668 u42 42) u106 106),Z7644,Z711⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5479 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2595 49),Z6067,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3394,Z6818,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R Z6881 u118 118),(R u65 Z24 65)⟩,⟨(R u15 Z738 15),Z4748,Z7720,(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5598 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2669 u20 20),(R Z6104 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z194,Z3686,Z6997,Z194⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4890,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1933,(R (R (R Z5718 u42 42) u102 102) u106 106),Z1933,Z1933⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6232 u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 Z394 104),Z3874,Z7169,(R u104 Z394 104)⟩,⟨(R u90 Z1315 90),(R (R (R Z5022 u42 42) u102 102) u106 106),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u44 Z2249 44),(R (R (R Z5799 u42 42) u102 102) u106 106),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3122 u108 108),(R Z6527 u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z613 u108 108),Z4470,Z7333,(R Z613 u108 108)⟩,⟨Z1447,(R (R (R Z5158 u42 42) u102 102) u106 106),Z1447,Z1447⟩,⟨(R Z2478 u40 40),Z5970,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3261 127),Z6706,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3538,(R Z6905 u82 82),(R u1 Z43 1)⟩,⟨(R u15 Z759 15),(R (R Z4806 u42 42) u106 106),(R Z7766 u118 118),(R u15 Z759 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5630,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2694,Z6140,Z2694,Z2694⟩⟩,⟨⟨Z249,Z3732,Z7031,Z249⟩,⟨Z1075,Z4917,Z1075,Z1075⟩,⟨(R u104 Z2007 104),(R (R Z5737 u42 42) u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2956 113),Z6303,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4010 u36 36),(R Z7198 u82 82),(R u65 Z446 65)⟩,⟨Z1341,(R (R Z5040 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2327,(R (R Z5818 u42 42) u106 106),Z2327,Z2327⟩,⟨(R u127 Z3165 127),(R Z6562 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4546,Z7424,(R u79 Z656 79)⟩,⟨Z1497,Z5183,Z1497,Z1497⟩,⟨(R u113 Z2529 113),Z6015,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3294 127),(R Z6729 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,(R Z6930 u118 118),(R u1 Z104 1)⟩,⟨(R u79 Z791 79),(R Z4849 u36 36),(R Z7852 u118 118),(R u79 Z791 79)⟩,⟨Z1847,Z5662,Z1847,Z1847⟩,⟨(R u22 Z2768 22),(R Z6176 u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3765,Z7057,(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1150 u24 24),(R Z4982 u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 Z2081 104),(R (R Z5758 u36 36) u102 102),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R Z3012 u106 106),Z6411,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z496,(R Z4082 u36 36),(R Z7239 u82 82),Z496⟩,⟨Z1390,(R Z5092 u36 36),Z1390,Z1390⟩,⟨Z2357,(R (R Z5844 u42 42) u106 106),Z2357,Z2357⟩,⟨Z3213,(R Z6594 u118 118),Z3213,Z3213⟩⟩,⟨⟨Z695,(R (R Z4624 u42 42) u106 106),(R Z7484 u118 118),Z695⟩,⟨(R u90 Z1532 90),Z5463,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2545 49),Z6040,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3327,(R Z6761 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3644,Z6972,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z940 u20 20),(R Z4874 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,Z5697,Z1893,Z1893⟩,⟨(R u127 Z2849 127),(R Z6203 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3829,Z7118,(R u79 Z343 79)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5005 u42 42) u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2135,(R Z5781 u36 36),Z2135,Z2135⟩,⟨(R u44 Z3083 44),Z6472,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4164 u42 42) u106 106),(R Z7268 u82 82),(R u79 Z556 79)⟩,⟨(R u84 Z1425 84),Z5137,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2396 u102 102) u106 106),Z5864,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3241 63),Z6659,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z715,Z4694,Z7663,Z715⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5487,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2609 49),Z6072,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3410,(R Z6827 u118 118),Z3410,Z3410⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3420,(R Z6837 u118 118),(R u1 Z6 1)⟩,⟨Z720,Z4718,(R Z7685 u118 118),Z720⟩,⟨(R Z1630 u24 24),(R (R Z5492 u42 42) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2624 113),Z6088,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3661,Z6979,(R u84 Z175 84)⟩,⟨(R u84 Z951 84),Z4879,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1912,Z5707,Z1912,Z1912⟩,⟨Z2860,(R Z6218 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R Z374 u24 24),Z3842,Z7127,(R Z374 u24 24)⟩,⟨Z1247,Z5011,Z1247,Z1247⟩,⟨Z2215,(R Z5787 u36 36),Z2215,Z2215⟩,⟨(R u44 Z3091 44),(R Z6488 u118 118),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z579,Z4182,(R (R Z7281 u82 82) u118 118),Z579⟩,⟨Z1430,Z5145,Z1430,Z1430⟩,⟨Z2401,Z5871,Z2401,Z2401⟩,⟨(R u127 Z3250 127),(R Z6667 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,Z6889,(R u65 Z30 65)⟩,⟨(R u79 Z744 79),(R Z4758 u36 36),(R Z7732 u118 118),(R u79 Z744 79)⟩,⟨Z1712,Z5605,Z1712,Z1712⟩,⟨Z2678,Z6120,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z221 65),Z3703,Z7005,(R u65 Z221 65)⟩,⟨(R u22 Z1025 22),Z4899,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1944,(R Z5724 u102 102),Z1944,Z1944⟩,⟨(R u49 Z2927 49),Z6255,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3880,(R Z7176 u82 82),(R u1 Z411 1)⟩,⟨(R u90 Z1324 90),(R Z5027 u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 (R Z2265 u42 42) 44),(R Z5805 u102 102),(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨(R u63 Z3128 63),Z6536,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z618,Z4506,Z7353,Z618⟩,⟨Z1470,Z5166,Z1470,Z1470⟩,⟨(R u49 Z2510 49),Z5986,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),(R Z6714 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3553,(R Z6911 u82 82),(R u65 Z65 65)⟩,⟨(R u15 Z764 15),Z4812,(R Z7785 u118 118),(R u15 Z764 15)⟩,⟨(R Z1789 u36 36),Z5647,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2717 49),Z6156,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3745,(R Z7037 u82 82),(R u22 Z261 22)⟩,⟨(R u22 Z1085 22),(R Z4956 u36 36),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u104 Z2062 104),Z5747,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R Z2988 u26 26) u42 42),Z6318,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z455,Z4026,(R (R Z7225 u82 82) u118 118),Z455⟩,⟨Z1356,Z5046,Z1356,Z1356⟩,⟨Z2339,Z5823,Z2339,Z2339⟩,⟨Z3194,Z6568,Z3194,Z3194⟩⟩,⟨⟨Z669,(R (R (R Z4564 u36 36) u42 42) u106 106),Z7434,Z669⟩,⟨Z1504,Z5190,Z1504,Z1504⟩,⟨(R u113 Z2534 113),(R Z6022 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3299 127),Z6738,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3617,Z6936,(R u65 Z126 65)⟩,⟨Z811,(R (R Z4859 u36 36) u102 102),Z811,Z811⟩,⟨(R u104 Z1856 104),(R (R (R Z5673 u42 42) u102 102) u106 106),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2808 63),(R Z6188 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3774,Z7071,(R u15 Z305 15)⟩,⟨(R u88 Z1158 88),Z4990,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2104 u42 42),(R Z5766 u36 36),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3049 127),Z6438,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z512,(R (R Z4096 u42 42) u106 106),(R (R Z7246 u82 82) u118 118),Z512⟩,⟨Z1401,Z5116,Z1401,Z1401⟩,⟨Z2368,(R (R Z5849 u42 42) u106 106),Z2368,Z2368⟩,⟨(R Z3224 u118 118),Z6607,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z704,(R (R Z4652 u42 42) u106 106),Z7594,Z704⟩,⟨Z1542,(R Z5469 u36 36),Z1542,Z1542⟩,⟨(R u49 Z2550 49),Z6055,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3355,Z6781,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,Z6844,(R u1 Z12 1)⟩,⟨(R u15 Z726 15),Z4738,Z7694,(R u15 Z726 15)⟩,⟨(R u88 Z1647 88),Z5503,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2635 113),(R Z6094 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z182,Z3668,Z6984,Z182⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4883 u42 42) u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1920 u102 102),(R Z5711 u36 36),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6223 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3849,(R Z7135 u118 118),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1260 u26 26),(R Z5015 u36 36),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2235,(R Z5791 u102 102),Z2235,Z2235⟩,⟨Z3108,Z6496,Z3108,Z3108⟩⟩,⟨⟨Z593,Z4426,(R Z7291 u82 82),Z593⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z5149 u36 36),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5954,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),Z6692,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,Z6893,(R u1 Z36 1)⟩,⟨(R u79 Z748 79),Z4764,Z7744,(R u79 Z748 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5614 u36 36),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2684,Z6130,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z232 65),Z3718,Z7010,(R u65 Z232 65)⟩,⟨Z1064,Z4903,Z1064,Z1064⟩,⟨(R Z1950 u40 40),Z5730,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2940 113),Z6272,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3895,(R (R Z7186 u82 82) u118 118),(R u1 Z423 1)⟩,⟨(R u90 Z1333 90),Z5032,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2295,(R Z5811 u102 102),Z2295,Z2295⟩,⟨(R u127 Z3151 127),Z6547,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4520 u102 102),(R Z7368 u118 118),(R u15 Z630 15)⟩,⟨Z1482,(R (R Z5173 u42 42) u106 106),Z1482,Z1482⟩,⟨(R u49 Z2518 49),Z5995,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3271 63),Z6719,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3579,(R Z6916 u82 82),(R Z87 u82 82)⟩,⟨(R u15 Z768 15),Z4836,(R Z7806 u118 118),(R u15 Z768 15)⟩,⟨Z1808,Z5652,Z1808,Z1808⟩,⟨(R u113 Z2743 113),(R Z6163 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3758,(R Z7043 u82 82),(R u22 Z267 22)⟩,⟨(R u22 Z1095 22),Z4960,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u104 Z2073 104),Z5751,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2992,Z6340,Z2992,Z2992⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4046,(R Z7230 u82 82),(R (R Z482 u26 26) u42 42)⟩,⟨Z1370,Z5051,Z1370,Z1370⟩,⟨Z2345,Z5833,Z2345,Z2345⟩,⟨Z3199,Z6578,Z3199,Z3199⟩⟩,⟨⟨Z688,(R Z4590 u102 102),(R Z7442 u118 118),Z688⟩,⟨(R u22 Z1514 22),(R (R Z5436 u42 42) u106 106),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2538 113),Z6028,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,(R Z6749 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,(R Z6944 u118 118),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4863 u36 36),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1868 u108 108),(R (R Z5680 u42 42) u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2826 63),(R Z6194 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3799,Z7081,(R u15 Z317 15)⟩,⟨Z1167,Z4997,Z1167,Z1167⟩,⟨Z2109,(R (R (R Z5771 u36 36) u42 42) u106 106),Z2109,Z2109⟩,⟨(R u127 Z3057 127),Z6448,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4118,(R Z7254 u82 82),(R u79 Z539 79)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5128 u36 36),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R Z2373 u42 42),Z5853,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R Z3228 u118 118),Z6618,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z708,(R (R Z4660 u42 42) u106 106),Z7640,Z708⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5474 u42 42) u102 102) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2575 113),Z6063,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3380,Z6808,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R Z6861 u118 118),(R u65 Z21 65)⟩,⟨(R u15 Z731 15),(R (R Z4744 u42 42) u106 106),Z7708,(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5587,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2652,Z6099,Z2652,Z2652⟩⟩,⟨⟨(R u84 Z186 84),Z3677,Z6992,(R u84 Z186 84)⟩,⟨(R u84 Z1005 84),(R (R Z4887 u42 42) u106 106),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1930,(R Z5715 u36 36),Z1930,Z1930⟩,⟨(R u88 Z2892 88),(R (R Z6228 u82 82) u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u88 Z391 88),Z3866,(R Z7150 u118 118),(R u88 Z391 88)⟩,⟨(R u90 Z1267 90),(R Z5019 u36 36),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2240 u108 108),(R (R (R Z5796 u42 42) u102 102) u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3119,Z6523,Z3119,Z3119⟩⟩,⟨⟨Z603,Z4454,Z7296,Z603⟩,⟨(R u84 Z1438 84),(R Z5154 u36 36),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5963 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),(R Z6702 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3531,(R Z6901 u82 82),(R u1 Z40 1)⟩,⟨(R u79 Z752 79),Z4802,(R Z7757 u118 118),(R u79 Z752 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5621 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2690,Z6135,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z239 65),Z3726,Z7015,(R u65 Z239 65)⟩,⟨(R Z1071 u86 86),(R Z4911 u36 36),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2002 u40 40),(R (R Z5734 u42 42) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2952 113),Z6292,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3998,(R Z7193 u82 82),(R u65 Z437 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5037 u42 42) u106 106),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2318,(R Z5815 u102 102),Z2318,Z2318⟩,⟨(R u127 Z3162 127),Z6558,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4534,Z7412,(R u79 Z646 79)⟩,⟨Z1494,(R (R Z5177 u42 42) u106 106),Z1494,Z1494⟩,⟨(R u113 Z2526 113),Z6000,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3291 127),Z6723,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,Z6922,(R u1 Z91 1)⟩,⟨(R u79 Z788 79),Z4845,(R Z7817 u118 118),(R u79 Z788 79)⟩,⟨Z1815,(R (R Z5656 u42 42) u106 106),Z1815,Z1815⟩,⟨Z2761,(R Z6172 u82 82),Z2761,Z2761⟩⟩,⟨⟨(R Z294 u86 86),Z3762,(R Z7050 u82 82),(R Z294 u86 86)⟩,⟨(R (R u22 Z1100 22) u24 24),Z4979,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z5755 u36 36) u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u90 Z3004 90),Z6346,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z486,Z4074,(R (R Z7236 u82 82) u118 118),Z486⟩,⟨Z1387,Z5055,Z1387,Z1387⟩,⟨Z2351,(R (R Z5841 u42 42) u106 106),Z2351,Z2351⟩,⟨Z3203,Z6590,Z3203,Z3203⟩⟩,⟨⟨Z692,(R Z4610 u102 102),(R Z7459 u118 118),Z692⟩,⟨(R u90 Z1527 90),(R (R Z5457 u42 42) u106 106),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2542 49),(R Z6034 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,(R Z6754 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z152,Z3639,Z6968,Z152⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4868 u102 102),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1875,(R (R Z5690 u42 42) u106 106),Z1875,Z1875⟩,⟨(R u127 Z2841 127),(R Z6199 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3826,Z7115,(R u79 Z335 79)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5002 u36 36),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2131 u106 106),(R Z5777 u36 36),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3068,Z6459,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z550 79),(R Z4154 u102 102),(R Z7262 u82 82),(R u79 Z550 79)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5134,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2384,Z5860,Z2384,Z2384⟩,⟨(R u63 Z3235 63),(R Z6623 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z712,(R (R Z4670 u42 42) u106 106),Z7648,Z712⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5481 u42 42) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),Z6068,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3395,Z6819,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R Z6883 u118 118),(R u65 Z25 65)⟩,⟨(R u15 Z739 15),Z4749,(R Z7721 u118 118),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5599 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6108,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z200 1),Z3688,Z6998,(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4892,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1934,(R Z5719 u102 102),Z1934,Z1934⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6234,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3875,(R Z7170 u118 118),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u90 Z1317 90),(R Z5023 u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2252 44),(R (R (R Z5800 u42 42) u102 102) u106 106),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3123 u108 108),(R Z6528 u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4478 u102 102),Z7343,(R Z614 u108 108)⟩,⟨Z1452,(R Z5159 u102 102),Z1452,Z1452⟩,⟨(R u104 Z2494 104),Z5978,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3263 127),Z6708,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3539,(R Z6906 u82 82),(R u1 Z44 1)⟩,⟨(R u15 Z760 15),Z4807,Z7767,(R u15 Z760 15)⟩,⟨Z1765,(R (R Z5634 u42 42) u106 106),Z1765,Z1765⟩,⟨Z2700,Z6146,Z2700,Z2700⟩⟩,⟨⟨(R u22 Z250 22),Z3733,(R Z7032 u118 118),(R u22 Z250 22)⟩,⟨(R u22 Z1081 22),Z4919,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u104 Z2009 104),Z5739,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2958 113),Z6310,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4014 u102 102),(R Z7199 u82 82),(R u65 Z447 65)⟩,⟨Z1343,(R (R Z5041 u42 42) u106 106),Z1343,Z1343⟩,⟨Z2328,(R (R Z5819 u42 42) u106 106),Z2328,Z2328⟩,⟨(R u127 Z3166 127),(R Z6563 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4550,Z7425,(R u79 Z657 79)⟩,⟨Z1499,Z5186,Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z6016,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),Z6730,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,Z6931,(R u65 Z115 65)⟩,⟨(R u79 Z792 79),(R (R Z4852 u42 42) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1848,(R (R Z5663 u36 36) u102 102),Z1848,Z1848⟩,⟨(R u22 Z2769 22),(R Z6182 u82 82),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3767,Z7058,(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1151 u24 24),Z4983,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z5759 u36 36) u102 102),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z3018,Z6412,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z497 90),(R Z4083 u36 36),(R Z7240 u82 82),(R u90 Z497 90)⟩,⟨Z1392,Z5094,Z1392,Z1392⟩,⟨Z2358,(R (R Z5845 u42 42) u106 106),Z2358,Z2358⟩,⟨Z3215,(R Z6595 u118 118),Z3215,Z3215⟩⟩,⟨⟨Z696,Z4630,(R Z7486 u118 118),Z696⟩,⟨(R u90 Z1533 90),(R (R Z5464 u36 36) u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2546 49),Z6042,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3328,(R (R Z6762 u82 82) u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3645,Z6973,(R (R Z165 u20 20) u36 36)⟩,⟨(R Z941 u20 20),(R Z4875 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1894,Z5702,Z1894,Z1894⟩,⟨(R u127 Z2850 127),(R Z6204 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3830,Z7119,(R u79 Z344 79)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5006,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2189,(R Z5783 u36 36),Z2189,Z2189⟩,⟨(R u44 Z3085 44),Z6483,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4170,(R Z7269 u82 82),(R u79 Z557 79)⟩,⟨Z1426,(R Z5138 u36 36),Z1426,Z1426⟩,⟨(R Z2397 u106 106),Z5865,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3244 63),Z6660,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z716,Z4698,(R Z7665 u118 118),Z716⟩,⟨Z1606,(R (R Z5488 u42 42) u106 106),Z1606,Z1606⟩,⟨(R u49 Z2610 49),Z6078,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,Z6829,Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37730 ok37730)
