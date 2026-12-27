import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s37659 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 9002776794681489833992) (lf 57349)) (node (lf 1826977) (lf 107215269593152) (lf 7305793456577180106802) (lf 1826977)) (node (lf 56630687883271) (lf 7600977391653600460852) (lf 56630687883271) (lf 56630687883271)) (node (lf 13429788193594314408036) (lf 1004403881905946644) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1138699) (lf 3277149) (lf 936830095748923404) (lf 1138699)) (node (lf 12550758539) (lf 783705508053106704) (lf 115462680231996) (lf 12550758539)) (node (lf 1062962225558880396) (lf 1135009369001033786) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8255332403) (lf 1044940128319766570) (lf 8255332403) (lf 8255332403))) (node (node (lf 1224996691971784716) (lf 819744752043212816) (lf 936846588960456724) (lf 1224996691971784716)) (node (lf 64324987412501) (lf 8855247889082935050268) (lf 1044950569250947154) (lf 64324987412501)) (node (lf 1126021967331868874) (lf 981896877006602316) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9298289549712696230074) (lf 909834883244310596) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237129) (lf 837768497676632116) (lf 8707664934791293583398) (lf 1237129)) (node (lf 138001260109979) (lf 9297969756748374245422) (lf 138001260109979) (lf 138001260109979)) (node (lf 958565) (lf 122609506254856) (lf 958565) (lf 958565)) (node (lf 141304157569216) (lf 1062972121699680338) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 1597575) (lf 3522881) (lf 8707691939896383438856) (lf 1597575)) (node (lf 6509830161) (lf 112161125564492) (lf 1062950674377441336) (lf 6509830161)) (node (lf 12101532526851584983048) (lf 98964100350004) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16980484301) (lf 105013293318164) (lf 16980484301) (lf 16980484301))) (node (node (lf 1155085) (lf 3539303) (lf 7305739392490930634764) (lf 1155085)) (node (lf 11745452199) (lf 7527109330774125920272) (lf 9002902928456405270596) (lf 11745452199)) (node (lf 8781650092016033906830) (lf 918839885153534016) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681396) (lf 1062972119552196658) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 3422773267) (lf 107212048367632) (lf 945837291111677972) (lf 3422773267)) (node (lf 134152768102578) (lf 864776895194464284) (lf 134152768102578) (lf 134152768102578)) (node (lf 12839366271999406604316) (lf 1135026961187029078) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 114852675792886373586534460) (lf 1098986074036666436) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107144219) (lf 107214464286772) (lf 1062940778772791334) (lf 6107144219)) (node (lf 68723570810909) (lf 1080959575597318190) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040927463) (lf 860268902083624972) (lf 16040927463) (lf 16040927463)) (node (lf 3260685) (lf 5460866824533992112136) (lf 3260685) (lf 3260685)))) (node (node (node (lf 565253) (lf 3490121) (lf 9002893888271801679880) (lf 565253)) (node (lf 30239724199943) (lf 138549404860502) (lf 936859785516105784) (lf 30239724199943)) (node (lf 8634058124478226456770) (lf 1080963973643829302) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040911055) (lf 860288695038050342) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537279629) (lf 3309941) (lf 8560172032700990390284) (lf 10537279629)) (node (lf 131954281660560) (lf 8043699229632225706000) (lf 9003074065242245660740) (lf 131954281660560)) (node (lf 16309248211) (lf 1135012667535917120) (lf 16309248211) (lf 16309248211)) (node (lf 7986896983) (lf 1004418177973239864) (lf 7986896983) (lf 7986896983))) (node (node (lf 1243022086335799314) (lf 89620667351068) (lf 936859783100186644) (lf 1243022086335799314)) (node (lf 100617327796375) (lf 918820091662532636) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695200) (lf 122605479125012) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 909407) (lf 945866978798223434) (lf 909407) (lf 909407))) (node (node (lf 33537319477261) (lf 107214598504502) (lf 1062940778773053478) (lf 33537319477261)) (node (lf 11806208975238779568160) (lf 1080959576134516782) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7584161893) (lf 1004410478438940684) (lf 7584161893) (lf 7584161893)) (node (lf 3522845) (lf 666607515668217864) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3227987) (lf 1062963870396416008) (lf 11208302727)) (node (lf 7046897703) (lf 6420169578360718196752) (lf 9003056044246666379320) (lf 7046897703)) (node (lf 12249052438445024641036) (lf 864793388808405050) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175194321) (lf 1044926379995160614) (lf 16175194321) (lf 16175194321))) (node (node (lf 5301723143) (lf 3359103) (lf 1098955282677727244) (lf 5301723143)) (node (lf 102816619585683) (lf 7084333436405832597532) (lf 945866978596896842) (lf 102816619585683)) (node (lf 47834326425623) (lf 131948912230472) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710125199416) (lf 115455096930364) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12147990677) (lf 864786796906020910) (lf 6567806593440074252326) (lf 12147990677)) (node (lf 8120705081) (lf 981870488727535644) (lf 8120705081) (lf 8120705081)) (node (lf 1892515) (lf 828737104602660872) (lf 1892515) (lf 1892515)) (node (lf 1827007) (lf 14966980700) (lf 1827007) (lf 1827007))) (node (node (lf 87971467575436) (lf 105564055601216) (lf 936859784576581674) (lf 87971467575436)) (node (lf 1728707) (lf 9297996781644673400884) (lf 1728707) (lf 1728707)) (node (lf 8255266891) (lf 1044912086343999500) (lf 8255266891) (lf 8255266891)) (node (lf 3244331) (lf 7748380183268449107976) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 90119) (lf 3522875) (lf 7305712368694143107080) (lf 90119)) (node (lf 1826971) (lf 13086933064) (lf 8560181060790966075442) (lf 1826971)) (node (lf 98531217821732469624815622) (lf 918833288083767348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429788193594314358860) (lf 882786897200971796) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 5033385995) (lf 3375457) (lf 6567788564747913576460) (lf 5033385995)) (node (lf 1941675) (lf 7527082309176361648144) (lf 134154378182716) (lf 1941675)) (node (lf 43435743043599) (lf 918839882200711232) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662515) (lf 1004403883919212594) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956873) (lf 878307490117713936) (lf 828743699323617300) (lf 9731956873)) (node (lf 3825639445) (lf 7084369465202851627036) (lf 1062977062656868444) (lf 3825639445)) (node (lf 9224371956382669815962) (lf 1135019264605683788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732019261) (lf 945863686705791044) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319061) (lf 107214463893556) (lf 7453313359374526644262) (lf 1319061)) (node (lf 1126004372998078618) (lf 7527109347266800336942) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15638241477) (lf 105012488011784) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 127558314950748) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3227973) (lf 909801896486076424) (lf 1335443)) (node (lf 12953329821) (lf 112163273244748) (lf 936856486981173304) (lf 12953329821)) (node (lf 50033081294923) (lf 1135006070466347060) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211047) (lf 1044916484390510612) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887580933094851559428) (lf 3309933) (lf 8560117989505461846028) (lf 9887580933094851559428)) (node (lf 16040452263) (lf 864770298124697616) (lf 8707773037675025088580) (lf 16040452263)) (node (lf 132505178579089) (lf 927847084408291392) (lf 132505178579089) (lf 132505178579089)) (node (lf 16980549875) (lf 101161445589048) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013707411) (lf 878297595318222876) (lf 1098959680723976212) (lf 12013707411)) (node (lf 134152768102548) (lf 8043645193033766928412) (lf 134152768102548) (lf 134152768102548)) (node (lf 12839492374438441746460) (lf 131949449314390) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1153060609606975724) (lf 122609506762822) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12550643867) (lf 864791194952532022) (lf 8560172046994641551398) (lf 12550643867)) (node (lf 11658900734477227950108) (lf 8855355985369596788782) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16040911047) (lf 1004393985764278284) (lf 16040911047) (lf 16040911047)) (node (lf 3408145) (lf 7231754255613330292744) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000375941) (lf 3244363) (lf 8560181037701221892104) (lf 10000375941)) (node (lf 127005875364007) (lf 119859854639194) (lf 9002920936257845018680) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 927841586850152502) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 882796792805621798) (lf 1974385) (lf 1974385))) (node (node (lf 112710479093893) (lf 3424633) (lf 936859782563315724) (lf 112710479093893)) (node (lf 63225878454323) (lf 79171280355344) (lf 1044949476047650886) (lf 63225878454323)) (node (lf 1728709) (lf 927853678659469384) (lf 1728709) (lf 1728709)) (node (lf 7986667575) (lf 1062950674377728056) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 107212853477404) (lf 9002920916466635718676) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 918820093944234012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942181) (lf 860264503768612872) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 122609103241290) (lf 2105583) (lf 2105583))) (node (node (lf 51129237020685) (lf 878307492936286266) (lf 828755793951522858) (lf 51129237020685)) (node (lf 11806492703664705568800) (lf 819754093060210740) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8121032777) (lf 909804096918732812) (lf 8121032777) (lf 8121032777)) (node (lf 3490079) (lf 936830095480487944) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3359063) (lf 8707809033486695284744) (lf 11208417415)) (node (lf 860169) (lf 7084252365015470014480) (lf 114362363183164) (lf 860169)) (node (lf 114912724082829) (lf 9298023806540972556346) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248952557) (lf 1062972118746890278) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745239183) (lf 3473791) (lf 6789149498030877360148) (lf 11745239183)) (node (lf 8929061900174174208146) (lf 783712102841171996) (lf 1062960569982353482) (lf 8929061900174174208146)) (node (lf 1794139) (lf 1135026961187029064) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 14966030396) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691175943) (lf 918829992434565166) (lf 936842192121839654) (lf 3691175943)) (node (lf 12953526453) (lf 1134992876326617116) (lf 12953526453) (lf 12953526453)) (node (lf 1990851) (lf 122604673794056) (lf 1990851) (lf 1990851)) (node (lf 8658067569) (lf 129756332286060) (lf 8658067569) (lf 8658067569))) (node (node (lf 270359) (lf 927847087293972544) (lf 1062963872678117418) (lf 270359)) (node (lf 97926681079912863791333380) (lf 864790090273521716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726091) (lf 1062972117002059788) (lf 15906726091) (lf 15906726091)) (node (lf 3359023) (lf 9002758780282980319240) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3309885) (lf 9002812823478508863496) (lf 1106053)) (node (lf 1564815) (lf 131952334995528) (lf 1062963873214988338) (lf 1564815)) (node (lf 113263053914246) (lf 981883680853770292) (lf 113263053914246) (lf 113263053914246)) (node (lf 16980484331) (lf 909832138022010900) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476770955) (lf 3490145) (lf 936839991353720844) (lf 11476770955)) (node (lf 1433647) (lf 810727104206766096) (lf 129749620588604) (lf 1433647)) (node (lf 114912858300615) (lf 105559559307328) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315699) (lf 1004410480989077554) (lf 16846315699) (lf 16846315699))) (node (node (lf 14026940557) (lf 89619862044688) (lf 828743701471100948) (lf 14026940557)) (node (lf 7852236853) (lf 819740902141902876) (lf 7852236853) (lf 7852236853)) (node (lf 68725718605901) (lf 113256140816462) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329366109) (lf 107758515617860) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12416458889) (lf 107214464008244) (lf 8707691956389057855526) (lf 12416458889)) (node (lf 35738222026781) (lf 7527136368864564609070) (lf 35738222026781) (lf 35738222026781)) (node (lf 1099008067021611204) (lf 1044909887320743944) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3318163) (lf 1062977068226936936) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 1044909887320457224) (lf 1409359877)) (node (lf 1400995) (lf 113262784872526) (lf 8707746009480191049784) (lf 1400995)) (node (lf 99740291233317385855918146) (lf 864791188845625398) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449927727) (lf 1062972117538930708) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887797112474236461060) (lf 3408241) (lf 909804095509331980) (lf 9887797112474236461060)) (node (lf 1433745) (lf 8855301925681393827856) (lf 1062963874422947908) (lf 1433745)) (node (lf 1080978823360118928) (lf 1080969471202082880) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16980549813) (lf 1004410481391730744) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013756563) (lf 878301993364799516) (lf 882786896999645204) (lf 12013756563)) (node (lf 93694038668630720082395158) (lf 9298023790048298139676) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778327) (lf 1080983765390327898) (lf 778327) (lf 778327)) (node (lf 140754468897004) (lf 122608834805830) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 12550627467) (lf 107214598225974) (lf 909818390368567334) (lf 12550627467)) (node (lf 516151) (lf 927837188803641390) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 860288693293219852) (lf 15503777959) (lf 15503777959)) (node (lf 3522833) (lf 7748263089678137262088) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1105927) (lf 3391821) (lf 7748542312855034740744) (lf 1105927)) (node (lf 1035927981531652258) (lf 10939727968) (lf 1062963873617641528) (lf 1035927981531652258)) (node (lf 42336231399437) (lf 1135007169977696310) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132323242088) (lf 114360350138406) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1171471) (lf 3539321) (lf 114358605283340) (lf 1171471)) (node (lf 11289920815357227335731) (lf 9298140877041540218896) (lf 1062958370959097926) (lf 11289920815357227335731)) (node (lf 14161584277) (lf 1080976068271767624) (lf 14161584277) (lf 14161584277)) (node (lf 66528440393833) (lf 107758515421244) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537312389) (lf 107212853674012) (lf 1062963871201722388) (lf 10537312389)) (node (lf 35737953558581) (lf 927827291588378652) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892581) (lf 860268901815189512) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 1062960575552520266) (lf 2056431) (lf 2056431))) (node (node (lf 85837127537679366701088780) (lf 927843788759089210) (lf 1044928579018129450) (lf 85837127537679366701088780)) (node (lf 1597507) (lf 9297978767246163886132) (lf 1597507) (lf 1597507)) (node (lf 15638249700) (lf 122609506287628) (lf 15638249700) (lf 15638249700)) (node (lf 3260709) (lf 8707529810309797806088) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1122313) (lf 3359067) (lf 1098953083654471688) (lf 1122313)) (node (lf 32438747488267) (lf 8043483056850111528976) (lf 1098986069003108412) (lf 32438747488267)) (node (lf 130306155323589) (lf 102262635036730) (lf 130306155323589) (lf 130306155323589)) (node (lf 17248952529) (lf 93464864194602) (lf 17248952529) (lf 17248952529))) (node (node (lf 11745222791) (lf 89620667195420) (lf 747678908178284564) (lf 11745222791)) (node (lf 3825639475) (lf 6715425576528734748700) (lf 1044950576230367314) (lf 3825639475)) (node (lf 67626072694859) (lf 131949449314376) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599019) (lf 129755190755388) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237127) (lf 107214061436974) (lf 8707628905994274553894) (lf 1237127)) (node (lf 33539064422427) (lf 6862999539014284247086) (lf 33539064422427) (lf 33539064422427)) (node (lf 7315726437) (lf 891817738707189768) (lf 7315726437) (lf 7315726437)) (node (lf 8658034785) (lf 134155385569396) (lf 8658034785) (lf 8658034785))) (node (node (lf 221199) (lf 981890282822516800) (lf 936849889508655154) (lf 221199)) (node (lf 13758931077) (lf 864790092555223092) (lf 13758931077) (lf 13758931077)) (node (lf 16846250187) (lf 747678908379611156) (lf 16846250187) (lf 16846250187)) (node (lf 3522863) (lf 7231889363602151653384) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 936849886690082824) (lf 1597573)) (node (lf 2214830097) (lf 138549404860488) (lf 891813885987225656) (lf 2214830097)) (node (lf 57729259987013) (lf 981883681256456244) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980517101) (lf 114359142178836) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476885643) (lf 3228003) (lf 765688906493804556) (lf 11476885643)) (node (lf 11142112669538808283150) (lf 7084369458605781860368) (lf 7453376426261984362564) (lf 11142112669538808283150)) (node (lf 8781650092566125297862) (lf 7600977398250670227520) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727597867109) (lf 945860937054306354) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1204243) (lf 89619862126608) (lf 882786895388966932) (lf 1204243)) (node (lf 134702591025331) (lf 837755299040804892) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332555702301) (lf 113257751511118) (lf 53332555702301) (lf 53332555702301)) (node (lf 114852675792889672658419804) (lf 1044957722250641476) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 828750302433935496) (lf 107214464090164) (lf 114360349851686) (lf 828750302433935496)) (node (lf 68723570860061) (lf 864786794020339758) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 1062972116733624328) (lf 7047274567) (lf 7047274567)) (node (lf 3457287) (lf 1099005860212703327) (lf 3457287) (lf 3457287)))) (node (node (node (lf 106501) (lf 3342663) (lf 936856483759947784) (lf 106501)) (node (lf 160535408967684) (lf 119859854393430) (lf 891813887463702584) (lf 160535408967684)) (node (lf 99740291233317385788735498) (lf 8855301946572114755638) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 1004396186532397094) (lf 16175194319) (lf 16175194319))) (node (node (lf 112710479093899) (lf 3506545) (lf 7305793435686459179020) (lf 112710479093899)) (node (lf 1581201) (lf 79171280240656) (lf 1044942872669552708) (lf 1581201)) (node (lf 12470512453668972421186) (lf 981890279936835648) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147507) (lf 114362028589112) (lf 8121147507) (lf 8121147507))) (node (node (lf 1220629) (lf 89620667236380) (lf 7453376399873705295892) (lf 1220629)) (node (lf 101717107957927) (lf 85768350007324) (lf 101717107957927) (lf 101717107957927)) (node (lf 70925010313249) (lf 1135039055815114848) (lf 70925010313249) (lf 70925010313249)) (node (lf 1056863) (lf 1062958370959122502) (lf 1056863) (lf 1056863))) (node (node (lf 1286173) (lf 107214598307894) (lf 1062963872409681958) (lf 1286173)) (node (lf 1564855) (lf 981880384332185646) (lf 1564855) (lf 1564855)) (node (lf 7584161895) (lf 76972189777932) (lf 7584161895) (lf 7584161895)) (node (lf 3293461) (lf 6124985639985762959368) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4765048839) (lf 3457359) (lf 9002920909869565952008) (lf 4765048839)) (node (lf 466983) (lf 131952335061104) (lf 1044936275599786040) (lf 466983)) (node (lf 59929625468997) (lf 1080963974181027894) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657395039200706664) (lf 1004418176765280294) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5301739535) (lf 3391869) (lf 945832893736435724) (lf 5301739535)) (node (lf 100617462112403) (lf 1080943083460100112) (lf 114362766032970) (lf 100617462112403)) (node (lf 2007189) (lf 1080977167783411784) (lf 2007189) (lf 2007189)) (node (lf 113643749955258445950943288) (lf 13960208444) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1220741) (lf 878300895061114926) (lf 1044916484390486036) (lf 1220741)) (node (lf 8120639543) (lf 85769960734748) (lf 8120639543) (lf 8120639543)) (node (lf 1876131) (lf 1004393985495842824) (lf 1876131) (lf 1876131)) (node (lf 2023647) (lf 115462680338514) (lf 2023647) (lf 2023647))) (node (node (lf 88521223348365) (lf 1080966176089964602) (lf 882798991627550762) (lf 88521223348365)) (node (lf 680003) (lf 837768492509249588) (lf 680003) (lf 680003)) (node (lf 7449976939) (lf 105012756447244) (lf 7449976939) (lf 7449976939)) (node (lf 3424553) (lf 6789149491433807593480) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9740205138888510980100) (lf 3490139) (lf 6124985642184786214924) (lf 9740205138888510980100)) (node (lf 1342130966160039946) (lf 9297861653864642740240) (lf 114362765885500) (lf 1342130966160039946)) (node (lf 1062963875027697860) (lf 918836586618650682) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7852679219) (lf 114360618573866) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 878287698908119056) (lf 8560054943508725055508) (lf 1187857)) (node (lf 33538661834773) (lf 7527082315773431414812) (lf 134154378182748) (lf 33538661834773)) (node (lf 104576584825607806998102042) (lf 927853679867445324) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846315707) (lf 891820491177246788) (lf 16846315707) (lf 16846315707))) (node (node (lf 10134659209) (lf 107214061633582) (lf 7453286337776762372134) (lf 10134659209)) (node (lf 94905178124558541550665754) (lf 810743596210094126) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852630117) (lf 909801897895477256) (lf 7852630117) (lf 7852630117)) (node (lf 8657838145) (lf 1044950569250971730) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319067) (lf 107215269396544) (lf 97862709379122) (lf 1319067)) (node (lf 47834058006599) (lf 98962489540660) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941613) (lf 860285395295158292) (lf 1941613) (lf 1941613)) (node (lf 3359031) (lf 7748398197666958622728) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 6789203534629336137736) (lf 90117)) (node (lf 1269911) (lf 1135012670153392192) (lf 936856486578520114) (lf 1269911)) (node (lf 98531217821735768226848834) (lf 8043699249423435006004) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429734148749317144652) (lf 105013293056020) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 2885787659) (lf 3293533) (lf 8559955859918876213260) (lf 2885787659)) (node (lf 15772115115) (lf 6862999522521609830416) (lf 13959397436) (lf 15772115115)) (node (lf 1062963875027648652) (lf 1080966173204283450) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7718199347) (lf 1044957720505810986) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224996691971784712) (lf 837759150552727568) (lf 801722103706828820) (lf 1224996691971784712)) (node (lf 4094107701) (lf 810733702887145500) (lf 1098993765584699474) (lf 4094107701)) (node (lf 999919527894007962) (lf 9298140910026889052236) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2072701) (lf 1004413780731969604) (lf 2072701) (lf 2072701))) (node (node (lf 1515671) (lf 878304193998700596) (lf 9002812839971183280166) (lf 1515671)) (node (lf 138001260044443) (lf 7084369475098456277038) (lf 138001260044443) (lf 138001260044443)) (node (lf 827461) (lf 945860934235734024) (lf 827461) (lf 827461)) (node (lf 3162371) (lf 1098993770618060882) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3547567) (lf 9002839845076273135624) (lf 1204363)) (node (lf 6510092321) (lf 112163273048140) (lf 1098979471933276216) (lf 6510092321)) (node (lf 1477237857281687560) (lf 1135006070466150452) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 9298240007368016167116) (lf 81370236551188) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 42333143932939) (lf 3178861) (lf 936849886958518284) (lf 42333143932939)) (node (lf 11745452175) (lf 837748701971038224) (lf 936859786321412164) (lf 11745452175)) (node (lf 132505178595533) (lf 9298077853035035983936) (lf 132505178595533) (lf 132505178595533)) (node (lf 13724918087124272316468) (lf 1098983324385181746) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5570256915) (lf 1134996725959720976) (lf 81370034962452) (lf 5570256915)) (node (lf 1098979476296319124) (lf 7527136358968959959068) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12839492374438441861148) (lf 131948912312406) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067245805) (lf 1099000917779185732) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107389979) (lf 1135006073083625524) (lf 1098969576328626214) (lf 6107389979)) (node (lf 11658630518499585720348) (lf 95665565270062) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16577798375) (lf 666609717040283660) (lf 16577798375) (lf 16577798375)) (node (lf 3293453) (lf 6124949611188743929864) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9463472261) (lf 3539273) (lf 7453376393276635529224) (lf 9463472261)) (node (lf 56628540203047) (lf 138551552344150) (lf 909828285973217336) (lf 56628540203047)) (node (lf 8043708269824413548682) (lf 100063611781174) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911023) (lf 1004403883113906214) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479126669) (lf 3342709) (lf 8707745985290935238668) (lf 112710479126669)) (node (lf 1466419) (lf 918813495263854608) (lf 8560199086184591867974) (lf 1466419)) (node (lf 14698569875) (lf 1080969471739166784) (lf 14698569875) (lf 14698569875)) (node (lf 7986896951) (lf 122607895281720) (lf 7986896951) (lf 7986896951))) (node (node (lf 1243022085866012676) (lf 107212853395484) (lf 909808494763917332) (lf 1243022085866012676)) (node (lf 135801968418983) (lf 8043699236229295472668) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585337444088922144) (lf 122606687084582) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 115457138689183988937637950) (lf 1004418179181199434) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129505521677) (lf 1135007172595253302) (lf 1098969576328888358) (lf 51129505521677)) (node (lf 11806492703664705601592) (lf 1135002771931463726) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642313) (lf 891789698409218060) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359007) (lf 7231790284410349322248) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3277139) (lf 1098992667415445512) (lf 13355786375)) (node (lf 7046750217) (lf 6641530507245635469328) (lf 9003074058645175894072) (lf 7046750217)) (node (lf 12249124504285601153036) (lf 864793389479493690) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057856721) (lf 1044957720237375526) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5301985295) (lf 3383707) (lf 8707908114877520871436) (lf 5301985295)) (node (lf 6863008549520194945170) (lf 783712101901647900) (lf 8560235117180634153034) (lf 6863008549520194945170)) (node (lf 12618104422856248672326) (lf 119853210615880) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056315) (lf 122609640030268) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 878307492130979886) (lf 765703200144965670) (lf 1237015)) (node (lf 106115288719541) (lf 9298140883638609985564) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990891) (lf 1004403881100640264) (lf 1990891) (lf 1990891)) (node (lf 9445859000902036996286) (lf 127557309030504) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86321998758028) (lf 107215269199936) (lf 8560199070791429079082) (lf 86321998758028)) (node (lf 1613893) (lf 864790089333997620) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 1044957718492545036) (lf 7181262891) (lf 7181262891)) (node (lf 3260715) (lf 747672311108517896) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 155655) (lf 3178813) (lf 936846588155150344) (lf 155655)) (node (lf 1237135) (lf 119859854393416) (lf 9002902918560800620594) (lf 1237135)) (node (lf 98531217821735768159698950) (lf 9298077846437966217268) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091627) (lf 1004410478975811604) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5033517067) (lf 3408225) (lf 6789149493632830849036) (lf 5033517067)) (node (lf 15906201741) (lf 7600869285471334072336) (lf 1044950569250865212) (lf 15906201741)) (node (lf 12322848423038629232654) (lf 927847081589669952) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577880275) (lf 105015306321970) (lf 16577880275) (lf 16577880275))) (node (node (lf 14026940559) (lf 107212047974416) (lf 7231952420594004721684) (lf 14026940559)) (node (lf 7852204085) (lf 819740898920677404) (lf 1099005860212703324) (lf 7852204085)) (node (lf 53332555817037) (lf 1080976068808933452) (lf 53332555817037) (lf 53332555817037)) (node (lf 70926889558109) (lf 945863680263340100) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12416360585) (lf 918833290969448500) (lf 936849888703348774) (lf 12416360585)) (node (lf 1126004372998013082) (lf 7600896323561772761134) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16443613413) (lf 74773166784520) (lf 16443613413) (lf 16443613413)) (node (lf 3227907) (lf 129749620613212) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3260741) (lf 114358336585736) (lf 1597587)) (node (lf 1319057) (lf 1135019267223158860) (lf 7748515317645549535288) (lf 1319057)) (node (lf 58829979623499) (lf 7084387493895012302902) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584211023) (lf 1044957719029415956) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887797105876965343236) (lf 3342701) (lf 8707691942095406694412) (lf 9887797105876965343236)) (node (lf 96218744414351) (lf 7527136352371890192400) (lf 945870284111102020) (lf 96218744414351)) (node (lf 131955422773452) (lf 9298086860234290741312) (lf 131955422773452) (lf 131955422773452)) (node (lf 16443662517) (lf 122607895019576) (lf 16443662517) (lf 16443662517))) (node (node (lf 14161191059) (lf 810737553593761820) (lf 7305793440084505690132) (lf 14161191059)) (node (lf 1499191) (lf 864776896805077020) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 1080983764853325914) (lf 1826911) (lf 1826911)) (node (lf 140754468946164) (lf 945864779774967878) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14698127515) (lf 100066497462326) (lf 8707745999584586399782) (lf 14698127515)) (node (lf 11658900736126696718364) (lf 918829989548884014) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16040911015) (lf 860280996711710732) (lf 16040911015) (lf 16040911015)) (node (lf 3440913) (lf 7305541231908302716936) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221601413) (lf 3260747) (lf 8707754990291166740488) (lf 13221601413)) (node (lf 127005338427527) (lf 1135026963804553306) (lf 945870283305795640) (lf 127005338427527)) (node (lf 1679437) (lf 981884780365398070) (lf 1679437) (lf 1679437)) (node (lf 62129856946281) (lf 1004410480183771174) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13758472325) (lf 3449251) (lf 909804096717406220) (lf 13758472325)) (node (lf 32439284424723) (lf 1080943082923016208) (lf 1062963874557165638) (lf 32439284424723)) (node (lf 2007251) (lf 112155958018120) (lf 2007251) (lf 2007251)) (node (lf 16577880247) (lf 1098979471933562936) (lf 16577880247) (lf 16577880247))) (node (node (lf 12147925139) (lf 1080953531236483100) (lf 945870280889876500) (lf 12147925139)) (node (lf 9076653869361651826838) (lf 9298077833243826683932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942183) (lf 630578720997998600) (lf 942183) (lf 942183)) (node (lf 2105567) (lf 1044946177043005514) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569877) (lf 102265520717882) (lf 7231952432688632627242) (lf 51131384569877)) (node (lf 12953526433) (lf 7527091336166825705524) (lf 12953526433) (lf 12953526433)) (node (lf 131957033582820) (lf 1004413776973873164) (lf 131957033582820) (lf 131957033582820)) (node (lf 3522847) (lf 7748299118475156291592) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 9002956938666584981512) (lf 13355901063)) (node (lf 7046897673) (lf 702640711539064848) (lf 107758314094652) (lf 7046897673)) (node (lf 130305886871749) (lf 918836583665827898) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177937) (lf 1098983323579875366) (lf 16175177937) (lf 16175177937))) (node (node (lf 13892722831) (lf 3506559) (lf 747678906030800916) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 783712103512260636) (lf 8707908148962381332554) (lf 8929061901273685835922)) (node (lf 51133398278219) (lf 131948912312392) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332411) (lf 127550328660028) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838659591) (lf 107214061355054) (lf 7748398214159633039398) (lf 5838659591)) (node (lf 105565532897460) (lf 1080949680529866780) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990819) (lf 882810539452432392) (lf 1990819) (lf 1990819)) (node (lf 8658067553) (lf 129756331606111) (lf 8658067553) (lf 8658067553))) (node (node (lf 270351) (lf 927848738507571264) (lf 1098992669697146922) (lf 270351)) (node (lf 11953940559313576148996) (lf 8043645206227906461748) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726059) (lf 1098983321835044876) (lf 15906726059) (lf 15906726059)) (node (lf 3440943) (lf 6567806576947399835656) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138821) (lf 3326269) (lf 828737102253850632) (lf 1138821)) (node (lf 1826959) (lf 131948912115779) (lf 1098992670234017842) (lf 1826959)) (node (lf 1035941177349128326) (lf 98962489655348) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726093) (lf 909808494965243924) (lf 15906726093) (lf 15906726093))) (node (node (lf 13624254603) (lf 3514795) (lf 747674510131773452) (lf 13624254603)) (node (lf 25841409253391) (lf 8855247882485865283600) (lf 134148203970620) (lf 25841409253391)) (node (lf 114912858300559) (lf 1080969471201968192) (lf 114912858300559) (lf 114912858300559)) (node (lf 16309182643) (lf 1004411580500721714) (lf 16309182643) (lf 16309182643))) (node (node (lf 14026940553) (lf 107212048089104) (lf 8560117993903508357140) (lf 14026940553)) (node (lf 64325524299797) (lf 7084387479601361141788) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398229021) (lf 1080977167783477326) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727329366077) (lf 122608700588100) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319049) (lf 981883685752750132) (lf 9002839861568947552294) (lf 1319049)) (node (lf 68723839311931) (lf 864786791738638382) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 1044957718224109576) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 1062977062656868447) (lf 3326211) (lf 3326211)))) (node (node (node (lf 73733) (lf 3211591) (lf 1062924286098374664) (lf 73733)) (node (lf 1466531) (lf 1135020368882270286) (lf 9002893914660080746552) (lf 1466531)) (node (lf 99739700883462732043010058) (lf 7527136373262611120182) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449731119) (lf 1098983322371915796) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321394720907) (lf 3441009) (lf 114358605021196) (lf 86321394720907)) (node (lf 1974447) (lf 864770301345923088) (lf 1098992671441977412) (lf 1974447)) (node (lf 131955422773392) (lf 105561170034752) (lf 131955422773392) (lf 131955422773392)) (node (lf 16443547829) (lf 891813887665029176) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161240211) (lf 837759151358033948) (lf 8560172037099036901396) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 918820090991411228) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778319) (lf 9298239996915272777818) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 1044943978019749958) (lf 1056891) (lf 1056891))) (node (node (lf 14698111115) (lf 981884785264377910) (lf 945870282097836070) (lf 14698111115)) (node (lf 516143) (lf 95663954772014) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 828739303625916428) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178773) (lf 630578720796672008) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 909801897694150664) (lf 2617319431)) (node (lf 1035923583015338118) (lf 13087211616) (lf 1098992670636671032) (lf 1035923583015338118)) (node (lf 59929625469003) (lf 1080963973644025910) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657386792662171752) (lf 122609506500646) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140973579) (lf 3187075) (lf 1044949472155336716) (lf 1140973579)) (node (lf 11289920813158069854226) (lf 1080943082923098128) (lf 8707908146763358076998) (lf 11289920813158069854226)) (node (lf 16443400341) (lf 112158239719496) (lf 16443400341) (lf 16443400341)) (node (lf 70926621122665) (lf 122608700391484) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12147990677) (lf 1134996726765027356) (lf 1098992668220751892) (lf 12147990677)) (node (lf 3825655861) (lf 9298086840443081441308) (lf 3825655861) (lf 3825655861)) (node (lf 1925349) (lf 666607518017028104) (lf 1925349) (lf 1925349)) (node (lf 2056415) (lf 1062960569982378058) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736280084) (lf 981886984287633466) (lf 1098971775351881770) (lf 85837127663781805736280084)) (node (lf 565315) (lf 7084387492795500675124) (lf 565315) (lf 565315)) (node (lf 16108036326) (lf 945860934504169484) (lf 16108036326) (lf 16108036326)) (node (lf 3309861) (lf 9002677715489687502856) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1140924423) (lf 3391835) (lf 8707908112678497615880) (lf 1140924423)) (node (lf 58827831894059) (lf 702640713149677584) (lf 114362497417276) (lf 58827831894059)) (node (lf 114912724033677) (lf 1135009369000837178) (lf 114912724033677) (lf 114912724033677)) (node (lf 9445818464107210014928) (lf 882810541734133802) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 13892706439) (lf 112161125400643) (lf 8560036929110215540756) (lf 13892706439)) (node (lf 31339638579221) (lf 6862999529118679597084) (lf 1098993771758911570) (lf 31339638579221)) (node (lf 50033349713947) (lf 1135039055815114824) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599003) (lf 129749620613180) (lf 16980599003) (lf 16980599003))) (node (node (lf 1499287) (lf 1080959579020197934) (lf 6789203551122010554406) (lf 1499287)) (node (lf 67624059232299) (lf 7084360467899201519662) (lf 67624059232299) (lf 67624059232299)) (node (lf 7852597349) (lf 891787499385962504) (lf 7852597349) (lf 7852597349)) (node (lf 8658034753) (lf 115461539463250) (lf 8658034753) (lf 8658034753))) (node (node (lf 188431) (lf 981891934036115520) (lf 8560118010396182773810) (lf 188431)) (node (lf 15369543813) (lf 9298023803242437673012) (lf 15369543813) (lf 15369543813)) (node (lf 16846250155) (lf 1004393986301149204) (lf 16846250155) (lf 16846250155)) (node (lf 3162419) (lf 7305676339897124077576) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 7748461248061741924360) (lf 1138823)) (node (lf 4362346525) (lf 138551552344136) (lf 114361557811256) (lf 4362346525)) (node (lf 40136939708425) (lf 981883682867068980) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177933) (lf 122609506353172) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624369291) (lf 3260771) (lf 801717703512834060) (lf 13624369291)) (node (lf 11142328850567594852390) (lf 819734303461523472) (lf 936857587298123844) (lf 11142328850567594852390)) (node (lf 8191291231262545068174) (lf 8043699256020504772672) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867061) (lf 105015306584114) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3422724115) (lf 107212048171024) (lf 891794094777925652) (lf 3422724115)) (node (lf 134702322573461) (lf 8855274910680699322396) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725987057693) (lf 1135020364117311566) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419772) (lf 1062957277017636932) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269787) (lf 1080962877555081268) (lf 945847186716327974) (lf 1269787)) (node (lf 35738221977629) (lf 9298023799943902789678) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047274535) (lf 1098983321566609416) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 1099005867393450088) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3375433) (lf 882780299929878536) (lf 4630618117)) (node (lf 1368103) (lf 10939531350) (lf 8560181064089500958776) (lf 1368103)) (node (lf 120410416455883) (lf 864791192066850870) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194287) (lf 860285396503117862) (lf 16175194287) (lf 16175194287))) (node (node (lf 13758472331) (lf 3539313) (lf 7453367388276404027404) (lf 13758472331)) (node (lf 1974465) (lf 1080943082922901520) (lf 1062957271447470148) (lf 1974465)) (node (lf 12470404365078690807826) (lf 9298140903429819285568) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147495) (lf 114361558097976) (lf 8121147495) (lf 8121147495))) (node (node (lf 29139004465171) (lf 107212853280796) (lf 936857584076898324) (lf 29139004465171)) (node (lf 135802102669491) (lf 1080949679992668188) (lf 135802102669491) (lf 135802102669491)) (node (lf 1585337444088922204) (lf 138546787582048) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1007735) (lf 1062972120894373958) (lf 1007735) (lf 1007735))) (node (node (lf 51129237069845) (lf 1080963977066709046) (lf 1098992669428711462) (lf 51129237069845)) (node (lf 1564847) (lf 1080959575597514798) (lf 1564847) (lf 1564847)) (node (lf 8121032807) (lf 122604942229516) (lf 8121032807) (lf 8121032807)) (node (lf 3326229) (lf 6272559592575707807752) (lf 3326229) (lf 3326229)))) (node (node (node (lf 79187223900077411688054791) (lf 3490127) (lf 945870280084570120) (lf 79187223900077411688054791)) (node (lf 319497) (lf 131954482544752) (lf 1062950674377703480) (lf 319497)) (node (lf 51132458639373) (lf 864793387868880954) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507192107241) (lf 105014501277734) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3154239499) (lf 3416479) (lf 8560235083095773691916) (lf 3154239499)) (node (lf 133602945179827) (lf 9298239956233342550032) (lf 1044949476316086346) (lf 133602945179827)) (node (lf 16443285653) (lf 113257751363656) (lf 16443285653) (lf 16443285653)) (node (lf 13872528070710259515448) (lf 13959422012) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1482901) (lf 819750800632234030) (lf 1062930883168403476) (lf 1482901)) (node (lf 4362543157) (lf 1134992876326535196) (lf 4362543157) (lf 4362543157)) (node (lf 1925351) (lf 860285394489851912) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 122609641062482) (lf 2023615) (lf 2023615))) (node (node (lf 720662262378037388) (lf 102265521111098) (lf 8560172049193664806954) (lf 720662262378037388)) (node (lf 1614019) (lf 837768493180338228) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 76972190040076) (lf 7315742795) (lf 7315742795)) (node (lf 3457321) (lf 747672308961034248) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9731907719) (lf 3539291) (lf 6789068428839538032652) (lf 9731907719)) (node (lf 1342130966965346314) (lf 6641611572038928285712) (lf 111056849027132) (lf 1342130966965346314)) (node (lf 936861435992506508) (lf 9298077849736501100602) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986896979) (lf 105014769713194) (lf 7986896979) (lf 7986896979))) (node (node (lf 18143082815497) (lf 783715955024183312) (lf 6789203541226405904404) (lf 18143082815497)) (node (lf 64325524299827) (lf 810733700605444124) (lf 1062977069367787624) (lf 64325524299827)) (node (lf 120410684874907) (lf 981896874993303628) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250203) (lf 891820484734795844) (lf 16846250203) (lf 16846250203))) (node (node (lf 12416376981) (lf 1135002774548742190) (lf 936846590168416294) (lf 12416376981)) (node (lf 94905178124558541550600218) (lf 810743596881182766) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693637) (lf 1004413776705437704) (lf 7315693637) (lf 7315693637)) (node (lf 17249050865) (lf 1044957723190165586) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319063) (lf 1080969474624847936) (lf 1044932977064640562) (lf 1319063)) (node (lf 56630687899719) (lf 1080962874132201524) (lf 56630687899719) (lf 56630687899719)) (node (lf 68727060930661) (lf 1004400583371014164) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424567) (lf 765686709618032648) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 801715504489578504) (lf 155653)) (node (lf 1269903) (lf 1135014321366990912) (lf 882803389674061874) (lf 1269903)) (node (lf 98530627489893313900199942) (lf 918833286473154612) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788193594314408012) (lf 122605479100436) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 5033271307) (lf 3342685) (lf 9002677717688710758412) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 7084360451406527102992) (lf 127557308317756) (lf 8633913991695749628042)) (node (lf 1695823) (lf 9298239979323086733370) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 1062942977796333610) (lf 16577896691) (lf 16577896691))) (node (node (lf 1224996691971768328) (lf 864780748316999696) (lf 8560090972305744085012) (lf 1224996691971768328)) (node (lf 33538930286613) (lf 9297969746852769595420) (lf 8707908153360427843666) (lf 33538930286613)) (node (lf 1126021967331868826) (lf 1080976068271931468) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727732084845) (lf 114362363404356) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10805747849) (lf 864790095440904244) (lf 828753594928267302) (lf 10805747849)) (node (lf 855786745484361882) (lf 819750797746552878) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15906709733) (lf 945830694914506760) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 127556167467100) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3178821) (lf 882780298319200264) (lf 1335435)) (node (lf 1319069) (lf 1080976071694614604) (lf 7305793459875714990136) (lf 1319069)) (node (lf 1477237857281671176) (lf 1080962874669400116) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1957999) (lf 122605479362580) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559941) (lf 3244397) (lf 7748461250260765179916) (lf 15944059559941)) (node (lf 16040452267) (lf 837748703581650960) (lf 909834883042984004) (lf 16040452267)) (node (lf 114912858316945) (lf 927847082126590016) (lf 114912858316945) (lf 114912858316945)) (node (lf 13724936101522781798452) (lf 1099000916571226162) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5570453523) (lf 1135014318145765392) (lf 1044916484390223892) (lf 5570453523)) (node (lf 1098979476296319124) (lf 7600923335263932383260) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 105181121531399715726917660) (lf 8053850198) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 141304224719085) (lf 1004413780866187334) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361555) (lf 1135014320561684532) (lf 936856485773213734) (lf 10537361555)) (node (lf 11658900736126696767540) (lf 1135002771931070510) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 15638257863) (lf 1004384090159480844) (lf 15638257863) (lf 15638257863)) (node (lf 3326221) (lf 6789032397843495747592) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000343173) (lf 3162443) (lf 936857583271591944) (lf 10000343173)) (node (lf 56628003266567) (lf 119857706958938) (lf 8560199078488010473528) (lf 56628003266567)) (node (lf 8634004080183119200394) (lf 918834385984782390) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040714415) (lf 105014501015590) (lf 16040714415) (lf 16040714415))) (node (node (lf 13758505101) (lf 3252619) (lf 936857583540027404) (lf 13758505101)) (node (lf 32439284441139) (lf 8855355968876922372112) (lf 945870284245319750) (lf 32439284441139)) (node (lf 16309182611) (lf 9298239982621621616704) (lf 16309182611) (lf 16309182611)) (node (lf 7986798679) (lf 1044940129259290680) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182836931262867980292) (lf 981874339434151964) (lf 8560199058696801173524) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 918820092333621276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843877) (lf 122608700391487) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 111063492952138) (lf 2105595) (lf 2105595))) (node (node (lf 51131384602653) (lf 1135014320695902262) (lf 8707908129171172032550) (lf 51131384602653)) (node (lf 96718788228421268288241696) (lf 6863008549512073887796) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121098345) (lf 1004411577950584844) (lf 8121098345) (lf 8121098345)) (node (lf 3440927) (lf 7305577260705321746440) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3293523) (lf 945830694713180168) (lf 11208351879)) (node (lf 466953) (lf 6715317483540607893520) (lf 891820483057057852) (lf 466953)) (node (lf 114912724082885) (lf 8855301948771138011194) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177961) (lf 1062954526560845862) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956875) (lf 3408255) (lf 9003056020057410568204) (lf 9731956875)) (node (lf 8929061901273753084066) (lf 7527055294175667142684) (lf 9002956974950468698186) (lf 8929061901273753084066)) (node (lf 12618104422856248672278) (lf 1080983764853276744) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615731) (lf 12818546748) (lf 8389615731) (lf 8389615731))) (node (node (lf 3691175955) (lf 95668450951214) (lf 7231889380094826070054) (lf 3691175955)) (node (lf 12416639157) (lf 1080949679992864796) (lf 12416639157) (lf 12416639157)) (node (lf 1925315) (lf 74771019038728) (lf 1925315) (lf 1925315)) (node (lf 2105473) (lf 127557308317791) (lf 2105473) (lf 2105473))) (node (node (lf 87971467526284) (lf 918839888039215168) (lf 114360618549290) (lf 87971467526284)) (node (lf 11953940561512800755778) (lf 7527136372163099492404) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040960235) (lf 1062954524816015372) (lf 16040960235) (lf 16040960235)) (node (lf 3309867) (lf 8560036922513145774088) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3244349) (lf 801715506637062152) (lf 155659)) (node (lf 1564823) (lf 6443040835) (lf 114361155420210) (lf 1564823)) (node (lf 127007486173319) (lf 927840485727911988) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175177963) (lf 891794096455729172) (lf 16175177963) (lf 16175177963))) (node (node (lf 9597722763) (lf 3440993) (lf 747674507984289804) (lf 9597722763)) (node (lf 1941645) (lf 810727103535677456) (lf 1098993765584617532) (lf 1941645)) (node (lf 12322920488879339945998) (lf 105558888218688) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 122607492366386) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731940489) (lf 918823943845543952) (lf 7305739396888977145876) (lf 9731940489)) (node (lf 64325255864341) (lf 819740900531290140) (lf 9003074085033454960744) (lf 64325255864341)) (node (lf 68725987057755) (lf 1135019264605880396) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558077) (lf 1004418178778546244) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1220745) (lf 918841538447507508) (lf 828753597075750950) (lf 1220745)) (node (lf 9224227823600260169882) (lf 837765194645454894) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676933) (lf 122604674056200) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 129757338239068) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 945830694041911304) (lf 7158066364012550996100)) (node (lf 1581217) (lf 113260637192270) (lf 882806688208945208) (lf 1581217)) (node (lf 50032947060747) (lf 837769592691966006) (lf 50032947060747) (lf 50032947060747)) (node (lf 7584210991) (lf 1062954525352886292) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887797112474236461066) (lf 3285391) (lf 9002839847275296391180) (lf 9887797112474236461066)) (node (lf 8781505959233624260750) (lf 864770299064221712) (lf 114362363379780) (lf 8781505959233624260750)) (node (lf 114912791199888) (lf 981890277923536960) (lf 114912791199888) (lf 114912791199888)) (node (lf 16980549861) (lf 882810542673657912) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013723795) (lf 878300893853155356) (lf 7453367392674450538516) (lf 12013723795)) (node (lf 31339772796967) (lf 8855301932278463594524) (lf 31339772796967) (lf 31339772796967)) (node (lf 794719) (lf 119854821277786) (lf 794719) (lf 794719)) (node (lf 140754468946156) (lf 1004418178912763974) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 12550627475) (lf 107214598111286) (lf 9002893904764476096550) (lf 12550627475)) (node (lf 532543) (lf 927837186521940014) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 765688908842614796) (lf 16577781959) (lf 16577781959)) (node (lf 3457297) (lf 7453115184498247565320) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3293515) (lf 9002902895471056437256) (lf 13221666949)) (node (lf 127005875298439) (lf 131952334995552) (lf 114361558073400) (lf 127005875298439)) (node (lf 51132458688581) (lf 100062001283126) (lf 51132458688581) (lf 51132458688581)) (node (lf 70926084186217) (lf 1004411579695415334) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13758603405) (lf 3473785) (lf 8560199054298754662412) (lf 13758603405)) (node (lf 63225878470707) (lf 1134986279256768528) (lf 1098992671576195142) (lf 63225878470707)) (node (lf 1728661) (lf 981896874993221704) (lf 1728661) (lf 1728661)) (node (lf 16577781943) (lf 1099000916973879352) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220755) (lf 1080971123422527516) (lf 114359142154260) (lf 1220755)) (node (lf 9076653868811560468630) (lf 927827290917290012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942187) (lf 1004379691844468744) (lf 942187) (lf 942187)) (node (lf 2105535) (lf 1044946171204460618) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569869) (lf 107214866546746) (lf 8560118005998136262698) (lf 51131384569869)) (node (lf 17248559289) (lf 819754094670823476) (lf 17248559289) (lf 17248559289)) (node (lf 131957033582820) (lf 114362028228620) (lf 131957033582820) (lf 131957033582820)) (node (lf 3178789) (lf 666607517815701512) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 1044909887320719368) (lf 13356032135)) (node (lf 1333122668064718856) (lf 7526974222785304559632) (lf 1044942872669356092) (lf 1333122668064718856)) (node (lf 112713566560397) (lf 102261024423994) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248952553) (lf 1099000915765919782) (lf 17248952553) (lf 17248952553))) (node (node (lf 11745222795) (lf 3539327) (lf 7231871355800711905300) (lf 11745222795)) (node (lf 1482805) (lf 8855220867485170778140) (lf 9003056054142271029322) (lf 1482805)) (node (lf 67626206978123) (lf 8053850184) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255135803) (lf 127556167467068) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838921751) (lf 981880387217866798) (lf 765703202292449318) (lf 5838921751)) (node (lf 1531963) (lf 9298239962830412316700) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 882780300131205128) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067521) (lf 129757339058284) (lf 8658067521) (lf 8658067521))) (node (node (lf 516129) (lf 105564055715904) (lf 828760191998033970) (lf 516129)) (node (lf 11953940561512599404548) (lf 864790090944610356) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943819) (lf 1099000914021089292) (lf 16040943819) (lf 16040943819)) (node (lf 3457327) (lf 6789167505832317108232) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 7231952413996934955016) (lf 1204357)) (node (lf 8191210140627507527822) (lf 131954482479176) (lf 9003056040948131495986) (lf 8191210140627507527822)) (node (lf 126457193447558) (lf 1080962874132316212) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175177957) (lf 1004413777510744084) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476787339) (lf 3539297) (lf 8560036924712169029644) (lf 11476787339)) (node (lf 61026049810471) (lf 810727105817378832) (lf 1062977062656868412) (lf 61026049810471)) (node (lf 131405666967751) (lf 105561169920064) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007157) (lf 1004413779524010034) (lf 2007157) (lf 2007157))) (node (node (lf 14027071633) (lf 981874338628845584) (lf 8707691946493453205524) (lf 14027071633)) (node (lf 7852171285) (lf 837755297430192156) (lf 7852171285) (lf 7852171285)) (node (lf 68725718605853) (lf 1135020364117229646) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329235005) (lf 1044942878508122180) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1515681) (lf 981891933230809140) (lf 882796790993616934) (lf 1515681)) (node (lf 33539064504349) (lf 864786792409727022) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449944167) (lf 1062954524547579912) (lf 7449944167) (lf 7449944167)) (node (lf 3482023) (lf 1062977070374420584) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 1098953083654209544) (lf 4630585349)) (node (lf 434181) (lf 119857706909782) (lf 7453376419664914595896) (lf 434181)) (node (lf 99740291179273090748661770) (lf 7600923349557583544374) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194347) (lf 1099000914557960212) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731940491) (lf 3457393) (lf 1044912086343712780) (lf 9731940491)) (node (lf 16174817455) (lf 9298023783451228373008) (lf 945863680062013508) (lf 16174817455)) (node (lf 131955422757008) (lf 981890278326222912) (lf 131955422757008) (lf 131955422757008)) (node (lf 1135041812513980596) (lf 1004411580903374904) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161436819) (lf 864780749122306076) (lf 8707745989688981749780) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 85767678918684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 1135026961187274842) (lf 1827035) (lf 1827035)) (node (lf 1056887) (lf 1044943972181205062) (lf 1056887) (lf 1056887))) (node (node (lf 14698373275) (lf 981891933365026870) (lf 114360350113830) (lf 14698373275)) (node (lf 1581247) (lf 1080959575597432878) (lf 1581247) (lf 1581247)) (node (lf 1908841) (lf 1004403881369075724) (lf 1908841) (lf 1908841)) (node (lf 3227925) (lf 8559919828922833928200) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4764803079) (lf 3408207) (lf 8560199052099731406856) (lf 4764803079)) (node (lf 1035927981061849222) (lf 138549404860512) (lf 945857082992246840) (lf 1035927981061849222)) (node (lf 51132458688525) (lf 100063611977782) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657395039200723052) (lf 945860936248999974) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1140973575) (lf 3219847) (lf 1062963870664851468) (lf 1140973575)) (node (lf 11289920815357093109778) (lf 79172891050000) (lf 9003056051943247773766) (lf 11289920815357093109778)) (node (lf 2007237) (lf 1135019264605519944) (lf 2007237) (lf 2007237)) (node (lf 66528306077753) (lf 122608834625596) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1286293) (lf 1135014318951071772) (lf 945837291782946836) (lf 1286293)) (node (lf 4362543159) (lf 981870486714236956) (lf 4362543159) (lf 4362543159)) (node (lf 1990885) (lf 1004384089891045384) (lf 1990885) (lf 1990885)) (node (lf 2056383) (lf 1062972121162809418) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280076) (lf 102265520914490) (lf 7305793452179133595690) (lf 85837127663781805736280076)) (node (lf 581699) (lf 837768491569725492) (lf 581699) (lf 581699)) (node (lf 16108036324) (lf 945832893937762316) (lf 16108036324) (lf 16108036324)) (node (lf 3326245) (lf 6272640657369000624136) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1140924421) (lf 3440987) (lf 9003056017858387312648) (lf 1140924421)) (node (lf 1342104577880973322) (lf 8855139796094808195088) (lf 108857825738812) (lf 1342104577880973322)) (node (lf 130306155323533) (lf 918836585008037946) (lf 130306155323533) (lf 130306155323533)) (node (lf 1990771) (lf 882798991828877354) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 10939531331) (lf 6789167512429386874900) (lf 13892968591)) (node (lf 64325255864371) (lf 7084360458003596869660) (lf 127557308317788) (lf 64325255864371)) (node (lf 104576584825608357357961242) (lf 138546787582024) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 129757338239036) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159251) (lf 1080971124630487086) (lf 801731997163995174) (lf 12282159251)) (node (lf 32439015923739) (lf 810743595270570030) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258181) (lf 1004411577682149384) (lf 7047258181) (lf 7047258181)) (node (lf 8657969249) (lf 115455097012306) (lf 8657969249) (lf 8657969249))) (node (node (lf 778255) (lf 105564055797824) (lf 9002839868166017318962) (lf 778255)) (node (lf 1026932878448541828) (lf 918833285130944564) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15772246187) (lf 860280997248581652) (lf 15772246187) (lf 15772246187)) (node (lf 3227955) (lf 7453250292487068925960) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 828737104401334280) (lf 1204359)) (node (lf 6509830173) (lf 112161125482572) (lf 101161244262456) (lf 6509830173)) (node (lf 57729259986953) (lf 9298140896832749518900) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980484325) (lf 945837291984273428) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624500363) (lf 3309923) (lf 828739301277106188) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 819734305072136208) (lf 891820484533469252) (lf 11142328850567594852366)) (node (lf 8781650092566125297806) (lf 918839883542921280) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528306044981) (lf 1044940128856637490) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 5570207763) (lf 1080953530431176720) (lf 909808493555843092) (lf 5570207763)) (node (lf 134702591025301) (lf 837755300651417628) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718491165) (lf 119853210615894) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792889672658288700) (lf 1062957271447494724) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946378259) (lf 1080971125033140276) (lf 91265639612454) (lf 1946378259)) (node (lf 68723839311925) (lf 918829986596061230) (lf 68723839311925) (lf 68723839311925)) (node (lf 6912794663) (lf 1098953083654496264) (lf 6912794663) (lf 6912794663)) (node (lf 3178765) (lf 1099008064269221996) (lf 3178765) (lf 3178765)))) (node (node (node (lf 172037) (lf 3424585) (lf 8560172030501967134728) (lf 172037)) (node (lf 3691372583) (lf 13087014998) (lf 8707755016679445807160) (lf 3691372583)) (node (lf 129206509478091) (lf 918834384642572342) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943823) (lf 801731999512805414) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321394720901) (lf 3178869) (lf 936856484028383244) (lf 86321394720901)) (node (lf 1974417) (lf 79172890853392) (lf 8707908145663846449220) (lf 1974417)) (node (lf 12470512451469747699730) (lf 1080969471202164800) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147479) (lf 122609506648120) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836931262867980292) (lf 918823944650850332) (lf 8560181044298291658772) (lf 10182836931262867980292)) (node (lf 101717107859607) (lf 85769960620060) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401457348640) (lf 1135039055815180400) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1007727) (lf 1099000917913403462) (lf 1007727) (lf 1007727))) (node (node (lf 33537319477269) (lf 1080971125167358006) (lf 8707809049979369701414) (lf 33537319477269)) (node (lf 1581121) (lf 95665565466670) (lf 1581121) (lf 1581121)) (node (lf 7047274569) (lf 882810539720867852) (lf 7047274569) (lf 7047274569)) (node (lf 3391773) (lf 6567707497755597504520) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3162451) (lf 114358336847880) (lf 9597689991)) (node (lf 860199) (lf 1135039058432458864) (lf 1098979471933538360) (lf 860199)) (node (lf 59928551661581) (lf 7527136375461634375738) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194349) (lf 91265841201190) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301723147) (lf 3506557) (lf 1044912086343974924) (lf 5301723147)) (node (lf 102816485367955) (lf 6641611578635998052380) (lf 1062963874825601098) (lf 102816485367955)) (node (lf 134154513055892) (lf 119852807929928) (lf 134154513055892) (lf 134154513055892)) (node (lf 13872496543863466164280) (lf 14966980668) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 99516339626117) (lf 878301994572759086) (lf 8707908119275567382548) (lf 99516339626117)) (node (lf 66524816023605) (lf 981870487116922908) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990887) (lf 1004400582565707784) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 13960208476) (lf 1958111) (lf 1958111))) (node (node (lf 720662262378037388) (lf 107214866939962) (lf 936857585553293354) (lf 720662262378037388)) (node (lf 1630403) (lf 8855274923874838855732) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 122604942491660) (lf 7315742763) (lf 7315742763)) (node (lf 3506473) (lf 7231871349203642138632) (lf 3506473) (lf 3506473)))) (node (node (node (lf 9731907717) (lf 3178845) (lf 666609714691473420) (lf 9731907717)) (node (lf 12550791339) (lf 7084333429808762830864) (lf 1044946171204288572) (lf 12550791339)) (node (lf 8707800064226900869260) (lf 9298140900131284402234) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986896947) (lf 93464864456746) (lf 7986896947) (lf 7986896947))) (node (node (lf 10035172900632860393480) (lf 810737552788455440) (lf 801722101559345172) (lf 10035172900632860393480)) (node (lf 3557187605) (lf 8043591149838238384156) (lf 1099005866386817128) (lf 3557187605)) (node (lf 138003407855771) (lf 112156629188684) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250171) (lf 1004411581708681284) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237141) (lf 1135014320159031342) (lf 801731999311478822) (lf 1237141)) (node (lf 102816351084699) (lf 8855247898978539700270) (lf 102816351084699) (lf 102816351084699)) (node (lf 893029) (lf 114362028195848) (lf 893029) (lf 893029)) (node (lf 17249050817) (lf 1062964973599031378) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319055) (lf 1080971125838446656) (lf 1062947375842558002) (lf 1319055)) (node (lf 56630687948871) (lf 98964100153396) (lf 56630687948871) (lf 56630687948871)) (node (lf 68727060930637) (lf 860288693830090772) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473719) (lf 8560054936911655288840) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 548869) (lf 3506491) (lf 7231925392399170682888) (lf 548869)) (node (lf 1564827) (lf 112163272884296) (lf 8560172053591711318066) (lf 1564827)) (node (lf 98531217785703672605851654) (lf 8855355988668131672116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788191944845590604) (lf 882810540257738772) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 2885804043) (lf 3318163) (lf 6272640659568023879692) (lf 2885804043)) (node (lf 1400973) (lf 810727102596153360) (lf 129756331606076) (lf 1400973)) (node (lf 61028197556295) (lf 1135009369001230394) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846332147) (lf 1099000916034355242) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956877) (lf 864770297789153296) (lf 9002812830075578630164) (lf 9731956877)) (node (lf 64325524332597) (lf 6863008536317934354460) (lf 9003056058540317540434) (lf 64325524332597)) (node (lf 1126021967331803290) (lf 112158239883340) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727732084829) (lf 122609506746436) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12416458901) (lf 878307492533633076) (lf 7231952430489609371686) (lf 12416458901)) (node (lf 1126004372998078634) (lf 7084387489496965791790) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16443580645) (lf 1004418174752014344) (lf 16443580645) (lf 16443580645)) (node (lf 3195139) (lf 127550328922204) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3195205) (lf 891787497708158984) (lf 1597579)) (node (lf 10805813393) (lf 112161125761100) (lf 7453367412465659838520) (lf 10805813393)) (node (lf 1663051) (lf 9298239976024551850036) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 1044940126843371540) (lf 7584211051) (lf 7584211051))) (node (node (lf 42333143965709) (lf 3260781) (lf 828739303424589836) (lf 42333143965709)) (node (lf 11745419407) (lf 9297996761853464100880) (lf 8560199085085080240196) (lf 11745419407)) (node (lf 132505178595473) (lf 927847082797678656) (lf 132505178595473) (lf 132505178595473)) (node (lf 13724936103172250566708) (lf 105015708975160) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10134659219) (lf 783715955829489692) (lf 1062930883168141332) (lf 10134659219)) (node (lf 134152566751380) (lf 864776896133988380) (lf 134152566751380) (lf 134152566751380)) (node (lf 12839492372788972978204) (lf 138546787385430) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1153060609606975724) (lf 114362497622086) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10537361547) (lf 837769597188259894) (lf 882796792604295206) (lf 10537361547)) (node (lf 11658900736126696767516) (lf 918829987938271278) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 15638257831) (lf 860278797688422412) (lf 15638257831) (lf 15638257831)) (node (lf 3375377) (lf 630578718649188360) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3195211) (lf 891787499184635912) (lf 13221568645)) (node (lf 100617059360903) (lf 119859854442586) (lf 8707773031077955321912) (lf 100617059360903)) (node (lf 8634058123378647646346) (lf 918834387595395126) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8855513644349823500462) (lf 882810541465698342) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537246853) (lf 3375481) (lf 8560181039900245147660) (lf 10537246853)) (node (lf 32439150206995) (lf 9298077826646756917264) (lf 114362497597510) (lf 32439150206995)) (node (lf 1089990970752647314) (lf 1135012667536113728) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986798647) (lf 1044957721445335096) (lf 7986798647) (lf 7986798647))) (node (node (lf 1243022086335799300) (lf 89620667432988) (lf 8707773011286746021908) (lf 1243022086335799300)) (node (lf 9076653869361651925158) (lf 8855355975473992138780) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876645) (lf 127558314950719) (lf 876645) (lf 876645)) (node (lf 2105591) (lf 111057050501194) (lf 2105591) (lf 2105591))) (node (node (lf 33537050976269) (lf 864793393975787578) (lf 9003056034351061729318) (lf 33537050976269)) (node (lf 11806492703664705601568) (lf 7084369478396991160372) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584161865) (lf 909832137485139980) (lf 7584161865) (lf 7584161865)) (node (lf 3473695) (lf 7453151213295266594824) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355835527) (lf 3342675) (lf 8560235080896750436360) (lf 13355835527)) (node (lf 860217) (lf 6862891436130552741904) (lf 909834881834975292) (lf 860217)) (node (lf 130306155323595) (lf 864793391090106426) (lf 130306155323595) (lf 130306155323595)) (node (lf 141303419347153) (lf 1062940778773078054) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9731956871) (lf 3441023) (lf 6567788569145960087572) (lf 9731956871)) (node (lf 8929043885775664726162) (lf 7600842270470639566876) (lf 1044946171204436042) (lf 8929043885775664726162)) (node (lf 12618104422856248573974) (lf 119854821228616) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615707) (lf 6376095804) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838659603) (lf 107214061240366) (lf 7453250308979743342630) (lf 5838659603)) (node (lf 12953526455) (lf 85769960816668) (lf 12953526455) (lf 12953526455)) (node (lf 1925283) (lf 105012487749640) (lf 1925283) (lf 1925283)) (node (lf 8658067577) (lf 127558315802728) (lf 8658067577) (lf 8658067577))) (node (node (lf 270363) (lf 918841539252813888) (lf 1044949474168602666) (lf 270363)) (node (lf 11953832472922519257092) (lf 7600923348458071916596) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16846266603) (lf 1062926485121916940) (lf 16846266603) (lf 16846266603)) (node (lf 3326251) (lf 8707610875103090622472) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 9518817189505810874372) (lf 3277117) (lf 8560090965708674318344) (lf 9518817189505810874372)) (node (lf 1826967) (lf 13087014984) (lf 1044949474705473586) (lf 1826967)) (node (lf 126457663250626) (lf 927840487338524724) (lf 126457663250626) (lf 126457663250626)) (node (lf 139104127639757) (lf 1004411578487455764) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10403029131) (lf 3473761) (lf 7453232280287582666764) (lf 10403029131)) (node (lf 15839084684) (lf 8043591143241168617488) (lf 127550328897596) (lf 15839084684)) (node (lf 12322920488879339913230) (lf 981890277923422272) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315731) (lf 882810542271004722) (lf 16846315731) (lf 16846315731))) (node (node (lf 114908697043081) (lf 918841536031588368) (lf 936849887495389204) (lf 114908697043081)) (node (lf 4094074901) (lf 8855256896282189807644) (lf 4094074901) (lf 4094074901)) (node (lf 53332555816989) (lf 981897974504931406) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889492573) (lf 107764958068804) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1515669) (lf 927848737702264884) (lf 8560118003799113007142) (lf 1515669)) (node (lf 35738222026805) (lf 864786790799114286) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443547845) (lf 1044940126038065160) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 134155384815708) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3342661) (lf 74772965195784) (lf 1089541)) (node (lf 1368227) (lf 113262784675918) (lf 8560172056890246201400) (lf 1368227)) (node (lf 58829979639883) (lf 9297996782744185028662) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960495) (lf 1062930883168428052) (lf 7449960495) (lf 7449960495))) (node (node (lf 9887797112474035109892) (lf 3375473) (lf 882782497342455820) (lf 9887797112474035109892)) (node (lf 1581231) (lf 864770299735310352) (lf 1044949475913433156) (lf 1581231)) (node (lf 1080978823360118928) (lf 105559559422016) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 139104664461493) (lf 882806688410271800) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161207443) (lf 819744752848519196) (lf 936856484565254164) (lf 14161207443)) (node (lf 65424633258007) (lf 864776898415689756) (lf 65424633258007) (lf 65424633258007)) (node (lf 778331) (lf 1135026961187078234) (lf 778331) (lf 778331)) (node (lf 139105000128748) (lf 108858027245638) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 14698111123) (lf 918834390481076278) (lf 936859784308146214) (lf 14698111123)) (node (lf 516155) (lf 927837187193028654) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 860285394758287372) (lf 16577781927) (lf 16577781927)) (node (lf 3490065) (lf 936825697433911304) (lf 3490065) (lf 3490065)))) (node (node (node (lf 882786900221427845) (lf 3342667) (lf 936859782294880264) (lf 882786900221427845)) (node (lf 819750800901554310) (lf 131954482479200) (lf 1044949475108126776) (lf 819750800901554310)) (node (lf 59928551710789) (lf 1080963973643943990) (lf 59928551710789) (lf 59928551710789)) (node (lf 13577380161132323242088) (lf 1004413778718703654) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7526974222789667537028) (lf 3506553) (lf 8707773006888699510796) (lf 7526974222789667537028)) (node (lf 11289668611578937106450) (lf 981863890047156240) (lf 1044943972181180486) (lf 11289668611578937106450)) (node (lf 16443400389) (lf 112156629106760) (lf 16443400389) (lf 16443400389)) (node (lf 135805928259766) (lf 107764957872188) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10537312403) (lf 89620667629596) (lf 1044949472692207636) (lf 10537312403)) (node (lf 1515577) (lf 8043708243428550230044) (lf 1515577) (lf 1515577)) (node (lf 13060808272824844976194) (lf 666607515869544456) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2056439) (lf 1044957722653294666) (lf 2056439) (lf 2056439))) (node (node (lf 85835946946058649289785356) (lf 918836589504331834) (lf 93464662868010) (lf 85835946946058649289785356)) (node (lf 1153027620231119008) (lf 819754096281436212) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 131957033582820) (lf 114358605307916) (lf 131957033582820) (lf 131957033582820)) (node (lf 3227941) (lf 8559955857719852957704) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7305658333200028598407) (lf 3539287) (lf 1062924286098636808) (lf 7305658333200028598407)) (node (lf 1400875) (lf 702640712478588944) (lf 1062957271447273532) (lf 1400875)) (node (lf 130305886871693) (lf 1080966172667084858) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175145169) (lf 1004400584847409194) (lf 16175145169) (lf 16175145169))) (node (node (lf 13892706443) (lf 89619861889040) (lf 936839991890591764) (lf 13892706443)) (node (lf 33538930286643) (lf 783712105122873372) (lf 115462680313938) (lf 33538930286643)) (node (lf 51133398212635) (lf 138546787385416) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599027) (lf 127558314950716) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237139) (lf 95668451147822) (lf 8560054953404329705510) (lf 1237139)) (node (lf 33539064487979) (lf 1134992876326813724) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876069) (lf 1004410478170505224) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 134154378182751) (lf 8658034801) (lf 8658034801))) (node (node (lf 778273) (lf 107215269314624) (lf 7231952437086679138354) (lf 778273)) (node (lf 15369609413) (lf 8855301945472603127860) (lf 15369609413) (lf 15369609413)) (node (lf 16040943787) (lf 860278798225293332) (lf 16040943787) (lf 16040943787)) (node (lf 3506479) (lf 765686707470549000) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 7305739390291907379208) (lf 1335429)) (node (lf 1318945) (lf 13087211592) (lf 882806686598266936) (lf 1318945)) (node (lf 1035941177349128326) (lf 98964100268084) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104396091597) (lf 114362028294164) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13624270987) (lf 3162467) (lf 9002758782482003574796) (lf 13624270987)) (node (lf 61026049810447) (lf 9297969740255699828752) (lf 1099005860212703292) (lf 61026049810447)) (node (lf 114912858267791) (lf 1135012667535720512) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528306159669) (lf 122609506598962) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 7674566190327676371080) (lf 981891930814890000) (lf 9002839851673342902292) (lf 7674566190327676371080)) (node (lf 101716973740181) (lf 7527109337371195686940) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725987057741) (lf 9298140911126400680014) (lf 68725987057741) (lf 68725987057741)) (node (lf 68726792364093) (lf 1044942872669577284) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1515657) (lf 98966986031156) (lf 909818389160493094) (lf 1515657)) (node (lf 68723570860085) (lf 8855301942174068244526) (lf 68723570860085) (lf 68723570860085)) (node (lf 7986815079) (lf 1062924286098661384) (lf 7986815079) (lf 7986815079)) (node (lf 3383707) (lf 1099005865245966440) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 7305793433487435923464) (lf 1409392645)) (node (lf 827445) (lf 119852807929923) (lf 936857586492817464) (lf 827445)) (node (lf 99740291233316286277107722) (lf 864791190456238134) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194343) (lf 860280998456541222) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537246859) (lf 3482023) (lf 1062926485121630220) (lf 10537246859)) (node (lf 16174669969) (lf 918813493921644560) (lf 8560235113882099269700) (lf 16174669969)) (node (lf 1728595) (lf 8855419045659984740416) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 909828286174543928) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 878307490923020316) (lf 9002893894868871446548) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 981870486714122268) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827023) (lf 131949449314400) (lf 1827023) (lf 1827023)) (node (lf 1056879) (lf 1044957722384859206) (lf 1056879) (lf 1056879))) (node (node (lf 8043618171440365453450) (lf 100066497658934) (lf 1044949473900167206) (lf 8043618171440365453450)) (node (lf 1564859) (lf 1135002771931185198) (lf 1564859) (lf 1564859)) (node (lf 62129454243913) (lf 105012756185100) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277077) (lf 9002641686692668473352) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764917767) (lf 3440975) (lf 8707773004689676255240) (lf 4764917767)) (node (lf 8486322024707295297670) (lf 138551552344160) (lf 8560235107285029503032) (lf 8486322024707295297670)) (node (lf 59928551710733) (lf 1135007169977778230) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200723048) (lf 945847187588923430) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3154255887) (lf 3375485) (lf 1098992667683880972) (lf 3154255887)) (node (lf 102816619602099) (lf 1134986279256850448) (lf 945870284513755210) (lf 102816619602099)) (node (lf 1613973) (lf 113256140750920) (lf 1613973) (lf 1613973)) (node (lf 13872528070710259515496) (lf 111057050353724) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12147925125) (lf 810743601377476654) (lf 8560235087493820203028) (lf 12147925125)) (node (lf 66524816023607) (lf 85768350122012) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876163) (lf 747672311309844488) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 1099000918181838922) (lf 2023663) (lf 2023663))) (node (node (lf 86322065875085) (lf 107214866743354) (lf 936856486041649194) (lf 86322065875085)) (node (lf 614467) (lf 7527109350565335220276) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 1004418175020449804) (lf 1925227) (lf 1925227)) (node (lf 3375401) (lf 6567788562548890320904) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4899086345) (lf 3473755) (lf 9003074032256896827400) (lf 4899086345)) (node (lf 1342130966965370923) (lf 702640714760290320) (lf 1044943972181000252) (lf 1342130966965370923)) (node (lf 130305886822541) (lf 8855355991966666555450) (lf 130305886822541) (lf 130305886822541)) (node (lf 7852679251) (lf 1004410480452206634) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600842263877932630150) (lf 734172510832263184) (lf 765693304540315668) (lf 7600842263877932630150)) (node (lf 4094074931) (lf 810733699665920028) (lf 129756331606108) (lf 4094074931)) (node (lf 104576584825608357357895706) (lf 8043708269816829296716) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 134155384815676) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 95668451344430) (lf 7231925408891845099558) (lf 12282159239)) (node (lf 67623924949035) (lf 7527082325669036064814) (lf 67623924949035) (lf 67623924949035)) (node (lf 860261) (lf 909832137216704520) (lf 860261) (lf 860261)) (node (lf 8657969217) (lf 1044950575089516626) (lf 8657969217) (lf 8657969217))) (node (node (lf 86441664369572614215221262) (lf 105559559266368) (lf 114361155158066) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 927840484519903284) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 1004396185324437524) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277107) (lf 936842190108573704) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 8560117987306438590472) (lf 1335431)) (node (lf 4362346513) (lf 981896879892283468) (lf 1044936275599523896) (lf 4362346513)) (node (lf 57729259970569) (lf 1080962874132398132) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676941) (lf 1004418175557320724) (lf 15906676941) (lf 15906676941))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 7231952416195958210572) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 7084387473004291375120) (lf 8707755023276515573828) (lf 11142328850567594819598)) (node (lf 8781650092566125265038) (lf 8855355995265201438784) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724936103172250681444) (lf 1044957721042681906) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5570224147) (lf 89619862323216) (lf 114359141892116) (lf 5570224147)) (node (lf 101167217918100) (lf 9297996768450533867548) (lf 101167217918100) (lf 101167217918100)) (node (lf 12839492374438441861196) (lf 119854821228630) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 114852675792889672121417788) (lf 1062972120760156228) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959660571) (lf 98966986227764) (lf 1044926379994873894) (lf 3959660571)) (node (lf 68723839311901) (lf 95663954657326) (lf 68723839311901) (lf 68723839311901)) (node (lf 108203214782563847118569510) (lf 1099000913752653832) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3244301) (lf 1099008066416705644) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 8707745983091911983112) (lf 4630683653)) (node (lf 3154436103) (lf 13087211606) (lf 9002902921859335503928) (lf 3154436103)) (node (lf 113813212455051) (lf 100062001168438) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943791) (lf 1004400584578973734) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940485) (lf 3277173) (lf 882782498953134092) (lf 9731940485)) (node (lf 16174817425) (lf 1134986279256653840) (lf 9003056050843736145988) (lf 16174817425)) (node (lf 12470512453668770955282) (lf 105561170116672) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147447) (lf 945857083193573432) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243008891726479364) (lf 927831143905607708) (lf 9002902902068126203924) (lf 1243008891726479364)) (node (lf 135802102669479) (lf 1134992876326420508) (lf 135802102669479) (lf 135802102669479)) (node (lf 12987084341976450695200) (lf 122604673818632) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 974959) (lf 122609506795594) (lf 974959) (lf 974959))) (node (node (lf 51129505521685) (lf 100066497855542) (lf 1044926379995136038) (lf 51129505521685)) (node (lf 70922862567457) (lf 1135002771931267118) (lf 70922862567457) (lf 70922862567457)) (node (lf 62129454227529) (lf 882782499154460684) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490077) (lf 6789068426640514777096) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3195219) (lf 1044949471886901256) (lf 10134560903)) (node (lf 3825524745) (lf 138551552344184) (lf 8707908139066776682552) (lf 3825524745)) (node (lf 59929625468941) (lf 7600923351756606799930) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194345) (lf 122606687322150) (lf 16175194345) (lf 16175194345))) (node (node (lf 3154239495) (lf 3539325) (lf 1062926485121892364) (lf 3154239495)) (node (lf 133603213615283) (lf 6715398554930970476572) (lf 1098992671844630602) (lf 133603213615283)) (node (lf 65426781003847) (lf 6443155528) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259417144) (lf 115461539381308) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537312389) (lf 837765199141748782) (lf 9003056024455457079316) (lf 10537312389)) (node (lf 8120639541) (lf 8855419025868775440412) (lf 8120639541) (lf 8120639541)) (node (lf 1892547) (lf 860288693024784392) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 13959422044) (lf 1958079) (lf 1958079))) (node (node (lf 87971467575444) (lf 1135009371618508858) (lf 8560181056392919564330) (lf 87971467575444)) (node (lf 1663171) (lf 837768494790950964) (lf 1663171) (lf 1663171)) (node (lf 7449960523) (lf 1044940126306500620) (lf 7449960523) (lf 7449960523)) (node (lf 3162411) (lf 936839991085285384) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79174032212100) (lf 3244381) (lf 7231790286609372577804) (lf 79174032212100)) (node (lf 15772016811) (lf 783705506442493968) (lf 1062960569982206012) (lf 15772016811)) (node (lf 1062963875027697804) (lf 102262635233338) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8255332435) (lf 122606955757610) (lf 8255332435) (lf 8255332435))) (node (node (lf 1224988445433233416) (lf 878300893047848976) (lf 7305712375291212873748) (lf 1224988445433233416)) (node (lf 7852171315) (lf 810733701276532764) (lf 1099008065410072684) (lf 7852171315)) (node (lf 138003407790235) (lf 981896875395989580) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846119099) (lf 909834889686761540) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416376969) (lf 819754099167117364) (lf 8560090982201348735014) (lf 12416376969)) (node (lf 138001260109995) (lf 810743598491795502) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564549) (lf 114358336872456) (lf 7852564549) (lf 7852564549)) (node (lf 17248952513) (lf 1062964968028889170) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564833) (lf 105564055994432) (lf 1098976173398392882) (lf 1564833)) (node (lf 47834057990151) (lf 1135006070465953844) (lf 47834057990151) (lf 47834057990151)) (node (lf 110016824881924623630630988) (lf 828743701672427540) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3506487) (lf 8707628889501600137224) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p37659 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1422282c5350a09140e29a85028a0f14d4283531f87be4c7a20bc3dd082d079611981e4a68f012c9a35467807e0faaa32c55d0d691f6646587d890db224c43647fb91961feaa31c02d00ca0852a30c1a903b5517e35183eb105a2302a2ec11b2869516e3dc88c0a8b306cc9ab441780da16c420b40f184661bd437782ea81db03c4076802c87d70f4c1f554578abe008412954558a5a1de429f54538de61caaa28c19f03a5513e0d980e5042951362c285d08f83208c3e0544b844650c2a24c22b0331511e37a83868a8714b42a154458b4e174231ac6370c6a15b2a21c3b902e60d12a20c88d1193232c464543f8182078aa1ed0311f6a071c7e75439a87250f40e581cd1f4150f67e681c71f6550ee2d385cca8733f047d381c9205d50de3a3874f0e4d50d61e9803f02864ff41f55433834e02dc0ed54318a5a1de429f93af078d50be8789093038e46721c4c3b7071150b60fc8203033150ae2ee80830a9e09e444f87e7902a1f9aa14d421284f089410181dea84b018412a54238b5e16ac3b15421844a0662a0fc6f5071131e66508b49072231e29d2c77b27490f3e3be83cea83b05cc1a5541b845e169c1285419876a08b41e7541781ae0ec4316877527724d3e32b87e9a69e1fa2a0ac0d7053d0e2e1db838aa8270edc37a838aa82306a40f050df8ece1a6c38e50cb8c8618fc2b650c3810609ea85dd0bb218642fc22790dea18742ec865844d2185433e20f857507d5432e22990bba19e432c22c90baa81f4d2c3ce540d8ed21c729a1c3d70bc64d0ca02540b88aa114495d540980760fb2a03c3b70d0e1a241c35405811609ea1f6c57b07d920b6443882ca807047401e831526d250069b181428f73221c3dc53ff8cda197c3b153fd905e1eee40a87baa7f7156c2ae8700a65716c499553f98efa1cb29fbc62d0766035c14e48b18caa236446d88b0a7eb1db41e253f38a5a1dd42a04127819a030405b812700ca00b29f8c57900664e1a9c9c57927254fbe2be85dd01064e3413c93eda6961f329f5c3dd0a6e105a9f4c08b04f11fce46987f2a7cf08ac9f2c0eb022d4f8e132825b230d4b062c0857d25814f8609a84c6866b0ec419a4827806a0fa403c879b8f36209a9d5c3ad27554f7e01a83e8a7bb0ce499553db8126110a9ecc1ab034e110a9ebc81727ab238c3f453d383fe084408b53d18a5a15040e893cf91164f3646d87bca7531afc9d453cb8eea14b4315848f0cae4d3c42953c98de21bbc2b64253845e094a9dec09308894cae117932aa1ab435495893bd254543569e48451089e43529e4d2dd08ba4322827d03920c2113c82753c7876a0f3a9e2c5870b994f0e0f88100a7831bcc3964ae9855e2ba29dfc1a109ed4ef622b844f21794eee3168656a77318b411e829e893b14dc07a849ca76f024c22353b5a76a4ac422d90d4a76b116422f90bca767434497b845d25594ec62968223275615049d7c81f1123224c44853ad87620d549d5c22307914ea61d8823d0c5a0a7c0f98336a74f1bb40d18378a74b18d43b153a38a6a0edc37f8762a74301341fa41e58d2604d417341e383c607e40f253918a9e4e44303539f8602046c0a248d58b3a0164204479b91aa1e6a9cec6f50ec54e6e3bd8726a73322943e753978e22117c30353958f0a20921f2c3d307c94e4e3898606a723228c4698896a71f1c44352538d807208e29c5c5db0c054e260dc8144a70f0c4411c538587a60fb29c1c5dd0c054e063898604a6ff0fa49bec60726f720a4452c8c511494de618893778e261a929bac11300fd211642288d310494dce0e480aea6e3211446987cca6df15fc01f83eca6db1a4437f82e8a6d704740a253698b020c5411c47c3843a07dc29f87c311c622229b3c3d90cee047425f5365828a4d8e3e887b7915a1eda9b0c84511a61e729afc04b07e94d7636f87f911c6231a9abc6f30a0918261ef93568c0b18242a38604a6b7061c0bd8214a6b3176c2298606a6af17d404e8444a6271bf41c3449d8c8a1272398c5370c8a1282093c1d703b202dc10a812726251cbe39787450e614c4e11780cf005a075c0ec9312a6ab01ac016532384660c6c991535382e60d940cc533b8a6e12723efd33b0fbd4d463a1865711c24d3e47188ae9063234c42247858f0a20c29a6c173042920ce00282fb10654d2e46987dea68b1c5c30348638bba4d123c6c78d10c54d262cc8406a68f1624426483386de19e416a47f78f1a1fda3c4c78910654d164518606a68710d49a0c7910fc94cfe303933d908a4cee46988a2a6731da432b484d87b611cc1fa47918f22213299bc7f50fc323143f05335820a4cce44787ad916e1eb20bbc17702ea00b2998c17102de00b2997c6f303561412996c0d702054cae03682548f2f200c47188d6878f0eb41e347958c5a1dd429780d704421504444888f0f2e1e5443887ad116a13dc08084570ca94ca604a82a305094c9e18b812905cd4c961ad835f06a630ea991c1290d120b9a990c1fb0406078298fc1a70356111a98ec45d24cd0bbe98e82ef23e20bec92942ef860e0bbc909531da3ee486c17a9288a63707f410281e0a62f0c4492e5315a62e4c5418582f123fd4c5e1819316a6331d343a281a907114c5698a931786220bdc8fa5315a3da0bfc911531380d208521f3c3d307cd4c46019803d00723e82987c2230789) (ReplayFast.packedGroup 6 0x54269ea87a6aa0f082c0cc55058dda10a427b550381c6123aa73c21b29cd540637f8508833b06740e954ff8c2a15b2a7ec6e9033e0ebc28d876b043a14b4444888b10064f34456837b06f2074c0ea871f0e3a4e3c04185dd0cf2046c053860311464d2c3f987c904f20b4c3638631112d53ee0b98348a95318aca5454f981ae53d2a7bc049019d53d61e394af020153cea5994970ca953c638f94ef8f82237aa76c6a90e4d53ae03b8bfca9d3128c5fe8c0f00ee4ea2a73c51b286153960d184f6a9c7018412954e18876140a9e1d3c303a9537e2d38252a9bb1db41e354db8356141aa6cc21d0a85535e03b8102a9ab16c420a54d3840a045aa68cb0317e252cc40e88b517fa171c9dd82b116fd533e0d08515299b1b9c27b54cb84d24182a64c0d90c56040c1348656a98f10ec28354c58afa530ea3493990c0d53061e394bf903e22442a154bd844a52ee0aa81dca97310fc04f54b788761272a5ac43b0cb306d437f85068ca7196439b8652a967086ca58c777078d5236252948d17f952be3d7881ea95b1de41e354ab91221fbaa54c0d909195256a4a8102a94f135424154a58b0e1742a51c8b50cad528631080c50905527e0ea949da79e14faa4dc6f30a0d526631583f9091d525e41088baa92b1eb44478542a927521c2a1549187f2108aa47c05f00fd523660785c7291718ac32b54898a7e521e44888b8a90b01dc15782bb16fe309406b87690b8e4eec9e8d3d10205520e15e82b1184a2dfca40c5c7277551fe319829ea8fb169ca12547b82064f4432b54798f1a20aaa3bc14528eb003405754738a7e513e38f941d915a222aa0ad46d28174ccc08147e78fce1f1aa04c1ab1835017e02e805f04291e3e3c787c4a7eb16142e65335a66a51b29f4c1f711354f7e080865527a31ec445d53bf8c72127a9dac2af16fd4ece2c2943aa76318e433953ad8dce232a9d4c0d902054e963b5939f8a3614fa404c80911294e5e09a869305d14e3e38e85790e3d049e02481268f8714b43e1537f87a64dfa3cac50b0f294e1e1dc941ca6f308749e8482787a6209a9b4c35927514d262bc938ea68716049bc532d8af24e5a987c3ad2761433e9da93b291db14d4a2748eb88ae502a474c45d2811239e01a90ce91cb1bc49d248e381164d0a470c3b32829236e1d693f487db0f4c1f648d987a64f7a469c5e327d1232e29793be918b0f549a448bf807a4da245bc581270d224e3bc93ac910f00fc9cf43c9875a0f2214ec3b3053910e61eb843890f3087c996440387aa100a204c3d508110cde1d88336853f0ecc14f429987660a6221ac3d708690cce1d8833286630ec4198429b87660a6a411c3ad261d0f161d683c487870eb41e143c1875a0f021f4c3d307d10f9e01f83e6897b0f6425e440587aa1012203c3d5080d102e1ea840a89730f6425c44bb87b212ea27bc52f09ed1236299848c8f33208c3cc482190462082404c8231011200641188008fe3208c3f847b190461ec20fbc89303ed1efe44987be90b7224c42d4841912621e23d7c8930f5d20564498840801f20540074813902a204a3eac8150fa91e9640a87a48f1f221c3c74883910e220a3d1c8870f452196443886480b722dc02d48b5916e22d242cc8b710b120fe45b883e8fdb22dc3f647db916e1f6a435c8cb10d520f6465883c915b236c46c487391b621ca428c8db10a1201646d8804912f238c44b487191c621c2434c8e310d1214e47188529007238c40147f991c61fe2450c8ad117d22064568880901f22b4407487f918a21fa424c8c510912036462880c8f3f23143cf47c991a61f223c1c8d30f052176469885c8e8723a43a1489f91da1d0a44ec8e50e85226e47587429133239c3a1489791c21d0a2cfc8a10b3d153e44d854e8f9722642a747c9912e153a3e3c89f0a9d1f1644e854e83ef1f240fb47bd8f8e07da3ccc7cb03ed1e4e3e281f680b71e6402d400f8f26003a3c7c78f001d1e2e3c5800e8f0f1e1c00747838f06003a2a0c21d0a5a150444588db0f7a067c0e988d90dd21c7444488e310060c041bc54718af24e1a1bcc3af06f10dee1d7837a89f314bc27c44f58a5e13d2271c53109c5139629884e489cf14c4273448b8a66122a247c533091d10ce1eb8432886f0f5c21b443187ae10c225fc3d9097d14fe296853e8a7714b429d453d8a5a14f2a2cc53528b151561119454a88f0edca2353578a6a4d5a1e7c3b5079d50961179424a83f0edca0f546f86d250629eec5b127b951b611093f2a8d71de49d554058bc650129ecc3df27b14f6e1ef93daa7c31a4c9f053b787be4eda9b7c3d326dd51a62be938ca6db08cc9b653a7875e4e9a9dec3df277923561ea88d4a7430f6c9d0535f87b64d7a426c04b10994c4e1db9312855b0eec15644a18a6e12821fac3db07e9140629a850088930f7c224444387be110a220c3df08814c9e1199326893714dc24d44998a6e126224fc537093d0d1e1dc834686970ee41a5434d87720d321c6c3b707190e1e1db8386870b0edc1c24255845e0952128c22f04a1095e1178256a65308c499442e384660b8a173c23305cd131e1f084c6849f08bc127441587ba10521a2c3b906890d261dc834885d708cc17542e584660b92174c23305d10a16118828488270f74209440f87ba103a208c3dd082111161ef8444888f0f7c22345098a6a)) (q (ReplayFast.packedGroup 6 0x2f3e6148b030f2a2f3c1cf9482979f1e5415c82bd17e230943b694d0952b21ac446499fa0be09747ef4795952a4ed4a188bf1043e1e5405080cd181230843bc899f184a0accaa48b7f134314fc999952c933f267c6148795051a2a549da943117e20284610872f019a30244d0850b269a306c3a581ab265e134c11281de93431de410f930f04ca4cd24cfc795050e4ed405b80c701422a54a188bf1043e26844cf876d181e30941598b7f01ae54b4aa587ad17be20741db81a9070a0e2c1e4874f0ea60d3c1aa8bcf02e60b841a5822528c5303ea188bf10eda4ed43ca80cd18120a3414380b701422a5410f81490bfa55749438b7f07262f7c0d4838b0dfe1bf460d8447093a549c96e4795952a50c45f8821f276a0524a538c210ef254c46048795184a0accaa48b7f0a7e223c3d694eb10f11e560a493b5294e54c46048c0f0f2a5542607cc21044a4f2a3cac149152a4ed4a539531181230843ca8c1b035652f23cad46d111221c437681a32a0a1e5427b8c0f182e2dfaa98c62103c61cbc26d8482aa4b21cc44554a798523084a188bf10eda2a5410f955327695216092878ea8634ed454a82bb055e30945bf9431014203341468c09290a30a43be8c21269a08843ba954ca90b2a543b4955d04423082a18c2af16fe0aec61293b504522a54a188c290efa308411087752a5251b49e5950d181150c615d82af276a553c61053b5952a2c0c10c948517e254c461494a701420a349da8c250ef60acc5bf952d0f5a223c61087792a4a14fa9dad4312769558e1e3952383aa52de3df881ea8635214a9894a7050e558c1468c2917e22c0c06580bb18421ddc05089a1133e1cbca18839117be1bd4a099447280e1cb410281ad05ce1d24a9182aca8632a5410c814929ea50c406c850f296e303aab3c0d90201529ea5393b598124ed461055278852303a9daca951606029ca428bf104321de49da85192a4e3092a53d531185218840a494a6aacb1dec39655638c920b02a53d4a70e5d55860a490b328620724397848309b6447aa98d48517e22a54581821929ba207c44893a5184152dea5b8c1aa90b2c0c15d82af184a2dfca428c290efa308454a82190eea4ed4a948c092a6251b2a42ca9516060864a428bfcaabf542c1f5555d8bfa4f7a60bc427093905260a482bd182d548e12382e10059547e13e9412a927067ca494c179842052460b822329070ae45f854098c5a4ee43f48654982f305c6048c2518421dd40a494831606089c08893cb0a7e223c45a9409029152360d281a70059520e3ba81490a3214fc44788b52813520c5fe53cb8a16502260bcc21184a52340f58149094a303c5fe85c7182e4f2aa46d48d1841524e1cc951ea91b30940a4877529265232a90c1ab03c11ef63d687bc90ab21cc42a54e9915e1952a3dc5c700ee51eaa29c1a928254d3628b850b2a4630a20a4c149152a308411082bb05662fc45bf877901ae4d3460495490a7e223c3d694eb02054d3654a814905662dfc06b8c210442128ca748bfd181e1e9c3198853091e305e1fc8c1682933084612934d1852514c25a82af17e21dd454a82212a420334310872f03c64c8414782a104fa0524aadd4bf079105261a78355179e05241a583450d0a0ba2a29d453058155660d186ed0f29555e3a3874f0e5955563d288aaa8a72dfc9a68c29184230943ba8a9504425484114877d2a5251b4a868c090962142c29b8c1b03564cbca2984d303bd543606686212822078439681a70de31bc4142828ea69b308461287752a422a54aaa8c090962145c2fe853728da223c44a88b51042195439e862d2a1a2dfc1dd82af01ea2fc44498393179e2f7c0d48225269955566128775152a0884a9080cd2a9e0abc5f89553a9820e4caa8cbdf044a5042aa7cc25152a2dfc1608775044208a4a9b954daa5251b2aa5c76d072653d2aa4c5170a1630a460d95478ef618649e055458852550e319848c8d1b1a343b155418c660a72a9fd31f094154f63c887c4aa7700ec05755398be60a12a9bc50d281350240f055358bf21cb2a99c6f50e5954be37a93f8a7bf035c31693dea9bb0e7ca6e5521952a2c0ca908c09014e08646108519276a309415d8bf10ef2549e29f888f056654ba9dac519014e08643ba946d266a222c4478071279a1eb49e1810103e2035c9bc8b7f02724ed45f89527261e0e44614834f17be09f4a169412a76b0864053851928da223c3d6810101ae4ed2a97cb7f0f5a54b2a7ec39929f954b606b8100aa432c0c54a8219184254b461495210ce219aca7495250f5a223c29e5521952a3084a968c291342267c61287752a5e2fc416095210c420e445ef827d2826080c10281b5035a06c460d850f261e0d3c1aa8bcf2a6600b4123834b0eae0ab2a99c0cb051d54be6128a952a5a30a43be952f2a631884a92552f8eea086429f9529276954b610c876b274a223c3d694e9184a549ca9493b517e154ae3b5853eaa53223c45a87ad11124f5406b862d277623841318102aa4f0e7ca7355258a1e548e39686f31835548654a8c2518421de410c94bf2961547e374837aaa3b1db4a8dc3c70e3e54664568818a9b71bcca6d5517907e223a0a8c151029200b2a8ac8992a2721ac27355118de6543e0d594c682bf524c32a40c98192057c0ee550d8eea513ca3654f38eee53caa85c7d5105d) (q (ReplayFast.packedGroup 6 0x9e405586030c0e18b43b4934f11c158b62ee85db1d0257dc7a555c986de5722b15c4731af936ae6d595f71b8d58a6aaa9358ac4f1d7c3a683bb076a4f4c33982c0ac4b57c46d3955d083e106c79956238e2e38ea77cc36f1ce5396e6d38e5b1df1588638183aaac3f158c1424f83823a0edc1dc95d905d61a247c1479b8f360faab0ec083010a39ccafb8efeac37198c2e555e58bc61f9ca024ef9abca3be4b0cc5770b063c5277cd5e51b4e580c77c95ad2aba3ccc78a8d8f0836015402083b90776093c12896050036156c2c98e9d076e0eec1428e8104723bb43e6836f26961e14a0284071e961214222561783960512b03c55b0c453be66d395e52aba3be46d396032c0e01047355607abca581c6d35615ab521fa447056138bd24ef2b08c6d50291583e2b186b4ac1b0bdc767560b8f061e74054560385da580c17b95ad2c133bb41348d66ac07580c74e82692b5a356ab03d5ad04d235aaafcc2692bf158161db83b90776093c00e82eb0aba0942b01c3b707720eec12bc2e505c6157400e8256ac030edc1dc8f212b8a3a3a77cd6011df21074afd5601aaba35c620c841f1ae157fe0488284abfb020c05555fbab5a35aaafcd5ad1b2935c6ad68d70abef0edc1dd95f58bea027414255e59b4e57941dd83b90aa20942af9c5dd0f9157c672d8da6abdf00441fa55ed8bc610d2af5c55b088957a62758b42abcb369caf283f4abcf1e3441b530f8ef2142c98747878f121e1aaf2c3b90776004412755e38b023e5a051c7cd0fa61e0c3dc80a3028957863aa820709921412aaec3b9077616c403682569cb70ee41dd941a9c8f17a49db4e3b8afa08e49cc93589bdf0214aae80ae9b4f38ec6f78da709ae391a71bc01b019d369e72d8e3708b2116c6d34e378082160c71b82ed2bbf4e14ada882eabbb1f4caedc7a3015d39aeaaf8238880716642014e6580c6105272ac08b0bc610da722c085015d38ee72d8e551cd622fc71d803d1c6e0bb472287d29cab00f471b82ed09aa391c2c18e549c8b1ee47224e5584721f4c3dc8e3b1c8b39140a24da79b4e0a347324e458396391271dc11d0236395471d95d9876e0ee4aebc1350d260baaaeac5e90c45574e02383f4aba316249af55cf914a1802ae6d5bf0155572e23b83f4ab93000c002827b266e0b52ae3c7f1113d571634482e497c30e445f055c3810602baae0c5dd218556fe3cf87ce95e72bd45798393160956be20e859900aa1022ab9c0412ae538de1db83b91c6e38ec17281e528c61a2472a8def280639aa720c8a10fa138dead78e411c8a0ee41da8bc7076e2f143aa874d06de0e4c71b8bd12b7b0a2439655bb82861edc3e88238ab7319e435155b7918656d63ea8238ab670eec1da81130cde0b02ad8d3332b013906ad783b9076a05241b583591c8156bead78e3b05ee3912ad7c3b707720b94a3186891bde0c5473555ad87720eecad5c061049d56a63168654a77f129c9df55a7873a236aad2c3af0dd2225aad1c77729eb087ca7a55a19042227a346c6910d19567e374871eab3b443c18a9252ab37163c9af55998d7a1b5aaa1c0e32a85565e1dd8214a98f088406c94c70a855656061822703c14d5610a812f26a9564e0da86ff0a0950763b5941cab2301f403d802cab1f52bc1e4558d833e562e3748378ab13188439655878d9a0d32ac2c76b0a1a14faac1c50b08524b62ab3c2212acd56061108542aaff1b240b68336aafb146c0ea557b8a3a3082abcc805113955de3ea87c6aaeb22d43a155738b060faa610c399184155c6446888f119222d436f873f0c9d55be0bb802d05b20d22ab6c21d0342143ca4f548b8b8a522aab5c6e7279555a635e86daa5d342ec47592a508ba4ba2097c133025e0852ab0c5c708452d8e28b85190a162d8aaaec515086d554e1b48198aaa30edc0d48214aa9f06a41c55473819251cc016554d8c8a03d424f54b981de52e2aa4c2ed28c64c521bdc37b100a2062a56c223295954de0d4941ea9d3225ca7445d38ba615442ea53c384321ebc3df93c2a74b029c10c93a502b34ccc080414d829a056401655338f1a12fa3dec7bd020154c61109494aa4f162c35a5513843a4e92a78c6e70e3d309661281d2a9d753ac5b3851d1a0d53ae28d8517169153463a7936d0691531e246885990b2223aa53c0cd2821528611d82c30699520e1a286cb05d151ce0d2814f03b950c60b69430a8c704a4171541d8a7e507438e54318a620ebc36482c5066a2006400889ea7971daca3953b587c20f7c281534d8352077a283c43b0a0d4cbea898856985306bc10a45078e8a1d242838205267530963df88069843067c37494f103a9150628d8540983708ec1364c17815606763d2882e827704ec0ce4c0f8eaa1cb237ec6fd05060e2a604c04500be00b25f8d41d0a7d2f7e817825b23392f3e30c953296ff1bcca634b03a0661e5612d91a085374f5414d41498f2a2c0c113814901820ae415882bd17e22dfc6128bcf1842088c5ef93cb287e302431094a117fb136c3974bcf985230843ca82bd184a0ac45bf82b917e22c0c0608227044654dc5ef4b0396061e5415c8bf1057a30941588b7f179e3024610821b0a322f7a5e7cb030f2a2f3c610821d0292031431082b905620af45f88b7f184a55845ef81cd0396120c39784db21012f7e3bc853f111e22d49dd85c717f9) (ReplayFast.packedGroup 6 0xc3c0e39365a6ca08e2b04c5e9088955762fa8446a8031214745533f810a115c0554f73832a060c10a4e8b810a176c7454edf8b32107402a84069d47176c21a4e9b86264ddc0e388c10f724daa74cc33904a91ca637a87289d17115c21a4e7b8f76050a710d40128d1384622e83e89c071d3c3a386af0e5137e62a985510922104c00d84449beb02142ed8457267e10d2406c239075220343e74dd3807200cc7d44da1850206c41c24b9b824a0bdc16a87f5ac6e08e22f5c03d06de046c13d87e326961fdc3e682d50a9208e2167d4792709090633a82cf0082160c3fa82411b5e36846db82fd023608e43e987b91ba60512120cdf904820bdc17e8e02848337e42c180410482380c11c811b0f9a1f4c42e87b9105a05149c284cb1dbe388477242419bf2160c02082390fa61ee41208ea30bd6046c0a145eb9a920edc1dd96251bea0dbcaae42418082160c11c87d3105a4e143dc87cd26961f546fc82412c4a37d41b794051c221d5410384cb0a0a11bc2f542418d621fcc1e983bb076a046c0a281cb09963dcc34182d505a60dbc1cc83911cf609045cd4df98b0601046fc8e8b061e08e43e987b91d363a62751c1ff040e58ea3fac58300820c9c3fa8ea32c1208e43e987b92c7158ee0ef8af0ac733a2c6fc96391d37072c74d5639828e37e2b04cd49076e0ee41dd96391c065894b048df4ac73160c02095bb823656ea751c7f50b0601046d78da11b6e37ac08d82390cf21f343e987d10fe61ee445082d5110e0e643524e99828a04742658e989c67160c716c0410471388628996308feb38cc6fc83151d4517ae71084591c590b3e33a8dbd1d1e352470382cf02360bf401e8ecf2c7208e42a385490afa3c6c2f58e7306de0b5411e87f50fc209dab1cce8f1c0e046c17e803d28010b3e08d82fd007a0a3478d82870afa3b3c739823906de1f343f982ceac6f1fcc3e65635889e3792ab1c21b2ac538ce17f82fd1c6558c60928683097d090e22785db0c0d09066a483b70776090c12087c70f06175c0408284ac57003416a56258b060104afb85eb1c2238b411c844f2c49589e41088d0ac130dbc5b8cb71047a2f12af8cc7d1902143c58f555d847a2dc2aa5c8a1114d52163b986db1e1f234441083c8985f1dcc1e44c2b88b20fb2583c3b707720ed46158c2f073e2c1a578c3b707720ed45e28bc707222bc2740c4eb097d37f606b821f2a95376608880ce9ba7072c6ec46758586352433a85830b02557233acd491c8e3a0478794850cea374c6f595fb04b236c26e9cf0f1d02391ca4286751b42010418a95d92be2374a33ac0412bb237f433a8f772c1235247cb95fb2b5b09647624e418faa22fa33ac6751c813e0e2ae85550ba13df600a8023019d39066a482591cb656cc75c4d83a70a4dec301467580820ee41da86751f060dac17695ba8ceb57641db83b91c8219d433b82eb002a00746a4807f04b6360a720c0412bb2500c76f828d1efa4d0c72094709bfb56b46fe8d49032e096c6a856258fa620b49c254859a920964a424f8382323e0aa42cf0f1d025212b0dc5852c3552166a4825b290a36840868d50a90b0104aec94851ba636c4afd8deb2c130c54af8d5f1117d57ee1db83b92c0552166a4825b2bf60c54a4255fb821a57eab01c68906320b92afdc3b9076a357c6cd831906d552166a4825b0082576411c810d2be2360a787ce810586381ca428f0eabe30474a0055ad84b23522aaed6011e420c6478a548585da0c54b004f0f9d9e00f4aec8f0904721f4c3dc936b03963c3a9bbc67726ed3c5612c8eac9d0306341dc83b728c60c5c72dcd4904b2096c6af4e4784ba3522237c46f1c8d17ae1db83bb0bd657fa6f7c8a51bdd369e2ee932c9ab713ac21b4d499a923a046d382692b5a58146ad4d71a732180a6a4ce5b1ae2352423b875f0e9a57c4239867307760ed4b194d49a90a57c46d395ad1a92589a6f7c437015e14549ac4d499b4e56b4aae8d711e2a3a042bb82691a9237bc11c82ff05fa366c26d8d509bdf1f3c45287d30f461f344188e5b1ae2119478a8e810aee112c6c48d7726b2176c6f755f987760ed4160555da90a3a04afc8da6a90b35c472d84711b4e56b49e983bb076a186c1604d719d0209a478a94851e2a3a042bb8e5b0896369caae87d3105a35c4afd8da69ae335c41f454859d0215dcaf88da72c0608e278acda72b5a00cc01c80411cb635acb158d489d03369cad695f11b4e396c6c780331d02582478a8f9108ee58c278ad5f11b1e3a04b0496251e2a521441488a52c5a396c22583bb076a180c3249633818a0b02b12d5f11d02396c2398f62ac1357c472d96190afa11dc7c84e81abe23a047c896252c1158c6b018f150472542ca425625abe2396cb129618ac1357c47408f911b1e00cc6d396310472581474e82f72c1158c6af88e5b0fa620b4a428f152c4b11c47b154858066396c22596249d0357c46ef8d8f0066396c225857d2c5a3a047a58085290a1f343e987cf10621e8c4528437015e181c28a8f84ac4b58941f45485abe258b42be8da72aba3ccc02a803307aa0ee41dd946904a258142c98e9d05fe0bf47cb8e2709a63ddc34194849d0357c4b168ddf0afa363c0198e5b0896369cafb8e812c5e51a4b028e9d2c620bf47135631abe2363c132818f1d8958be04187cd0fa61f3c9a587a3114a)))) (q (q (ReplayFast.packedGroup 6 0x2a367c48ec70a6a05540ad8a8d15922b2c287835f1a3d2b2e1af8b58959314d4608850f15f52ab6564853517652a360aa8f890ea61d2c29a8d1d16ae145469384d90e5528de10e8acd0a7d084e5658a8d0426082429a8aad146e11d430b94bd1f122b245d9cd210a1e2d6a51bcaad15962a3422582130c923e547c48a3708e611a478c8f4f0af6176c02083ed104a20bc41488310f7622942ff850d0a362b2421b8155001a04fc7154a379f121d2c7ca844b0c921d4c10485351bc652f45648605115220b45d9850f039228dc6908e2b11d21c9c26d8f1897671d2c3a9872d16b52b2629a850d0a362d52556c213151a2b2c5568ac90c363e5466f85351a3a28f42258f89176611cc2348f191e9e13ac7bd93e11d3e2ed45ab81551c5600fc08d83ed182b4ff409f4bb58a6a34743a9874b0a2a1cb46934bb39f1208246f194bd16ae0724715818b00ee364a565c213151a1d743a5861b0ce52ab615e8212951b084c15e8537095a3d9a109c2130a6e12ac7b34213842614dc689834f151a32c41b48367055e0ae460a8c4f1a523bbc5da8acb0d7e08f406b8633053e1fac3fd82f706652a3669188bb8ef22276111955a84270d3c29b8a8d04261dd444e8ca504464eac40f881d112222d429a85371a1e1d4c3a595850ca654d468a489d8eea2a341a7862b0cae22e445d87af104251ac5d98aad15d2559c050889c97670d3c31587750cae22ec410946b115e4f547b38a8d0562044c5c98d9301c6096c14f4213951a0d3c29b8d11195e2edc56482b1018a2ecc29b8d1101c60d3c5db8ac90eee18ac51d8a3d0426083c10082091ece195c08988b9115e22ec42d93d51042123c246829f2a820f241fb8427047609bc10d806f013e51cc5ab4bb78eee18ac10f8b79900a0f22546cd470a6e0d9c15782b916f22a346888c4d1a4a2ecc56480d927721dbc9a74a8d8ea62a345d6c62127f12de629b862d0c562eb2574c77528da2b36a438656951b3bbc15c82af06ce0da41008209151a0334a5d4a8d95d2312c5468acd074229ba574cae916f20e845db4c4b84421dd429a94172a52312cac28c508f3f02ac3cf878a9aa307a42a14d4f8eee0f0a44ec2090a6a51ac656850f297a2c9a402d4a310391f862148f4e8f8f546438e4721861e38b2279cde309e609a46a644f3808236ec2798575031a36941878e6a8e1b0f849f046a38a6a14dc2eac5e9088113ce29b841f083235346e2842b80c610421fec76b0e410fee37f81b507150fce3b686e72a3507062ed816b8af6360a091c06d29a9028e3bd939c80b707e4a69404dac8e500c05196470b02016c33b83f1008e013401780130246592c0b541238146591c2c0805b0cee0fc4023804d005e004c0918fbf061605ae0b582388247004c026804700b6028cb2383f107e600bc00a8011024505ae3e6885d097e13a42238fc709d63f32091c16b1d32048c7dc416b9a9e354c2c0867707b2164c1fd84471f8e02141fe82ed04723f043e687d30fa221743c187c90f46228425f84bd0bbe178435286a3085613cc0b5870d0d7a5774055889b038203540fb43fd8b2615746aa8d5105d20b9c1b6833b067257947dc8fbb04ba0dfc7e785a10ec619b42ea43fb8b0219dc27484bf10ce1f541fe40a3809a011c08e964707f60134023811d0b0219dc01782390fa2228435280a30e2a3f32051c04d008e04747e0405bac8e011c026802f0bae016c051811d1f8e1f1c3e688310d8a3f323e3c58107f9048e12e96488147591c02d8677008e0134017801101463f1c2c0808502461f341fec23907f70c447e041238ab6175c1ec885d0f921e0c25e84012c79028eb238e410b020c54023812300b6156c2eb867707e200bc00883d910ce1f1c25e84150fc2166420083fd07f622fc2ad87cd01461e0c66480850c7a126482b961b20a91f86008855b082a0c5402d8047005e410cb2790468d8b021422a8d5a824715e42eb867707b2091409187c8848b1f3445f4123805e15e474d805b0ab619dc023801107b2217425e841502461e0c2009043062a590c8234123810a40a202dc24505860054017804d008e0fcc3f085f50bd2175c33b83d90b02016c11c811d02461f343e88d531a9e3f447dd934b0f9222849a193ef21861a9435186310dd21d9c35d889d100a0de2122c047009a016c092811d1f79016e2c08011002a00bc026804707e61f8433b85e90bea08e43e888a10d461a943b387cf114a175c1ec87cd0f9221742ad84bf097a14bc37384152ca24cb47fd86c501064fbc3c183b30c6205ac06f82450802016c3a156519ffe412c04184010f051f863f0964b85fe0c547de47e185da158c33b83d905d20b9c1b685f50bd2156c2eb83150b020c2c7e88fbb1f7e570419c87e11f721f2c2cd96498ba23f3ab23c047009a00bc7e9811d2c8e41dc2be9648ac8f011cb259059009a3f4c08e83f1005e004c2f4844709d2591c42e84bf0a925926b129034ac8f011c0268fd3023a00bcb2487b32c8e0512b25c047009a3f4c017964b20e2593e042811d0392115427581450f6620c442e84372c9b153425f564b808e01347e99649861e40d2b23c1c920e159163db87a0ac8719dc08e81c909d659069b584bf2c7f21743d9563d882a3f12b1dc7570ce5579eaf384b8abbb160418895dd047158e618981c726d558de3798500ac4b) (ReplayFast.packedGroup 6 0xce412741218242106470741c38f4a57f202bc05703861222271cd330a1e34e2244cd151a3d070e02b86a30896119c01c82130aee138c41781c30911138e29a80570a6e17a4224801b0102004c351844b0072084c3d280af015609a407c826709c614e40c58d8d039a35a229ccec71c49138e03f8d628913015c351846b0426382c13482671ade062c758442f9bc64e121ffc8311d15070e1f4841f08323ca45a78d80833b088c3bc83c9275e51520b3c19d07d1048629b841f0822018c6aa4057842614dc6f785951c4a385467b80571c1e105c5a78df304c6355202bce351c4a382c2b9803b182220944188455010a0284100820903ba015c21b85e10bbe153421983d70a6a1064244816719ba15cc01d8c11104a0ffc090878282cf12dc26e412182ce15cc01d8c11105622044508d410a5614d470f83e127c237ec09081c30d7a3cda0e1c4e510de21ac3cc8899038614e429040579f3615cc01d8c1110562284412878507ae3504295853509d613b470f83e127c237ec33c8f950da21b4c3e485df085e226c4368b4d09c6139420c8057080d2d3629b8d110a1e2d327cdc5370b3616646f984171c1d3e5633c8f378d3e1c547024cf79c6a33dc1094d459692143c6834cfb967a143c6764cf78ae6115429a85370992387c27586771c36351470785990e16176c718847119f633dc1fc8ccc9a8b14dc20784110aa2164c00883f50e1611c42ed8e308b2b135c79b8def042613342ca83d30aea00ec22d8d451f2a3d0c7ab8677270a20943e485370b36166472784171e493e5610985751f3609a47ca4f9b88b600ec362884527093e56266818d1b0d35166f782131a8a09a47c4c18d1b3d35162a68def1e6e165422d803b042615d49c2882b114206346a2869f0e2a09a46b44d458daa063c1348d628f230364a98459584263c0c79185950daa063c758470b87ae54f436247078a6e166c2cc8e4b082e3bf22cacf23099a3c3410985731a8a14ac7c48e910b2a178c73b825d04d2099c7258d6f1d62165e03083390542093a2cac4eb0cee15cc1eb86c510961e44450878d0f8a1a7c25c84bf0b2a165c2cc87070e16059ca8a4f898cee3a6c42e88bd0d3e1c547694f7b8a6e39b420b8f3c9ecf04a41744f4f822612ca79bc213031a3634135818f1d853c6629b859b0b323bbe72f84171e6137be10984d91c4a385422a80851bde38c478c84cf1c1615d401d8c11105e1e947774f199c4a0284100820903ba3c642c584550a6a387c2758f371bf61a2470281cd1686188435a4f379d36219c3ea8e9f05ee381278cc08508aa0bb401c8e9f0fa61e8c777c0af1d8f07347024e9f8aee4e3274dc4eb2c6137be0428455042615c42ed8e9b1c3e133c705803b270a2094417882910621e946f74e9b8bb60f5c3628831104a23a4741c4d51c1539ee344812906360ba2735c1cd015d38ae19c93229bc720bc3d280ae9b8b570c0ce83ec9b7714d429b846927b5364e36b8d83919222626adc0590b3a101a5dac677176a4daa6a3c4730a6e04442564d298f1621247454d0fa8821b7a243c44f0bb621843c68849105610dc00183ec8427343c78c8f89090e3d3c109857b089e176c02083ed105222949a28eee9a4f018c9f54d0f89aa3e6c2648f7b0cee121c7a784d71a1e3e24715884b09d60474a994d0f89923dec26a8f9b090e3d3c10985db0bf21d4c3a585351f121c9c22984eb0d8a1c446f18d0308e63d9a627c5db08a613ac2184b4f8a6e10aa109c213189e378a26fcc0515f2143c601421389be084c2658f7a8427135426c8f89090e3d3c27580a1041252f478c803b010a0f5c10985350a6e38ac0e4811d169e04fc59b87b307f21e0c79b80510821137e7c48f9b090e3d3c04284551a1e349c71581c9015e1e843db84de9a4f343c2438f4f08aa3e6c04284d71e3215fc608882f0f4a02bc0e68eee9a1f00dc01d8d0f1c5534962ae82e69a47047409f44df806e07240a383131ddd121e2438f7b1a46137c2668e2a9a4714d429b84430882008c564c563098d137e22584df1bc600dc68a8e83010614d41ef84871ef64f8474f811b1f12072405787a10f6e04fa556ce7b105d137e29a83df090e3dec9f08e9f023614dc23793db1f2a112c2368f891e3215ec01f9385105e1eec564813e890f14dc29a84871bc64f6c2348f66890f34542438e2b09be3e547c48aad1d061d4c3a58201041214d40ad81551dde0e2c38b81cd2be22c141b7838f1d3e2cc4a318367278d2ab626f8aac9a3f02841474d158a6a14dc689c09d0bea1122687c4d71e31314634482e8890f121c7ca84df8d46119c7b344878272121c26f8f1909aa3e6c2fc80a10ea61d2c10082091f120774393845f0e222d2c2328f6689bf00dc08e83d9182a23a2243c1c91f11038627084df0912121c9f440dd81ba03843c14c4f851a3e52625c5350e19304622d9384976b516c3524aad8ea61d2c3964a8d82c2077a3f0c0e32a81084e1098f89151a38ac55687e116ae2b260e58eee8fc314d45568d1d147a084c5468e2b1f1208240dc94bd0fc2112c7b3847508e611a47ca8f191e9e00fc2bd938509d620bc7bd87bb27c204fc08d8e9e8fc314d468e85371a2233f49ed87e0955b08041098a8d0412077c1098a8d1c563e245568ac917671d4c3a58b598d621caa565c70d09b92b2676383091591)) (q (ReplayFast.packedGroup 6 0x38e29a2c0830bba09e221fc43f01de126a99ac58728894c8e2d085a30ec54b262c495d2866b1afc19a529b84fa0fea93dc53f10b2123a282c1ab0a09499e2af85570b95482e0358410a27f080c0fd81dca1ff019c10a505787824f5c4705045844e039c10a5037a06e411479b841d255d41167949038a06f41147949036a08b3cdc94d4fbb8bba58ba7cdd2cd08324bf27cacf9505fe0bf489f4f95a1fe0c549054f7b9ef6485418a91049ef70bfc17e915e9e6f107c20d92c89e53417c20c90449e4b352412e95ac9e3308241038f0d8d1a0ba277bc53701d60852769c22f07ba16c49e44ec78a1e14fa743c87f10c13a0e7418459089e49ea741d26b08a6499a740cbbd01ae2b52729c38f07222bfa57dc38f07222bea727c63d0ad9390e06b815928d938e602095de9c5b1d243a8872691db08ac4769591185314d46144e2584524f1a574c62b15d1375e99881989b7706846d24da7843a074a6d2c21d03a9350e3b895689a832084a354d33807a0c545da4d279eae345474342d38cf20b4a5a7c53519c62cdc28d8ce891331064a334721823a3a02369c85d097919fe18c82e689e71a2435a40579a82015c13384f300ae09a433f8d6f1a8e360233fc4d5032e3ac2279c577007a132c26a8f0d1da6370408e962480af099c2da805709b2048401f85bb083215d41f5882f0faa022433f86d31c59015e2da84f31b6a015c01b85750e420474b128eaa8e4313cc2dd84190aea132c2da8dd700ae00dc1f5882f0faa16d402b857509961c8477144f384ce13cc26582691d82065c6c345938ee255b2279c5b509e61364090803f0b7610642ba83eb105e1eec13485928cff0c6433f46d385fa0c3c746467f8ea60824344833905ce0b9400e8b4e8b27065c26c8121023a378c1878d6889e7099c04482691ac6038602180610b2502262da80890242015c6d484cd1cb215dc2dd83d50a8a0384736867709ae392c20c804107d620943e4889909e639a2070c5b50da6022672f85bb1b4a392c20c80410aea0fac41787a51a66396429a85370112038472784430d464f6c0408e691b52117c9b940e18a6a13ac2268ccc811316ec6d28e4b083201042ba83eb1052229441787a50f76209442e88311a6639646938d430a56112c6d38dbb1c9e13ac25d84bf0a9a19fc21b84310112394c23a8e69027e06fc070864d0e1e17fa6ddcd331cb2369472580410b7610642ba83eb104a20c442e882f0f4a369c6dd8e529b4f112c6938da9039237bc6d38e4e9bdf13acb2686c49b4f3454ae18e389b4b34cc72c81390a8a080410484d51cda397c2b986771ca6351c6d481dd0392369423284711c9e39a4385c5db0e15369672f8e6d0ea61d2c29b84ab0cd639a4393845f0e222d2a699c5bb0992392c2ba84190992392c29a83e127c238fc69384cb1cda0c04a1a4d278a6a047408d8e590e1a38fa67bc8bf27da234a5a7c24f05420e2a5a6c3131c8522662eb85db19ba393a2ddc5bb04d222623e2c33906d516ee5a78f2902262d3c7948e4d00c216ec2ad85350a6e12cc2568649089619ac03f8f3b002600bc02384491dfa07047924707807a58922ddc7070f8a16ea383cd271c9a018410787590586065c1a482548b2b010c2c9c10d00fd15162da85930b3616642a282691132349c3838121169a16ec17f8594969b164c2cd859904d222643e2cb4d1a4e3892383c59b0b3209a444c85450b26393417e83090b7637bc3e245bd86720b9c00e8e988b7714dc6d345458b32166c2da8cf70b761c1c0cb88990a8a135c0904545806216642cd85bb0e0e13246d2859b0b32164c6998ed50b7a3dec2a28f191c87072c38a8bb48b7b16ec26a87068b7716f42cc859b0a8a14dc72185bb082e517471f8c4b1b4a0474a1a45bb8b7a00fc2a28cf70b32166c2dd8f7b1c860fac41287f30a96164c7268e8328ba3a4c344831905ce007412a4e8386560ce4749811b05a5390e2cc859b19ee107c0cb88988b7716f401f85450a9616ea2dec5990b3615142a585b5024213640208f7b0b7716f42dd945e9c4b39346f7c0611d311fd63fa82d29bc700f40a14da79d26105c71f4da58a6e396420b8f2c9a8316d43694d338a6e103a67bc59b0b322d3613387c4913314dc6ba84171ab11f1629b8eb5082e390a279c28d0242015c27984d71b811b4e26c81208cf70ce417245978b1a012cae5412180ae3694090828d1c61048602b8da50cf6084c02b8da50b2e04847058d471c35165e5a685971c6a1b4c1098f9b0aee0f5c3e2882d1c3622647058041089e0fa244cc0571a8e36922cbc21311322d342cb4cdd8a6a14dc0498448969b176c2ee8e151a2a37da44cc1211d05165e10980571b4a14d42cb8e1f07c24f842678dfb1c1619ec2bb8e2508b20f94412934b1f360f4c3e4882f0faa15dc1438e2d1bee0b24a02459780ae369410985971d0521be29a853708da4f6a2cbc5970cf738546dd8e1a8b2f01041ec85771f363504295844f07d220944178829269620c43e487d5114a19fc33d86831bf6165c6fb808b280a234c21a84370472180c9bf839703460de4319864d2af1165e133825d04d238046f985971aa91e6608884b08da714d433b86791c3e1c346fd46d184424cd234fc5712be517867cf8f8f0e2e3bda271c4e316d9177e388869e8b2b13647bd453987a6369c9bd88e88913) (q (ReplayFast.packedGroup 6 0x1ddc1e44c4d8d7a3132b74c7770ca9521ea438652a18f106c86356e78eea057ab72c22329831de4a6046518eee1944b71d49729615b860fd820b022d5b7eb6f8393073e2c62b6fcc8107222da2b6ec0c508f9074e374819f03a61c7ab0ad61505d5321e17583269013544c4049492963b321c1c9839f1639321e5b78391190d5b6e2c584f2adb3114492056858ee253546a1549f94ce2ad204fc2030416027c99845ef8ebe1d742f782852d0a025410a52a98442527a85dc51d158523ae85d92e911d6117c22d92a8adaf0e5c62e549f814e1464a4f5627ac4e1b72b6ad6272a595b4e55a83a1150956263a887492b115b460b081e2a73f1d9c9cf4a6794ce29a41cc8a9e8f2f1e5ca4956cf872a0e5c59856b18ee65ac25d7c0d901ae2eba3fec7ed0ff95b3602180ce94cf0e4c1cf8a66ad971a6c3b3821f06ba569cb139568ad930c3c8a9565b86ba596ab63c50d165147b688482fd23d95b161118542ad8718742b656c18ee21af468756bf86165af695992cd0836418ab5dc153284159ae0a983288e0b225c38286d6abcb0b5cb35838880b30164af2527b8ed649eab5cc2212a8154663b99518ad6f5adc1ce839f14c55ade53c839b152d5ad639d8cf2aa6b086c1cd9534ad67005c01280ce9c6f004471b54ed8ea21d24a7656b18ece3302b57c39518cd5ab61ca8c5a97e3146c5f856158ebe1d74096961485030a0404f56aba4be42a422e922ead0b0264b425517aa2e108ab54c2c518895a9e3b983c4ad4b2cac631839919815a8e2878c9aad3f5a7c5a596a187262c5ab4fd4f9072231eab4ec2f724255a6e8fb82ff25115a663a8874916b15a5e1c98b14ad2b114489a56938d120b9ab48c0eb09352f765ee8bef18ca0e54596568f8ee21dcc65e568d8a1e32e2a9ac7732a695a2e073806ead1317f465056878742331ab42c5ef05095a0e2d4840ead033314596839918c959fe598850f19752c7e1c7839b073a2c7ab3ec7510e921cb2626c6bf189959ee28e851519fd59e63568e2ca96f086c1cd965b296e073ab3bc39b073a2dbab3ac21b0736548cb2d567395ba0e7c5c04bddace62c041c88bdcace70e6c1c78b1aace317b42225515a0da3546967841b2571215e1fc848f10ae214c43588891aa25452b37c08f011a0852b36c067082558c635e83f92c62139ab1cd4872c711f0e0b687c2acd7080c1a4541f83f2507a3cbc7972b3d59a60b1834c9807145c2868c028f87143c0d087c2accf52ec36e4347869e0d1ab32d6271045598e11e957eacbf0fe4b2f8542acc316842e7565f90b2540ab2ec23d1fc9596e10d839b07890b6e1b282daabe30d74af856598aba158c323473b8ece087439d5657898210ec28052c385ae0e2294cc22f04660d1a39dc3a10a361a6c39d853e984b4eac1cc819f1849393e3208e4ea16f0b7c1c44735a4fe42dc937450589821412370c16d2a290b6e16d94fa8dbb1b8439a86dca087410c961841f253159463b59650acab0d640585653843a29a2b28c5170a751cee446888b119222b436d873b21bd36966d2853c90ab4fa442a93eaa65f038c0b6932ea9df1b9c0d0871d03a753bc0e94bf197e2567a997c3f90d924cbab27d24f246e1064914564d873a52fab25c5c9084955ae3b885429f2b008c00e80f69ef73dec7ca841d2ad559260b684e49b4b4f3c6d255cfa1a61b5486b480187621b24400957ea65f4cbc24754f98a360e7ca7c464f8ede170c32795cf2921534e3b794d29f373e6c959564784060d32b21c3f90d7a139ab1ec7750a8558e63ba853aac6307cc247562f80824e12965d2cb20c158963598590ac2b04c410a55f38e2e1c4c92e55f1873653e26ebc5590aae375aaf2c59d0815577e22783ecabbb135c2649159023a4c02ae7c81511714b4e83992bd08364b4aae5c03300823fc2ad6d5cf0f9d4b2e958841b25954d769ae957eab1b48a480c841b246d47768eb91dd08363fdaabec7f9066d55e697590e308a24af2ab6c21b073e236a439c873103155aeb258fd305fa4042aadc3151c7115063b58540aaa701a412a5545a4be408420f9230aa831dc4687406d80da094aa9ac3c52a67589c36f553197de52fc60f504da09a41d420c9040aa5b1d9c34d86daaa374dec1f65517aa2e150aa8cc2231a1d54561fc84e6a97f088ca5f550582520b9a94fc41d083e4a7aa7cd455275e208aa5fc779297e208aa6ec12f098d343e687854281631afc36f40ad8162000c05654d5a882150a6c1cd830dbd534e32786df2977232445950b1911e22d432750afa162113c85750b788a242daa51c063082551be33c811b05a9388608d82d2824f08bc0934b9b8d062e6a2f5c0391c410be617c85eaa6ff15ec9bf5057843e415a735c0831cd5177e2bc85dea6ef0c4c9bb41c1889e0702a2fc50d2ad551763169614a8b70874abe4f37843e53e22a0c3970a813ca679b8f289e3304c478c4ec7843a3b1a721c2211c8536ee2878dba913315d444c40a3876e028a9fec0372c71304601d8c10848715ec12153ed845a554a9f5c0e32a894fa60d19504a7c3087ca9653b987664ee29dfc58307c9374e0208dd2a7570e64ac6539d84365372474c3d311d1239e1e988e690471de4411537381d64efa731c77d28dd02260448e62a69f4d3c9b989df0722254a9b9c393073e24ca9a7c9c714060e6449a4e398b06) (ReplayFast.packedGroup 6 0x105c79883d504d200e47618d151cfe020c2c08eef01f203ec7b0866f0962112c23388d91f1a20942ee8fbb26fe4d2c3c1827b117e38cc6e282c71849173ec028f8f0b023774761825b1cbe169c2e78f132ffe114446c882f0faa38cc774c3111dd1173e2c498030b9d3bbe29b805300aa3bbac02cec304b6397c2d393c5300719bc7b058018cde12cabffc537083e106c10997f11e613b0e109826704d23b0c0cb8d8caffb19dc25f57fb8b1a5752bfcc46d2fef012c06757f58452077a9d7d79b275e5baa321c3bb0c861d8abf9c22701820782bf8c5a5081d5f9e0d997e6af7f010cbdf57ef850e0feabf6c58b0c455fae0da86ff07115fa64519382afb30f7c2c597d8afcf06bc01656618c725982bcad7950ad95406061847a8df706d4a8046f78dee1bec2b657e58c724ceabf1c5810e2a0c44b8857e18afe3042befc0eb093d5f76150806c9d0b3d4cbe98e84afb7179c2f48500afb317a42b657d789923752432c86511815f5601c88b6afa714cc297808b0bc610e2bd8d7bb2f625ef2be8c4c91b095f3e26b8e22af9b18e4bb557cb808e5da29acc8a326b15f269f88ed0af8f133471757b98a6614bcbdc563f9baa13346d14e85850e3a129b5d63f26d55f1633b852f0a6212e2743c52f0a6219dcbde8e8709715ef6297852d2f795f0ebda97c19c82219abdfc09300595ef6388851eaf7714cc29785db0861100e299853108055ee60428432a8f351e4bda57b783921482bdac52f0a62047425d57b388665ec6418887caf5f04ac01657ad8b1a11c41fa57ab8bb610da54ad63d152a139abd4c7130af21802baec0e32eb953fe30694feaabb0274aae51d5a3aa476c20e8ff0af4f065c0c78f7aaf4b113471c57a38ab6154c2e85135a2b644d4226914696a733a41fc8d168d1f0fe45a9468b8d1e1a2c3b157a188b238e2bcfc6870d0a1d8ab2bc6f72cad535e10f94d6a8ff038ca3f56ef873e5bba44ec77711395b0e30896c2af3b0fdcaa6558f843e563a9b0d4bb2de14cfe99f93611d15563eac78102af371dd4ac04f0f8ee20d747878d42ab2f14dc07a95968fd317143b780d727761fa49dc57998ede5604446888f119222d436b97978e7e195aaaac6052aaa02b2bcac025088d5e4e0ee80a1048150c61a894309b8b11746e257918c5a035ca3d578f8bd21122bc6c5ad0ec55e2e99185caaf1308bc1565787843e5caab33c5c32cce5bc2bc2c5c5243d019e0338410af0718b4b785781843e0f1abbfd5bf2b855df6976930b09d64c1abbdc62d0caa1fa414f56f18ede5bc2baec6332a865d7414f55c78a660ecc31995c7053d5dd6315876f0b86195c45988b910d65dd2bbcd58f02015dde0b98198995732ac8a7577590b658c2bb9c77329e95dc62e186deaedf05540ef4bb78b8a2edabb6c68905d55dae03f805d00c6127abb4c06300fd54cea9983c8aecf1884397576586d23892b79c76f2de55d8e11683ceaec31ac4397575f8ee62272baec85b0fdd051e02b82128283051c0028140aeb716942e74a378eea28dabacc58d08e2188a655d12f083244ea62fcb2518be0e646554b6d87262db2b52d6df2d4933163ba876b19895d5e5958cc10a2a32d2695cd2b1a7214545b2575599de32441cf8b38aea7171c3294d338b0234ca9bbc57926ed5ac63b896b0ad1f1dbcb4755038c66540a16dc6cb05b5141637b850480db16c4036535587ba4d52a04c3b328115d463588328988f311cba88ca0988f0d541b08c46aea30d6461956f9adf258f2621cc4306b20d846184c4398860d5464a574f8b8a1724ba6cceb19ca143c59d518ba49e09748c5574ba4a2428c22e9228ae9309648db574784ba464a6a2c45b214534066a28d00ae8b463412e9258ae8709b43ec881a98ef327c63b8391168d5d060bf8214ae7f0184b8a573d8a3e5cee43f8828a19311348645739a52e09748d15737a32a09749365735a1da09748995733a34a097495752c5a5e24b1420e905aae531714a69543da87209a4b87943d2e46071c12d90f298ab5ca41aa836118a95c96b92973184d2096c8df45ab8b560942616cb0d072230b2b97c5e30fce234aa44c77529121952b93d7272dd55cb63a887490e5542c63ba90b10a7d41ce8dc825b20c13f9e7f391c504b641ca7f3c26904ba3f9a24ac5a9092a191ab95d72729615ca665f8359186d3eae7d584191f694b5620f841b25a95c9ea4b96e8abdb022caf65459a8b25822b92cfe304ba41b2b91c25b21295c86132825b23253e8e7d1825d1f695c7e9989448aabf38cc2c180412abd50d62bf9434aa1738cca8593beae3b22843f1571b86520ce41934fe58aee4c327ecd7191fb2099c12c8fe49fb33f6480f571984ca09a412d918eae2f15dc2be858325795c562d582529fb309747ec57138cf21a927eacffd04ba3f52b88c6770d495c3eb87903104ba3f6ab87c25b04d2467ab86c36119115bde1c896f6ae175c34132970aae1b462c12d9018933f5c144cf570b84b23f7ab84d2292032107c92757078b92171c685516f84d2096c8b7570584d2096c8db5703a0564a1420f9268ae0312949f356ff807a3f0ab7ec03d1c755bee819826925291abe3578590adf31dd456648058eee2014a5956f7833e558ab7ac15b2859589e3b9962707915bceb1e85c315995bc62e18656addf06842878da6addb16040e48d32add7))))) (q (q (q (ReplayFast.packedGroup 6 0x2224448889b2b4a607a968d82712c60f741ef86250c5a18cc4fe981513d54aee2529690a1631c0c858856507ba0f7c96886390cd61262858c3dd25764b44858937313f94b464fc821d0ed6279c28e982712c60f7c1f089eb0a7e22244458853279a22b49f5954313e61bec4e48b1308ae60aa95dc9e70372009c1ed801907be615a858c9f9043a279c28e982712c60f6c1ee862d0bfa42c44f192d108324aeac2bc0cf11d5609e1589826b0ab0f6c1ef80c30901614e1ed83df090223ac4f35851a3fe441ac27c7ad111e14fac26c2212911612e116984986ce0f3a4e6c3df07c2273437d8a0aae4709a4b9158478bf21952c22c1f9278d610e47c93b5122d6106c208a530eea296ac20c76f0ee2293ac1fcfe72e4a1c5cb87583d84520f3ac1dd31b055960e622792d8b04f0abcc1353d1aea601dc9e858378f5e040ac1ad5130a8253f2c19c6bd13dd609e1599826b063058426e582fa76a27cac16d6f3140160ae1cc959eb053608c4f958279212609c03b89e2b04f27f4c0e89eb01b227e4c12c22102061eb4447979ab0470f7c1f09636b043029c368581d8c8a6072c0fc9c90dce1bec4f9581d87ba0f7c07a84a0b0370f741ef86390941606631c8498a76b06ac9da5817a57240ec94ec41d2539517e111839328bd60562518498aa13559ca8487e08e6303d43985813844a2a32c08cc51272e04c49ab580f844a5542c06c44b1c712f861cf8af2963f2bcc58f8be0b017494c1819288b0130c448835807b00a0d2a21ac547086960162d68e64b0070d9ca2140b18d7e02c2140c1b105015ffe3ba85c32a2d5ebe1c9959ead031724a8b4f5188ba11447a84f4581361122209c4650825179e22d84511e8917962f285e70ec5321630f86130ad92db6941926908b642ca3cbc76b0a361e5a58dd68116da2c6c1cf8c8496db0e445b6560f8aa6583a634c3a118d11ca63be8728af2f3b3c8695789810a02aab15c36f2c5609eabb8d5ed2682234a253c0eb0c72129c99d56d984fa0ab2a4cc0d929322164bcd564184ca40aab0ec519291158661ac8bc6aac358f4446883d2ac155ae110956aaaa705ccaa955e7845a5ddaad7d5e72b5d583600d801300fd5806248920aabb712b415e84aaab7f124420b45cb8aba15542e54df98cde174a209cdf909220fd400880132bd6104aabec3150bd547fe17f8311062a43f2883d10705fa0c3c8ff5107a2520bdc8835525a95e03faa61c6bd2ee152ce1c894b28fbf181c3ef94049627067c1cc81d495e72bcc58f96cf1625521e04281cd08aa02ba9fec0f905814dfe2c286630c454cbe34682ea8987155431141af835e130c28150b7823a1c1c18785492c813eee02297ae81ff03fc0f581048e331dbc40d881d119222d4bcb86de8d331a642fd87189f1f1db40d085152ac53e3629f952509ed0dee1c894b3033e0dea3e1c7710f853d8612f82630dbd3d2637c90b69e63521ca364f2183564f0478dc28d03c13c561b0946a9e2708f406b862d11c23c26a8481029dff18b4566c775159a5e6a774cee921ad3be64f389e500593bbe2e2826c9dd34acc22e92fe9d9f4abc22e92fa9d871d5cb9f834a9d5b17a42234e8f8e9e0e22739d0a32db248a2703c231051d36f623d978f090536362c18577245d35ae01c82392b7e02a25b8c5610ab217322b2c5650aae188a583c55108290c6e118978885a352340ed42759d9e2dc41768d49076e0eec13a8e732bea0a241438eff1e3636f42ed84570afa51a4b0e803929861f4c38187130f463c8473f80af1c0e06e41cc831d06362c1c6c68eac84eb352413a836f1d1e0b4479095fb1e290b4613a836f1d1e19d401c83b9076e575c7848b711a9222dc3e987b927fa381c18b8f1484eb2dc41db83b904ea3a3caeb86751e1200e416883172bf63b0c7038f210fa61ee49fe42d19e2a352213acd491e2a09d45b883bb076a0b444518ec3007200cc6de82411ad60a34086831d1e360b0479085dd0c925ea2761cb7105da08e42be96191e36371633285d285a32dc417687f31b8a151c2a68239000a0b5213acb7105da35243e6934b0fe609647568dc50a9a0b54168800d047a09d26e2c7f326962dc417690c304f60904006831d1b8a0b525b8cd49076e0ee41dd8ee91d863b3c17b8b709d873ba47618dbd007258347774ec3850e3b0a777cee9076e0eec767836f1ce657d414482871dfe3c6c6de85db08ae15f4a34961d29861f4c1cc95da9dd30edc1dc8e8f2c02575ca318f092806381a761cef91d9d39fe01b81c7015d397e1cc8c5c9bbb0edc1dc831705c5371633c8f209b1b0cb47474d0f82e60ee43b19387069a0d941c08f18984b18cc99740b18ee217241ac823d0162343c46381e92af91e662ee86068b9f14dcbf840fb81f6173c7898d471ec1173e07d85830b9e3634bff87990c923b0c61288d9105222943328f8d27060a1c73f4c258a6a14dc22593db1ec23d24331844f1f191e6607d8537184a112c3cc8f60984b173c6c697ff0b0623644178ec304b61f5472f8e330b4e4f147748f8e8b9f3b0c07d85371ec2043cc0040fb9d863d84337853701f636347a78f6081f73774c028f8f0b9e3d2476180fb1e2630942328f60984b162429a85370886305e00983f481f7345473f80830b0200e4bff80fb058e112c22e86a31f190b1e60b88d881f75ffc29b825b1cbe) (ReplayFast.packedGroup 6 0x14b42ab855f03da17242e886d3069e0d841ac9827091e515cbb287470efe4e1c2b289bd12ba26c44da93bb0c5a1af437395748da706e40ad82ed0dc2123c369836504465464b6086bf13611b4e11183e124ae444c08e81412a325b043d986b90da51b8601083db00320f741b4964f245e48ec20d9375203d07b69da876b0a5a20fc37081ed0446609c24797650efe28245058967142a1af4373862d305d20fe1a7836106b2609c24794572eca1d1c9c389ac8dc328249da876b0d7a282c286853f111a225446488210dbe171450a82bb1e2a123a015c2b70dc224ec4a8985712861dac0ad85c9129a123c41f88b31192566436f869506b224c4c2e802a929b172411183612d8120fec13848f12524eec15d894c8dc30adc3b5821d0a3614fc4468889111e1fec46493d5116a1b841cf9827091e515c1168369278e1d1c3bf9387304e1c1441f896712d625d44ae8359298520fe41f8a1526d226b241fc5c9277659544de4705942e4db4a408a5a8dc30adc37083db02b60f8426e402b8ad200acc13848f28ae08b41b493c706461d1c9c382ea8dc3146c3b5821d0a7e223446483df07c21a54a0e86e30dd21b9c28089cd14722924327c5c92b310afe1b094f8856f1b8451e8a5702b6283c298894914a6617c3b3982d0aae157c2e885c9056e293cc0a82bf123626e403889f3145e5244327883b107e233438249f387ba0f7c0899690937308acc0a85c930be1d9c1ed83dd206e4d4c4dc816d06b2530ca6988cf0bfa21b45119643094a28ba15fd81504325fa4a3d42b7941e17244a4802700320f7415f82b7123601dc82483f9145e550ca8080cf1f690ade1ef822b094e4d4c51789b9184a0adc4b842bf941e1724010801907ba0f7c0cb807f094e28bc1fc923b06c20afc24746e194a6056c1ed83e1276a137434a8a3d141e172452b8767148e14bc3738d93149e08949a689d730be1b5c467886d102a27cc5119501145e1b844dc935300e252424f9c8cf1082291c4f993e9145e606c10298129b27617cc1698150b86364ac30c77f1c49617e35e8a3c92c7248451880d712c5410e1ed83dd07be410a95dc3dd07be4aeaa80c4a32a015fa606c80d72fd161761b182d7064551461cc9450b0b70ae449058599e2a609ac2bc6bd128561560d497f4b09303340f15663891e08b4c1389792cc661244e0566386a6598ac29c3db07ba04440869036b09b0ae42475843873e3e3a58fc683163d60ce1ee83df095612d407584a0b05f17149a8582d875a0eccc138970b05309bc147581f948e1bec4eb58158c5618b4bf4ca2f303a25c2b28c15b06d20c7aac1c23d21e555de188955eaa870f74a8093730946246c0538a22a94f029c721536db04e25e299bc6e70eda1c72968c0850bc609ea77cc3ad0766609c4ac4e9b856e01fa5f0c2090ec50b3e0208583089a0b3c74d4b1f824a0b561b782d5266e5012502c1a907092806469844f26965fa24fec3031c6510e61818e38801f003c427843893f315f42ed9577047127ce52b8511148d27be15d848e93d72f8458f49e7914a090a4f1d36d0a0127262ed844f0c05261e316862b1462258ec0e8978926f15ec301937b11b1242628d850d308515961d883b312b9123ec13802b0042009c00c8963121227e44f1848f130e24dc10e85651df24b4425284a913d627f43ba965f13dd15964fc8987126e0874c1389630a3214f444488530aca27cc9f589eb07ba242407583df094218949b989fd13f2261c49b821d305a278a2b2c565304628124c3d82712c60ecc1ee8909294e27ac9b989fd0c5a27e43ba83df0aca2814a6d89f3091e12944f3850b0a762224296898713921bb45008896a94f2424a5389871391529ec13896307be159450294db13e627e4484802b0042009c00c8da51df21884c2a4da58a1621524c3c1a92fe5123e4fc89090aca28141ee83df2d2227ac24789e7130e24dca6d958313e5261e24789e713f20f7448483df2d2227acc1389630aca281410e85190a7a222442993eb3051123e4fc89e307ba24241ef969113d6609c4b180e30c6615945029823130e27cc49b850f043a14f44448853091e0fe44f74987b046009c1ed80c31b792426c1382c10aca281401080190056009ca538ef90c2e1dec484982330a627cc05089f90442033449b81a10a1e3694396872f0dea1ac44e48395130d529ea538565140a608cc2989f30cd659444fc54a788961594502877b004e006406786190e5a1bd44e489f90aca28141ef94db13e6609c4b1850b10aa6052858c221020115962b289f9216224dc286982e8acb15942fc89f90ed6609c4b198530142529ca278908a94f42c406089368acb609c4b183b32a8627e42b292d1216224dc9da89f30a1a529c500d8331401529e3b5852d1136224429d456593ce15944fe90b1126e609c4b193b513e6529c444885327d660564f5981b040a07f4bb7565187be5404ac189eaaa030f741ef9818a94f59444fc544f81ae056611081590a7d159632489f9216224dc38193b513e61434c0a9501289e15940889852a89f42c449b89f9276a27cc28682270ed6550c06194a72da227244c3853b072e513aa80c3db07be4bdca808564b02b609c4b1862d309a2422858d0b113f1550e1ef83e10dd2607a858d0b125a228043b39833304e258c1d983df07c214b410e851b0a7e)) (q (ReplayFast.packedGroup 6 0x294c50b87792d8a223c3d68021124202c403b82b310f225e2058c019004224840158a53142e1de4b62888f116a1eb41118a3f0e06296c933898729325ba432b89630b7e040c0808df500e2107482140218032294c3bc8a172d8a223c45a86d3057a296a00cc021003200ac05883db122655ac44a88211e2a612c24743db804261341e8c3612ebd02c600c8021141226c435f85c901620d644b59519304d009e2e483592d71008651e8019805600843bd801907a2186437089990576123c1ed80a1004e0e3c39686f513ad0f6e1ed83df090223ac511402792365fa4bb9848e80430064507802100560064527981530820f44c1686bd0a62170c25a84b3303a1b844b8899927764d4445986e31192530c1ae8bad091d00860158019149e6054c20982d3046291c35e853107be0f8450792670b864b6c97884f126a100663b883d10056608c1ed83df0916245c00c86210dc2120447f80a1019a23e410e81a10a1e164c9bc855706265a1200cc3d1091600acc1189170ee2009c1ed801907be243c285853b111a23241ee802125d2085c11180cf091e24943be93c70d2a0d3c6a1448b89521dc4ac0888d119208841e8802b00420f7601586e109161dc41e883db07ba0f8430c9267096a40dc0cb818d2ec6593c26e848f0d2a0d74acc85c31339008637083db07be0084475898d0c9e0d741a7855e804300840138019019e0554327834f00fe50a2254c02b07b60f7c3108481014200ac24586210951193eb4285658d2a1cba254c7712b02223c3d6888d119221ac11084a88abf5d8c24744a98d7a1cbc08080ff0d2a07ccacc841d09cd122e1e8802b30460f6c1ef890b14160884245862109020284066893b0e5e1a5435896850aae2622245ca07121655ac44a882130b2608c505850b2ad6223c3d682210ee2259c245848f27c20674053835d127615944c4448b857654a450a43d187a2283c1e8802b09160f6c1f0984d095219544cc44a986ba1af44a485c92a69122e1e88a0f0abe1cea1e8c02b0ee21b8437d984d2d8a223446483d1091624b449286950c9d122e3b896c5112a2084111835d07910f463b896c5112a2084c1183d12cb626521e8c7712d8a2224429888d10d6143caf8870512b260744c79631091618ac214899d131a12a41e8470584461dc41ee87c70e0a263c9b996f313391cee0aa985303c51bee37098231312282c37d893b0a1e57c4c2646fb8dc226241ed83e102aa137434a984d0dcb088c787448b9112214c446886b09151b861ed83e10cab1ac430bc15b09b9122eb2183f903e6122a2dbc7711d8d15a642e88bd2e2115961ed83e10d6260c22abc7711d8e222c9e6821d0a1e06842c9830503a1142695480a7060a4de2253c77b179d0f461ed83df0c2e11e2015c02b07a2269452f85690aae1ad41af8a4307b60f8452b8a1b0b921b84253895487a3159439d8291107e0f4435b8509147e1b244e086e51492143432a848f073a512a284c6b70d7a1afc4d88509112a20842db848f0cab0d9ca2b93868b6f0e741ae882287a3159439d883f07a224c446788910a131dacb62853b2ad6123c15c890887a3159439d883f0ed628fc50b83d10c66038c42b43d18aca00ac39d883f142e1b9452485690aae1ad4494888f116a1eb44a1876b0a5a0f4451886551242258c11085b714b65404c0d8a29040a07f428486fb13ba088408093a5014250444a846fb8a2e0884438839729ca4f2c22b81008dcb0f7c1f086fb276a27742a089508a130f7c1f086e30dce142452445b7a7aa0ecc31693f7277656a444b95a5020257042ee85bf0b6e1b943f3465587ba0f7cb4892bb26e628a4c198a5b0bfa189432a49438056159439d883f0ad2155c35a8889118e24c4494c3db07c2544c2538950907f0ecc5298a3d30be1d9c2988929107e231c498c35f2a5924a652983dd302a18cc5278a2f26e6246cb6589ee907f0f7c1f088972b4a1b9cc0f473b8aca15a42ab802b0d6a0f6c1f0883f1262250cc1389710e76129c49449438d361d9c1ce8943303a25ac4b896652ad1250eb26985f147a283c517952d119e234443688212c8607a4ad3493192f2294cb269826907f0d7c4bc835b304d15962b4855700561ad40a48ef90ece159441f8991133214c44988959303a609c4c782230a86222444b862b05662672498c9910a6226244cc883f0aca1d9c77c83dd07be2494496851b043a1c1429f898f1112225c312862d0f8e12844ce88ff01a254049d2898c924b0f6c1f084a6907f0f7c1f086e90dce260c37d89948f8f0f743168633133a4dcc4c745658d7a26422afc5570abe1742253c15509b90ade3e3939c83db0b5c18f402b8056286c0158a5f14861af415b877102b6155c2af85c90ba215944aa821d0dc20d3c1b08359304e123c4e2897d045a05ccaf381ed094e28cc382c6332cbd1b8610e96c08acb172452186bd0ee2159437086df091e35044684565869e0d841ac9827091e2714a2b97650e8e4e1a0f6c5c900420064492807f2d724d4c1ac89c480570adc0f6802a894f0f741ef981d094e4aecb488ec3306507b69da815b03da28fc524850d142e1dac2b2848f28aa22244478853116a1b4c52d819d044a008400c83dd069e0d544e0977700fe4dcc51883f92a063a6c4bc46d38b8e261c32b4565877a5d943bf87052c72296a0f6d3b50ed6) (q (ReplayFast.packedGroup 6 0x259e11782bb149a0c6c5288b710b8a467a18dc105046608bc11e9803136d0416082897906360abc4fa435186aa510c4db431b863604141a88979145a0ac448c821f056629343bb94b1103e20743d78988863725e44b3810506a20c6c4ea897713ea0e4c1c88a55128e0ac44b9897c92f304141588978931322d4a644979820a0d444bb897912ce04141a882230ef2150c44a8821096619244c4946a92f324144f489ff0ee255ac44788b5291625e24c8c5c50cad263e117970e931b08ccb284989846608bc1a7835528860acc4dd497d856612c24bdc35512fd25e615989fa92ef0abc08249758b6a195a4b9c22f04625624066983a92cf0414159896692e31adc1a643f38eda567c1f989d5071a29124b7c19f255125b6117907292cf259c5b8896992d208bc8c5822f2e9125a611785b504ce462a4b3cb71045e065c4cf4965846608bc8bd825d241d258e06c958e92c3251c1c889d492bf0d3ca21495d920a240c1c888f692b7464412e925e92af087cb75495186c217142c9431b846608c41c28387040a1d4418d494d80ee24b24a4d7231f45250e845825b1f4924c600f801700fd249e03b905e86a303d4322831a856f18acb74410592de041449382b712a22584118877906a225ec49d877b0c32257c14780a12dee143c39686f312d90d464a889610ef20414493821b046608c41cf851b06a2257c1c6838712da1b8c7c7951d014217e4703435192a22584082892704360d4405096f6820b25bc08282b711f625a428b850b12f6551c4b648fb819a186c703410592ca257c15b895112c20af447d821f12de0d44050895112c2087c3bc853f111e1eb415b822f033a04141a780712e32237e337970a86a30adc4a889611c0e17e430c897b07261ba4a8e42b784660adc1a8893b12be237c4938931128625244b18956929325444b0838f04664a4c17f91f8926308cc498494392de0adc1a888df124e5d9c4b4897312a22584111850b12da06acbf993af11f5237e1a8893b12be25444b0839106a20adc4a889610e5e18844b4898712dd0d4615b895112c225ec46f89270436250c4ab8351103e205c3df8803129a25b41c6895f2756256c4a4896e92b704e4180895c929b25444b0821b06a22064456839f0a2a1b9c86f8976928725ec46f8927056e08cc4a68321128625ba4a6c2b704660d3c19248df856e08cc46f8931869e25c44a8835b12c1237e4bd897311be255c4a8896112ca257c1c98d4f12ea25944af86e912a225841c98777103222b44a6871a91bf259c15bc95112c224c44bd82b7073e0e4c493896512bd0ade4b9893112b625ec34a895112c21ddc15b892712ca257c4ba86e90e36237c4108d4f11b708cc1a7816182c20c7a15bc93112f61a544a88961056e25b44be88da856f25444b08973126225ec34a8777071a257c3748979056d25f646f8821273925e628d896e92b715ac2ac86b491b7145499b435192a225841ce8233045e236c1a783512886256a4b2c23304622812498c979124e25cc4a88961046608c4a23895f12fa24c4a59828f103a17e445a975312c9261e28c944a92f325e44be49838c420334703497d92a20b024bcc979045e158411880c1051e18844b4943f09b62db408993c52e1d25e64a88961046608c4a23895f071e1ac44ab4975846217e42fe828f019a25a24b5c2330ab215848fd91fd0cca17324a8c233045e2544c01895a92a325444bb896b06b20aec4b98b712f0925461b4895712a20aec4b9495192a2257c4bb82c512d608cc32485c516e247ea4b5c95112be08cc4b5897512ae0e5449382bb12e60d9c4bb8b7112b61714162830f02aa44124bac36912d725444af823312ea255c190831f0d6225ec1cc896a92eb25444af8395072e249cc1e897a92e30c844ab496b82c2249a4b3c23312c7058419349598de62eb2192c15b06492546119823112a20e140fc83870e8a0da49e34951846608c4502856b0ab2255ca238385070e25ec0fc8745278e25444ac86b512bb08cc883495992f625444938957074215ac2ac822f03161ad44aad1a304b640d24a8c957129b1a6c4bb438d836a0e324a4c39f0a360874a2896ef1b4e257c4b6819b0719250e4a18895043a4e7c4bb4943904255b41b48960927708cc118944692631ddc05080c5056225a44b7892712be1464b7b463f8c7e0ab2496c7732b1d24862e2892092531d3c3a398450711249632296709243088c48dc62b0b25245e04994f6922733bc59c851519c5243e091890bb00a4e1a484c03f023a30541f548ff97f206745f148f9808e01fa42bc7792b1d20fe1ce8b4a9047010c14747e7920601dc4e547c791ee01dc49c473b9266275428789d28e0b248c03b8a188df724ac4cb850f13251b861cc8bf28db742cc94181c9223d1b4e10e821b04322aba1c6c23304621bfc1c6465584360864482464f8a361c7a2dfc1c7216d164e3bb8b788abf157c812841d24d9157e20d84192061155e2e38efe8a77107491244f1a152106485044a98f5a20741e0448fa02e106480f448b8836107c91d41fb83f64f1a1f0c4a109650f7e20f91de87bb1afc1ab86da87b70a1caa740b19d0649fc937844d252100ae1ab946a804340ec823841920d9006600c8021091e616c00c8021304e25e406b802b14a608842478e630292285c51f966300ee60dc3ff40218032) (ReplayFast.packedGroup 6 0x284060944f12090d461fe81d506a2277c4a98a55295a205c439887581421f92439c7790a5a04141d98233045e08c438f9321211a426484d823d052a0ddc4e18971112d1c7e3bc810501823cdc491435187fa07543b68351103222b438f8873014221d406680c111ae1f8e08287e313a91e56117879491af143428b8a1f10f706ac43bc2252edd21d605081051266251c28b893d018a37f447b487387fa1db41a88819115a1c7c0828231051e17e43f289470446145c49e861b1067252c31686510b8e24e23fbc35b02a625ea3f2c15503c50d46119822f078652b41a783508e3f1db41fe81d5020a08c43f2871f0bf20a3c050944b13aa251c06087e28fcb1ba4a2589d489eb565416043fd83aa259c0dc934f09ea0ff40cf89c729ce27521fec96703aa06e49a784f507fa207c46e939d13ea1a0c3b5821d0a3652721fec96703aa06e49a784f50f7e0ff4401881711ae4e74341c231138e27d4374876b28b6265432743fd9122259c0ea81b9269e13d41fe951313e90ff63df823304624e7440c88ad0d06275428d945b1b4e028409c828f0bf20ff434a832723fe2602341d39d103222b49d59493020a1ba43b687bf046213dc28d851d14421a0c38d85f9051e028406287e39bfa2462341c4f70a36147451087110d06265c34d8a508d071a5410d8105046608c41938139039e0284147861b0d06293414a86510b8a2942341c44b045e465c17f846b1c724652317c105052208c4b19828e89f3199414744f7a73a2064456876d033e08c4bd789952ac513d64b381d5071b06e49a789671406086ca608a5483ab259c082823304620e341c3838512e61b8c0cd81a909ea280c4e18a4b12a60d5411e81d509f218bc27b44f990ea1fecabf8a4083ab041427a8973138608f44b38a0306aa08cc11883850352254c1c68a4b03360db427c828f014207541cd862f0d0608cc118838503520db4117916d0afa04141488025045e005ca0285e326961f3445186010fbe08e4324844b00660b046ec810d1fbd18be2878a5483ab086c11782310782458c8d0881f280a15f43df934b26b2075227cc36d09ea25cc4e1823304620e140d48953084e041411e8967045e0a3427c9163211a5014a07862e89f313d44b989c3046608c41c281a912a60a34082823d045e13e484381cd22d913e627a8967140608cc11883850352254c1cd89a306da25cc4e1828d084e041411e8355045e50142f1808b0fca1e8c27c862f2112422c84b82f9063a41e2317c5590ace00e44c9862314560af4053892289f30db4a02934b0f9a1f8c3fb84f512e6270c1468105047a08cc11788b7106600e484444f5846608c41c281a9033625cc4b381051282263c11e84f5126a0d5427c862f051a08cc11883850352259c49a839d12560e3443989450ad600a4117871709d6131c8de4873846608bc118917d22da463434185dd01161c4c17c91c3063a43c2317c38d0c5e251227cc967046608c41c281a9128225cc4c784f5126a0d54082838d128a08f40cd83870dc60db414784f9084e18be4a3850d112621cca6644f9926a0e744958233045e08c427c9089210e423c4d6908b0bc6022c3f1934b05f21fdc3e69079063a425c41988b689f324d41ce8105128a08cc117823110ee00e44d8916722f2020c86185470c5e2e6c6b584f911c21fc443d49b1845e08c4a02916d128a15ac014822f046213ac263916a90ef25143f2934b0f461f342ac8567045e00e474f89930c4624f43328511237d1f0601d95c289eb04144b3823304620e140d4894112e6263c11e838d073e27c428a84f50f8221da4d6c22f0462421ca02908e93270414148822f0462112c30d82c101f257f4055808522cd21de00c8231073e0e344f88515074204141198385035225cc4c7823d06da15ac2ac8567045e15848b69093285e020c01c89930f9a1f4c9a587a325a2430c9d691b10c5e21dcbca87ed089623840554993845e424c01c8e33116e469c26d91c28f830a34341c22f238113d61c68967073e27c428a83a1046217e4147868309ea195415e80c513f617f44f24683845e08c48b644f58bba08c42fc828f014208cc117857d22fa0e344b389f1046608c41c2819b070e1b8c1b6868309ea21ec3e081d1007a56ea341c6832b922e6a4c7c9a9073e24ba4a0c967020a263c11e8940931f08cc118838503520e1c3718973071a26a44d9892f043614547c789952a3925064b3823304620e140d4898f126a1db41aa83c310361fecabf8940931f08bc8ce838d0a36145452249678572259a4b9c233045e08c41c383850e9e591a4b3c10512ce0aec4b9892314ba08844c6c77512eb54a4bcd497393260aec4b985590ac217341198231131e26344cd839707422764502894a92e7264c4b38975135a263c4c68972935b0aec5b8499d819a26724bac1050c5a1dac11780d7044254a4a899585133202849ef81010bf21ebcc1f88b912e9266608280d704620a3c2fc9409133226744d2c979125d26761149520933325e44d949958bf2347a4c9c2bb131a25e45b885590ad61ad44c98989931223f24c9c233045e4c540c5980923fe5ce24c4c105133625f60a487e912fd25e6119822f300525de117823104b6458a4b9c233046223f41cb83a11206281447b496794aa259c4b9898d132d25ce1198231072e0e844ea8a05128d)))) (q (q (ReplayFast.packedGroup 6 0xecc15e83fd0bf218842e68223295a206c40f88c903ee058c1a2834d069e1d1c3a7944b0e561a543178519106518be50e8d43144d1736082893513f6279410e83f287fb0af42ac822f0ac208c4147810d0b9a5c3a1a8d55706990c6e0e1823306a10a6e14d82bb053608cc11881c3288e0ff44ea8947063617061ca8e63132d0c6e11782310636458a1fec29b046608c40e19447020a0ae431789d9120618b43ba93f727aa0ff445798470b8118be0e18105046608bc1188e6312f22dc44c4862f047a0b148b0462f846226fc31789bb0b8a4742317c92f072a25fa2e0c29b057208c414796b3038608bc2b0846908e61cbc49885c1278a45ba2e0c1c30e0608cc1188fff1fd63fec7fa8fef2b960bdc71d43fd8ab208bc2b0823122d209742e691e6853704141488025045e08c400b829b126a27d410e83fd058213d44fd89e50c5a146451b94890b6a17e48b7828f1bb204347fb43fd838604141188017057a1864482828f01425acca8489e90c72128cbb589e100ee3fda14dc29b046608c40e19447020a0ff41c8894704461de42e082bd0c32257414780a12d66542449f84a3020a035c1178231020245a43d68259103a0f222e0c29b07fa0e440828291004a08bc1188017058213d44a585c10bf20a3c6ec810d0bc745a412d8ff68b83041431689470ef2088c0af43fd846208bc8b185590ac20ff412e85cd23a113d61c681c287fb0af4118801f002e25dc03f8fee87e718b4b0e429b846608c40e1944713aa08cc11881c3288e24cc14d89c7020a0a4416082330462070ca2381051206035c499821d0c320a3c05083f305320ff440f87af04b603f21fecf1513b50fce082890301ae1fbc1e0c7af0fce03f214dc2330462070ca2389c7020a0af44ec829b139e0e36310862e853718b410e851927e628dc0ce888904c20a6a1a8c6b106410ade40e88b5103e1ebc08282312dd226549f041d5a95a5e0448c41d38a6214bc51a41c387820ff41a881d512ce13d40dc934f071a0af4082862f0bf20adc4e389fb0c5a1da40e18515116253c20e1c0f9089627d428d821d0f2e074c6108e55006e070c42742b78c5e17e422582b7273a206445688171006086c3b683d7020a275452683f30dd24eaca49862d0ca2145438d86790bc639542e085b92a790ade9ce881d116a2064456876d089608c4327851b0dd2276415b88e3239d0e364b381d5071a13d61e083fd03aa259c08280c509ea280c4ef8953057a18bc52e85f914aa18b411196d113460e3cb9544f587fa0f0406281d512ce13d49a78655138e0e5cb6889848cab0e741c9893889eb0ff41e084f509ef0554a1f44f592ce0af431785f9020a24d44a5862d128e088cb9543c187fa07544b38105052208c416088fb0c364d3c14780a1078224d44a988f70eda035c10f83c7103e1ebc3e343c183aa0414148896705820ff447d82310c360a3c050934f0c92112c1a8865509ea277c491819f01ae13dc1e080fd12ee1e5472a933d0c090f064b38a0304661ea43d693cd103a073c1e08139069e0d6c18f89a289ef041427a892301ae07544b3865505220b041fe88fb0462186c14780a1269e13dc07e87a9279a36ec52a44f78e0a13d64b381d5020a0a4416083fd11f64d3c27a890509ee041448280d7138e067c32a829104620b0430d828f014203f43d493cd115a1a0a27bc07713c113d64b3865503aa041414882c107fa23ec118861b051e02849a7844b06a24e747c7881f0f5e13d448180d701fa25dc2f1808b1caa4d0413d44f5a73a205c401881f0f5e1efc7c789670caa0f5c08284f7033e4eaca49851b039e022c72a89190236212406b80fd00ea01cc3c543fd86a207544b385590ace08c43f1871f140627941fe82bd13f6188c2fe828f021a25b21fec96713ca280c082829104620b0446b934f13ea1dac27a83fd10e60a3a46bc22f2332097412d9285205619949649287089e49a238fc7e306a2075438f8967020a0a4416082310ab2159c311828f01824d3c46b8967269e28ac4e78a21127a146c27b48d7845e4a1c8cc845704b642cc086902a8e3f1f8c0ea822f057a1c7c3328931133d1f8e46b88dd03aa19ac38fc231057a0a3c05096b30fc6295438f894112551f8e05081050eda1f8c49589410a2e3cdc486492b9256512a46ec967004a08c400b8a0311ae19ac1478dd913ea1dac27a887291af259c08282910ab2159c11882c10c46044414747c78f8e03f21a8c1d506a2237446b8a550726275246bc8dd12ce4d3c082829111ae250416080c12fe606ac4b48393071e5b444d1496993be14344e9494192ce4d3c47d89410a16145c4ef8a4b071e06acc0989a2928328ac1c989ce91af237411888d7057a24ac14786650cd606741a7896892571de41118105014224ac1c989a1120524ae08289a11245235e46e8967020a0a441608967269e030446b892b13be0e7449cd6d1130124ae1c98a4b0ef2088c37694e510e2222429f48dd92ce4d3c50189c713ea0e5c3b584f5130a21ccb6848d783565fca1fec105052208bc48282c101ae0884332866b0a7e5c14a05435187fa07544b38351140624d44e389f511ae13d608282910a1a145c4f889e5035623ec27a48d792ce280c3b586e9020a0a44117823110e60a3c2fc959f11ba2104a7289f103564674bf9825d058219949474873820a) (q (ReplayFast.packedGroup 6 0x258406f80db020a058c1c889d90c5a066c4ae82b70056276a0cdc2330462070ca2380c5139e14641aa819c82c708cc11881c3288e001c06d829b12660dbc0b18105046608bc088823d22f5058e00382330462070ca23810501be252c316896101b6257415b802b129d037e06d8007053608cc11881c3288e041415d8619057a0a3c4ae80a101be25840b1893306de08f41aa88931036205c3fd93d506661cfc4704163843e041406b839111260f0440f40df857a08c40e18619051e5acc22582bb0c92036c003829b0466511c3818105004a08bc4fa8935138e0dbc1ca823d2302181445188ab10621f5471991772ff245e48be850f1ca9036e0e180db02c6037c15d86190c9e26a20b1c0db000e08cc11881c3288e27544a389b713ea0e540cd899681bf036c00382330462070ca2380df02c627644dd89fb072a266c0cdc3630635058e06d80df000e0a6c11982310386511c0828025002e18b40b189c706de066c4ae84f50ca2173451b85f90b6a0a3c6ec89648337041414893fc82c71dd41498105057225e44ba890081bf269449a40db800e0a6c11982310386511c08283b3045e258429682930ef2036c06f8933125e252c1b9862d2c7a222444a889710421adc1a3946a82bf0414316815e81bf08cc11881c3288e001c4b080db0ef20a4c082839113b218b406f815f8bf2057a06fc2330462070ca23800707220e6cbb0898081b7070c30c80db0c9e24ba06dc231038618640038233288e0e4432789a6800f08cc11881c3288e058c0cd8007134e24bc06d89a90ef2037c3bd8619051e0284b7b850f0e5a1bcc4d940df9352070c4c3838d135d036e11982310386511c4d3892f033e0a4c08282b9057624044dd87752a523b1c95489b312b226ba003c19b05260a6c11982310386511c08280071266075406d89c705720aec48189d91e2609a4a0b40db820a08f411982310386511c08294ad130e0ff440f89cf03e2035c06f80db0f7e073a0eac2330462070ca23893303360a6c082822f0e6e18b4319829513b2274415d8619057a271c14781d501425acc40f844b0f7e238c6dd91970876274a003c29b03861c0c0828233045e08c4139829722ea0b3416281e70c5a18c41978619057a0a3c8d096b30afa112c30393911156001cada432f845e2dc452c919f0b922842165ce631335079e119822f052e45d4162829b06ee0dd4082827303360a4c29683b30596167c14f832f0ee2079c15d89fe865f1fbc3f681f7065e1d0a2cfc19b0526070c08280d70b3e17e431086190caa173447b961d1239173615c85cc8cab279415c890c8b3f08bc082829b01c6070c381802504620a3c8d0857d0b3e181c45188ab10621f54af68e330472465c8ca80332ff204347ed459f84620a3c012822f002e1a0a165c233045e0a5c8ba82cb059a0a6c1bb8375020a09c4139819b0a5a0ecc0128231002e1de4a5683fd103e205c06b80df0f7e225c363859f051e468432a8683889637648cc46558afa066c149829b03861c0c9c888f1039e23ca2cfc22f038617e43108619051a19548468039130e23cc3cf43fda95a4f5c14f4297847a0412149c2230442087449a82b911ed079e3b8877514b1066e0b189b70536041411982310386511c4ea8271128e066c0f3827311ea1c0c117828d047a45d48d082cd05960b142be899705263f6c08696b31232398c22589f527220d543189056852715f4082823d04d200cc11c87cd0f9e1e0c3e488a501be015431886c70c024ee43f8859e83cf0414117823d2119066e0e181050462028414785f90c4218645108a4d014e18b448c82b929e627d20b1c29b046608c40e19447020a25e40cd89f513aa251c0f38919057a293431687772966207c410816301420a3c2fc94f282c708cc1178a3b0a62086c11881c3288e27540cf81050766294435e889f06ee45d484d8293051a058a0f3c19b12f227d44a381e7144208cc11881c3288e275414d8105045e03e405396b3211a0a3c14a8619149a0adca5941e7846628ec298821b0462070ca2389d5033e0414310828f018a246406b8163103e5e043b98a5082c7070c08283b3046608bc0b181f6833725e411982310386511c14b819b07fa079c310828f01420314a56881f0f5e1a0c49988f70346559c4a28b7f127d1a0e0cd82330462070ca23819f0342240c4e9956716fe27420f3c2330462070ca2381e7139e067c49e41e7846608c40e1944707fa1de40f881e701f25acca7a944b051e029c22f86190ca90ff64e3819f1269079e0f3829b020a08cc11783fd033e0dd449a88f722ea0af414a894b04b209742c943fd846608c40e194471266261c4e3429792f20a6c0828025045e08c400b83fd01ae0a4c14b8905057a13d434185cc852f08bc082829b07fa0a4c06b8979004a08c400b829711ee0af427a86550d0717e48cc8dd9051d0a5e082829b07fa52b440f87bf102e1de414980db01be035c0f5852d039e261c117829b020a0a4c1199175052e08c40e194470766273c50e8377112e1af451341cf845e08cc8ba81c30e0608c42258621051e468405080c50bba15f40e788ef0c0e046c01e88a50f15195611188330209194649a851913c90ff64bc81c3020a0a441fe82c106a31864327416382c60d42327c1c3046608bcaab862f82e60d321fec52d12f208cc11781c3020a) (ReplayFast.packedGroup 6 0x1c62118c25d222507de2bd882683d745bc7ea41e7a116097485441d5840e2f82014c21d0051074e10f83c8839f0d8449040278d7e009a0e1c3bd13d5066e3b794c282db1bcc393416981b2535a0b2c7792d89058e1b395e682c3024cbfc412588d65fea076c7791989037e0948ddc80570064148810501d900a63b58bf0804b1454a77401f8a62200200bc38f2d9d001e00c856b0ac215640b18567038600a43bd861927825e54003801f0051001e0b1802902c2001c0e18105004a159c118844529b60af430c82bb051e028400b812501be243401589e481bf037c0b081051b4a142ca2589e8824b04144f8891500571de479b40178052070c30c80070ace058c012844529b628845168a450852058493f8559002e0fd474140298386001c015816d29b6030407c80df02c206e4082856b005208bc118812522c642348cb827304e200e4054879d1062131c8cd86c523390496082823f000e00ac0608231051e17e40e1816d29b603e406f8161037215ac014825d098e2dc44b5928b23a242d41ec812504e200e4b05402b8386001c015983d02c208bc5b881972e1d058e00389830385037e11982310386511c06f890302c2058c15d89c7043e073c3d689db103a0d84b534163846208cc0e1944702ca028408280df1206035c0b089d92b46058a0b2c2330462070ca2380df12060584082828f0bf218644ec862d2f0e058e0b289c681bf001c11881c302c6030c06f4163846608c40e1944713aa041411982310386511c15e89d90572271c31689cf000e089c0b0856704465cac2fc80c10896078c0f0931f17fa23aa0b0c163046608c40e1944705720af40b08169033627644fd838f1336001c06096d08337001c06081c302da536c118828f0bf20ae4082862d0336041431685f9046608bcb93834f06b6079a0b4c161000e058c06081c304620a3c31085f9057a03e41199447020a273c32a8a25071e18b4b9381691315066e4fa89f10a165222075c0eb267505b60e18231000e030414786210ace4c7cbf94161820a058c15c82bd02da27ec316816103d6001c0608231051e17e4119822f03361dd4a0489a902e60d344ff86b72e51066e0b182b913e905b6082819b0c5a05b20cdc00702c6030415e82330462070ca2389d9071e5b444cd416d877e07ac00381630182070c118828f0bf208cca238105281207ac08296e9115e4f5414e83bf044607bc1d98233045e27544db837302e60d3435b94e882d3236c003401f8c72001c00f8561044a05540ef8205082a12820b1c1d5033605a40e181630ef6074c14989a90c324f044f8852f034627b4082823d02c2035c1d9816d2afe1ffc0fb822113e90a4e0b18351038505860038233045e0d3ca2189a906a605844c241d382d208cc117838f03a60d3c0f3d443069e001c119897b0fee0c7a0e9c1d5020a035c0b1823103a651ac40f87af27c2215c050807103ce19ac14741e782c608bc11884f9133d074e0ea81050386058c11881d303ce08f430c828f01424f8411bc21f0f4e1eb49ea881d11c21cdc1e441e7820a035c4d5894d137d074e0b1816903aa070c3bd86192782074c0d18a4483a7074c10f81c30462186414780a1020a035c0e183b3046608bcaab96690f79075600c819b02d2070c0b1877b000e04142b585590ace1584482861911f64f04bca890d122a075411e890103ce4c3c48c41e7846608bc4af41d5921a08cc2ac822f002e07541b7918122f2113c1fa917683ab24342ac822f0462005c8b39171089e0fd48b24169846608c40e1944713b608cc11881c3288e240c0cd89c7043e058c0b483610792207c3d781cf8462070c0828619051e02849f0419b8576058a0b4c1c3046608c4a23877113a9058e015816302cb041411982310386511c48189d912f2269c3f489da82c7070c003802b0efa5d940e18007005660f40b1816502d225e44dd4169820a08cc1178561058a08f4188830f2306439c9e2917f04d2062c7eb41658056070c003877d04523c840b289150dda001c0e1877d04523c8448a852f020a18b4c1e834f0766244448f86bd0ede17146c14165820a001c14881c3005608a43be8f2102c654340b28979136626bcaac89b682cb006408280d70ad615842ac85672f2a070c003983d069e0b140cd82c5020a0ecc119822f046208f49dc8e3d22c245e43f587ef04e609c41b88237046a0f5c3fd81f7066605a40b286c70d861e3a0cdc10501ae070c003983d069e07a411e93b90ffa0cc20b1c10511fa266c015897912f9057e3f4814881bf188414740db8a262152015c10505220b02003c2330462070ca2380070056036c4ea85c1128d036e06d802b01be001c11982310386511c4ec894b072a0b2a06dc02b057208c4082862d02be0a3c05080db1c8623dc51b85c5123d036e01582b904620a3cb5980db000e08cc0e19447020a2eb439786f30e761ac437d839511ee1fa44a7415f8eea0414316829300560ef400381c30bf21884a44815f0caa24f40e693de82bf0a4c01582b9020a18b42fc9489051a1dd428c850b133223da015c02b000e24d411982310386511c4e38395130a27d414980df13f65d84082862d0bf2188432894888057037c00382330462070ca23896105261de4015828f0bf218840b1815f1295058e082839113b20fcc4e7402b846608c40e19447000e))) (q (ReplayFast.packedGroup 6 0x51342c484dd098e008c2248088837708ec3b087530e961734a528146811319bc23c40578112015c0cb84d507b5037615e88f880af065c3f587e70112015c1a781e10b060f8c109869509b2132c06e8e591be624240e48da92f46174c332866f075903760f0844b0b060f9441787bb104a1e1402083d30a5614d446a8d5b04b634fc6aa8d870fda047427081b9037606fc06e879311921b743e347eb80ae084c2e78e4d032e096c6ba47e78fce015c10985cf032e1fc43f58e4a8fe3015c10981970b9e1fc4726841b1ab11fc63f380570426173c0cb87ea8fdb35546918d868fd7096c2e98d750cde3c1c20d8d808fcf135404440578112097402b47c799f6339a39dc2ad058112c629a8913169e143c2868b3e87b7392c12d8d6e81130f6c6e2808887b702241ed84b10b9e3cf2258c3db0962022439d87c70b9e135c70747e3af560034bfe47c78b9e3bf239dc3db01121cec38885cf1e751cee0f0844b0b0258bc41588a107c60f6c04485e10e76063c26e473b8a6e312cbf88e928bc3160417f971287b712c40f0844b07aa1e7c2f087c70b02063c7058df309ba58bc2ce84b718960f6c33c8dfa87b71604412882b0f92228435282ff07b6176c2ee873b1a2a39ba3e3c4b1031e38d22f0c5e109621c440c78e308f3f1e7c26b8e308f3f0f543a587530e4e14d429b857d09ae132471a8df31c3e1c442ce86770f3e2d4c690479f9c3e078422584eb1c2a34546fb85dd27211bde1fc8d1a896312c42be85811f3d12c62588e6d032e096c6cf44b1a8060c5401e84b11cb239a46258e3f0cf256dc9a444b1862a04e404481e1089614d425884dd04b63e0c0cb84c71ade04641d744b1862a00f404481e1089612c438886f7269215342e986490bfe56d4455473b8a6a3a543868f428def0c5401e95b6896313247c040898426097404443db8a6a3a843868f80878b29e4538850d14e50ece39d8b3e875f4dbc01f8aac875b337423c43578e1a3b021a8c2230d7a0eca0f0c1e10ea61d2c39686190a6a14dc2ea872b06a20d5c26c84cb0956386c76e8f3f0dee3d6a1abc1e10ea61d2c396820104123c6a0f0c1e106a2080410485352ede1e5a0f0c3510ea60804104835718ea0eb43cf83db03c10eb63a9874b041256f4a09435786a21f8c602853719f20eb45618d0706ae2e9c15782b3193a34141af8bb686af0d4467e87e3180a0eb45618d070d7a14d467f86ed075e14dc67c852b0c660d5c15d8c9d071e087c1ae87732b420f121d6c53519fe1bb429b8cf919fa083c3ac82bd05620ae46828ba7193a18ac071838f0eee0d6ca188d4f188a205c9ea8803053e52849d3435781f20db41ab83510fc6301429a8cff0a6e33e4107875909623d6c2758f3f2eba1104221823b0ac6008c17487c71d2d0d5e1a8853519fe33f42958c4b0fce31d43768357075e327415782bb174e34143168d070d7a1dbcc17435786a2312c3f38c750fc6301467e83ad06ae0e3c68386bd0ee61fac40b83c28fd714d467f86ed0a6e33e429588970c5618cc68282b3174d1f9e3a9820907110d5e1a88d07041e1d641a78357069231123f1c20104122ecc546879e8f8f0d34b5447bfad462c8a3decac70a1a2b023d4cc9b0a1a328a3cfc3510a6a1e5c6848cff0a2a2d123cbc795169614345a147958a1e146c681478f8df6302a3aec31505fa3a9237bc1cb2bd11a8e0e58ee286a30d4435186f686a31a8c1a8853708aa113425587971e0e165c6e846a38a6a14dc351878f08811bde1a8853709563cfa1a8c5350a6e0d4422086f70eba1e543cb8f551a8e1e7a3aec6f70a6e14d41a884410cd63cfa37bc4550dee19ac1468dd08def114c29b853506a211043cb844d1e3e351c3ca45678dee308a1a8c75d0ab6158c2b383508ebb1d743a9878f0bee0a1c3ca479f88b2114c78147979eda114c79f47958f2a37a422a8f548f2b117c2298dca8f1f154c29a853727b6110c60b878f1e3e117c6e0478f88b2116c6f4478b86960d341b282e88e87352412e8eec8e775a5c59046c98d9259220fdc363125257941a4874503f51cde04c81912e811c7e33c85790e26177435288bd26961fccb15471b81de03cc0a6470587f60baa37fc58709e51bee6018c050a22306237bcaff0a2a3062363c31521f5009610c80248d871464a5346839caa20c44314655840e07fcbc9406b80d643fa328c0a72785193e0da86ff258518d63be8b5888df11bc22385f10e5918c6112942d03b5173611d94230b4e051a2e0c2290efa3c822d4c0f30059167e1c682831c060a522b6c06d093a105a27cc1a1043a3e32005c22128290006000800b028513d615995f4898b15f441788290faa2294719879905da1c0cb0744458ac2169c2d2806f00590ff65b98be317ce2f1c6128be887e72b845848b25184a2c9a1e0c5a92f190efe2628689026d0ece1ae96d52b4d006600c8c84871b0064b61437780323eea1bac0192f7d0dce00c86f686e30064bf342d180320b421a9c01929190d4600c94fe868f0064b8f409f8032027a199c0191c9d0cc600c88ec865f0064ac8431b803255ba0a8c01902a1053600c814c859b0064a3942cb8032432a15bc01918110a7600c8634824f0064093429b80324f220bbc01902ed0a5e00c9330805b00640164295803215b2149c7110c0909ce2a6932c84e353f4a89423f8b8a) (q (ReplayFast.packedGroup 6 0x209e0ad881d89aa0ca23efc5dd0fbd0bbe26a82ef0e5e0c940a48a9718462f440138bfe9033174c06e80610cca1ffc40c82592372466438b91b49033493490d871724a11f1eba183c882d31f1c0b44801839a2bca3ffc113300102be04281c9006e02bcb2281408ffb0e0c14247f78de606da3f1c5d12f4614dc1db82848f6704740e48037041e1ecc0a24201810a08023e5d3970cb21c322a7c5790bb60f5c27586770f96153c424878d0fc51fc63f8830905e244023f8d10f05fa47c23f6c2bd0ba5037606e85d28ec7146c2868b36835b06c40c2c1ad005905e62c496612592011c3b18465094a1284079807e82a301240bc81850b9a054406781d700bd1fae04d844682eb05d409b47e7847a0d649ae47c786aa08f411b479f83fa541a3cbc3b902e608523c9c771044201dcb4040e9845603a410a4763afbe5daa3b0c3652d7507ee16b81fa82a3001c2e6804902a2033a3aec5832c5d1d6601582ac80d301a403282148c7b08149ec931f0c7a127a3a9c57f28cd1d2e1808e208e6f1bd4395472781320852390c0d90c5651ea385c22928c101ae18a955e80af015c03543c180ae0f0237bc0570e6d179602b85e48d4b015cc0746a380ae3dca347c057265d190e02b86428d1b015c687468b80ae3c322e7c0572f15173602b966e8b77015c345457380ae5e7a2b4c057291d151602b90448a6f015c991453580ae4ffa051c057014514ae02b868c8963015c9aa43f980ae5542097c057025d0ade02b82b680bf015c02f43e580ae23921d7c0572845049e02b8126875b015c9ad435780ae1d8a10ac05704290bd602b868b29b90b4e5b1879684270184a6f4209838e35aa100d469007257320f0c59d0f91051e150828e82870d8458e40fb801a39fa02bc05701f504865f58bed0a1a2fca02bc20100ae051c12e821280af080410982670402082402b8d6302860634090414383c2112c10082130aee015c1698eb12c5e20bc3dd80410272050c26e8c4b1d110b4e100805709ae04841ab8ecd05ea36d416987b70fa222fa17ac05705ea07821abc20104ce084a17ac4731d790b4e02b8535039200dc09f8143023a0d5c744414380ae046c0a182f306023b32104c3ad0403078410083ef288a173c02b82091d6a0964726420983c208041f7944505ea0f9416983af04110f9602b820109923b0412c8e5885eb078410083ef288a132426b84d51c3e0bd43cf43af875e080426a874b0ea617e439381e100ae112c1f28ecd1eae349c184886f0bba53146f643e5823a14dc33b83151a664d240dc88bd09622174bfe84bd0a1e1bda1d7c20109aa1d2c3a985f90e4e135c2e780570a6a14dc2758d1719d234841fc8eb51e7a383c18686770e4221949a4420984120bd616981e1040211c426b8e1b0402078423b847108d6135417a81c91a663dc217acded1b9619dc2c083150ad21c82104c2d30402135c71885cf1e7613543a587530e4e0784c2484b10412072c77a42d3840213540f083ef00ae0b4c7668259288a39b2169c7112806080426b81e11c6211c470d420f906221746f74201840206341078d6f00ae0994758420f83c2112c107820109b209947c4828b861638e2107c20109b2015c766820f06223aaa107c20109b2015c766857f099a3b041f281e1089606346b1841b11b220ac45097110e2a3aaa100c54509ba312c1458201041e1d74107803f1896078422582d31d4a14ac08d8aac85a7312c29a857303c2112c1d7936f105e1eec01f814503963a32107c20f00ae1d64625834928fa07842258e011c6a37ec6f9857f05ea0cb4b178535104a1fcc169857382323e0c2634201841e015c10081988517083c02b87590a8a1374625834907ca0f5429a85371d62382c7918e91061a046c33c85bb0ae635bc02a81430f661ee43c188c101024d2478f978f1e0602140458dc1051639da2b9c0571d6251f42b945458a8a01042ddc03d1c1515162a280571d624cd42b9c2591c95151602b85450ae638041818e048ae70c241878eaa8a8b132c02b93350a8a20bc3dd85731c0209646f945739bc6050408e86a28a8b0784225852b8b064e12270c6630ba50f962e780571d6a3bf41f284d90996383c796803f023a138441787bb02860c1476a44e18b9e383c01f81e108960fb479d83e78c36174a1f2c5cf1dfa015c75a81e108963cf41f284dd1c1e312c1868e93075f046c1d743e58afe173c0f0844b099a3cb41f283e7270a20ac45097110e2a3b521f3c5cf006a06346ba43e580ae3ad41838ed487b700fc55683e6841314dc3478b5a837f58a4a4341bb95921122044c55b29c5015e0cb80570476022410985bb037607843a9874b0a6a06fc26b84c907b61074104846d08e611dc3938f711eb63cfc7b684eb0e2233a2104c201041207741f243db8a8a07846cf8d870ae619dc1ed8d4d1b0211c42328d990e1635ea1f2c7530e9614aa1edc1e108e636020dfc0570476022410985bb037606fc1ed85750b9a367c1f2813909c213746258d5c87cb015c0dd8089042608ec2dd81bf07b617346cf81e1089615d41f2882b114204842668d872fc635a22e6c089075914ae39584b089c3078422583e51056228441787bb060219e444386a503721c0c25843db811235bc1d6c269042506fe20e84191add022602b81bb03c214d429b85a70ba6063ca228f832f46) (ReplayFast.packedGroup 6 0x4abc52792da81d710ac732864101d5296e2a8960694b3126c24f96990249290e0208a4294af146459f4a558b92171c6614a53892257aca51494d87722532528d28321a2071c8a64a4f88a2434a526d0d3038e453a525c37d1493587c1754a478d9a538a522c717039a5552521c039007a41fa520c1a913d5130626095f4947f5574bf595f491af071c46b44c1afd6344a1b9c4c106e528f6baa88bb164128ee1cf8c5a947307fc0ed4a358b8e17245b54a338666127a518ccd30b8a3342517d219243e106490b4a2d8b1a11acae94a2b968e17145a44a29a7f60eba261c5630985289e63c85c518ed2896512830f05ee4412512d1fb05fa44923c5c3112a150826187820889f3143c27c471f82e61e2a17dc2fb0e3d24de22e893685a3001c16847958afa1e6237cc5190f290f763b983dc85bf1be416f496d8ede25b20bcc17901b919fe344867e8ec305cc3b047378efa1cda37fc3190dfd26c634889b0875f08ec1d74a238b5e0d5a007c3d7001d0b1e01a82c68a1314642844a218ede55c249bc5dd126d28062bd8a008d331dbc34c45bf807a16fa3e1c3b10f85287e28c8a36943b0f5cb97431ba5320c6a50dcb91047a30ca50cc30f0622445a47ec44b11f91c361fd870c8def025437b4a0786ca4e1a4bdc97b2b3928165028a07073a0e7c57f4a179946146c5914a15ad621dac663417786924a640bb497992f208bc1a24a11a5b2434422892ac941f283c4ec835f1941283e4ec8be494175a1c5974a0993b22bd41af8b2e940f2fb41d08b2a940b2da4660839b1845280e928922908b249324ffc44f248527ee098821493d327a4b5242df85be0e1a4fccb2f06b22c224fad01508ba40824f4d69f13d127ce4f989f517da0e5463149f59ca60e6c5ed49f39656394c58c47678ece1a6c36c49f1ad5e05221dfc3bf2a4d257e4af83268dc31b845e94017802e31a24f7c39118e504be097802c8403115c10049ed971e08f461849eb81320a124f4cc5d16460e646514633991a2e3c6188c8b0ed618cc00f49e595ee2f8c1cf8bfe93c3145c28c8b308bcf09d42f3824093bf4174956841f25e903a620c925880530e640144069aaa608ac03480e904a527768cc825b2055276e499830f11ed110e04d844293b30d6c1b0814893af1bd49cd49d58de60d5a4e9c6bd1ec251fa4e8d50b204927364e689cf84ce099481849cda43e09a480949b7936e099c12c919e93973f0412d90ea938f1dcc1e1414b82ae052c01649c58f2e026c19741ad876e06b24e1c06d300d2706ad68238937f09648d2429dacf20a724dec23b04a20ebe6a483ae853b53b414e49bb88ba38e24dcc3d713f1244e3a287510ce51d8e4898763167e143c67449b7a30a097490f41ad835a238a1b8c3710a0526d68178269251d26ce6678c8919aa53e459949b1870204c417549af89b209020d9c1b303621c024d6c0e32b8d151680e82cd84d24962113c0c3044e4f4cb70805b022e1514166494785ae251a4d5c5130a1e333a4d4c45b1eb9269e8c3825d245d26966a2924c93471634ae9417585b205d24c2d325130926863bd86730ea21cb24cdc7472c752666115894e83ef01540fb499788fe0fd24c9c09911c511b623695d0918f231c36c498fae1a334a4c5d0af08ae4c724c4c251049e1544af7498582920d84b0c4983999e3354599851b199e512c64449818b461b3a4bfcaf70a322fe21a8cccb19aa2fd46448cd306a2333a4becc891176333a4bdc3090616454a4bcc92f069125de49794fa92eb1b3c49fc573127d08360ff820d033125ce29b93c492e31dbc36f496d8ee21d9c69c496b81261282166c0e50599138e271851b0a1a2d7a4b0c74f12c125a69189021083648f24b3d10f2496428c92087b32499259628d96c692c317dc497495fabae13724aec5b3052925662b9952692a705b4223494f80d2093a4a6c92f06ad25164a28fab083e431a4a5c0570821251e1b294fa928b42e4860841d1f51250628d8af8927f16ec26e493d8ab624aa49cd0831f42107c83f4935ad2a451a499c93322663f3c20d913c926724cc20f84191f8924ce7e1841d225524c680c924f083a48da497c6cd0d960a522f8c5f106ad24ae2b186ce92531dbc3b88cea9247431485e841921a504be09784dc924314ac993491f844a076a486c90d2165247613a8d67083e3bb248cd269250a10649394915a5a64a7c81f841920950f7e8ea891507be3fca48ac41908363ff2482d02b120a4a12488c419247924369419279223e1ecc940490982fa062410a48f78abe23dc9324905883a49ca481d5cf2145240620b903691fb182486a48fb840a07f40ef48f7a4ee107c81348f5a4460c5488448f38d560ca2478c58d08e2574a432c865251123be939902b083649a2476c7250ae5014e02981f682ff06440bf85cc91cb06440bf821491c706040c9821486a70d4c10a48dd8aee15f487148db91ae1f4a1b9c3730a0123660e587171609235e01b87b90f4651da46ac55b050922c638b871525fd227e92a81c92149224e9cc8292910f00e4bc447e78d7e1f9a439d5f52b26344a437c37d051d219618a911e90c714ac1734857a70e168c2e842ef89fe20ca06ec2ef00f60372419c5f108910bbe0cb82ee90331c5c30247ff85760daa177c81901ba01842c485d10b464e1c7c185d30cca1ffc00e82ef05ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c40cb836515592e1e0ad8e0496e3174c4cf4aad832a063c2e98aad12030d3c4328ac11202267a556d3e505821c3666281232a9906c60d886110c4218740038b870d521ac41b58aad16e1185e26682f5098e125c08c88f7128a24cc7278706836306c430886210c3a065c0038289051a12d415c861706d624bc0c780f9287e1374705870d272d382e0c7862f02460be2570c12d0d1d06c6310819705120a3430b8ae107f6511ca0981b11d5a174c25a82b9069e1f140c7897d1582382cb874ae18c422b845c3c2b909692b8630b834f031e13749cb985115812b2e5ee89f311765b9c3168b73170e0e5457046178c2e0a241fd9447062e257e56583268c2f185c266836512bd39a616082a90c5d190e1dd8e688c5f18bc1b545ad8b5a0f043218e689d631d8cb9245f1876a0abc2f84eab8b165fb4aea89830bce1792752d4590ba90be62e988f7128a0f7c4998083038e082451a85470b060be49034ea1a6565c9274dd03d04b646a274bc3af07193a561888d929cd30ed47344dfd9bfa5a6a749c30f062244da748c3af0c8d3a36744836f22de3fc2744d00704b645da741cfdd04ba40f273bd1a504b640e2737c25b1fe139b663f8cbf07222d9a734d3d3058137ce348954e963f390c58f8bfd083e37ca72cc2150702235a5cdd4391c862e6c20f91591ca7071c86e4e4f8b0616042bb92be945328a41294e4d91ee25146c983df1ba65dfcbea4d6b928a364c1ef80830b0235aa725ccc5058124e60e581cd12710b3e93e91fb059e49b2721d02f24d6107c9474b1fa0ca40348178ffb163e414a6f9d20523b24ad458f92a493df27bc64b4c81aa1649aa63ecdf3058130861c78c7c872f30841cb839d071e3202707ce0f2dd530866108bec9c7f17149dd4e3d8df6308a71ac1ab0a050f8623383e09c6317145104e21ac0a386a70fd04104b646b270dc251129e26c41d74e15814e03fa707d4970ca5382e1878311210a5cd422891489c0f203c1d543a3838e0e8a702c32709ba1c344af4bc997922fec5fc8a8716ea29c4a0b4e01aa162e6a0f2c1e530a137f6188969c9bf7308c57f839917b51fae2f487ea9bef55349958cc49beb0fec1744df3998a4cac3984baf8b8a4ada432cbaf10c9260e60489829bdf02741bf82849bdb0554a104de9a95651fa552caa5072229da6f1c2d7128e1d3c1c34d559aaa180a6eec251075e1bd43fbc23b1a920944127894f075e006c00e87f69ba305543184d93a09a4b54950841d257d0986130826b1fc52de62ed8d208c63364c3184b1182aa18c24fcc9f906c20d5458846a796f2006c00e86a69b972ad428d8a689b8b13643974d159a2a48726e0c329130936ee37684f88daf1dc4a6a87710dad36a6b608c8c9b4b36a46d24db5852e01ba6d4c1531b25369e49793869b4b054c3184d9f8e361e7a6ccd51b0c09364e06380b71b0f0a5ca104727812a1c9a6c0c1290d1514ee48a894508be1174c0b448f8a76122c2474d7b88d2245a6bacca3117634226b8d5f324c61c5492d4d0f86fe343a6b7c4690bda4eda6b4cd671b361c4c6ca4d63844254aa6aec5dd1a4125ae046896a97e35adcb698a6893cb2fc44f249f593ea3e9229dd22f0a7640526adc03b1ab317740b548df91be3f626aad37b07d1074e0e994af27c1353604b82149a47348c69fcd3f08b6117492d4d3fa156116485349ff9a9a34fc22c89fe9a9b48c492d844d248d351e28a8d2c9a8b48bc13490149a870acc0364d418d521ab414a4d3fa45a114c9134d278b9a033a691d231245a117c84f4d218afa35c411c4d17a0460c547df4d15a42e11649104ba786c233b258ecb1d174d343e2f987009997105c6654d03925e09249c34cff93b232541af8be299f73e9413490a899f3127c07994de99cf14dc14a4cdd925e0d2a665c40f241616b41a54cc58c8a330607a82ac9937199433790d4990b0d5c1e086ce80f300d403c4c7b825a0baa353c1b700ad1a8635385490d4131d69278269203131ce188921a98d343a412d8fbe943f18b450f4c638a2a2b3a625c66f267526962e3901e91af04b41744811934a48a21d1c8d710220e8a5e7cb1b179e17145d34c31ad1e34da612d6d7194530865ed83931845305e1c7839d18f52e9e5d38c670732331a5f8cbf1192e0e845904c1584ea090422e8f6898133354644839f1665300e64a85c519252ff671c92b8969731ec651839116952fc61ce839b167d2de65bc841497c357d4147439798c60e5c660490d90ca24325e9d55f24d12f3e58d85c51639080694a927d040242d25dbd1f705fa447a5d7c3112d912d4e64e8a5d98ea0e4c6844a11975e563a4aeca1116a6297213fc2cb055a09fc497895c90ab32a45cc8cb910aa319a5d9c25d251d20fe41f8be515f20e7c605483f907e328c1d08b22907f0e6c41f4b9b973642fc0e5907e974f2c745974b9b839a071c8984b79a7f60f025b8c7250e4625325afd7ed16b71e042f24b59aaba12725a9c45b21912d3e27a828e9687033431e4b258c425d8258cc30f1c6525863ab896093f71544a32412d825a27ea584c479093e3d12564d11305fa47ca49ac93508ae11748964ac197f222ec5f1483390661202556c33309552a3632c939694e305242e485c517f528c6b838a3094bf17b422349d58efa27522f8d6590ae517b62f685f094bb42f422a92a2949f) (ReplayFast.packedGroup 6 0x267a16ed68f13e62f742e18a212b021b82078cb9b25f900ae5c3806901e2049458d828d099224342e9832705ba0d9401542dd85da0b743d9402b80d22c6c5c380f109860fc43c08125051a132448683270582174c034812505da0a241468007077600ac3d986a30502027c0cb82df136200b400c83af0b5a01ba261c781064e16343118a5b09860fd45c5801505d60edc3678b5a8c2f107496340f1970e01a458d8289051a163431083f5002a174c26480f12e5a01a42c6862107ea004c308832716360a24752844726ae081452c82c127ba3302078c327069e0b041488b5f12020d9407885010c2e28d497e91e725b633dc8a7461792fa185c59c4bb7a2460c549494b9b84d2418a5c5c3b90676179257ecafd09bd2e1e26b806895fb142c28c8afc963711c425a449d80c223e20d8d32b0e6206c224dc49d00da126a3d9c3b3163a2c6c2e192f1229e4bd486987b325b52dc68d790ef212246d43d991b296b72d6c3114b63807a00e484040af88aa02ba480c9010db52d7e96c91e525f233dc8a64afb97b22bec5f442ab8556093a552caa5156517c62f8836a8bdf17bc2504b57a4ea4a3c20c926a96a303bc24f4b1fa2320c549384af3876e0b8a565c5770e0d073e6678cd119a632240e78cc886eb001c7be8374949b3bdc4a54a3d928a071c4994a3b8832402250bc37f1b0124e649c8b9a941744bc8a7841f1f9127be3dd814093d30e445c549999a12144c69749018396073484045cf8e461c942e748019b6a00b2386cbb7061e0bdc88046e1952638c453194d915211aae6a38d3a8d4f02dc063802c8d0b27cc45d8acb043a2bd2323cbd517c60e4457b464386726142320c9e1142d185e2858519166d17c6497862e8bcf2ffc5f18bf929f22bda24dc49b093203ccb8a44fd8b86194ca5d8970892b501ca9343c1894201b41a642cf859e0f021d9c3b313de125451d44a5876a0edc00b449586da0e641d9447b992633cc1cf8b3a87e759dc50543c186220efe83a825b238d0b3e188822784d209747f441e5859e4a2a0e1d55f24d9045612e8fb8802f045457981c3002d06ce9428269205506c6036824f0b560194250411583861b84579406983ca174c08a819705f2065c08a8b71051a065c08a864303ca01a4158805b133101a60f2932b00d206cc113828d063a0c6408a96d105da174c0d8836905120a34160954d17a636f45e78a4d07650be681b932b133d089e0f281b305122e1a0f2c3650367174c03481150362065c144828d036604bc0f289fb2a4e501c1b583b507960f3415785f104a2595c353903705f1079603485d30366112c08a819703ca0ed41e582b9079a0abc113903700da063c4328a711c723a6a113cbc9044e267a17cc47b0876191a113ce1b1bf907962e9836b03670ee403481150362065c003828d069e06cc15c96e100b6089c9f386a3031e0394073804f082200b481b83bf13ca2b04b8787c530a106ce0d881b32a4e0d9c3c08e6883670d9c08a8197051206ca034c1150362065c52d93f500d20be4157836303c90be6146819700d2045432183650362296c261828905f21b3c5af42f986ca2e1a034c1b114b64fd408a819700d20abc52d836703cb09444cf4069851a065c08a86430362296c9fa828903ca016c27b806910010796261952714b64fd40d9c2c1031e1c34480411583ca174c0d984a505720ac407c8115051a5b44233844b05da06c40cb800705120d3c0ad83651c0a0c6435584cb00320f0417c8b1f0b62125449c83f311762d5c5b38b652eea2d4224ace392e6d0f061e08e0114790f064e88e3904d249b20f2c11506d2079425981b308ce0e8e1448c7c83cb0d9408a41b3836212d415c8a5b27ea04540cb8289051a5b443c084c314b6001c1a7815b06ca1b3c70297ed06322d7cbec8eab262624742f389e8822b04542e982b909660abc1e683cb076a2d8c23381b1032e001c1468367036615744fd864103ca063c02784dd0c2e06bc07784a107461a8a0f2c9fb1792063c0f284dc874713f41e041b396c604bc08a83670ba60ae425982af079a0ef41da86130c3e112c0d88197000e0a24146801904a2595c323849509e61a1c34281b31d8225140c78933061e0e8c71c8e8c892b174c0c7893f092a50f472646478ba63ac20d9c8f7123a3b02097c155309104560d8878116c6119c309861f0896065c0038289051a174c1b583b9125e3b5415884a5022a042c27b87970c8e27ec097970f12925c9434689e5039a1254726412f8aba1e5c1dc83af049a06cc0a6804f025d191e30980070032191c0c7893e9dab12cc1608ecd998a048c3984b63896a06c4261952714b64fd40cb8289051a0ae415880f91d9a13dc400d7252e1e20045b1883e9d9b0d3c3e2806d031e078cc2882f9158136f61fd8da11b792d8e50283fb16c52006b92970f10022522761c23d13593a464b6876b0eea34f22d4ce9106ad03be07785a89d83179424a83569cd30b041dd86850d561a2473485729d7b2f94591839518b93ad68ca825b204925ce83187f784b646ea0d8c7f70e4a1c8c00386111a820ebc0d88197051a25ca58ac38f162925ce3218973133d2ab697e92b3083e418a3fbcaad055e0f341e5828d032e06c42e98eb5031e1cdc0f187f7133d3ad61b38aac9c17127c0778eac955b0a340cb81b105122ab45c38289051a)) (q (ReplayFast.packedGroup 6 0x132c439848081670ee4054822b01660854085848281675c0405484dd090204cc04d84fb037502a607582d10166030c05e8155015208ac9af810d1bad0b460758155015208ac1f7807b00fa0b421f7c155227e1e82075c705021a03ac054882681d71c1408489e101d61c14ae98559057a36f405484d509ae0fbc4bd8a7105064bd21fec383249d03ae05484d509ae0ca407542d985b224ea1f7c1812bc20cc2075c4d501521c1426b84c902260fbc0758233057a36f403e807b02120ae40d683fd0c42005c47a8a7118e90ff603e823300f606b415e8dbd0456265c79283f3025a24ea075c4d501521c1426b811303020fbc553846b0c2603ac4bc969105720ac44c288f507f92a9e382807d07de044c4cb807b02120ac400381ad17c10226a21808912f117ae88990a90bd6497a52ccdcd2e89287e4b3825916e1278608987048f43135c0cc470589ae02a4106822b2eee0ac4a16894f057a174c7ec4685a4b2407420e92388c871a940ef8207034a235c1b282ea815302a406087e50151137e5828519184502a60c780a885072bf452c84de815302a415e85d30506132426a886514e2300a1fec90107fa22ec57f4283857202a415e85d3032e0d3c26a811105620a0c1c186430f8a5c3ca1e82cf16022bd444e8afe8c87614432187050bf20a24342944726265d62382c72f140a20fc45d89e1190a4c248ac95dd0afa1c1a321c64311762f945b98af5143e2fba321cb7b17da307c6da8afe87072a9c45d8a5485070ac4054836b0772060c115810b042a001c088819709aa0af41f78c192e021194397828f0f02190c00b828310de0e0c49785a90c5d190e2e9834f2e1e190c3d041078b861c62054c1970306135411582bd06ca174c15880a9018a0a1c2cb810726be26243979725064e155416995e118521c12054c22b032e02a415e85d305620d949e9805b184b253c4cf40a9857a174c1b28369032e060c1a780a88f4330949479125216a02bc93e40a98562044408582ed09aa08ac15e80f9262238c41938e0118320a244c49725129207aca1e808301521e843db880f028238f445d96210c8138f65538aeb2b062c32700c72f051e292c1db95e11c025a9445d89649c630ac426a822b057a0c9cb878e2113122c943c04c25954e52fc52a4c03a5fa4bc4a01914e94ab29546014aa79c3630945534e1b8b92171467546fd800e3d24a0986fd14b60a5263acc75252d14a60e48528949708540968a4a9b7b16246de4e01876e3b945e78f849bdf5d3c3554dcd84b246fa6ded75b02f136d63168804984b171c6764c198b2e11c408b4b55ad1a2cba52cca590a263062311c6231a012ca628c850b16a91efe3df8519165124f60d3931f127a297a09bc20b026e03ba60bcc17184925964b2967e9b4360fc6ba4d4dae4a252422f8fe69a8f35740f54d359a86267a579caf324d934be94192f925ee483417d91e49a2322ec3c74af3a57e481c8ed82fb257926a622c844f22851ea64d48dcc8f1f1ea428b878e90c72bcc4314d09950a06745484d03811a03da5c3cb8709b9321686e82691f6516ee2dd8c84997751745c846fb8df638f260ec52d0a6214cc6884b6fa9d62dbc6864ac78a3614645634b6994e629b428b8a7896bb1c9439186110b1625dc6d386891d2d296657e8afe8f1f1ea42858cba8df71e3c37d850b18390b7e52c8bec85a70b7c1698b4516d214445ae4185870a36840c24cc9830e01240bd81531a4d288e12885ab27f6288a567c19706511ef63de8acf1a062b0a3deccc90f79340e2888ad696df53ac5b785191a7512961dc84a5130a3a9a67bc5170a3a2bfa093c14f024d332628b850b15a133067e08c7d84d244925d9cbb3233931d68929403251531ce13392ae97d331d4132826720bd2f767398267149d299e132826720d91b3e367830314cd2f6604b8a3296532cac2858b2897ab448c17e91f897931aa439187251d2d125624a8016976b417413492f496c323d47b393148a9f114c2a746f9aa9223d21bace3706e90b7e37c82de9497026452549d58eea5202155c065055527162fa8dee93270ed44ea42ef81360bba4bac74712e924ee11589c488df024c237459f9276167a04ac09513251aae3558b6716de14345b04b9b96be07340e5907a97173ebc13490d294a30334b6846ab8d56146c2878d34920324045284b8783be06940d584c696bf442490e81c921392d6e065804e96b32d64662413185ce0b9409894128fd71fac6a68eac96373d9ca8281730d49049e11d8d49024d2a9e69b88bb1985299e18592929433302c5f2839317ad23d62d68a1911e92886510854494b3088454247b38f660c2cc054a219a8a116c67d499996ce144c696490d8a3260823d9cc7330151b8613e8f66871b184430e8d0307191b6e11096528d9f4c5c90e46238a32142c5b045ad86120c0c185912889870d841ac8a9887e704b417142dfacf6266216ed49f14ce2a9c1c88a78824b3ebc026905a82430fcc0a4402b851a00ac5c381e281db163431093a103c500ae0158b8700d22c6c144828d069e0b7409284c910ca243400b8bf1140a0fec11080ed1176150c5f781212a522d7a16ec069099201a42c686212ba61c0c58d8b8710ca0a3401582890bf20d3c2e98ac109860d3c0a482df05b9130e4328b6325124a0488f86db0b022ed216fd4470f8a) (q (ReplayFast.packedGroup 6 0x1c8c305865b11da339a2d4c10712ad153e2ee827a8a8b542c91641678076059ca9d45119ea258d46e340db994a2e4c6308cad01b62c9a27fd2b12546114c95644fb88b260e227bd33301fd0c06180946e89bf04b425a44ab802a007403f40f780ba03da24ac66b096911ae59f8331166504de1028136878341940268fb287030cfc128437d8cd601a20e8c219014e0742096c61b02590d4626b8480868f18b4b3343318a3a144459b432f8e7e5502183cb0707e90be6188830f22910b662cb8068858f418c97e841d25990a066498b3b19ca610c67942618b32153a115c6231331082e2958d0f06ad08261a28a4729f502d632380b507362c520ead44112e1070e1338265207906b625080bd813602f40ea4099813207542f987fc82631cb42f986f513d504b603486130c425d6208bca35167a171459d41098b064b02073c2fd04d24012072d6e519d503165338544817b13fc22340a984c241b412f91be80fb04b41be868e80b71a24098405389ee014c08682bd0ba602f40ad805300fa05cc11583b90b9a02a407c8111051a0ae4003814d00a2031426c872f01ca33fc4f2805a81cb083481b40c5831e02f6029807d015208acbbb816326a60d3c15e8111050e031409187c5206e03944f29447017903961c18a2503850316088899e817f4e1c3a393c680fb014c086807c80b7404c90b92230afe016a05ecac113e622ec05ad6ad164102ce1be83f2813f106c89d40898e9a303a03ec2b900a60a3408880bf016a031400380a9057a174c03e834702b613644c28a030e5e5c241a8407d81120ae41588053051a044406280a9057a0d3c1b580b300fa027c05e821d033a325452a8da8817b1464bb08c08813f1cd46768c3f173e027c66f40b3857a174c17c409fad1e1f9a04ad37720b5022615c8053022202a415e85d32e062f4c176836b139901f659a8ae3167a2cec58589290b8a1f9a03cc07900f733dc26f407998162504602405b80f200d43cd405380b6001c029820b01ca039c0a681092891014e02d808905720bb415e805300fa001c03d81ad03020634054822b02260ac44798329063e132c3588781012a0ee416c83311452287a04ac7812c2a2b8413a87a91c710226029809500fa001c03d81ad0302063402d80a9057a044c15882b9051202cc04f858b16ba5b6c044409f857a174c07c88f51c9e0524538809f23ce573c942914f01060822059c5d3130a027c47a88112b8a23d48f68ac9092a1884513409f8ba629c4927409580a6016c15c82b102260af42e9807d000e01ec0d6818d015208ac14783c1012a57d419796dd21aa046409684fa80a7001c02d80a904560af408b80530166056c9a99449285a05bc14488f306520c7c027858b05d6027c23386fc8167014c115800700b602a415e82b105120ae42e980bd2eee1e5c26c80b3058e0a04183846b070233fc5104381857a174c07c89451d2a29c46b581cd2a290c1e0b983b905620af4b80861f0c42184c3c0801712f224bc1c085a8850308ac3cb81732eee0ee4a2193872d161d1c3ab814d1b02026c14042c7857a174c106c1231fb102f615e85d300b602a407c8985017a136472783831fb233ec6a28a21239a407c091808309160b1a05ec22b041a50b44a78fd881670af42e989cc80a70ae4115811700b602a415e80bd0f2e0ac42e984ab02b6512402980b306521ac418389f91272310a183c5d3060e25f46ba83832a8a1c5c92c40b3857a174c0599601026628c4623921e80a7512415e85d304561e5cb808053241627e46218a3d016512ae02d822b056202f43cb81170152261402984ab1212136439784a489570af425584850ba603e4a248307146211ac80f922f2152497cb008035267e4912183c5d307065aaa029c2bd0ba608ac3cb80f908965c041c18ec5203e48bc92f894f1296463c247805281670af42e980f9016623dc6218382817b08ac08b805b01520af4a16815b09b2174c3d08cff104e12ac50788eb0922364c4a288f7017a0c1c538482799fe261415e85d30e5e5c046658d93122a23dc389830713b22fca3d0c2bd0ba61cbc07c83831a4642a492f9259243e57cc52281cd140a227459847359c3633b2382c30d2c2117ae12c91a889f7283c5188ac90bd511ae507848f12f9016e0cb805a878309d460a8ed91c2e0b461878e3880b7063c02d42018ac61c7a0fbcd410b2106ee09182ad198a5a0a099c98b0e6902ce47b80b2821733c459d96b519d502f605e92bd08b64c2205ec45f08ba4ae2059d0b5252a49b4818927708ba07da02dc0bd01520af405985d306ca0da411582b10306016c115813327a6309202dc2b1057a01a41a78205040e016c255828f14960c9c51f86b1036223ac6d040bd81520af4034822b030602f41478481090657dc085821482670d3c15e810b0d460e0c075cd490187096c6c740bdae0202cc1b2822b05620af4054806903060814103828f1496130424040b38572001c1b583b9057a174c11582b1015201a40c1834f051e02cc061820500b602f425584cb01d604b44378c5081d70d3c51f88eb146225f4075883f03ca390a075c6a90d5a555c19983c081870af477b8a4d095640dc47e897c817b060c15e80a900d20ac42e9836b051e02cc14784dd017a21bc9cb40bd8e5e0af407c8a3f30a223ac538883f040102ce05497010166) (ReplayFast.packedGroup 6 0x31e40cb8df91af931e612d8d4898ef0eec1da87ed058131d60508a4d048103b61da80ed071908c611890e898d743b40cb825b1f85318e041842e98c351d409f43b187621afc6c14c5d8922576a625c457271530a671684ac984b1c449414c19a51e4c2c3899308981f303c0e581c92169303e729928e93db27b45c78de919150eae45d83aa97c31c4c302954b0d412f6624184810946344a5ebc21f0d7e28e210dc21b185d2f4e0e581c721c12f2638a915a813f027c7e447df86de1f7a5d8c06300fd07861ea81e0867b0cf44a74b9ba7aa1fe49b44b93988207ec6374b89b00a0d325b8c62d053d26463b789908bcb0a5414d85e50e592d7e45093428cff0ce433f44bd8802117c1d692f508264b3a200c40109ae420a216c0050471100626a90e5117e100426490da88031f4445083150cee4d2486e43ad8afa0eb422b844f08a6176c1eb844b2572437402584d709921354aee915926024c2c01e88bf124219dc3e6842d0f9221743c184bd00a2100418392ce85ab0c4c08d867905a90eb61d690cd08be4b9a5aec66109690eb61d692a708b24b9a1d6cf4b08962d748a2805302aa0544a7b9055011e023413283ad24892d76225959b25da132497392e30e2224842898d3292435f049b340df81be24824e4c57b13912c6e0a98b1a969708bc5e443738aba0dca258c7550961054652681508bab1d5c2ea4b09822623e236dc22300a61b6a50cc205161109fe003827e899b15ec6aa43738aaa0dca258c6911cb10b3613282cc83bb0c34a1a40c9982e286205cc1ab000e543c21d87510eaa38d40d780ef0942089400380c9096202e426681dc81df07f406480ee966f07c49544441888e2f642204b3597362d7c85381c722212cc6417875c964f00cc01e8fc8963f2c7c3b8877319212c7e676877919292c5ead890b0962b0aec62343ef844a0fba585c03707d220bc3dd816715c3003409f4a5794ae3f4c57082690ba6457a583c49129452bf627584530d052be62bb88311146171c9c54ae195c2295c1348fd295c7186c4d14a5794ae457c1338197222d2b868af866f22a5295e6fc915282f31fb40bc497b8922584a4b3c9670a3a145c59c496794ae33ba32ac97b12cd06ee32a893e80cf048c662806703752a9e3b18bb489c7138c6954aa18a36318a526ca4d1a9257e4088810d14cf096c6be4a599f2e1c4c7c84a4d9a9208ec0c68a4b831e237a523d62d1f2125b66b89223243a1c44910460bad620aec4b6442f807610ba2e7c58b0c16173a522c0cd090528f60d483b70ad2010ca304a3582aa289e112800728c250cc0638296943f099c4d346d5a4364a1436a9288935339bc8b2499985ee542a4bcc0392bf91c6618f84db064118464b29756875f099cbcb43818e9e1d1c1d783808bab1d1c19d8862871b25e400385d5169626644d487190722186463b8a1f18f21dbc51380531556184430e85f905b6369c1c6823b1975289e2ea8b4b13521c641c8861900a6287c2e98c77191231e42e18c470fcd1c6663c8a35144e31741b08c5d00a62a8451a8c770e32255a51cc77306c254ca51acc5d18f2014c55082b317120d8406b892d00ee31aa514c1cb0339287e4cc85d51696014c358802a92f325e44cc4a0380a629b24d4c9a9164527861b08b4893532d141e88c7893333af44cc8b17071e2be24ccc39107362f5a4c5c2b3172125e62ea97611695252e06b89418ee201dca4a45d58baa5a8459145d5873e397a0c4ce0b0ba905f6029818902fa349a49dc061008e01fa49cd1e1127209a43f691e29273044c7fa492983960502484c5d3288a237a47ec7ed2ed121ce9098873230609746fc921491db1214257487390e623b490a88f38566174a476c8ed032e099c8fa48ed84d24042439c873242a08bc134901129c656ac2a8855b032e25da44ec367058121ce6fc9212904f018403fc05300fd05e6be581788ffb2c643f8d3630281026e04d88e28fcf12d4927473baa4a255a06ec0dd0ddf1354397468d850e514a256c77b0ce5022604485d283ef0a1c39d40ed840e28e206ec59701d9022604486190ef6001c06697672b124c6caab872d0b0e028c14d828f0b4a0accafa84a101b90226256808903ed11be7498b1e83ef18e430c877b2782001c397872d03c6161c14d846f0b4a23ec25040898c321dec9e08007088a161c04495572cfa1cb405183e50536169425681f7018e11bc250814f01dd12b615980dc888b186439741f7851e55749948c4a81bb0894003877b0c321cb439785870536511406e88df031e060ca1981e303be031c10281a50889037630c976101ba084c15d86190ef60af40fb836b2cfa0ee41128173031650cc07b82152aae1a320fbd67d03ee1dec9e082bb057a001c39780892aae1cb42c380a307ca0a6ca2285a511be12acb06812f044a05546d38c51088e077c4c28205035a27fc25692290fe238e20fbc0070dde15442a981f68ddf1dec39687e50dde001c14d874f0ef619cc9e080cd018e02dc23780a32bb61f9c76981b1094205dc10281fd1ece077a3f3c2bd11be5da42d947a98b1250ea3d0d135135244c4229912c8f37010c08785688f2f290c9c24723ae764e1237ec28d1b89196e01a938488874f6c22181dc8c8f5d141338a588c4718ac3168bb0845708ac680415d82ba013a2dec5550aa216f2305c77b0b0e)))) (q (q (ReplayFast.packedGroup 6 0x23e602997cb2592574c47c82250aa6017402f931f0b3625d249cc083010a24e252fc34f12ea56ac5f44a598cc61fb423384b494831164149492b875a4bea406d3b70ab64edc495880c83b70a1c52081da8fd7433c3f5895c949b09a48384a49807a4d92523c21f2ef128e6003849700c60d4a1d7c3af0bd503b653480ed1509167e16d8de30b3e251a108c21f0421288e3b4957a943f001c2e7447f8c4216242e9865f0cde174423f85a301462d3a378c2b30de1286e208840f003a3144ac346c7aaae16cc2f24379a20e0bfc363419f833e0de250bc05313d227f633584af051224f472549e9832e26ba4d3c197135e25640cb828d11e2191c2f5845b03cf24740f345eb8bd6269a4e4d09108ba46e24acc44b032e25644e4893f0bd6191c22f891d12ea272e023811307ea2c24be584a50aa601745ae95db09424c7c0b045eb943e17aa4e4c9590896065c4d3895b09aa011c03f84d70c8e117c0f3810d1c6e129406e8329035623d437d49afa31625d612c8267236d25660cb864708b2253e4ad893f84b2099c8e2493d857612d248ec25904ce42521d7c3af12b611740f343af84b2099c84a845d23890cf61d7974a8187030c19e45e581861792472c0c311c9238e0618c7a8b9f030c2e7417d818605f204dc0c301351e6e061879a91af030c664407d818601f2059c0c30165082e061820a87e7030c1f9489d818624f22ddc0c30b751fae06187ea910f030c511480d818635ba3f1c0c311ad1d7e0618a5e8bdb030c2f6475b818624fa3aac0c312e91d3606189588e87030c471472b8186253a17ac0c305e9015e06180568d47030c351468f81861a3a345c0c30d15173606185cc8ae7030c2b94569818615a229bc0c30a6d14d606185348a57030c29542b781860ada02fc0c300bd0f9606183e486af030c1ab421581860852393c43b0e611be6061877b0de614da37bc0630b291b8628d821d2a264f3c58942f185e20c24882469f81861c9c14246759a1a0d846514641940e311a2f7c28d0fc905fe061817f2d99175618b81290baa17bc2e980c30cbe285c29a45ef862e014c33683cd0b961b84160432fade6170c1974353818608941a945bdae3a56e22d8c6411939167600a82e102ed13ce2de84f28b37576c5ae84a08a23011c5d844fbace62dca252c0c300a6064c2b4447d8186014c0c981810ad206a46934447abea17ba21bc0d901ae2b9c4f48c5e87af10ec25043d388b6072458543bb86de0bdc2be87170bba0ea4405880f26961f4413d800304710ee6187803d10190ede17b938c876b13ec96e844d25ed0df631c954d19f10b2616483b522490b262da8cc1032e0df2012d11f01860ed489283bb223610641db8fc10772010413a91270af6014c164855b07a60fa4a858825105e20a413388310f4a229488483d705421bdc14382852b5641f419c97eb23fe009488e8d13088e128c44e40258bb627241218887010a193421b80252a750f5e1db8fc10772038413a828e87a709d41e9912685930ed489283bb2236166420c83b71f820ee413a912729c60a4415090f705920f4e22c9122859309d489385dd00820ed489283b71f820ee4030857b07a60fa4a85882504ce4d2c34f910904ee3a6416490fc87770edc7e083b904ea449c2d8806d160e105cbee8291223a121487b844f2ee10ee61db8fc121d6065c12c9108876f31f41dacdf9223d09d613a9125076a09a47e043b5a23e23c413a91250cd601a41bec267221109d62c2866504ea01a4884943b04b243aa13ac1790b1a1994a1d89ca8423172451c42078186012c2398d2683ff0a3c08882c081d70e3447740c3818603ac26a84d7065203ac26b84d501861d543a681ff040e0ed40ef872b0949030e13a80c30422065c6cd4211842209a47cb40c3876e0df472380c3042203ac6a4818b00a6389c5d895f9280622fc7998ae31eee1f341ea859d148e57643e486791d390ede10885772bc50df6075804701870844061432d80a612d213ac4d501d5084602982111a920eec1da82c10cde299a131c3d7010a34a2108c17901d5030e6a4825d018503b61ca8a9e81d703b479280ed01d608441be8f628423084407580ed1e4a01a4335832d1af9090634484ab05d503ae076832d01d60cb40768d4904763f6413a8241065a26bc05083bb076e0a3cafa85112bf601046a4823b0eb60ed4317805305da57e432482631b2a2de46bb424181da09d46a483b90cea09040208a4d1b6e377c6d78de51bd60a3c188859b0cf209bc4dc8daa877303b413a83b70776028468f95f50a220cb41dc8f911f3a3654778841f0f150ee61dc87431a920c447cb82631b350ee613a80a10a2238cca8587cf123a22941dc8f4b083e35da1dccd49048629641318d68865b065c0768f248423098c6a440ed98ea35241db83b9076a03b44d78deb1b6e19d46d782ff042236c4190832d15e22f1c5e2839301122f42108c0ed031e0902076cc750eaa0edc3a683b907760ed463c82110b0e1be41b5831d00a60b043378665051e3054afa847d01da1f8cb068d668df331e413a86f91ace357c4fe87d3105a160c6088d888df33524ad982591d71084663a82751a920edc3af821107720eec1da8ca50df232b43f695b318ee199414795f521aa11f499d950b143658342558a49064230045448bcb02d22dda656ce5b194b) (q (ReplayFast.packedGroup 6 0x5ec9a3802f013614bc2988e2f1c523874711867703b256bc70984131c19075e02a82f9099205ec017809b0a5e14b40eb8d531c5e3874711810f2f8a1c440ec886106ee384a0ebc05505f213249a3809b03ae5f0c1228f7886ef21fc0b081b90a45091602a84c90136099cbe181971d7d075e02a809b0a5e2484be8417b89ae01520a7c0cf02f6061c2e64055829e12bc017809b00aa00d442281d706ee1c8c2018f53089a0912201c2f9005e026c297852d1af606e477987150622148c21c8e3286ef152c02a814f006a00bc04d8f8b1dce4fc418887cd2abe20c420d840306ed152e02a814f006a211417c802f089611a41228f8b06263d1a122c09b0afe4e144158881005e14bc29687230a3e1c5477941d780aa053c01a802f0136075c122875310620ddc201844b1302048c12d8e668807211417c802f0136100c3918c5d1d09100e17c802f1f160c4c62e8f46848b091404d4377805e026c79787231e71075e017809b1c461c8c7174055895e0be4139802f013614bc2968dbf1e3a3c4438881d91e0201543e6887d0a4606e46bd88bf1c1101561398dbf05f2026c0178f1d1e2207647808711095e14bc29681d70a4606e46bd8e0900aa0ade72088c283af026c0178f1d029e22143ea97c880ab026c3c282731b7e0be40178f1d1e2207647808469029e382402a8c5d1df50156299853100aa102c2a583152691053e257800705f209cc017809b0a5e14b40a78dbf1e3a3c446b6871103b23c0423483750372075c2918e091c8222120ecc4532f61075e297852d0372075c0ec852300be21f4418885d08065f141bb8f0a829f2304257800705f200bc52c8f8b1b1620e4711804106263d1c0498d7b03ae07640a782b6907300bc7c582f9013600fc1898f47012611a45298f2f01c2397402c8e4110712966460802f0136296401f87231b2e00bc04d803f0e460384733819704b23b2252cc02f013601043918e2f031a365a460c09b04e600bc6f38ddb08b23a1c422803f2c7d12be4608a5904e612bc17c4a5982220be2460c2f904e6230452c47238afe1c8a460c03511820be252cc1111b7d1d4e20d8405272a1d4a4c0c09b0afe4e14415888105f20c4cbde8f4714ce3cba460c111108b026c2bf8273005e379c6ed872388b21c8cbde45299b1611646cb4403812602444c043138cea2114aef42f9813600bc7b58f5f05f23c1422c97bd110220ac3ae42f98136135c70c852f124213247ac427394b2026c0178f6b14be3d647af871108063c1417c827306263b6a139c71108be14b42948881114e220c460827326912b8e0e488db917e0c5446d4a5f9ebe117c7434a5995c6026c52f803b0af211749c2882b1102296441787d52faa3b9a571cae709922b8c52f809b160e3d04be2886110fe29647a34b0795ce297c04d852f0a6214b42328cfd08be3dd449097ce95e314bc298852d1a392b9e52f809b15ce117c7884ae79e225ef444287d52faa3b42571c09b14be14cc22b8e8b10962204bde8f1108ae14cc745884b11025ef43c697c509923dd202cc5330a620162219c0850a6614bc2194a5f805e297c78e84d71c5e00dc7c581c915c510ce22a97b308652b8e01784d71c5e026c2648f7f062a4dacbe24a678922307252fc09b005e297c7bf97c50f1a20acbf08f8a94bf00bc7c5802f013614bc29697e108b620ac440852103925f1a52cc45f2f79260673a97d31e0112be0898d4a886714bc29684552f6d100e297852d2fc2116cb9e42f989a2386204bc419083e3cbc04b8d8a8517373c7af845b1e0904b69ca8402805f014c146809b025a0a24146809b095e0a2c2c683f5274200bc17c8dad1b7226046e442f981362b9c04d852f0a5a0be422a8ed7116e1c540e687d31106148a17cc09b08663b5c70988b705f2073446d44338a6614bc0428433109e1e943ea9487117e09d2145c289051636fc01c8ae285170a2452f866b00d22964583828b039a372418897a494b3376c7a3845114cd12be144828d01362bc452f866b095e01a42488b0b0d9e3c44797955f083229647c34b0b8cd601a41448b07051607346df8dc30622557c20c8a591bc10a2e7688db91d52116c1454b07960e3b446dc8e710afe116c6314b078a5e14b438a8523110a1f5418897d51c6636fa52fcdcf1cf23b6c7af8f050106160452f4af1851a026c297852d0b1a0fd49d0802f092a3b6c4808f5f0e2a148c45b84398faa2212096c44b051204b46e78e791db600e4bea87d30f4639ac7af412d8512112c2338471025a299c6df8db9087236ca533c03915c6299c573cf471cfa26047734ae39cea3c047688981930222da533d7e1104a38e441883112f723b5a52fc45b039a10ba4e4c419080526c63c288252ae526069b897d291fb11a452948f9807615ec70844058a6614c402a841b080919d622797ba8137026c7cc8df91edd026e1348f6f0cea367413381971d95025e5298097013519d66fc8f9889631d3c25883488c8326044d883568c7b190447c8053069e19d452f866f0c7a09644e491a48c7b19041a7805311f219d452f866f044a031c47e85690c7a0ed44df4a5f94be0b0233ac641069e19d452fd8610ba519d61a78a0f188e054c194858710ad19061a78a5f30c2269c4db893f0c8e1c5c50786412aae19d252fc053058208a41a793c70e8e4e1c160893d14bd) (ReplayFast.packedGroup 6 0x6eeaed80c702a6060c003849706a61034330822510f619c417a86a502460a1c15d818f032e0d3c0dc866b0cde06ec26e864303ea1cb4356829a83eb5c5c324970f1fce07acb9285dd090e0bb40fa82bd0c9260fcb878fe703d65c9430087bd115222ac03b87b9102605041d4836f1f7907d64be983f07565c942858cee82df08942e684a110f61d7a0a9c00702a637b40b8816f0d4d054eaed81530ce21984021818103ea0acc252847d10f6081478c84a1041220320a9c0071b4a054c3388e250cd619bc02182b308fa038443d975112b226dc5a9863d1a22191a25dc4f72ad512be146872e890f03241cb86fb0f1e142c28b8c2087575c3c7f39725307e07ac2ee8601115222ac44188130756148a228c2b3049d11362cc904688731dc458b44338d1e0c9a218c6fb2e49102e3308356880b017425041d3973e074c55c414f8092053a0b5c45902d5100e01996fe841f083c3ce8e44878b0f145508ad10a1e2b5a1d8cb69158e42ec56b4377876a13fa1bac4a309050b8671c922c84173e0c2c382e10d6a065c26594a503264cd442b85a30c6e0af425584d9063e0bacac986650cda190410588230ad10b969fd853485c3064ca5285a30c6e001c3bd85cf0df2028c29b8089057a12acb0681b70ad2010c37842cba6f61e52145c02305c20a12122d25104ca4182056c689015a4c6c58d81e2815b1a34056423394160c3cb8140ad9cf623ec3448233048a0ba41728015003a02b2122c6890632091213ac291020a0b2a122c153044a555ca1388fb269a50a42e688e300860c6c030834a800b00141d841ef800a4d420ecc0052b49075e002889a825b001444b40b18f420c3c058410f80c24d4c12840ad82e60d4a04dc2691f7d016619c89bc805f161c2b98294800b0164002802f012f1694a524005800a3cbc002802f04ea001402c8f27025a3ce404b93471df61164017875d104a2174bda828a80b3001402c80ad1e69016602c810f013609a478b410f80b200bc0f78f6503ae386408781d883df00bc26c80ad1f0e38a40f784cb1ef107be02c8035012e5ed43c6882b0eba30ac225844d1f2625ec7a640ad84d20166017824500b2065c1ba84d91aa61d74412885d2f6a132c6c24059848a001404b802f0a5e01646b08ebb1d6607bc0bd818d1d6e02b46ff847509963b2475f84872f690dd66bf80051ae6362c04b844b0a5211344bd8d7885171364706405984ce016213ac4cb1e55016600280971e6a3d9402c8d90848b00bc12284d5032e3abc1338f16848b00bc26a8d6c83eb05ec056410fa8f2239a056c10f000e010c05641ef812623f2056c2972d9a28e4aed4059821e010cbb44005805e132c0f780ad0136001404b802f0a5e14b4785841908363de46c2812d266a043c7bf8e5700b220dc41a8881109219d47a0846906ea06e47ba84590a4107be002809b03de3c2c04b81f51b0a0a340cb8f7f1eea3b8475f84590606542a0fac005013607bc78589b1080907be265802e82f702340478742815b00bc00281d880ab03844d34005813600140178403000a5ed4433885f0f761e2402c8e490a6614c402a8f171dbe16646b6840b032e00041848eae80ab4cd40174005800a20943c2885d2f6a02b2002c52f0a620154bda84bb097200142a483eb0832075c70c8e29025a38bc6158e2280ab217c3c48055015b272402c802f015a05ec99a84d91be105ee0c68e28815b10140eb8d5280ab217c3c48059080a00bc02a80ad1b224cd46ab40ad80aa217c3c48059005e02b472893351ec902b601f805510be1e2402c8097015a038473040ad80b2025c070812d1cce30ac056412d805e025c331961b08ea287c52d40ad805e016499a8e5c812f2bc41bb817b015a04b429681ef03ea091413a8b45012e2ce2122c17b025a0af4056852d15862ae404bc45b0516091404b86631f0d09d60fa85310a5a04b40538cfc83eb07bc0bd84a3183907be0298439015a0f8c0bd84b3087612041bb874103de07d439c852d04ea10c459c8a7328f62d9213ac1d7025a3b5c13a84331dcd10e625a817a8863075c09681c7039a388a1bbc1d703c50be63388356851702b4096845108b63d1a122c0ad025a117422d8f8a82f705ec0eb8e1882f700bc0bd81d989963d620bdc0ad2f6a218443f83e3025a14bc296828b2f6e3d7a056c02f09aa0be4096802f1e0a3c441bb8f170b0e19bca1d8e49015a3c0412288470f120164bad8efa815b3c44782802f0e8207bc0fa87391da207340bd8f1d08be076438b888511021e9445380ad28f618120bdc46702f5100e26c8e0886ef09a46b68267032e3aba189c5370ba10be6298852d19bd09ce1878e9e848b1154bdc41d98a5e14b40e687170a49075e26c802e825b00bc09684d91b4504b66e7802f0a6614bc04d8dbf007e04b422581d71bce119c6e484cb1baa5ed4430878d109220ac21885472709075e04d8dbf007e04b4225802f03ae0fb2096c02f025a075e412885d2f6a132c6ea412d825a372404d8dbf007e376c6158de7005e162c6e7866b2baa01a45a581e702f717a450f937e825b376c04d8dbf007e0c4c6f3844d051236b4be98831104a1d7204dc4d5005d015620c812d113100be139802f00aa5f5c139802f02f6026c6d1402f85f201549a384c903ae00bc04d82691ef1026ebe1809a805f075c02a82f90992))) (q (ReplayFast.packedGroup 6 0x12fc2df827309d23ab4bbe43c18156268c29081232e1d0cfe2c683f5067e0f02209c30f0622295a19fc9b5067e295c98590e1023a2b2a19fc581067e0474383826921b90cfe1349158860f02ac2c683f51346148426484d5060e4c0413483c0860f0c1c26480ab134614847d8826921b50c1e05589a30a4213241838455067e14c4292433fa5e2104c971430789ae047c0fa81c9039a0b2208fc4d703c502ae0078521024614a47f3400f8a22003a000c7830f720002007c4d50992135c29080ab023e576c24284130bf21cbc19f84b9060e6144193800f09790cfe26a84c909ae1484055811f2bb6121420983290a460cfc980915526061c1492a45238bf21cbc293852320e24c2c135925c8a4f0ca447a800f88264d7c2b7800f0e22302c22983ad04d23f1c814803d16990c1e26a84c909ae1484055935f023e576c24284130ade12e425e800f060e0b24bf1816f11863f1c3ea93f0860f00f45a693dd2e1d003e2098a57001e4bb41349058801f00f408e804b0bb613ac1838051001e022c1ff828723a512f625e85238cee26d428fd34311861f549f888bf1f9912e619f930104d2419219fc33f14ae4b9494683ff807a0c3cb11433f8e220cfc1ff90512dfa3f2a1ffc33f0e2200cc1348e3b25c50cfe18a83112241047e08f905b04d24bc208fc0f1176a1c4422b8d33133e06e4036833f0ad902ae29084d709aa02ac08f8bb517160ffc38896ed08af3f24134914e87ff295c2be811d0e0e4a2208fc0ab08ae135c29084d50826576c24283ff0972047c52b81c903c607d208fc3f70af21c4408f96ed228a09a47e344b9897212fe7db826921c912e62fc88dd07ee047c29690cc823f1c4433b85db09d6313c425883111421e3444088a30bbe12fc25c851f0a4e17fc35e811f043a2a521ffcc8507fe12f6838826926150ffe1ff9469117e0bfcb9280c527ba440a1ffc7cd10623a2c973826920a502ae26b84c909aa02ac86c915526064bbc45f84132bb61f34970848507fd02ae1fb84d50992135c290852308ae12f4055852f0a63104c13490508a5f452c57192f28157135426484d707ee148429180ab0a4b09a482d40ab89aa132426b845707ee148429184bd262209741348fe120d614947e597dd117e19240558ff8897b09a47d844578a42115c1fb84bd08a6117c296c94904d2105c7d784911f59115e1fb8521097a321422b826920ba104c8294529aba615447324525852622ac28887d5117e3f2a291c4bd21b6455c9808ae3260d14862c485a50ba113fe7488542898700dc0188fa6815f130c05744e181a2291a24cc4c90a05125e1648713179111f6612928687cf05e41f3858926be112c2cb934708da41cc0ad89dd0e262c9c2e986490c0a22ac3ea947088db1624a224431acc212621f3c15b07cd10b638b928887cf4d1c14692ff14ae00f4176928908da4be4b1192de841f1e8c3dc81c908be3182057cab306aa2a7204dc09b08e6272a04dc09b022612740bc81e681371324089849d02f2020c057844b2ba6163c04d88f112b6117c1f39254815f020c107858f2ba61194089849d02f202ba0ddd693037502be1188647136e0c3c0574231a48a09748c4420f841e026c041823107cf0474abe42318142227c46d420f822612740bc88f112b5077e01b81c9041d026e04d902302f2044c24e81de8137020c018925d11ea0ca491181cb013608c49248413247e0f9c85681e303ea2bdc22f841d24c6138493043e7a68e165c930872f12da10745ff423191ea4974118859724c625b471d4231a4ba020c91181cb215a078c22a81f48137488c92e808308e611c40f192630e5e2362041d10f1bf2444c04d83e7221a443c1188083221e044c24b847d086212042164231ab7e08c224bc3e7221a443c3378d4304610f9e218910b222211f483d845b221e0f9c324866b0cde44548898419277e20a445284970c090f9e218910b221e0f9c20c8df922250f9e23e907b08624444885845b09fe3efc887811301060f9c118911508fa44448848b3503c60a3c38b8b3f05425d8c16044ffa216106ca85826904b6444c874943b0b0e23d227bc4c92b2510c688784310cde13da218d10f222610c404d44f78b1250ec0bc8c6881571f4c3d187cd1062109c22a95ed015623b224bc717221111f61f391130136038411843e79bf2443a0b3c2a92e7d020e1f380832216011c413823081070a3483d828921ea020c1f391130aee11f42258497166a059a24bc3e7222610648868123046111f6029842d0cd6443a1f3c7ed07ce199421644318462044c24e442d896a443a19bc23d11c21cfc19b43ab8b5a345a19fc2b102c10bd697b871325f10ad63bc8a1483eb07d45a48b410d7a0af453682b51646084459942b5857607d65a48a2b168e07d45a086bd12e2234441082f5056a2c8a17ac1f512ae280a0facb3313c22c8c0fa8b48856b2ccc0facb4500a629b415a81f5168d0ad611082b512962b920fac77100a629b4ac0888f116a170c9dd82af15c9077eba39260837745cc12e91f282df0c442c086772fc613ac45e88c310ba1f5421684be815703e449c80aa82a7054c0c1818f032e19c433080072bb6031c0dd887b044a23ec0ef8353094205bc037833f113906ee43d95db02a6060c0c78197044a19bc24b812303762134acd80dd0aaa190c19398510861) (q (ReplayFast.packedGroup 6 0x9540c68197045e020c033806311ea045c478844b0c36174c538922f2ab64982117c06700a608bc30f8615096908be0c08193032e014c12a8985045e186c31086130f02001c66e82c1054e059c258894c845f019c08bc0530929019e0298007031a065c031811700ce268c2c6849d0c26369c6e0406780c6065c0c6832900c6065c033818d11ea045c0c0822f0c2a183430d80532c1a12ac0038cff130a05245078cdd12ee172403080e1288a094c527855d1d5a0a246fa422f8566019e029822f0512019c160425580c6065c0c68328845f174c0318197031a23d408b80532c1a01c414682c10652553412a822f089658245ee425597f62f8c5438bf717f21ddc3c8422f9f3632ac133955b255d045e1468117031a065c04180631022494caad9228822f06340cb8063145a268c23b84c90ca9018e289819700c6045c4d740638cd6044c259822f00c6095402e83e10e92119c3988524845f045c0c68113032e144c11787450cce1c943c084b508ce132c28083a30d1216540f186950c8e0a24355974f09c60f14b288387136e0f64bcc8dfa874708bc0898667096a1c942258197022e144c26a952705da09d671c85ea845f08bc3358255822612d2117c22f0cd6119c0cb8113022e162c00394190c26369c1d1422f8cd63d3a08bc0e100c2162c0cb822f04ea064c0c6933509aa1a545a584cb0246177c225861b2a4e0bb4b6882551202045c25ece39255d095614482ed0c36112c029823b0bf212cc1f0846701a2081415381b10a060b046f193c70eca09543b18bfd190212f4170425580a6095408b8def0b92171c5ab8c83073234f212acbfd078a1aac27193d12f325dec10c8aea845f08bc2ae85cf04a9177e5a58123099606040c9818d032e1354029960d01c201840b38495051208bc2ef82b30576093c029858b0b9e549c6f181e3120207d44ae9609093e03445b683b3163a5a9416e85e9844225022efc1e32fda5f6c2d845cf8ac61a244bb45bf856656aa2d8c9010fd607d22cfc1491512301c5bb87e917951666366859e8b2f1bcc31a457f8bde1cba1f7d537015a275a1d8c597001e0af42bf82bb07de05e402383f500fe12742a9819300ba26bc32385692bb619c40d684050b321adc98f8b6f13060ec410885b087df0aec2d68df909aa135c000857f07de1cbc194883f139916b65f4846d2e151666ae98b092bb658342a9858f12a610122cbc6610cbe18ec31b8be929c626ba14ec29d095909d613a97148aff15fc335832d0afd05be0b7913a8a5f078c297457f8b1a4d7c9d085ef0a5d15b62fe8a2282f704340bd96cc804b0c2418180248ab323d41948148878f0f1ca588c308aab433caea895c8a9710f425a45498b0a24222a3c65f005d14de0208039217914ce0e681f48a6301b42d5849e8a5f24040fa452d88be07d2294c3270be1149e23295da8a4b0b041168197278d148e15e97cc8a4305e4023807f00c2147e0cb89b68a2b136416445138416174a275c66b075d12fe164830923d910160318404897b045c39a821d097a33d455e84bf0a36358a25ec5c5097912fe55e8cf12a522e8a25eccf316760e641ac8b92897306bc4f1415180a605420ebc85b03ad125e1f0849e88d709941a789cd08a737e4815444d8cca4eca216c1e3287207d21ecc3d9061e0c2490f43d981060c0c16443c18db61b4c595437196b20a846fb433f89661c9c25a4331b0120c9c0a443078ee61db469e42e78d7a084215fcabd157e2ae455482bf14d50b56817928f04d6487215bd05d0c2e4bd2139c3ad261100061398197000109ce13989cb000109ce00095d1021a12744d7426185c637cc173411185062ed2060c0c125ed02ae1e6878080634a1c90891e922a24bfc16a92dc8003000443d84d7000200c426a84c904e602ac060d28325de4be433b851e80634d7c2a993b7001e135426b84c90002037413985972ba20a1c01880ab8182054c25a4031837215bc01880ab085a335422992de81571c4466a8453164e49e48a08b4d25ad00c648292c5058e1c5c0188d3304c100062cb84d50e5e0004037c05302c100069af85590aa2132426b84d52ba2012c00780010a060dc4101820500de38dc08882b104a25c6c43280791769000613984c90b2e135c26a95d1001e0004055830720ca098415b9070860f02ac13483ad18323352000c27326be15bc2cb84d709aa5744025800f0002132426b84d52ba212e2000c2870002098415b907120b241d4800808b08a613ac57c97aa856f00f433b8315056e41b4829844d13710ade18a8677056e4d22130ca571f9a3f1c7e782611f8905be20e914e80030f6414380311bb202040b7811d05a60002018c905058e00cc0b78677169a147a000c001061e2eda000c03104721f3400087d282df295c16484970cee147c0b7841d21f22bf48a2416f82de44e2139d35f0ade13242cb84d709aa574419f8273260902ae055846b0a2a144c66a40ab999a0cc4674400f89aa003c26b85210156165c9af856f060e14a419fc33f2df60f048ae82691fa10f0601e8b4d261209a4837433fa0ee09a498643078992003c05585970a424c14294827384d241a20a2c06d2e4902ae18380ab0b1a0fd400984d713464c4429084c909aa0cfc1e081450b025f8c5a688c30faa5f547d082692105051652b8bd3023a0c3c0a287b70fa2) (ReplayFast.packedGroup 6 0x16341fa84c9024910e64d1858d005610e46fc866509c510e626b802b04ca020c13489a300020cdc93085810992495c08e870713990cde19b8cfa88630ec415e8179093a25621f2c4ab0ad258340db438586fe0a3a172c3730471082e2c284e2826f17d431f40eb8036004c03f40b598920d5465440978afa2702044cdf9000e02242ae85630936172a044c513011200ac2a44089812e161c35a82ed09aa144c0448587288a112c71c8e76812f022426a84d90a26112c2c387030d622914a5285d3288a168c2d08649005e0aec05180b505922c0c01e8d991d6902263f680890cde12d2044c0eb294a5e8c26c81e3026e025c9de84cb1c6a082c04489fa8417529426c94270d62168c35282e50ba5025ea5285610aba025c2c38a33026f136447d40eba94a16842b097a30aba169c2d1809709aa161c21884cb13f613642e9866f041619b41f2834f0dfe11fcc0c954d146606b451f80d1026e0e14b2880a101d610e41d9896717bd10e647796a5163a10e416e40eb81d626ca23fc5d30cca5e8c23f8609277a0a3a23fc5d30cde155ca5284310ba60f941a78665041619bc32484d90b4e025c26a828705760ddc4d98b27259647746ac8e768883155429744318ba6287ca5285612f46157404b84d50b0e19bc01786f907ca11041a78377057625f20a5c14b0f3d0f96a5285a708fd0c4eaab83e483bf0a1c7f64195823a077a076c5850e5d00be01785a70cca5294397402f857a16940cb834f0cde00bc32f80072f461994050877b0b6a022415982bb0b621a5426a85870936025c18986f911de1bd40c181950862286410a80d10d6227cc36d80ed00ee10e445d8b5520b903b60769627154910c60ca81830b9a38dc7be93b70862340c0db86a2886710cc1b545a58b6211fe10588de805f16c423f865f000e5e8c7c1866f0ef6161c01786f90b4a11042abc4d509b2326c297447f88fe155a2d8c6650e5d155e332866f09050a2e145871e8a8f54bc01583ce89bf1ccc39e865685b30b04a6f9715095907a601584e280f32e3c45d8b9e80d30ce4710402b80a601e426f806905b2135c0f1890103d200ac43282af06d22bdc56e8b0114c6155c57f41e983d201e60cb8078893719b42a3418984fa331203cc66b0cca186c159807906ca06244c4899e8313186c33482b30c3217bc0c782bb032a060c4cf81b30cba0a341c08189274616c20c4c3b31a6a0c1203cc669133e0aec0c785ef0c361864159818909360d3c19c80530e1a052403c88ff1a12177e2e489268937267c20b898903660c144f2418985760dac4cf86190c721d3430d85ef031e0aec1a7849b1a860ce40c497eb30a2005c48285e68a630814a9f4065849e019429842f9896a2d7417c441b883628ec807441b8836107c904459d893e11a425042298efa08a42ce45cf8ee60d74b3a459f84fa378a08fc001023d15fe358857e8b3b0abca864599992a0e7c59e44bd8ada248a19ec62b0eea531a182d037031a32ac18290370b16593c031856d067a099c25e4305860a24622b6c56d206d162e0cb90368adb065c2b5c0e1135d0c1681b8305032e593a2accc0515122ddc06b84388a4b0824ad5451d88e60002280c57d1fc9138e5f4943b2e1510061768b6086f3183caab4057836e015a19bc26704ca3ed2185c40121c509b6c278e14826f013c09b406786f20c2c033423d8432029c2b641e989aa01a20a9c76b166e4e9207ec4e301fa1f94066815281fb138c1598b950fca033464e80c7197e02840298aaf02aa32442e4807701fa03fc3d3885310f632d49f58ca70c725dac7e4902b0ec20c3c5f640fd81ae30dc62a823d04da1f743eb87af27aa1fe407e81e9066d0c6e1b2831a89c71f940668c9d00a62abc65e8cbf0b8a02dc063828d05820a1c6488077096a174c495905f124a12ac070875888fb21b43d784e503e607a408043f38a3a55b41cf9522869711f49444261af4651146d38c4281bf0ce406f41db97a22a5c5c087e9184d02ce2f78155044a014c00383f3055e4f1c31887470166076c9c38a3d065223ec18f868911c502ce003815507e618c40c08225278e1d1c15785ef01660d2c0edc0e129c60a3c2ad81da816708941f98053000e055431880b304c21c34029812f12790986029815507e6001c31882af2b560aec2e989a7025e167a059c4ab04c20b8c059870b018e15a21f9c15503c6089415d85d306ce0da42f781550372014c06684b530aa23ec1f982870e1a29c497d928523ce483c1dd92f48963520c9c3449591ee0c0c247447784460884559440389ae0c9a1ecc599128d0e8e3b78e3e82ff04340bf40c38406030a03ec20500f902f62f680bc860f1ddc18340ad8bde02b21b9c0410805008e011859c8227044cbb440b3840a02ca1a4c56b06e50d163ab875485e70f8c3cb41ad840a06b212ac1ab113908260b9820880fb07e403e4185800e06120bec04902f908be02988d6816707e405941e785ae0d120d8c1c703cd064e133914e822f020c133825921e5019e52b887305e60de2031c19700ce0aecbb185d300c6296c15794e3142d018e0cb818d00ce112c15d806311ea045c2e9828d05120ca42ac8a7116c6240c36a92fd229e479cbea81c72efd045e0318197031a064c03388f508964f1c3a382bb0ba6060402988f10966119c19484dd0f960d240d8827480cf))))) (q (q (q (ReplayFast.packedGroup 6 0x14645d341dd99fe310cb7b81dd128e0b5c74741dd86c231c20e8c361167903b6621834f01da048c48788de81db0af45548c91044203b458f8c950a86223c3d6888b10a24f34446886b191a310c67f825f0946263c31c81d116421d8403881030297035c0a541d18d7a088405385191c2a040413580d103e207cc36b84a103a21394213811d03ba118212fcc8b057a2aa411085430f22222412f93d5042751fc0a5c2b3171d03b66218cff08da0af41a782b301da266c23f9387128e2fa4b0688d529c503b61598c4302e633fc003846d057a0d3c13097a30b0e1624b3580ed03ce237cb06814b050a5b3414740ed98860d3c67f82b3000e0984076858706860c92076c5872cd64e1c4a3821301da0ecc0de448988da0a3a23fcc4308da0d3c4cd938717d210fe070828e829733fc00182ed0896542a079c007094618e421f849f01e6052a238c3611579107e2cc94e7167900860108d51083e4a720b7cf29032605bc7e4446d8056018c335866517d10136238804c889b2a5c548850d151d111e25f8303061e020a1f3c5810a010f763898096875309647f4438988b24bd21c3c3e300250dbe0448864866701b44d7433198665b9462242f5800e0cca175c48f15810b663958fd8858f187435742b7adc6194a158d689198d013626a804c84f70eb4abc41e98542111a0edc8b105e9004e009819389ae000a086c28f003654e2060c4850981004e0018013008e209c001801302f227a204ac57d0471012e0c980828027004c001804b17d25c2c15987a880972c9c0098003012a115c4cf82a105220ac4032802b010217742be899f00960304831810d04721f349a581b304ee0dbc1b6900b0672580a086c30f20550306015808104d203041879284818309a42ee857d04721f343e9934b0f7209e40d992f5001a585a040d4cb25f5012e45f87cf114a1f4c3dc87cd26960c542ee93ef04f22e2c0068081009606cc9c9844b2712033a04ac8f3002502465f48089003901968f382691fed005e7e4825b21dd004e001810d002e16b40158091133e06cc00985510aa6163c12982512e36006c19c8163050a014c160891318520e240d4833117e2177c4f240138b5a02444cf81b30026019400882530912093c2ad870d050a13540b18489064e5c54015833100a60b0416c8673263228145f884fb13ca1b6c4a54065850e13542d6802b0e5e2194048899f2fba06cc0f180952bea2404060971b00ca13dc68940c195ee2c141638715056d02562d6802b132d004e2d6802b002502462d6802b0b120254009c013012202744cb4095800e16b4236858901121744bd185d3050a0aec29485a306fe14d200bc10d0006005c26a8be90182091404a81bdac82486a060c5890cca07a204ac01d164e03047e488b70fa222842648094818300744328b270af208e413287d1010622849bb84c924950076831826524a5005e08680030056005c044801d20e62774060871312e5030601580170112219406083e7051d0306044802b069e174c15e81490e5e2e0454b8bff01ae0aec03b892d17e500762368002802f00ac4cf81b3002e0ce42448251003a157433f82eb06da115c2648c030aee030445881cb077100c619c83cb079a388200bc053036600ac14780310582244c4d0838702c2005c26a832682c30334000403180560a3c029870d133e06cc1e582bb02c60f341b480b31bba05240b084d503b600c43898717149a4bf209ac827135d04360018179127627a2001c003255e09a41339039032e48a2019c9c7103623241ee400380664ac404492b30006475c1439269217a5f543e788a50ba619248679380806700ac914806304ca40e2001c03300064ac4015922904b2099c8d293b3255d00ce00192b1005648a43328c728007113409a8033207249a423f810d037a48a418180030a924aca001c5dd0afa1c4c289934b04f6000c04082390fa21f3c40788a507524e4c0dc844b29ed144e389880b11460ea49c981b9089605ea0dec0332072062c09a4033826a144c09a81bd217a49a40aa8033089a177445b87cd0f9e4d2c452827b27260204225830180a653da0dec033089a57049a587cd04d24abc04492b3116e49a209ac135207206f41329228837b44bc0de92af026a09a481c41bd869e11342ee857d0b6a02249598315117e1f343e887cf2696203c452827724d21c4cbd483b9074a18b40de8592826b065c897803d089a17742be9229061208e43e6934b2b8209ec85e80810a92001c021912f007a48a418482390f9a1fcc959856106024aac9018135005a01844df444d86da14bc2aa844d0aae15849558329272d15869599403225d155e24d90bd00921134914826504b240e441391a4889b14bc1b6844d062e518c0c583391ced11362aa92b30a5e0db489788bf0aae1f343f9844d032e39da2abc8bf0fa22284aeb92ab26ee49a22aac52f06da0224344854924520c6433d97328a930224639452fa4060dbc934451389b24aca24dc0a108ff17e4c14444d86560ce43a59202887352a442c946c824b04944088d23089619ac21c8585287627f221cc3f51441049669182bd07ea288409285852876250c22d901d04b64632074c0e924710fd60318d22866f018c092d01527c611346a2404d8872268c000802b024a37e4bd684c9066e013483382672035049621c89a30002) (ReplayFast.packedGroup 6 0xbe1128155005e017e0d4805f0b2a5182017c1350192112c23682bd009618e4017976b0102011cba5402f826e0324225804b0c720af4255813502aa00bc04d86710cde1a2ca2181510b2a13aa0a8c6390192112c112840504aa017a09bc0c9057a127409a80e107e904d609a822502aa0af451e4135805e0af409a82b30a4a538c2ae84ab05d104d601782bd026a05cc25584b0826b0aec4c240c9844a055401782bd0956032451e82e302aa05cc15e84ab019200bc62893970962127426e40c9819200bc15d898505660822064c12f0fca0aec1d88225005e11b402580810dee1e6c31c81a90a6225f4bd18313019228ba05ac0b506b20d8461a402f805e08940aa846d057a0acc0708a3d29c60a3c48f855b13d500be15e8155044a28f417681b9000e11b4194831f0112135434481352e2e4e1c3669625025e5b4414a802f0bae020c0a087b5114a11b432480550c06253a09ac2bd048103c60448f83190d037e15e80ed015e31544fc8219056a1e4405a894106c20d6406b8b82813f325420f8cec812f11b425193b08103010c291404babb6005a017c285057a0aec076802f00865da403f81b300ba166a017c2bd057603b4021846d2ed201fc07081b300ba576c5ae84a50a6204dc31e401d87fa005e00e801702ce054406f801302f62194c06401d831a005e009801702a2012c97c80f10026010404f828701020aec06f801d057a192404b802f026a0c445f883dd00ee17747fb413580260f8c09a89dc812f012c94180130082037c15e86490e260c443c580970896113c2ee891723c103c6159815100260f8c236928725fe05e4abb409f8566054400983e308da027c8a892ff02f201aa04fc01302a2219402083e301e2027c16489dd00d604d66a188ee81e3054402592f88103020414380f113ba11b483982ed02a2004c32480410bc625cc2ee83dc81e302040a8801d0b4e0acc23682512e36537c176801301be0af43248e37089604d418b80f1048a181445587d51c6504d6236828702a2012c69740df803a022402592f9009604d406f9282826b11b402592f681bf004c0aa88650082027e324826a8097004c0b7846d026a0544025809f003a19b432f846d0316054402086491c7236646fe80df20e505be0a8809f0f6638e20a8c089003904d609a8041013e11b432482c922a21c5c6cc4135813e007409c836f1c71027e236801308b24a1c1da83e30896020400e82b301124bfc188955f02f21bdc0bd8b4310ed007600e9285013e0c4418792fd09b2453a04fc01d08da4bec009809f23ce192402083891ab903c60de80910e260912032c21f0951012e0ed834a803b0acc04085b501e2012c22b804b02a2112c2da80a1013e0074324801300ca267c26b80410bba01b425e84cc8097054406585b50096062c09a404b81e216d4025415181e216d40b781510097065c025416f81e2027c00e85b508da0af4324816f002609a422b806507c601042ee8155099a245c827416f8b6a34d40b741b380865da42b640f184ce06cc10a830f0dee03c210ac197243503c600983e3014216d407841b380260f8c2da80a1133e06cc036830f01e312f4aaf409f850e020600b8012803b11b4133925108da065ca65401783ba059c159846d07c603c400b8be9133e020422b806d08ba162ca85830f0365005e00b83250039005e00e80f107c6059c159846d03ba05e422e955b013e01b400b4179a59601b4839401d81120f8c0b382b308da07748318ee9003a5af403687f681e30f8c0b382b308da07740bc80f101123ba400e96bd00da292a00ec2152a160c6c00e40f182ce2fa40bc83e302ce077407884d9155903c62c1846d01e2267c0408e2b11f220bc3ea81b3076e483c134900a82f3063c0bc432582f21a542c181dd0072059c159846d0c920c941f4950b0f1620a417f88a50666506c19c91f6866741cc9c1831b0bc50c961f1832482f3059c23681dd02f20ccc22e824486671e2c0de417985660f8c0b388df00da1a5423681dd2b1a4b2cb5f89ba82cf0634199816702f2000c71c836f02cd0cce0b38179064b11b4867431b90ca17546fe4167832e004c0b382b307c60ccc182416788da07740b3831b07c63b3c133974a8637059c001844b050b11b421841678566004c236950b135e0bb43d9816729c612b44fd42619032148210ac46d0c924bfc831893723d507760ee821521ad077613081dd08da004c1f182850fa620b4867875c850b004c2c183e30a6e08e2135d47107ba1f442a68b5e84c30c4485941dd8ba6434c0ee85d31715085604490d3171607761338197214505960a49531065e041c1e38bec820b0ef40dc8ceb130e14641cd839108f606745fd8c6f07b2310a04cc0c30132085200ccc4302ca0d3c07685d305223f6412382490542378c0b98ded05b6014c08281d1096a00640ee85d30766273212fc6292855077602984b5051e032c05d9557063507462e98be882cb05940708063028d059662182db02e6014c07685d3069e4e1c0f3890b0eae074407a8cc504fe07dc1448e032da205920e8c5d3096625d20b2c3b3136d03b6076836119da074415e807101da11c40b2888f0f5a21e41598ba283a303b46218173069e37b40e8898f19fe2c941b08ced083e33d20e8c0ed188605cc1a78ded03a22c7c15e847119fe029c0ad942d03ba)) (q (ReplayFast.packedGroup 6 0x3d8410940a380e62c840298c911552005c2518c89014e052c858407980a62aa400b8e15275232242518c8a80e701cc1b28079069e03e40298ab9167233b45fc821f0436206c40f87af023a028c66f86bd0379028e07c80791672014c55c8073077a2c7c00b836517f20e6c676834f0436207caa38ce30146128c08540a380a62ae466789ab0ca101e607c8073069e014c55c83bd163e01e443a8a4680f303e40298079157101ce0d0807280f3035c0a94073877a01e4076877300e603e4029938729f62ae411d82c3043e30bc40b93d510062ce40518cd728fe054a051c21f002e18e42518ccf014e291c0f883f319de1dec051835718da1b8c1c8819e823b4ea400b8b3919ae38542518cce80f303e467640758cde005a039c0f900a62ae4676877303420ef407686b701f2005c10f8079185e1214251881b103e333c5068cdf167221ac46487af014e3854523807500e607c40f980d30272020c36f847d09ce04743c388c4827304e40ad94b717f106860b981a080f30ef4076821f185e1dcc07c8cd700f2258a0dec8c919de09a43b34079902e4f5440d88c90ee601e20d0c02f1bd9054e1598b9e8217087c1de80ed0792207c448810b19b655ac66b410b843e0ef407683c9102e4f5440d88c912c601e615983bd01da22ec03c8ced13a6337a082ccef01f30ef407688ba81cb088464840b9820a2cec07c8ceb1426042c15c8abb017231bc072827119e503960858bfb01f20ae455d810516762c94bb08cd1096a0a3405381dc8173042c5fd80f906d203e41578ba105722aec06b810b17f607ec620815301720414ba68cf106b2039490e41538d621cda085c0f9045a042c07c8153055e02e4082974d1676151c67983a119e2174c1af921d079a01a45d9410b82a6041407c81a119e20d7c08541a1a83e151a0a9c0b9020a5d3459d80f918de0e540a982c5188233c41af83672439054e05c8105167631bc1ca8ce519d64e9c40388910b6e33c2082c0b301f333ac05c8ce5020a03e4285812f19a103e607c810519e233ac649819d06ba15fc5fd4105820a01c40298abb19d6324c3bc822301722cecba6815304da33420a9cceb192602e459d974d02a603e607c8cf3034233ac05c8ce50a1a512c64941a199260e4c1ce8c6f17f606a4c094105992633ac05c8ce5000e0414668850b033a512c1a781a11ba211ea0d0cc9300a6041467580b919ca3344285819d096a2aec3bc81bd16760684053850921a22fec1469760837b0d3c0c5c1552851041605c8105031602840668280831733ac05c8ce5020a33cc2868c9301f2512c1ce96d117f503e667580b919ca33cc28680f8820b33ac64980b9020a1f9459d974d02a72c945fd839b2895041605080cd19e2324c05c8ce516765d340d085cf164a2fea07ccc9308f6512a072cb3b19e60e6463783a117f607ec6208ceb0172339467887c319c102e605c8ceb037a33cc082818b19a2054c43d8b3a8173062c67580e5192604140de8cf301f202e425981db133a2cea0edc51b250502e60de8cf3031633ac50980b9296a2cecc1a8c6e837b039464981b38de606569fc802b2ec504160728c93020a33cc37985c10b2e4fe459d8bfb00560e541e78c6f03f20a241c5410581ca324c0c58ceb10f62ceca898399111231bc9ea82af07f62e8413780d70fc24e9466c94b519a103961de80e5020a21ec23d410581ca21ec59d839b020a2fec5928cd08317014c55d417988da125a0b3c02b1fb104de1b1872a8193022c22e803b07c6028411d80c9057a40bc21681371fde0a846a182bb11ee32242668ab7173a11ac2ec9056826f14e409ac4d92069032622e80a104760a3c13782a11752014c56280d705321fbc3d7810304423412045c269010b4a3c0b382c9026e0324936808b010a487c0159295026a5c3c0bc91d12fba23dc47c8829114a1174a8582a100a6290417f864923f600c4160417982ce0b240458085243e00ac94a80c924da14e409b413582ce04d41644167810a487c015929501160324936845d007615ec0508c0f11d204fe41787bb15c210ba064c08b250a03242258465251e49f426b82c9032a132494540c989ae0b2404580a1010a487c0159295251e303c0f1852c811742d40458085243e4a1401592950a3a04fa045c0c9010a487c942808b08d2014c07182c9007a00ac94a851d24da0a1c1f691d1098a38e426593b705da28940cb970f2b261a2433d40c9a50a022c234805301c60b2494b955b0191038e0aa891681174a1404580c98a3a49b2045c28701160b2494783e3010a487c0159295075a032409a970f1c56134c0f2408ba51e4744042921f00564a541d6927d1dd600fc1f68825105220c445295ed1caa13bc276934b011615ec2ed81c10486153c469862b0e1e038c99c81ef117222bc42d93d51006540c14f958b0cfa0782042c16705920c2404281791c7249b2042c08502f204fe9368459251d021694a846d02ce0b240bc926d007e4a14029818b0896119c23a928f24fa42d460784b3090a02143dd89ef027e0c3408e929709964a2a042c085105e213c21a8c1083170a34947817924da059c16490b5181e078c22d81f482f314844e7416fab7e23da0b3c18d139d0546151827d0fc504de26c9296826b01140c58827136d032694a927d251e4a5c388875d13ce20a2040c2cb07d9) (q (ReplayFast.packedGroup 6 0xb0211bc053096508be02989068457014c541421b80a62a5a10bc053150908560298a90805b001c016421380a62a8a103c053153d07fe003829483f3014c53041f180a629ea0f7c05314f907960298a7e83c3014c56a41dd80a62aa20edc053157d075e0298ab8837b014c56941a380a62ac20c8c053158505fe0298a8a82ef014c549415380a62a6a0a6c0531501052e0298a888273014c531413780a62a6209ac05314d104ce0298a74825b014c532411d80a629da08dc05314e5042e0298a9c81f3014c56c40e780a62b6a072c053155d038e0298ab281bb014c53740db80a629e2064c0531555030e0298ad68183014c55a409580a62a3a045c08b0011021ebf783b280a30fc45ad403d9fb20224b9083a92045007e003855b0ac61054519854b094100268158009204a007c0269032803f0024812803d1f4e114c042902b0ae240bc22f801f08ca40a42ed8051010e40d438886071146134441886c52059021e004902509b6014601e82c9098650e48158009204a007c23290290bb63e9c817845f1c8a1e743d2883111561b14996902d099e40d200fc03d1f4e40bc22f8009204a135c216400987c600f47d3845320562734b87800900560bb4819902f010e007c0648fef09025f74150902702de40ac22983e3007a3e9c0159033003e3fbc22e803b010a15d41f4882510521e1445282930c0a40d438189fb04a60944028833901822312043c453139a00ac81980092e1e00f47d380530c92126c7f782a1058200c480282ff05fa145481a403d851a40cc229902b050e3fbc01e844b08e640bc8128041010e40d404a82c908d638e4809808105da0bf4b87870309e6401204ac28d20660a1c7f7803d089640ac8178473204a04d4043c0410e22020201ed02b0a3a4094146903308a6021401e902f08b228c201ed02b0a3a4094020828d20660a1c7f785dd0c9205ac817401f8bba0214812857508ba00ec9c184cd114605bc47b88312052500420b4009a0562734b87802b2066002400f803d05220a847f793ef1f4e14740159033010a15dc81280411c6628043e99029105a05bc1f5403d805640cc04285772056014c1c0806d007a3e9ca3487cf114a312c81480650ce219841ab80870896119447b89d0810f00ac14789c5147d01ce1e5813680cb00ac04c828e807b40ac036803d005640cc28e902513a21164817403da04e14742af401f8012273401580852e1e099c8158053003e01b4813803d0172157c2e480db0a3a0a3a01ed70f010a099c4e6802b0012007c15d803d16e622ec5bd403d857609741338053007a2a140a4836b0b9201ca01ec0d7007a03fc43c8103014208643f28af4807b08dc5f185c90291007e819829105423fbc9f782b300a62a4c15780ff00ca2fba004c0850b8a05244e6808504ce5c3c2bb825d0c92171c01590330c9619342dc85c5003e0a44029802b2066192406d89951f4e3fbc8158d65055e00241958339200a021c01e86810cfa04b201eca1d205211a407182c9007a046c3fa408780a61e9c40b80ff1a9e2aca004c02b206617748158d652656409c1ea80950f9a4d2c3c287c904f209dc4698009010e1bac20484070d82075c2464095805640cc04a8e33007a40941648473045d007e029802b2066036c4ca8fa71fde1774815806d03fe409c1e58031079a030c802814906c6093c4de80510dc6007c3e680951c6600f481282c902aa081a00fc3d50f0a1f2420484070cfa007c4d68b8481b7052404cc2a107020b041b183cb079a0aac2d58098815b01dc25d40a7800e02b4053802f1ba1029e236967d014e0af471b80ad2aca1bcc18993b70b2a012c46f8d4312d61284a7b879e815b11b439786b108da59f43978089057a029c05682bb056605fc7be84ad069e55943798313276e1a5437a877b0ae6555c3ff814f0d161c7c0b98d4301ba289406d838d136a08ac2e4807881b711b415e80b12fee081c4b5821701b608ac07289f301ce0b22072c7bf0dca2ca206dcbd513e6067442a968501b503761418149136a27cc57d86db2d0902b6236872f0626555c00380ad02aa509c47d80c7057603743ff862f06a609346a040dd88da5d8205dc7a10fe20b92053c4450112029c07086f70ef6001c236967d0ae61ab436340a781ba1ac4159844b0ef611b4ab283132aae1bd4aff8089012e039415d80cb0176136446f841708da192407c825700f224541ef8495014d03e60bb8447130a0baa072c00708da11cc14e40dd88da022407280dd08e62682072c0cd0ef611b415e80430322129c9e083e481bb1ab435880890ef6025c159844b000e11b4324967d2aca0c4c2b986f5053657fc06e84170cf60aec05d836b00f2093448a83df11ee028c0a683730bba0bdc69040dd8d6202243bd846d2cfa15ccab286f5012e001c36380070576032c05d836b052e286a053c3731ab9028e20d920724021074803407980f20aec076407980e611b4029807905762aa464880e5034205541b28b1f17c6028c64b877b07de0374c2493c10566316c6448c8f171e068c376850b01ae3e340ac8427014224d41878132814701e415d807303420d945f18c9500a62aa40728c910d365a146464079857601cc6488b2100f21eb44478b1f29b101e605180731642014c6488c8b078201e458f80731642536444493d5111a232464a8c8d0d7a) (ReplayFast.packedGroup 6 0x3ac14e82af0e8e4e1ca7185510881064e106838682c30aec196819307c6013c2e9820f060a05840ad90cf1462334c5fa835f249d083e09180bf845a02fa106c2bb0659069e13491a8834b0eb4185827308aa4baa06cc69d01b105f60c4824081b31a5c9c840c9993a03246448ca100ee17a406c80d7131503660648c9d191255ac44787ad0442040c06b8b910ee21e4464c8c9f065a5e74bff40b197da085c0be8af5043207445f780b10c5603645f181a717e6146c93d8ae9083a002a058cbe701622f8c0a4834f041a07445f785c3042e174c4c280770466083c0d288b909bd08ceaa6890f20bd06960be8af501ea19140e88bef17c61dbc5f681a505fe12845f5842709f1083e10b817d15ea08640e88bef112258f45f6420d829207445f7821716e618b40be8af504325bcc5f6420b8b8a0756566963d0e7e0752058c14917c607445f780b117d90806251801683a305f457a8be317da085c00b81492ad6223c3d681d117ca128c5f380d90bd1074610b80771c29056606c815882fb2f8c10b8077042e2fb40be82b90a86223c3d6887501fd069e5f18bed042e05245f785c32f321a54027872e834b2fbc2e38bed042e2fbc1fb8775057201dca8b417d8ee205220bcc48f00f105c611b832d08ca1cc20b4c51f2e1d0576063815c82cb11b41ba414f82aa053a0b0c15502f9043e23693b0820f11b44cd4037806e083a078c437050503be2368bd8819b055416540bb840a03ba058c2b9065d0146019815500a26124196405180a200cc2e9834f02aa0e0c0584051817600cc2e9819700a20d3c0278155037203c43f281070dde043c066832c821f06e40018a0b13de2cc2083c44b065a000400187fd141503c60a4953102ca5a3c08383c3057102ee01985d3032e00cc0aa80bb01e21f9443b984903560d3c45d832d0f1e00042e989de81e30144019834f044a055407e839728c20c1c05080f109c208940aa8a2707f103c610a839d018502ee01980f1017634dc2e3808481e300cc1a788bb14aa021205dc5c9010902c68a7830f01090146097836900660cb4120836505da013c11281553026078c0d583710886000400183771c7100ce0aa82bb00a2078c43b80a7034a06ac01981a100ea612417482b300a602c4030806d02c223dc24380208163014443b815511f600cc11282bb034201d40f180a73092031c02581a5056603c431c82e9021e1284202800f081a02c4365875b0e8a0be2058c16903c6028402781b903fe15bc05d80b1182e5c3a05dc04f029202ec19241698ac6583c5c3410f80a221dc0aa88fb006601d40f19849018e012c0d282b301e2069c248816881e318e40d2804f13360a7cbf2806d04024c7a019c15503c6029c15d887703560dac00b82b3006603f4c24878f0096031c337810f17620512019c01702aa0aec1b582ed10ee06ac0d281e3014e01441a7804f037222ecc2480c70096043c5d88c5d001e03c4b8b895f0d2a02ec52e80330661043e0aa9849058a078c43b81a505d2031c0d388fb044a14c42ad810f02d3065c18d41678ce2102a0abc0c318ae346c0b48bbe80a30554112934c809f01440ad804f00560ca2027c17906de059c0e8846d0056022426c84d50512018cb7a93ed2fea05c4146804f04661044105404f82ae013a0bcc46d02f20902105c237060a2a9a0bcc17900c611b4015820b0056018c5f4817983a211b4233823705123b32048c26d0121059e03181d10c3e11b401584e308ce08dc1a482f50ba6059c091800705c5024636d835706250146106817903a20a241468063012200ac0288233845a50b40cc94b904850836015817908da174c0e894190e92018c0488271041a0cca0bcc09108da0904119812302f108ce2368289198a0902048c28d08da08dc03183890466024443281e312022bda048c02b012108ce1c4802b07161ecc04484d504650e2e1c4802b01220e2c1c384dc871713241c58002871300ac1c4819309b21ecc1c5d80d03a10e26236823681231a540484381849209021b7c62103a3018c236832d005607420bcc46d2a9a191407a817906590d760ad816286972a3425c41a186ca06820d8c1b1136d0aa61af85c513221cfc3b34025804a0c3c184921c804b44c40128082839f0aa4120401f849a19fc358814f04aa029c015967d00021ab412082a701120d3c1b58249052a0cb400f81230b161c341a581ce86af087c08d435386c60abc12742dfacfa0b7a1a5c97f11fd00ce64e80331a0d014e03c87fe803f014c00f406580a6019204cc0530131074e02981d282f3014c0bc433f80a61132003c0071b3d0cce029849685f3014c17c432b80a611da192c0530ab10c6e00388008627014c1e0430d80a63e5215fc053057d0bfe029833e85d7014c1e2414f80a6053a174c0070d4d0b8e02983e085bf001c36342dd800e0d4a165c0071b0d0b160298b5c81df001c07742c3800e17920fbc05303ed0b0602987e6857b014c25540f780a603da15cc05305bd0aae0298aa4853f001c5a8429d80a65b3214dc053122d02be02980ae8533014c6e54297800e369214ac0071a810a4e0298bf08507014c16e4281800e253213cc00712c109de003892e84e3001c38d426d80a61b4a12bc0530ad109560298e3684a3014c740424d80a63df2122c0070535090e0038296819f014c067424180a6)))) (q (q (ReplayFast.packedGroup 6 0x7f400384d709aa0c9c0348197006a01d40564035806a001c15d80c9069e00cc05381f4806b001c0198007057603241a7803506ca22ec15d80c90322341c62286bf0422333a01ac0350592063c003403585760e34253883e800f005c03d803500960b1406280070941031601a8d4311bd021e03d800f0e62012a03dc035019e237c6a1807b010e19bc1be407b81de047c06780ef076200d423684d709aa0ca447a872f00f60312077c087019e00d446f8d4301de043c089816f024200044a2846d004214ec2994121806a033c0008b1082270aec03c80cf0002044c07681248227032461e835512f903be0678087006a237c6a18639000211b43bf877b0ce2127c182820501da5d2ca5e89b2819f021c000846d002e124c14784f52aba06d435140b78b9202b40a483391ef502b6000846d1a99021e236860900020a3a022c0012da100d60008035008e065c0228125008a065c0258035008e005c15986710cde18e4000846d09d601b429295ab29c60d0c2ad81ad010e099c13d408789261d0a022c197005e00d402280ad162a05840648a0f016e5b9404340b783da0e32056c02f03ea065c01a80450106029c15d80c8814f029c6838ccf03220b9c67e40a794525b92043c3611a0d00d603f804b010e017401a80a70e86000407784f4814f000424440878c72101201ac19705090006000804301d600d406780a70002065c00b847308d203842368df9050e021c2c88279270d029e00080350576005c0388197007e063423480e108da02241438087270e09e43598647022e26dc0e58a08810f000401a82b3002e01c40cb803f09460aec05380de806b0004017c033005d000603a80ad0002048405680350066044c05b83650576095405382870566093c09383fb010e01dc1414127814e0b4cb98412188da00d405b9717015a044c0a782ed02420b943e987b91f8624a481d4121814e00d415d80b706ca02b4089803304aa04f40908c0908b21144b924121806a02dc056814f08da5c5c019811306ca0bb415d864905ca1f3c452812708b2048209ec46d08a23f9a093c0c903ea0e7c3024113806a02b405b836500660954228970e815b005c0458035016e11cc251846900660d9415d834f014e02840898121024e196458e8283015a5a92093c04105d61aac30884bb189a0842089c0a1163e0eccbaa82bf022622ec3b18159191504867508020816f00d415d803300a6029c050808b140a0484056829280831d8c03b82ea806b04f401a82bb01da00d403a846d11be350c24a8915050e0f7c324826504ce40f40208d5d08b241b201ac46d027a237c05b8127006a112c14d89fe806b04f4143803b006a237c6a1846d0c9204fc0b5810912da181445488ab105a1f5432d93f1246505ae26c80b6827f00ec236923112d21e2c13492630112497a01ac46d0c92485c91091c9006a34546ac40b7827a237c6a1813f0112273409e88df1a8604fc044848f00760aec05380b7010e1d8c166413f86e600ec23688f5027e19240b5923304d6485a0b5d55f00ea122a09fd23112d2557a09ec00108e6005a05bcded016e031c121412b93b20742077c1b501de5572094c0fd1655044e234865881f7024c06740e9882e59b4156409d838e1ee43d180fb027900360e38e7f001a2922012c46508ce5c5c234844b004a00ec01c804107d220bc3ea818d01060f4c58c909c804b00ec2a28647104e0114012409b807606346fc803f010200e41f1846d2e2e020c179882f0362020c01d8039007e01046fc842b0f4a1eec2788ae12a75020601c83e308da5c5c01d804100c2105c03f80450106020407484f1039204fc1794081813600ea026c4a3007637e401c804d082e020404dc0790b7d02062368649008202040e0809a809b00e40208df9009a00e204dc91124bd020692284192469013623686490136253a01fcdf9007200ec026864908da020423480e1031a020c4a7803f0137191c11885db02d5020601d8081009b0cb4234803b0086044c2ca8237080a1cc43a49419048100e602680231bf2000a011c04d0076026c011809d01060cdc9188d8d037200e484f81c9245902760c6803a80730a1c0bd91cb242e112c2349227245a0ffc38b808315fa1f7c341922b23de13a40958693098d008e026803b0046427c07085ea8047013401d83372462363401c922d0252485c38b8023037e489a011c09d1b1a17ac03082a129c656acafa85af06da008c1dc802d008a020a094c0a1066e0a3a04dc04d00050206017817a809b004c01ec03b09ae026a01dc03b202a406401e804d204100f60408193203e408c01e8083117e1f4445083ab02523e9401c80090e2609ac2e286a0832737e480c4129a03200ec28e9014810300ec26a9014807b00ec26b9014807700ec027902080770f8c040901d007600f409497a08103407422c804100121c5c04081de82530c44004403b8bf227d47d281930c92174c324823b202a00ec2bd89a507d2542c412882f05da4d2c3d2881303323fb4150824100120ef41888999061e408c8018083025231441b6820d074e1c5c80e420d839a40720ccd34512f21f0406b8b7104323c220c9c5f913ea3e9480a8d5b1fda00ecbee80090326206480e4193a02a22a4455882d0faa4efca38848f0112408a0b0c20d002e064cbb18161045a05cc0598199278e) (q (ReplayFast.packedGroup 6 0x377402d85b30046093422584d506e605147f381eb2e1e17740078c6b002e3a22011c0b30046023404786a28047015c016401d809e1cbcbb0967d0042062cbb184d9000202243cf84d503ee048c011801d0b3a08dc5f4401d80020cb4507801c80470004027844b01f60cb41bb40218002013c03f80e10dee174c02e80010e5e1ab4354967d05be1df40fb401b91ee24cc01083df122a028c00bc1cb0775004612285f703fd003e2bd937d07d9001e23480fa800301d400880070002005c25182bb164a0114048800f01da315405782b50a8601dc01b400f801e135c264802f002201140038b25002e11941f1801b004650b42818041059900be15d8011008a02440038b25002e128c000802e801f005c0008011000e128c15d8b25008a0244007802f80e200bc62a82b50a8600de057888f0f5a4ea405a402f803600ba007c011008a0acc33880070946000400d88df006e08ec99589bd091e1b8c0038011164a006c15d800f163e0acc0008b2502b6020c02988bb03a65d5459c81c905a900de000801b000e004459282b30576128c07680af052e01dc06f40018002006c0178001003600dc26488df024605e201bc01b00225bd40ad817305b6001c0ba80371996048c25181e7020e1c7a01bc0790002006c00896f500760684003848f12621a142328503164a0102000c087000201140084001802200f400d8007089600042368649009624ec48e893f0c8e056c08b803711520982025c03d0566004400d820905ae001c000846d169e120201ec011009600f403c801b009a332c176800708960004236864900b2374c24089151aba0f7c32784f480b30044025803d002e001c232801102b6006ca168498809b001c2518507012d012e0548d4300360aec0768011000e008426b84d50646273c15982d72d4a0a0c58e80f301e217a201ec6ab06c20d74308403380963f9a00dc001002211b414782b3000e00f415d8033009a0bb42258649002e128c33884650cde1984043815b003619640408069064e01f41bf8059032e05a435180352e4a3f9cc1f80d117c2184417585e902ad01a626a804c8037005c3308671009a0acc000846d051e135401e82bb0022056c00384a30035013615d8033000200440ad8a43002e01ec176846d0c920acc3378671009a0a3c193837f00b2065c0b4803504d63f9a026c0170cc219c433782b3007a00440ad804d010e001c251807b110e01a400dc327086601f400d406980220bb403480eb000e005c251809b01ee239204dc01105da06dc15e8068810f001c592801081030d3c58f8007002e128c048803d001e1d8c04f82b3010206744f6853e810330fc66b8ce301022e7a026c04d002e01ec000846d056619bc338816d001e0a3c0088007000211b40ad83270902271402c8197307d013600b803d00f60044003800108da19bc14782b30ce219840ad832709ba12044e285bb032e013203dc011063201ea040c6e70d7e3b0a03dc00108da001c0b28080807b0d94008402f80e200e41f1800708960004236848302ca120404d802480370c343514011800e08040088079002e006c03a8007000211b414782bb056600bc1a7807b010e1b3419d840f007a5e9c04e82770b1e120204ec3792c1d021e0b98167069a1a442f9837f051501ee0a481d10ee65d7c10a8077142100be00b80110036510c159800108da198433880751fb203ac15e80f70d1621bc3a1401b80ea00440038017094601e420b8087013a006c05382bb00f604ac247401b813a021c00d8695057600440a481d1005e53ec04886b70256521204ec0870036001c00b84a3082e004403c80a7032e01d42369717000e112c0008dd311ee251411c84d90fa6027449940a789aa006a043c0170036001c2518417002201e403a808709aa13644ed4087802e004403a8079000e128c20b801b014e065c22384db010d029e00b801b000e128c20b801100f201d419c83430682059c05384d50929029e003800108da03ac15e893b29a220ca043c18d092901ee00b80110672001c251807500e204ac03d401b800e005c2518417002201e4330867100ea0004236872f010e0ce41a1834102ce029c00d8481009a17b407582bd29a21122053c52b08da00041c28400810f11b43978007002e128c20b801100f201d404397a72629021e003801709460004236801b010300f4240404d800e112c000846d0c92374c6c988f7122a0084449947080370aec00b80070946149c0a4807503a201341b0801b2ebe2812026c007000211b41a881e2807b000423682b309820a3a00dc93b0115004600b866f002e0044159800108da0aec4c2877b007a198400d828e807b1dec000846d137a093c37a810c8023001c00b84a30ffe000423682bb130a0a3c33886610566004400d802f0079006e00384a30ffe3f64b8c82bd009a218c2604011800e005c15987ff057626140089719004a0132008d5ab049e2734008801b019a279201ec41700f601c403b89cd091e0a0c293803d0cb20baa03dc0070896000404040698002374c2368fe7000e112c3248d4680a718cc648403d807a01c4342402f800200bc588404b8e2600d611383be801f041464b400780f60004236803511d6003c0038197006a01d403d800108da135c26a804b0ffe014c05b81a48097005c0438671001e01ec330804b0942) (ReplayFast.packedGroup 6 0x314b78404b809e0b6c2cf80f7011a1c04b128280804f01d403b809d00a2026c3c9802707ee55ac446883d2c960f8c182805f00b601740258081009b035c2f4404b8126167c0568731009a012c2138dba80bf026c3c983f700ee55ac446883d2c960f8c182801b0896024c04882ed0146013cc1296f32f3203443128695094202ec397896517f9014603a80fd0442028c04d80e300be0d3c0288da91929017e1128155052e0af402f8acf01cb5db407340e3809e03943b040758146026c02781dd01c6041403a8051052e039606089a7025e0322060c0e101e501d603a80e503ba013c048963d111a2224445888f11924f3445688b501d6275409b81ef0b3e030407685650dad03b639f96f28183081c09a80750eea08bc0608299050603b2082c0e303ba039403a80a30136015c1af810501c6015c1af81dd020f01440aa984901510416048832e81f75b6404b40f9a7de476a07bc2c703fe092413f40f3828e025a078c45f15c503be190931500ad03a618482c881cf0c7c2238056819b013c23c40bb812610ec00d40b1812a024c06640a18c8a03d42ce409591ea0ca402b407f8dea2eb2037c09b0109015e073807f0142015c3f2813880af01bc073809501620abc0f8862d00ae08740a485c52df1025602b809513b2067204ac05700fe0734b72407f81d2052407380bb0272015c0378775016203c410d81b3012a3b1c44788b500fe03ba078c14900ae039c05d813900de544c44788b5055e03be1d181f0817702ec00387e48177039c10d8057016602c4111822501de01bc05d812f10f64fcc0a58095111617f4428945f08c608ac21481a9146a565c0bf40ef80de039c0f8862d0292015c05980b104462542073c0e7012e03bc07380f11702052402b822100de5d8c1a7820a81e3039c02b806f01de05242e280b315ba146ca898f31111a17f441e8b7500ee38e4b2540ef80ae08844c6806e81cf0abc0a480e7016103b637480ed162660ac404938f0d761ae4a1540ed90061dd458986e9275660ac0ec839910121a64a06867904bd03ae35f83590b8a25c203fc2af016101be02b814900de03a405882af00fe035c2f480b481d30524073c3d100ad02ee43d833e80af015c05d89d90161015e05d834f00ae0854073976318461da41578b7b2f222fe2073c215043202cc57f40cf88ba542a05dc0cf00ae08545fc80e90b8e039c058809700a21ddc10f873b12c6164c57f87c70142303439e823b01760624137837b17b5039e02b8215055e0d9c0738b7a81d32fe403b821481cf057c5e640dfa6c2066a067c215019e00ec03b8bf8819f063410a814900ae2fe42d480b10b8601c4609819b119e233440a88b508465244bc183f7181a2decaa680ad0036112c038803907c60b84c2497630acd02ee015828e8053033c66380e300b232fc05d8b2f2a261dd419580292a522e62014c0cf198e016465f80bb165e544c44588ad1112200c28d87750522037c0738c67163a150440480290dd21b840cf93450bf616f438e40e7819e331c65f80bb165e146c0718059296a196465484270871037e0678cc701c6016405d8b2f019208f494d8c668177033c6638cbf00b2013c05d80c90562145c00d92f6817706ac02c8cbf0eea038c28280df195252d421d950f29c206bc3a78751096e02ec2508cb302465604446886b0d921c7c61d40df997e038c02c8cb329323252067ccbf01c6016406f80cf165e544407494da819f037c59280e701c62e6406b80590c5a32fc3ba832b019d039e07581b513e232cc1018cbf0656038c02c80e72c6e0d2c25b963d111a21ac3648c3b192a5264654873102462e2404d808a81cf037c65f80e300b2109c21d80e681d7037c02c8cbf01c6526c5bf80e9884e039e19e8ca881bf32fc07180590192037c43d8b2f0d862e6407381b52a3d039e02c877501c6319c4f8896e81bf013cbb040cfa8f63252066c0890609032e28e8386818f33bc0ed80b519ea55ac44a88210eea0884a948f15174a0abc64b40c58c4e5312000c00102f902e600081ce816f00040b840658002019204cc001013102d600080b8815f000427f40ab800202aa056c00105fd02a600082c0814f000439a40a38002295204fc001179d0276000968e813700042e9409780020902049c001046d02360008780810f0004641408180022e5a03fc00116f901f60008b6480f700046294079800206f203ac001034501be000817680d30004099405d80022cb202dc001187101660008cc280af000460f4053800232f2026c00118c9012e0008cb6808b00045e04043800203e2020c00101cd00f60008bba806f0004576402f80022c3a016c0011a61008e0008d368043000462c401f800232c200ec00116d5006e000832c802f00046854015800234e2008c6ad032a1df434382de800f001c06380cb0092010c00a84af0d5a1ac40279557099659f4008959326ae264cc08942d003e18ba008c001065a0224088870d2d26138c19c899e800f000400e804f0e5e022435486ad2ec259f401082870dfa005c120836b02e6008c3e282a70702091c008829505ba024c03780fb000e10f4016844b01d2046400d84570e1a0f6c0014023800209040448287198a08dc4cf40178dfa0074027872f01121aa435697612aae59f401082870e060abc3be952f13260f2c0b180b30586))) (q (ReplayFast.packedGroup 6 0x8401c8267002e56ac04d829105424af407c90c0802f0abc1b4822d278e1d1c3a295e502e6013c00b4021800a557a00fc05706d2013c009801d000a026c2f583af2a15004e49d8013055e011c009822d04ae026c002852100c60f8c00e8071051e007c06381970072253c133825909aa1c4c8e3401f80c61df409840138a220f8c04b80b7002500760108197003a007a00cc097000a0062010c09b04ce03840428303069e032c02a8274802b0abc00a401f80e200fc04d924e803b01c42da8267007e15aa00dd0f304b63f3a00bd4e30ab61a7c21f4015aec6002c0b180bf29c627ec04a401180665c3a005c09b02aa063c0c6800509b2013c02b80ef0d9e1cbc3b18be901760d2a002c011000a00041b0975f002200140058091012e00540008361185e026c00b801b047e01e200dc27d000202441b08c2f103e1ebc0278d1f003d005e00085c9002e046c10983910109005e34a800101220d84617881f0f5e206c3fd809d0b92013c03b801f125a1f1c04281f3047627ccbea96df0fa21c0ca1b88a1140e30b42f08334802b00041b085c92c4d001600b80110b92026c0028071010a065c0548039089606341688082800b001402b8017001600442e4809b010a00543b8801b003a2234a6c401d91920c4436e401b855e006c01b804d00d1006e197822103f218b406f80dc802b026c00885c9010a001402b80170016007403b803b06ce0054586807d055e1fa45754015802e00442e4800b000a015c04d8085003a01dc01d8367079a08b41d0801b00f600541578ddd2cba00f200dc0110b92002c00b800500ae026c042801d04320e8403b876f2f22417c00d82af177d006e00d809b010a015c1ca82af00fe2e3200ec04f00f2046c157876f07420e540f280c304261ca4c25869502a61afc5cd88c6800b005c00580110b92013c04d8e6306d2182c92f901f00ee0abc0428021003a01e40f280c30c5a1c241cc8005042607ec0a9402181b607e40348713068d007610e832f0082146c92c401780220d7c02b815b002e0d3c116809b02c650b415782d8802f063404d80110b92002c1a7835906be015c00b82bd045a013c0c0801d278e02543a384d5270e038403082af1386094c14780b10ab64ca40f4401d869e039404a401783f6021415795ab022e005c0968adf161a3bfc01740178396191a005c0b30022172404d800b020d004604d8021012e005c2e3801d0046004400b85c7005a28dc10e853d0e7a189431686231112223c0a688710f5a01dc0148e15304a0fdc5d580d109420f5c21388cb177100b600b85c7013609445de81e10c5a01dc10c947b02064f4439987690f561e9c69d883d27aa21c4212842327ee0f8c2bd83f7060a006c049844b090a1e6445188312bda232c0d98d2c8023021400b8023009e07140e6802d04a22ef40f093d1020201dc38b87ab0f4e34ec41e93d50e5e108c5b883f704760042016c50f0a365be43168bc303662ee2011c11d15de3bfc5b3401d804202cc04b4017809e008c022804301ae01dc11081030f5a223c057853d0efa1cb4379802d0a16143c00b8229003900860288023055e000445d89d906aa5b940058021003a167c1c8808680a30164148809b00a601441a782af00b6331404989ae80b700041aa89d906b6002c2e3804f00b631540f08b671bc631fc73694b3056e201440f873d0f5e0dec9f7801e80b700042e3809b2c7a5b9444787ad116a0304ba9805b0216378c155405b80ee007c9f78ffc80a7016402982af069e0a8415282a30136000407d800b13b23f644db818d2ea2050a02cc2af00020cac10f81e080a7026c15782a1054a0a8c2e3800101f61ddc1e488bb0b26383c63f80851036207c0f0862707260e3c41e87af00ee109400f845d298901462e38051055e0002028c777079222ec48d881b03c234643ec807718363312013c34f06d20d94013819d014e075c6768bd7187d012e0e18d44801700041ad80570096002c02780c0809700041ad805714a2026c00d8974805301dcab0401f80ee03fa005c34f052d0006051809b00ea009c02b800b013a0d7c00f805313ee04a464880fd04da01dc3908ca7000208ec77787dd0fb61f643d788cd116638540148652800300044f98084803f002c03a8221004e015c1af80a3003e075405a401f84420d7cb60832f003d00a61af865705521cfc313862901b21b62005c0750146026c0278cbf00b200a464a8cb900ee002c064801b0a16004c97d845d0da1002e64a80a300ea009c02b8cbf044201643ba872100ee5e445cc8ca90c8a03d40978ca9005232e402c877504422cbc5aa8ec7121a002c3688a371e62223444580d5014a1cf4313883d279a13e42138263094204ec1fb83a1001e1082013c075014601440488027197e01640148c95165e1dd4bc8872119722d5403b8b9919523b1c00586d1146e3cc4486864501ea223406980a50e7a20f427c84271d46128441883f7104a0fb4210402780a2024403a80a3004e324405a81d51dfe00645c7402780a2024403a80a3004e012c1fb805300ee108c41d8843107a21a43d888b302065bc40f9873f09ce32ba025c02700a2024403a809d00a61c846539791172a03d43228b2b05da026c398849f084e02ec00d80b7196a112c21e804b186e315435f807701d613f446788cd0f5e210445a80ff299e) (q (ReplayFast.packedGroup 5 0xc00080132e2e001c0aa815d064e0b943e987b900ae1ac40aa81b9019600141a780b306ca060c04b80b901560a9c35182dd049625f41a28141017a1e82003c00f0012015c04c828f0196000c12a80070d620d4c002834f004e259c4be40118022022400080132abe00b4744802f1c3e0bec4d44011aabe00c2003c00304aa0014143805700020c9c0248301030a001c047955f15e6027c1578072801b004c7f38949019e00c2004c2ed0011002e00580568007112c000800301ce03bc04484db004a0bb471c80168007003400a82ed0896026c002950b00060f341578363019600c403989bd00da16ac102859d05de167404980cc8007112c17680052a16025c04d8365019600c499580a10126000a006c001001a004407787190039004602b800d0036002e00580108037004c13382690075003604d828f002a026417680050026007c157827d001e25247f3857d28d21f4c3d1809b05da112c006801b063a0554bb383b2803f0da404b401580ae002604d800b00022894134800880230004033808900290026000801300120c3c17b8fbc8003000426a80110016026c00880570826003a008c00101960bb404d801300420ef4027801f062e0c64032931107ce08e4007801b002225243e881c71c0d0086009801f062e0c6404d802b01e600d400d8fe7129203c4b92401f8002135c40e80018136008400f8023055e1f14000400f8026022a000c01f0042008c1578057046a000401580132e1e3f9c018830f059e0e7400d8689030e054414781eb029e1774225800e8037004c00d4021803e0c5c18c8021000a0bb4aaf803101323812010c01f05da0ce40108030803f0064005801e804700a40058022806300c412d81a68063004c74140238046025c018802900ae004c0198089082611bc00282c900d62552019c023012e00c40148057002605a4187801b803609a408a402f802600ba014c02300560bb418c8317000a025c1de83630062026c014402fa07e096c8d5402d80263ad2014c01302120b943e8880f11420dccb878fe7002200d41d2836d2bae557c13586a12e222eba012c00b012a022400f40238046002c04d801880470254044801d003f004c02b801f01060c3c4e6401d8112006600b82ed0041005e009804a802b0bc456440138136005c0cb8015002600740388063007234fc002897d090600942404017802a00041ad801900ad00560cb82bd002e0bb401185b504ba099c0c68083062a0bf400a80290376464a014c01705da005415e80291a4a5092014c2af0a49008e0c680170046020c187806e8047005c00fc30301d1005e00f805706d2013c009801d00e2) (ReplayFast.packedGroup 2 0x4f0006000400d82ed00150006002800300020224077400580ae0014003800309b60062003c0030002039a002c003000203ba001c009000a000c003828701960042003c0050136003426a80570002100a001c09b0012015c04c828f0196)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37659 : (runProg 6 (evenMask 217) (s37659,get4 s37659 0) p37659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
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
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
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
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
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
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h40 h76 h82 h84 h86 h88 h94 h100 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u76 Z2272 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s37659 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,Z6792,(R u1 Z3 1)⟩,⟨(R u79 Z746 79),(R Z4548 u124 124),Z7588,(R u79 Z746 79)⟩,⟨Z1785,Z5551,Z1785,Z1785⟩,⟨(R Z2775 u22 22),Z6124,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z194,Z3746,(R Z6894 u40 40),Z194⟩,⟨(R u86 Z1057 86),(R Z4811 u124 124),(R (R Z7712 u40 40) u94 94),(R u86 Z1057 86)⟩,⟨(R Z1975 u110 110),(R Z5704 u112 112),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u49 Z2930 49),Z6338,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3998,(R Z7100 u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1298,Z5112,(R Z7837 u110 110),Z1298⟩,⟨(R Z2342 u110 110),(R Z5809 u124 124),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3175,Z6539,Z3175,Z3175⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4374,Z7330,(R u108 (R u76 Z600 76) 108)⟩,⟨Z1492,Z5430,Z1492,Z1492⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6004 u40 40),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R (R Z3316 u112 112) u124 124),Z6668,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3619,Z6827,(R u65 Z27 65)⟩,⟨(R u15 Z767 15),(R Z4606 u112 112),(R Z7641 u94 94),(R u15 Z767 15)⟩,⟨(R Z1841 u40 40),(R (R Z5582 u112 112) u124 124),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u86 Z2799 86),(R Z6154 u110 110),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨Z247,Z3792,Z6973,Z247⟩,⟨(R u88 Z1156 88),Z4840,Z7740,(R u88 Z1156 88)⟩,⟨Z2029,(R Z5723 u124 124),Z2029,Z2029⟩,⟨(R Z2988 u42 42),Z6444,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4044 u124 124),(R Z7122 u94 94),(R u1 Z423 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5138 u100 100),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2370 u42 42),(R Z5856 u107 107),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3203,Z6566,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z622 15),(R Z4416 u124 124),(R Z7351 u94 94),(R u15 Z622 15)⟩,⟨Z1519,(R Z5470 u100 100),Z1519,Z1519⟩,⟨(R u113 Z2621 113),Z6030,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3376,Z6713,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3658,Z6847,(R u18 (R u1 Z45 1) 18)⟩,⟨Z934,(R Z4690 u107 107),(R Z7660 u40 40),Z934⟩,⟨Z1918,(R Z5614 u100 100),Z1918,Z1918⟩,⟨(R u127 Z2849 127),Z6246,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z287 86),Z3848,Z6998,(R u86 Z287 86)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4871,Z7768,(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2115 106),(R Z5749 u112 112),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3030 63),Z6472,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z4166 u107 107),(R Z7145 u40 40),(R (R Z482 u12 12) u42 42)⟩,⟨Z1381,(R Z5159 u107 107),Z1381,Z1381⟩,⟨(R Z2478 u40 40),Z5882,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3244 63),Z6607,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z685,(R Z4464 u124 124),(R Z7393 u110 110),Z685⟩,⟨(R Z1627 u24 24),(R Z5506 u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u20 Z2660 20),Z6064,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3458,(R Z6737 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3701,(R Z6867 u40 40),(R u65 Z117 65)⟩,⟨(R u20 Z979 20),Z4753,Z7686,(R u20 Z979 20)⟩,⟨(R Z1946 u40 40),(R Z5657 u107 107),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u88 Z2895 88),Z6283,(R u88 Z2895 88),(R u88 Z2895 88)⟩⟩,⟨⟨(R u15 Z318 15),Z3880,(R Z7033 u110 110),(R u15 Z318 15)⟩,⟨Z1273,Z5091,(R Z7804 u110 110),Z1273⟩,⟨Z2204,(R (R Z5776 u100 100) u107 107),Z2204,Z2204⟩,⟨(R Z3097 u44 44),(R Z6511 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u106 Z504 106),Z4326,Z7294,(R u106 Z504 106)⟩,⟨(R u20 Z1412 20),(R Z5185 u124 124),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2533 113),Z5983,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3262 127),(R (R Z6640 u40 40) u110 110),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R Z4514 u100 100),(R Z7461 u40 40),(R (R Z721 u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5531,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2717 49),Z6091,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3521,Z6773,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3596,Z6809,(R u1 Z8 1)⟩,⟨(R u79 Z750 79),(R (R Z4568 u100 100) u107 107),Z7602,(R u79 Z750 79)⟩,⟨Z1789,(R Z5557 u124 124),Z1789,Z1789⟩,⟨(R Z2779 u22 22),Z6131,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u1 Z212 1),Z3758,Z6919,(R u1 Z212 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4817,(R (R Z7717 u40 40) u94 94),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1990,(R Z5708 u100 100),Z1990,Z1990⟩,⟨(R u113 Z2947 113),Z6404,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u88 Z385 88),Z4008,(R Z7107 u94 94),(R u88 Z385 88)⟩,⟨(R u18 Z1302 18),Z5116,(R Z7849 u110 110),(R u18 Z1302 18)⟩,⟨Z2347,(R Z5813 u112 112),Z2347,Z2347⟩,⟨Z3186,Z6546,Z3186,Z3186⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z4384 u100 100),Z7335,(R u108 (R u76 Z604 76) 108)⟩,⟨(R Z1496 u94 94),Z5445,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2570 113),(R Z6014 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3320,(R Z6692 u110 110),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R Z6831 u94 94),(R u65 Z31 65)⟩,⟨(R u79 Z787 79),(R Z4616 u124 124),(R Z7645 u40 40),(R u79 Z787 79)⟩,⟨Z1873,(R Z5586 u124 124),Z1873,Z1873⟩,⟨(R u63 Z2811 63),Z6159,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3816,Z6979,(R Z268 u22 22)⟩,⟨(R u88 Z1162 88),(R Z4849 u100 100),Z7746,(R u88 Z1162 88)⟩,⟨Z2072,(R Z5730 u124 124),Z2072,Z2072⟩,⟨(R u106 Z2997 106),(R Z6451 u94 94),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4132,(R Z7127 u94 94),(R u65 Z440 65)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5143,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R Z2374 u42 42),(R (R Z5860 u107 107) u124 124),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R Z3225 u94 94),(R Z6576 u40 40),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z647 79),Z4426,Z7359,(R u79 Z647 79)⟩,⟨(R Z1525 u22 22),Z5478,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2632 113),Z6040,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3393,Z6721,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,Z6853,(R u65 Z66 65)⟩,⟨Z961,(R Z4704 u124 124),Z7666,Z961⟩,⟨Z1923,(R Z5630 u124 124),Z1923,Z1923⟩,⟨Z2859,Z6255,Z2859,Z2859⟩⟩,⟨⟨Z291,Z3860,(R Z7009 u40 40),Z291⟩,⟨Z1242,(R (R Z4890 u107 107) u112 112),(R Z7779 u40 40),Z1242⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5753 u100 100),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3037 63),Z6487,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4176 u112 112),Z7151,(R u76 Z486 76)⟩,⟨Z1390,(R Z5163 u124 124),Z1390,Z1390⟩,⟨(R u49 Z2511 49),Z5954,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),(R Z6616 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z689,Z4472,(R Z7423 u94 94),Z689⟩,⟨(R Z1631 u24 24),(R Z5511 u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u20 Z2667 20),Z6071,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3465,(R Z6741 u40 40),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3716,Z6872,(R u65 Z128 65)⟩,⟨(R u20 (R u18 Z986 18) 20),Z4757,(R (R Z7690 u40 40) u94 94),(R u20 (R u18 Z986 18) 20)⟩,⟨Z1954,Z5662,Z1954,Z1954⟩,⟨(R u88 Z2900 88),Z6288,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z334 79),Z3884,Z7056,(R u79 Z334 79)⟩,⟨Z1286,(R Z5096 u107 107),(R Z7813 u110 110),Z1286⟩,⟨Z2295,(R Z5782 u100 100),Z2295,Z2295⟩,⟨(R u63 Z3128 63),(R (R Z6520 u94 94) u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4334,(R Z7300 u40 40),(R u15 Z529 15)⟩,⟨(R u76 Z1432 76),(R Z5189 u112 112),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2537 113),(R Z5988 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3266 63),(R Z6646 u40 40),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4522,(R Z7472 u40 40),(R u15 Z727 15)⟩,⟨Z1735,(R Z5536 u107 107),Z1735,Z1735⟩,⟨(R u113 Z2732 113),Z6096,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3536,Z6778,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3603,Z6817,(R u65 Z19 65)⟩,⟨(R u79 Z754 79),(R Z4578 u100 100),(R Z7616 u40 40),(R u79 Z754 79)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5572 u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u86 Z2788 86),Z6138,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R Z6925 u40 40),(R u65 Z226 65)⟩,⟨Z1129,(R Z4822 u112 112),(R (R Z7728 u94 94) u110 110),Z1129⟩,⟨Z2004,(R (R Z5713 u100 100) u112 112),Z2004,Z2004⟩,⟨(R u113 Z2956 113),Z6412,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u88 Z395 88),(R Z4026 u107 107),(R Z7114 u110 110),(R u88 Z395 88)⟩,⟨(R u18 Z1306 18),(R Z5125 u124 124),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2356,(R (R Z5824 u107 107) u112 112),Z2356,Z2356⟩,⟨Z3194,(R Z6555 u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u76 Z608 76),(R Z4400 u107 107),Z7341,(R u76 Z608 76)⟩,⟨Z1503,Z5455,Z1503,Z1503⟩,⟨(R Z2593 u82 82),Z6019,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3326,Z6702,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R Z6836 u94 94),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4644 u124 124),Z7650,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1892,(R Z5598 u100 100),Z1892,Z1892⟩,⟨(R u63 Z2824 63),Z6164,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z273 u22 22),Z3827,(R Z6984 u94 94),(R Z273 u22 22)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4856,(R Z7752 u40 40),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2080 u112 112),(R Z5740 u107 107),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u106 Z3010 106),Z6456,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z449 65),Z4140,(R Z7133 u110 110),(R u65 Z449 65)⟩,⟨Z1362,Z5147,Z1362,Z1362⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5866 u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3229 u94 94) u110 110),(R Z6588 u110 110),(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4448 u107 107),(R Z7373 u110 110),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5486 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),Z6054,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3399,Z6725,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z88,Z3672,Z6857,Z88⟩,⟨(R Z965 u84 84),(R (R Z4714 u112 112) u124 124),(R Z7671 u40 40),(R Z965 u84 84)⟩,⟨Z1931,(R Z5642 u107 107),Z1931,Z1931⟩,⟨(R Z2881 u24 24),(R Z6267 u40 40),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z300,Z3864,(R (R Z7018 u40 40) u110 110),Z300⟩,⟨(R Z1257 u17 17),Z4897,(R Z7792 u110 110),(R Z1257 u17 17)⟩,⟨(R u106 Z2171 106),(R Z5758 u100 100),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3073,(R Z6495 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u76 Z496 76),(R Z4184 u124 124),(R Z7156 u40 40),(R u76 Z496 76)⟩,⟨Z1395,(R Z5168 u112 112),Z1395,Z1395⟩,⟨(R u113 Z2525 113),Z5958,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),Z6622,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z693,Z4482,(R Z7441 u94 94),Z693⟩,⟨Z1659,Z5520,Z1659,Z1659⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),(R Z6076 u40 40),(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩,⟨Z3493,Z6746,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z141,Z3733,(R Z6880 u110 110),Z141⟩,⟨Z1037,Z4763,(R Z7696 u94 94),Z1037⟩,⟨Z1962,(R (R Z5670 u100 100) u124 124),Z1962,Z1962⟩,⟨(R u88 Z2905 88),(R Z6307 u94 94),(R u88 Z2905 88),(R u88 Z2905 88)⟩⟩,⟨⟨(R u79 Z343 79),Z3903,(R Z7064 u110 110),(R u79 Z343 79)⟩,⟨(R u18 Z1290 18),Z5102,(R Z7820 u40 40),(R u18 Z1290 18)⟩,⟨Z2312,(R (R Z5786 u100 100) u124 124),Z2312,Z2312⟩,⟨(R u127 Z3152 127),(R Z6526 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4356 u112 112),Z7305,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1455,Z5419,Z1455,Z1455⟩,⟨(R u49 Z2542 49),Z5994,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3270 63),(R Z6652 u40 40),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4534,(R Z7571 u40 40),(R u15 Z732 15)⟩,⟨(R u106 Z1756 106),(R Z5540 u124 124),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2743 113),Z6107,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3543,Z6783,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R Z6822 u40 40),(R u65 Z23 65)⟩,⟨(R u15 Z760 15),(R Z4586 u100 100),(R Z7634 u94 94),(R u15 Z760 15)⟩,⟨Z1821,(R Z5577 u112 112),Z1821,Z1821⟩,⟨(R u86 Z2794 86),(R Z6143 u40 40),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3769,(R Z6935 u94 94),(R u65 Z237 65)⟩,⟨(R Z1150 u24 24),Z4827,Z7733,(R Z1150 u24 24)⟩,⟨Z2024,Z5717,Z2024,Z2024⟩,⟨Z2976,Z6426,Z2976,Z2976⟩⟩,⟨⟨Z406,(R Z4034 u112 112),(R Z7118 u94 94),Z406⟩,⟨Z1318,(R Z5134 u112 112),Z1318,Z1318⟩,⟨Z2363,(R (R Z5833 u112 112) u124 124),Z2363,Z2363⟩,⟨Z3198,Z6560,Z3198,Z3198⟩⟩,⟨⟨(R u76 Z612 76),(R Z4408 u112 112),(R (R Z7346 u40 40) u94 94),(R u76 Z612 76)⟩,⟨Z1510,(R Z5462 u124 124),Z1510,Z1510⟩,⟨(R u49 Z2597 49),Z6024,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3345,Z6707,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3651,(R Z6841 u40 40),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R Z4676 u107 107),(R Z7656 u110 110),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1897,Z5605,Z1897,Z1897⟩,⟨(R u127 Z2840 127),Z6236,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z282,Z3831,Z6992,Z282⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z4864 u100 100) u112 112),(R Z7763 u110 110),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2104 u42 42),(R Z5745 u124 124),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3019 63),(R Z6466 u40 40),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z459,(R Z4150 u100 100),Z7137,Z459⟩,⟨Z1369,(R (R Z5153 u100 100) u112 112),Z1369,Z1369⟩,⟨Z2470,(R Z5870 u112 112),Z2470,Z2470⟩,⟨(R u63 Z3235 63),Z6595,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z671,(R Z4456 u112 112),(R Z7381 u40 40),Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5501 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u20 Z2654 20),(R Z6059 u94 94),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3418,Z6732,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3684,Z6862,(R u1 Z104 1)⟩,⟨(R u20 (R u18 Z972 18) 20),(R Z4722 u124 124),(R Z7682 u110 110),(R u20 (R u18 Z972 18) 20)⟩,⟨Z1941,(R Z5650 u124 124),Z1941,Z1941⟩,⟨(R (R Z2885 u24 24) u40 40),Z6272,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3874,(R Z7023 u110 110),(R u15 Z309 15)⟩,⟨Z1264,(R Z4901 u124 124),(R (R Z7799 u40 40) u110 110),Z1264⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5765 u100 100),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3093,(R (R Z6506 u40 40) u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4316,(R Z7167 u110 110),(R u106 (R u76 Z500 76) 106)⟩,⟨(R u20 Z1403 20),(R (R Z5181 u107 107) u124 124),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2529 113),Z5968,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3258 127),(R Z6631 u40 40),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z708,Z4502,(R Z7449 u110 110),Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5526 u107 107),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2701 49),(R Z6086 u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3510,Z6767,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3739,Z6885,(R Z163 u12 12)⟩,⟨(R (R Z1046 u17 17) u22 22),Z4767,(R (R Z7705 u40 40) u94 94),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z1971 u110 110),(R Z5678 u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u49 Z2921 49),(R Z6323 u40 40),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z353,Z3980,Z7079,Z353⟩,⟨Z1294,Z5106,(R (R Z7829 u40 40) u110 110),Z1294⟩,⟨Z2321,(R Z5792 u112 112),Z2321,Z2321⟩,⟨(R u127 Z3163 127),Z6534,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4364 u124 124),Z7324,(R u76 Z593 76)⟩,⟨Z1470,(R Z5425 u107 107),Z1470,Z1470⟩,⟨(R u49 Z2546 49),Z5999,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3274 63),Z6663,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4540 u112 112),(R (R Z7584 u94 94) u110 110),(R u79 Z742 79)⟩,⟨Z1770,(R (R Z5547 u100 100) u112 112),Z1770,Z1770⟩,⟨Z2753,Z6118,Z2753,Z2753⟩,⟨Z3572,Z6787,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z6806,(R u1 Z4 1)⟩,⟨(R u79 Z747 79),Z4550,(R Z7590 u40 40),(R u79 Z747 79)⟩,⟨Z1786,Z5554,Z1786,Z1786⟩,⟨(R Z2776 u22 22),(R Z6126 u94 94),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3747,Z6898,(R u1 Z200 1)⟩,⟨(R u86 Z1058 86),Z4814,(R (R (R Z7714 u40 40) u94 94) u110 110),(R u86 Z1058 86)⟩,⟨(R Z1976 u110 110),(R Z5705 u124 124),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u49 Z2932 49),Z6340,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4002,(R Z7103 u110 110),(R (R Z378 u24 24) u40 40)⟩,⟨(R u18 Z1299 18),(R Z5113 u124 124),(R Z7839 u110 110),(R u18 Z1299 18)⟩,⟨(R Z2343 u110 110),Z5810,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3177,Z6540,Z3177,Z3177⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4376,Z7331,(R u108 (R u76 Z601 76) 108)⟩,⟨Z1493,Z5432,Z1493,Z1493⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6006,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3317,Z6670,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,Z6828,(R u65 Z28 65)⟩,⟨(R u15 Z768 15),(R Z4608 u112 112),(R Z7642 u94 94),(R u15 Z768 15)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5583 u112 112),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2800,(R Z6155 u110 110),Z2800,Z2800⟩⟩,⟨⟨Z256,Z3810,(R Z6975 u40 40),Z256⟩,⟨(R u88 Z1158 88),(R Z4845 u112 112),(R Z7741 u40 40),(R u88 Z1158 88)⟩,⟨Z2059,Z5724,Z2059,Z2059⟩,⟨(R Z2989 u42 42),Z6446,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z424 1),Z4046,(R (R Z7124 u94 94) u110 110),(R u1 Z424 1)⟩,⟨(R Z1337 u94 94),Z5139,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2371 u42 42),(R (R Z5857 u107 107) u112 112),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3208,Z6568,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z634 15),Z4418,(R Z7352 u94 94),(R u15 Z634 15)⟩,⟨(R Z1521 u22 22),(R (R Z5471 u100 100) u124 124),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2622 113),Z6031,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3378,Z6715,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3660,Z6848,(R u65 Z62 65)⟩,⟨Z935,(R Z4692 u107 107),(R Z7663 u110 110),Z935⟩,⟨Z1919,(R (R Z5615 u100 100) u124 124),Z1919,Z1919⟩,⟨(R u127 Z2850 127),Z6248,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z288,Z3849,Z6999,Z288⟩,⟨Z1235,(R Z4872 u112 112),Z7773,Z1235⟩,⟨(R u106 Z2116 106),(R Z5750 u124 124),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3031 63),(R Z6480 u110 110),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4168 u107 107),(R Z7148 u110 110),(R (R Z483 u12 12) u42 42)⟩,⟨Z1382,Z5160,Z1382,Z1382⟩,⟨(R (R Z2479 u40 40) u44 44),Z5890,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3247 63),Z6608,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z686,Z4466,(R Z7394 u110 110),Z686⟩,⟨(R Z1628 u24 24),(R Z5508 u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2664,Z6067,Z2664,Z2664⟩,⟨Z3460,Z6738,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3703,(R Z6868 u40 40),(R u65 Z118 65)⟩,⟨(R u20 Z980 20),Z4754,Z7687,(R u20 Z980 20)⟩,⟨(R Z1948 u40 40),(R Z5659 u112 112),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2897,Z6284,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z320 15),Z3881,Z7034,(R u15 Z320 15)⟩,⟨Z1282,(R Z5092 u100 100),Z7805,Z1282⟩,⟨(R Z2210 u44 44),(R (R Z5779 u100 100) u112 112),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3124,(R Z6512 u94 94),Z3124,Z3124⟩⟩,⟨⟨Z512,Z4328,(R Z7296 u94 94),Z512⟩,⟨Z1421,Z5186,Z1421,Z1421⟩,⟨(R u113 Z2534 113),Z5984,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3263 127),(R Z6642 u40 40),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R Z4516 u100 100),Z7465,(R (R Z722 u94 94) u110 110)⟩,⟨Z1712,(R Z5532 u100 100),Z1712,Z1712⟩,⟨(R u49 Z2719 49),Z6092,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3522,(R Z6775 u110 110),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3598,(R Z6811 u40 40),(R u1 Z9 1)⟩,⟨(R u79 Z751 79),(R Z4572 u100 100),Z7604,(R u79 Z751 79)⟩,⟨Z1791,Z5558,Z1791,Z1791⟩,⟨Z2781,Z6132,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z213 1),Z3759,Z6920,(R u1 Z213 1)⟩,⟨(R u86 Z1112 86),Z4818,(R Z7720 u94 94),(R u86 Z1112 86)⟩,⟨(R Z1999 u40 40),(R Z5709 u100 100),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2952 113),(R Z6406 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z389 88),(R Z4012 u100 100),Z7108,(R u88 Z389 88)⟩,⟨(R u18 Z1303 18),(R Z5117 u100 100),(R Z7850 u110 110),(R u18 Z1303 18)⟩,⟨Z2350,(R Z5814 u124 124),Z2350,Z2350⟩,⟨Z3189,Z6547,Z3189,Z3189⟩⟩,⟨⟨(R u76 Z605 76),Z4386,(R Z7336 u40 40),(R u76 Z605 76)⟩,⟨(R Z1497 u94 94),Z5446,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2572 113),(R Z6015 u110 110),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3321,(R Z6695 u110 110),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R (R Z6832 u40 40) u94 94),(R u65 Z32 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4618,Z7646,(R u79 (R u76 Z789 76) 79)⟩,⟨Z1879,Z5587,Z1879,Z1879⟩,⟨(R u63 Z2814 63),Z6160,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z270 u22 22),Z3817,Z6980,(R Z270 u22 22)⟩,⟨Z1167,Z4850,(R Z7748 u40 40),Z1167⟩,⟨(R (R Z2077 u100 100) u112 112),Z5731,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨(R u106 Z3001 106),(R Z6452 u94 94),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u65 Z441 65),Z4134,Z7128,(R u65 Z441 65)⟩,⟨Z1341,(R Z5144 u112 112),Z1341,Z1341⟩,⟨Z2401,(R Z5863 u112 112),Z2401,Z2401⟩,⟨(R (R Z3226 u94 94) u110 110),Z6579,(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4430 u100 100),Z7360,(R u79 Z648 79)⟩,⟨(R Z1526 u22 22),(R Z5479 u124 124),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2633 113),Z6042,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3394,Z6722,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,Z6854,(R u65 Z68 65)⟩,⟨Z962,Z4706,(R Z7667 u40 40),Z962⟩,⟨Z1924,(R Z5638 u107 107),Z1924,Z1924⟩,⟨Z2860,Z6256,Z2860,Z2860⟩⟩,⟨⟨(R u86 Z292 86),Z3861,(R Z7012 u110 110),(R u86 Z292 86)⟩,⟨Z1247,(R Z4891 u107 107),(R Z7780 u40 40),Z1247⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5755 u100 100) u107 107),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3057 127),Z6491,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z488 76),Z4178,(R Z7152 u40 40),(R u76 Z488 76)⟩,⟨Z1392,Z5164,Z1392,Z1392⟩,⟨(R u49 Z2515 49),Z5955,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3251 127),Z6618,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z690,(R Z4474 u100 100),Z7424,Z690⟩,⟨(R u88 Z1649 88),Z5512,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6072,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3467,Z6742,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,Z6873,(R u65 Z129 65)⟩,⟨(R u20 Z990 20),(R Z4758 u100 100),(R (R Z7693 u94 94) u110 110),(R u20 Z990 20)⟩,⟨Z1956,(R Z5663 u100 100),Z1956,Z1956⟩,⟨(R u88 Z2901 88),Z6290,(R u88 Z2901 88),(R u88 Z2901 88)⟩⟩,⟨⟨(R u79 Z335 79),Z3885,(R Z7057 u94 94),(R u79 Z335 79)⟩,⟨Z1287,(R Z5098 u112 112),Z7815,Z1287⟩,⟨Z2300,(R (R Z5783 u100 100) u112 112),Z2300,Z2300⟩,⟨(R u63 Z3137 63),(R Z6521 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4348 u107 107),Z7301,(R u15 Z530 15)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5190 u124 124),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u113 Z2538 113),Z5990,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3267 63),(R Z6647 u40 40),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4524,(R Z7473 u40 40),(R u15 Z728 15)⟩,⟨(R Z1736 u42 42),Z5537,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2733 113),Z6098,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3539,Z6780,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3604,(R Z6818 u94 94),(R u65 Z20 65)⟩,⟨(R u79 Z755 79),(R Z4579 u100 100),(R Z7617 u40 40),(R u79 Z755 79)⟩,⟨(R Z1814 u100 100),(R (R Z5573 u107 107) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u86 Z2789 86),Z6139,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R Z6928 u110 110),(R u65 Z227 65)⟩,⟨Z1141,Z4823,(R (R Z7729 u94 94) u110 110),Z1141⟩,⟨Z2007,(R Z5714 u100 100),Z2007,Z2007⟩,⟨(R u113 Z2958 113),Z6416,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z398 88),(R Z4028 u107 107),Z7115,(R u88 Z398 88)⟩,⟨Z1307,Z5127,Z1307,Z1307⟩,⟨Z2357,(R Z5825 u107 107),Z2357,Z2357⟩,⟨Z3195,(R Z6556 u110 110),Z3195,Z3195⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4402,Z7342,(R u108 (R u76 Z609 76) 108)⟩,⟨Z1504,(R Z5458 u107 107),Z1504,Z1504⟩,⟨Z2594,Z6020,Z2594,Z2594⟩,⟨Z3327,Z6703,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3644,(R Z6837 u94 94),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4648,Z7651,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1893,Z5599,Z1893,Z1893⟩,⟨(R u63 Z2826 63),Z6166,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z275,Z3828,(R (R Z6985 u40 40) u94 94),Z275⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4857 u124 124),(R Z7753 u40 40),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R Z5741 u107 107) u124 124),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u106 Z3011 106),Z6459,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z450 65),Z4142,Z7134,(R u65 Z450 65)⟩,⟨Z1363,(R Z5148 u100 100),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5867,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),Z6590,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4450,(R Z7377 u40 40),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5495 u107 107) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,Z6055,Z2645,Z2645⟩,⟨Z3412,(R Z6727 u110 110),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R Z6859 u110 110),(R u1 Z91 1)⟩,⟨(R Z966 u84 84),(R (R Z4716 u112 112) u124 124),(R Z7672 u40 40),(R Z966 u84 84)⟩,⟨Z1932,(R Z5647 u112 112),Z1932,Z1932⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6268 u40 40),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z302 15),Z3866,(R Z7019 u40 40),(R u15 Z302 15)⟩,⟨(R Z1259 u17 17),(R Z4898 u112 112),Z7794,(R Z1259 u17 17)⟩,⟨(R u106 Z2172 106),(R (R Z5759 u100 100) u124 124),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3082,(R Z6496 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u76 Z497 76),Z4186,(R Z7157 u40 40),(R u76 Z497 76)⟩,⟨(R u20 Z1396 20),Z5171,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2526 113),Z5959,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3255 127),Z6623,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z694,Z4494,(R Z7443 u94 94),Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5521,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),Z6078,(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩,⟨Z3495,Z6747,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3735,Z6881,(R u20 Z147 20)⟩,⟨Z1038,(R Z4764 u112 112),(R (R Z7698 u40 40) u94 94),Z1038⟩,⟨Z1963,(R Z5671 u100 100),Z1963,Z1963⟩,⟨Z2906,Z6310,Z2906,Z2906⟩⟩,⟨⟨(R u79 Z344 79),Z3939,Z7065,(R u79 Z344 79)⟩,⟨Z1291,Z5103,(R Z7822 u40 40),Z1291⟩,⟨Z2313,(R Z5787 u100 100),Z2313,Z2313⟩,⟨(R u127 Z3153 127),(R Z6527 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4358,Z7320,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1456,Z5420,Z1456,Z1456⟩,⟨(R u49 Z2543 49),Z5995,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3271 63),(R Z6658 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4536,Z7575,(R u15 Z735 15)⟩,⟨(R u106 Z1758 106),Z5541,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2744 113),Z6108,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3553,Z6784,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,Z6823,(R u65 Z24 65)⟩,⟨(R u15 Z761 15),(R Z4588 u100 100),(R (R Z7636 u40 40) u94 94),(R u15 Z761 15)⟩,⟨Z1822,(R Z5579 u124 124),Z1822,Z1822⟩,⟨(R u86 Z2795 86),(R Z6144 u40 40),(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3771,(R Z6960 u94 94),(R u65 Z238 65)⟩,⟨(R Z1151 u24 24),(R Z4834 u112 112),(R Z7734 u40 40),(R Z1151 u24 24)⟩,⟨Z2025,Z5720,Z2025,Z2025⟩,⟨Z2978,(R Z6434 u110 110),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z414 1),(R Z4036 u112 112),(R Z7119 u94 94),(R u1 Z414 1)⟩,⟨Z1324,Z5135,Z1324,Z1324⟩,⟨Z2364,(R Z5834 u112 112),Z2364,Z2364⟩,⟨Z3199,Z6562,Z3199,Z3199⟩⟩,⟨⟨Z618,Z4410,(R Z7347 u94 94),Z618⟩,⟨Z1512,Z5463,Z1512,Z1512⟩,⟨(R u49 Z2598 49),Z6026,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3352,Z6708,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3652,(R Z6844 u110 110),(R u1 Z42 1)⟩,⟨Z917,(R (R Z4678 u107 107) u112 112),Z7657,Z917⟩,⟨Z1899,(R Z5606 u124 124),Z1899,Z1899⟩,⟨(R u127 Z2841 127),Z6242,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u86 Z283 86),Z3832,Z6993,(R u86 Z283 86)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4865 u100 100),(R Z7764 u110 110),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2105 u42 42),Z5746,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3023 63),(R Z6467 u40 40),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z465,(R Z4152 u100 100),(R Z7138 u40 40),Z465⟩,⟨Z1371,(R Z5154 u100 100),Z1371,Z1371⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z5871 u112 112) u124 124),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3237 63),Z6596,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z678,Z4458,(R Z7382 u40 40),Z678⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5503 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u20 Z2656 20),(R Z6060 u94 94),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3420,Z6733,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z113,Z3686,(R Z6863 u40 40),Z113⟩,⟨(R u20 (R u18 Z973 18) 20),(R Z4724 u124 124),(R Z7683 u110 110),(R u20 (R u18 Z973 18) 20)⟩,⟨Z1942,(R Z5653 u100 100),Z1942,Z1942⟩,⟨Z2886,(R Z6278 u110 110),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z314 15),Z3875,Z7024,(R u15 Z314 15)⟩,⟨Z1265,Z4902,(R Z7800 u40 40),Z1265⟩,⟨(R u106 Z2182 106),(R (R Z5766 u100 100) u124 124),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3094 u44 44),(R (R Z6507 u40 40) u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4318,(R Z7168 u110 110),(R u106 (R u76 Z501 76) 106)⟩,⟨(R u20 Z1405 20),(R Z5182 u107 107),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2530 113),Z5978,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),(R Z6632 u40 40),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4506 u124 124),Z7450,(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5528 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6087 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3512,(R Z6768 u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3741,Z6889,(R u76 Z172 76)⟩,⟨(R (R Z1048 u17 17) u22 22),Z4799,(R (R Z7708 u94 94) u110 110),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z1972 u110 110),Z5679,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u49 Z2926 49),(R Z6334 u110 110),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z364,Z3990,Z7095,Z364⟩,⟨Z1295,(R Z5109 u107 107),(R Z7830 u40 40),Z1295⟩,⟨Z2339,(R Z5802 u107 107),Z2339,Z2339⟩,⟨(R u127 Z3164 127),Z6535,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4366,(R Z7325 u40 40),(R u76 Z594 76)⟩,⟨Z1471,(R Z5427 u112 112),Z1471,Z1471⟩,⟨(R u49 Z2547 49),Z6000,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3292 127),Z6664,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4542,(R Z7585 u94 94),(R u79 Z743 79)⟩,⟨Z1773,(R Z5548 u100 100),Z1773,Z1773⟩,⟨Z2764,Z6120,Z2764,Z2764⟩,⟨Z3575,(R Z6789 u110 110),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R Z6807 u94 94),(R u1 Z5 1)⟩,⟨(R u79 Z748 79),Z4552,(R Z7593 u110 110),(R u79 Z748 79)⟩,⟨Z1787,(R Z5555 u112 112),Z1787,Z1787⟩,⟨(R Z2777 u22 22),(R Z6128 u94 94),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3749,Z6900,(R u1 Z201 1)⟩,⟨Z1075,Z4815,(R (R Z7715 u40 40) u94 94),Z1075⟩,⟨Z1977,Z5706,Z1977,Z1977⟩,⟨(R u113 Z2940 113),Z6343,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4006,Z7104,(R (R Z379 u24 24) u40 40)⟩,⟨Z1300,Z5114,Z7840,Z1300⟩,⟨(R Z2344 u110 110),(R Z5811 u112 112),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3182,(R Z6543 u40 40),Z3182,Z3182⟩⟩,⟨⟨(R u76 Z602 76),Z4378,(R Z7332 u94 94),(R u76 Z602 76)⟩,⟨(R Z1494 u94 94),(R Z5441 u124 124),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2568 113),Z6007,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3318,(R Z6690 u110 110),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,(R Z6829 u94 94),(R u65 Z29 65)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4610,Z7643,(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5584 u124 124),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2806,(R Z6156 u110 110),Z2806,Z2806⟩⟩,⟨⟨Z258,Z3813,Z6976,Z258⟩,⟨(R u88 Z1159 88),(R Z4847 u124 124),(R Z7744 u110 110),(R u88 Z1159 88)⟩,⟨Z2060,(R Z5726 u107 107),Z2060,Z2060⟩,⟨(R Z2990 u42 42),Z6448,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z426 1),Z4048,(R Z7125 u94 94),(R u1 Z426 1)⟩,⟨(R Z1338 u82 82),Z5140,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2372,(R (R (R Z5858 u107 107) u112 112) u124 124),Z2372,Z2372⟩,⟨Z3214,Z6572,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z645 79),Z4420,(R Z7355 u40 40),(R u79 Z645 79)⟩,⟨(R Z1522 u22 22),(R Z5472 u100 100),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2623 113),Z6032,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3380,Z6719,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,(R Z6849 u40 40),(R u65 Z63 65)⟩,⟨Z936,(R Z4694 u112 112),Z7664,Z936⟩,⟨Z1920,(R Z5621 u112 112),Z1920,Z1920⟩,⟨(R u127 Z2852 127),(R Z6250 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u86 Z289 86),Z3854,(R Z7002 u40 40),(R u86 Z289 86)⟩,⟨Z1236,Z4873,(R Z7776 u40 40),Z1236⟩,⟨(R u106 Z2119 106),Z5751,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3035 63),Z6482,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4170,Z7149,(R Z484 u42 42)⟩,⟨Z1388,(R Z5161 u112 112),Z1388,Z1388⟩,⟨(R u49 Z2509 49),Z5914,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),(R Z6614 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z687,Z4468,Z7395,Z687⟩,⟨Z1629,Z5509,Z1629,Z1629⟩,⟨(R u20 Z2665 20),Z6068,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3463,Z6739,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3704,(R Z6870 u110 110),(R u65 Z126 65)⟩,⟨(R u20 (R u18 Z984 18) 20),Z4755,(R Z7688 u94 94),(R u20 (R u18 Z984 18) 20)⟩,⟨Z1951,Z5660,Z1951,Z1951⟩,⟨(R u88 Z2898 88),Z6286,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z328 79),Z3882,Z7035,(R u79 Z328 79)⟩,⟨Z1283,Z5093,Z7807,Z1283⟩,⟨(R Z2212 u44 44),(R Z5780 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3125 63),(R (R Z6518 u94 94) u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4330 u100 100),Z7297,(R u15 Z524 15)⟩,⟨(R u76 Z1423 76),(R Z5187 u112 112),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2535 113),(R Z5985 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3264,(R Z6643 u40 40),Z3264,Z3264⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),Z4518,(R (R Z7470 u40 40) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨(R Z1733 u42 42),Z5533,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2727 113),Z6094,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3524,Z6776,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3601,(R Z6814 u110 110),(R u1 Z12 1)⟩,⟨(R u79 Z752 79),(R (R Z4575 u100 100) u112 112),(R (R Z7614 u40 40) u110 110),(R u79 Z752 79)⟩,⟨Z1810,(R Z5562 u112 112),Z1810,Z1810⟩,⟨(R u86 Z2783 86),Z6135,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R Z6921 u94 94),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4820 u107 107),(R Z7722 u94 94),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2001 u40 40),(R (R Z5711 u100 100) u107 107),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2953 113),(R Z6408 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4014,Z7109,(R u88 Z391 88)⟩,⟨Z1304,(R Z5123 u112 112),Z7852,Z1304⟩,⟨Z2351,(R Z5816 u124 124),Z2351,Z2351⟩,⟨Z3190,Z6548,Z3190,Z3190⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4388,(R Z7339 u110 110),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1499,(R Z5450 u112 112),Z1499,Z1499⟩,⟨(R u113 Z2573 113),(R Z6016 u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3324,(R Z6696 u110 110),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R Z6833 u94 94),(R u65 Z34 65)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z4634 u112 112),(R Z7648 u110 110),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1880,(R Z5594 u112 112),Z1880,Z1880⟩,⟨(R u63 Z2815 63),Z6162,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z271 u22 22),Z3823,Z6981,(R Z271 u22 22)⟩,⟨Z1181,(R Z4853 u107 107),(R (R Z7750 u40 40) u110 110),Z1181⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z5738 u107 107),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u106 Z3008 106),Z6454,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z446 65),Z4136,Z7129,(R u65 Z446 65)⟩,⟨Z1343,Z5145,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5864 u112 112) u124 124),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3227 u94 94) u110 110),Z6580,(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4432 u100 100),Z7361,(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5482 u107 107),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),Z6043,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3395,Z6723,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,Z6855,(R u65 Z70 65)⟩,⟨Z963,(R Z4710 u112 112),(R (R Z7669 u40 40) u110 110),Z963⟩,⟨Z1929,(R (R Z5639 u107 107) u112 112),Z1929,Z1929⟩,⟨Z2870,Z6260,Z2870,Z2870⟩⟩,⟨⟨(R u86 Z293 86),Z3862,Z7013,(R u86 Z293 86)⟩,⟨Z1248,(R Z4893 u107 107),(R Z7781 u40 40),Z1248⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5756 u100 100),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3062 127),Z6492,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4180,(R (R Z7154 u40 40) u110 110),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1393,(R Z5166 u107 107),Z1393,Z1393⟩,⟨(R u49 Z2518 49),Z5956,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3252 127),Z6619,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z691,(R Z4476 u100 100),Z7431,Z691⟩,⟨(R u88 Z1650 88),(R Z5517 u112 112),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6074 u40 40),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3488,(R Z6744 u110 110),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,(R Z6878 u110 110),(R u65 Z130 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z4759,(R Z7694 u94 94),(R (R u20 Z995 20) u24 24)⟩,⟨Z1957,(R (R Z5668 u100 100) u112 112),Z1957,Z1957⟩,⟨(R u88 Z2903 88),Z6292,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z340 79),Z3886,Z7058,(R u79 Z340 79)⟩,⟨Z1288,Z5099,Z7816,Z1288⟩,⟨Z2303,(R (R (R Z5784 u100 100) u112 112) u124 124),Z2303,Z2303⟩,⟨(R u63 Z3140 63),(R Z6522 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4350,(R Z7303 u110 110),(R u15 Z531 15)⟩,⟨Z1447,Z5191,Z1447,Z1447⟩,⟨(R u113 Z2540 113),Z5991,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3268 63),(R Z6648 u40 40),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4530 u107 107),(R Z7567 u94 94),(R u15 Z729 15)⟩,⟨(R Z1737 u42 42),(R Z5538 u112 112),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2738 113),Z6100,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3540,Z6781,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,Z6819,(R u65 Z21 65)⟩,⟨(R u79 Z757 79),(R Z4580 u100 100),Z7631,(R u79 Z757 79)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5574 u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u86 Z2792 86),Z6140,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,Z6929,(R u65 Z232 65)⟩,⟨Z1142,(R Z4824 u124 124),(R Z7730 u94 94),Z1142⟩,⟨Z2009,(R (R Z5715 u100 100) u124 124),Z2009,Z2009⟩,⟨Z2965,Z6420,Z2965,Z2965⟩⟩,⟨⟨(R u88 Z399 88),Z4030,Z7116,(R u88 Z399 88)⟩,⟨(R u18 Z1308 18),(R Z5128 u100 100),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2358,(R Z5827 u107 107),Z2358,Z2358⟩,⟨Z3196,Z6558,Z3196,Z3196⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4404,(R Z7343 u94 94),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1506,(R Z5460 u112 112),Z1506,Z1506⟩,⟨(R u49 Z2595 49),Z6022,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3335,Z6704,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R Z6838 u94 94),(R u1 Z39 1)⟩,⟨(R u20 (R u18 Z878 18) 20),(R Z4674 u107 107),Z7652,(R u20 (R u18 Z878 18) 20)⟩,⟨Z1894,Z5600,Z1894,Z1894⟩,⟨(R u127 Z2834 127),Z6168,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u86 Z276 86),Z3829,(R Z6989 u94 94),(R u86 Z276 86)⟩,⟨(R u88 Z1217 88),Z4858,(R Z7755 u110 110),(R u88 Z1217 88)⟩,⟨(R (R Z2082 u100 100) u112 112),(R Z5743 u112 112),(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨(R Z3013 u124 124),Z6460,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4146,Z7135,(R u65 Z452 65)⟩,⟨Z1364,(R (R Z5151 u100 100) u107 107),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5868 u124 124),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3233 63),Z6591,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4452,(R (R Z7379 u40 40) u110 110),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5496 u107 107),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2647,Z6056,Z2647,Z2647⟩,⟨Z3415,Z6728,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3682,Z6860,(R u1 Z92 1)⟩,⟨(R Z967 u84 84),(R Z4718 u112 112),(R Z7674 u110 110),(R Z967 u84 84)⟩,⟨Z1933,(R (R Z5648 u112 112) u124 124),Z1933,Z1933⟩,⟨(R (R Z2883 u24 24) u40 40),Z6270,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z305 15),Z3868,(R Z7020 u40 40),(R u15 Z305 15)⟩,⟨(R Z1260 u17 17),(R (R Z4899 u112 112) u124 124),Z7795,(R Z1260 u17 17)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5760 u100 100),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3086,(R Z6500 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4188,(R Z7159 u110 110),(R u106 (R u76 Z498 76) 106)⟩,⟨(R u20 Z1399 20),(R Z5178 u107 107),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u113 Z2527 113),Z5960,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3256 127),Z6624,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z695,(R Z4498 u112 112),Z7444,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5522 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),Z6079,(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩,⟨Z3496,Z6764,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3737,Z6882,(R u20 Z153 20)⟩,⟨(R (R Z1044 u17 17) u22 22),Z4765,(R (R Z7701 u94 94) u110 110),(R (R Z1044 u17 17) u22 22)⟩,⟨Z1966,(R Z5676 u112 112),Z1966,Z1966⟩,⟨Z2912,Z6311,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),(R Z3959 u112 112),Z7070,(R u79 Z346 79)⟩,⟨Z1292,Z5104,(R (R Z7827 u40 40) u110 110),Z1292⟩,⟨Z2318,(R (R Z5788 u100 100) u124 124),Z2318,Z2318⟩,⟨(R u127 Z3154 127),(R Z6528 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4360,(R Z7321 u94 94),(R u79 Z550 79)⟩,⟨Z1464,(R Z5421 u100 100),Z1464,Z1464⟩,⟨(R u49 Z2544 49),Z5996,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3272 63),(R Z6659 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4538 u112 112),Z7577,(R u15 Z739 15)⟩,⟨(R Z1761 u100 100),(R Z5542 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2745 113),Z6110,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3557,Z6785,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,(R Z6825 u110 110),(R u65 Z25 65)⟩,⟨(R u15 Z762 15),(R Z4598 u107 107),(R (R Z7639 u94 94) u110 110),(R u15 Z762 15)⟩,⟨Z1828,Z5580,Z1828,Z1828⟩,⟨(R u86 Z2797 86),Z6147,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,(R Z6971 u94 94),(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),(R Z4836 u124 124),(R Z7737 u110 110),(R Z1153 u24 24)⟩,⟨Z2027,(R Z5721 u112 112),Z2027,Z2027⟩,⟨Z2980,Z6438,Z2980,Z2980⟩⟩,⟨⟨(R u1 Z415 1),Z4038,(R Z7120 u94 94),(R u1 Z415 1)⟩,⟨Z1330,(R Z5136 u124 124),Z1330,Z1330⟩,⟨Z2368,(R (R Z5853 u107 107) u112 112),Z2368,Z2368⟩,⟨Z3200,Z6563,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z619 15),Z4412,(R (R Z7349 u94 94) u110 110),(R u15 Z619 15)⟩,⟨Z1513,(R Z5464 u100 100),Z1513,Z1513⟩,⟨(R u49 Z2610 49),Z6027,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3372,Z6710,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3654,Z6845,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u20 Z922 20),(R (R Z4680 u107 107) u112 112),Z7658,(R u20 Z922 20)⟩,⟨Z1900,(R Z5608 u100 100),Z1900,Z1900⟩,⟨(R u127 Z2846 127),Z6243,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z284,Z3842,(R Z6994 u40 40),Z284⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z4866 u100 100) u124 124),Z7766,(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2107 u42 42),(R Z5747 u112 112),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3024 63),(R Z6468 u40 40),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z480 u12 12),Z4154,Z7142,(R Z480 u12 12)⟩,⟨Z1375,(R (R Z5155 u100 100) u124 124),Z1375,Z1375⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5872 u124 124),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3238 63),Z6600,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z683,Z4460,Z7386,Z683⟩,⟨Z1606,(R (R Z5504 u112 112) u124 124),Z1606,Z1606⟩,⟨(R u20 Z2657 20),Z6062,(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3452,Z6735,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3697,(R (R Z6865 u40 40) u110 110),(R u65 Z115 65)⟩,⟨(R u20 (R u18 Z974 18) 20),Z4726,(R Z7684 u110 110),(R u20 (R u18 Z974 18) 20)⟩,⟨Z1943,Z5654,Z1943,Z1943⟩,⟨(R u88 Z2889 88),(R Z6279 u110 110),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z315 15),Z3878,(R Z7031 u110 110),(R u15 Z315 15)⟩,⟨Z1267,Z5088,(R Z7801 u40 40),Z1267⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z5774 u100 100) u107 107),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3095 u44 44),(R (R Z6508 u40 40) u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z502,Z4320,Z7170,Z502⟩,⟨Z1407,(R Z5183 u112 112),Z1407,Z1407⟩,⟨(R u113 Z2531 113),Z5980,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),(R (R Z6638 u40 40) u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z719 u110 110),(R Z4508 u124 124),(R Z7454 u40 40),(R Z719 u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5529,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6088 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3514,Z6769,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3742,(R Z6890 u94 94),(R u76 Z178 76)⟩,⟨(R u86 Z1051 86),Z4802,(R Z7709 u94 94),(R u86 Z1051 86)⟩,⟨Z1973,Z5701,Z1973,Z1973⟩,⟨(R u49 Z2927 49),(R Z6335 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3994,(R Z7096 u94 94),(R Z374 u24 24)⟩,⟨(R u18 Z1296 18),Z5110,(R Z7831 u40 40),(R u18 Z1296 18)⟩,⟨Z2340,(R (R Z5803 u107 107) u112 112),Z2340,Z2340⟩,⟨(R u127 Z3165 127),Z6536,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4368,(R Z7328 u110 110),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1490,Z5428,Z1490,Z1490⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6002 u40 40),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 Z3294 127),Z6666,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4544,(R Z7586 u94 94),(R u79 Z744 79)⟩,⟨Z1782,(R (R Z5549 u100 100) u124 124),Z1782,Z1782⟩,⟨Z2767,Z6122,Z2767,Z2767⟩,⟨Z3577,Z6790,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3595,Z6808,(R u1 Z7 1)⟩,⟨(R u79 Z749 79),(R Z4556 u100 100),Z7594,(R u79 Z749 79)⟩,⟨Z1788,Z5556,Z1788,Z1788⟩,⟨(R Z2778 u22 22),Z6130,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z206 1),Z3756,Z6917,(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4816 u100 100),(R (R Z7716 u40 40) u94 94),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1989,(R Z5707 u124 124),Z1989,Z1989⟩,⟨(R u113 Z2943 113),Z6348,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4007,Z7106,(R u88 Z382 88)⟩,⟨Z1301,Z5115,Z7841,Z1301⟩,⟨(R Z2345 u110 110),(R (R Z5812 u112 112) u124 124),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3183,(R Z6544 u40 40),Z3183,Z3183⟩⟩,⟨⟨(R u76 Z603 76),Z4380,Z7333,(R u76 Z603 76)⟩,⟨(R Z1495 u94 94),Z5443,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2569 113),Z6008,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3319,(R Z6691 u110 110),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R Z6830 u94 94),(R u65 Z30 65)⟩,⟨(R u79 Z786 79),(R Z4614 u124 124),Z7644,(R u79 Z786 79)⟩,⟨Z1871,Z5585,Z1871,Z1871⟩,⟨(R u63 Z2808 63),Z6158,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z262,Z3814,(R Z6978 u110 110),Z262⟩,⟨(R u88 Z1161 88),Z4848,Z7745,(R u88 Z1161 88)⟩,⟨Z2066,(R Z5728 u112 112),Z2066,Z2066⟩,⟨(R Z2991 u42 42),(R Z6450 u94 94),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z434 65),Z4130,(R Z7126 u94 94),(R u65 Z434 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5142 u107 107),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2373 u42 42),(R (R Z5859 u107 107) u112 112),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R Z3224 u110 110),(R Z6575 u40 40),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z646 79),Z4422,(R Z7358 u110 110),(R u79 Z646 79)⟩,⟨(R Z1524 u22 22),(R Z5477 u112 112),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2624 113),Z6038,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3392,(R Z6720 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R Z6852 u110 110),(R u65 Z65 65)⟩,⟨Z960,(R Z4696 u112 112),Z7665,Z960⟩,⟨Z1922,(R Z5623 u124 124),Z1922,Z1922⟩,⟨Z2855,Z6254,Z2855,Z2855⟩⟩,⟨⟨(R u86 Z290 86),Z3858,Z7006,(R u86 Z290 86)⟩,⟨Z1241,Z4875,(R (R Z7778 u40 40) u110 110),Z1241⟩,⟨(R Z2135 u107 107),(R Z5752 u124 124),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u63 Z3036 63),Z6484,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z4174 u112 112),Z7150,(R (R Z485 u12 12) u42 42)⟩,⟨Z1389,Z5162,Z1389,Z1389⟩,⟨(R u49 Z2510 49),Z5942,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3249 127),(R Z6615 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z688,Z4470,Z7396,Z688⟩,⟨(R Z1630 u24 24),Z5510,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u20 Z2666 20),Z6070,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3464,Z6740,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3706,Z6871,(R u65 Z127 65)⟩,⟨(R u20 (R u18 Z985 18) 20),Z4756,(R Z7689 u94 94),(R u20 (R u18 Z985 18) 20)⟩,⟨Z1953,(R Z5661 u124 124),Z1953,Z1953⟩,⟨Z2899,Z6287,Z2899,Z2899⟩⟩,⟨⟨(R u79 Z331 79),Z3883,Z7055,(R u79 Z331 79)⟩,⟨Z1285,Z5094,(R Z7812 u110 110),Z1285⟩,⟨(R Z2214 u44 44),(R (R Z5781 u100 100) u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3127 63),(R (R Z6519 u94 94) u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4332 u100 100),Z7299,(R u15 Z525 15)⟩,⟨(R u76 Z1426 76),(R (R Z5188 u112 112) u124 124),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2536 113),(R Z5986 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3265 63),(R Z6644 u40 40),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4520,(R Z7471 u40 40),(R u15 Z726 15)⟩,⟨(R Z1734 u42 42),Z5534,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2731 113),Z6095,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3525,Z6777,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3602,Z6815,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z753 79),(R (R Z4576 u100 100) u112 112),(R Z7615 u40 40),(R u79 Z753 79)⟩,⟨(R (R Z1812 u100 100) u107 107),(R Z5564 u124 124),(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,⟨Z2787,Z6136,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z225 65),Z3761,Z6924,(R u65 Z225 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4821,(R (R Z7727 u94 94) u110 110),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R Z2002 u40 40),(R Z5712 u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2955 113),Z6410,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z392,Z4016,(R Z7111 u40 40),Z392⟩,⟨(R u18 Z1305 18),Z5124,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2352,(R Z5823 u107 107),Z2352,Z2352⟩,⟨Z3191,(R Z6554 u110 110),Z3191,Z3191⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4392,Z7340,(R u108 (R u76 Z607 76) 108)⟩,⟨Z1501,(R Z5454 u100 100),Z1501,Z1501⟩,⟨(R u113 Z2575 113),Z6018,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3325,(R Z6700 u110 110),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3641,(R (R Z6835 u94 94) u110 110),Z35⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4636 u112 112),Z7649,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1885,Z5597,Z1885,Z1885⟩,⟨(R u63 Z2821 63),Z6163,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z272 u22 22),Z3826,(R Z6982 u94 94),(R Z272 u22 22)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4855 u112 112),(R Z7751 u40 40),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2079 u100 100),(R (R Z5739 u107 107) u112 112),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3009,Z6455,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z447 65),Z4138,(R Z7130 u40 40),(R u65 Z447 65)⟩,⟨Z1357,(R Z5146 u124 124),Z1357,Z1357⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5865 u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3228 u94 94) u110 110),(R Z6587 u110 110),(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z657 79),Z4434,(R Z7370 u40 40),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5484 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),Z6050,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3397,(R Z6724 u40 40),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3670,(R Z6856 u40 40),(R Z87 u82 82)⟩,⟨(R Z964 u84 84),(R Z4712 u112 112),(R Z7670 u40 40),(R Z964 u84 84)⟩,⟨Z1930,(R Z5640 u107 107),Z1930,Z1930⟩,⟨(R Z2880 u40 40),Z6264,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z295,Z3863,Z7014,Z295⟩,⟨(R Z1256 u17 17),(R Z4894 u112 112),(R Z7791 u110 110),(R Z1256 u17 17)⟩,⟨(R u106 Z2170 106),(R (R Z5757 u100 100) u112 112),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z6494 u94 94),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4182 u124 124),(R Z7155 u40 40),(R u106 Z492 106)⟩,⟨Z1394,Z5167,Z1394,Z1394⟩,⟨(R u49 (R Z2524 u17 17) 49),Z5957,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3253 127),Z6620,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z692,Z4478,(R (R Z7440 u94 94) u110 110),Z692⟩,⟨(R Z1655 u94 94),(R Z5519 u124 124),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6075 u40 40),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3491,Z6745,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z139,Z3724,(R Z6879 u110 110),Z139⟩,⟨Z1023,(R Z4762 u107 107),(R Z7695 u94 94),Z1023⟩,⟨Z1960,(R Z5669 u100 100),Z1960,Z1960⟩,⟨(R u88 Z2904 88),Z6300,(R u88 Z2904 88),(R u88 Z2904 88)⟩⟩,⟨⟨(R u79 Z341 79),Z3895,(R Z7061 u40 40),(R u79 Z341 79)⟩,⟨Z1289,(R Z5100 u124 124),(R (R Z7819 u40 40) u110 110),Z1289⟩,⟨Z2304,(R (R Z5785 u100 100) u112 112),Z2304,Z2304⟩,⟨(R u127 Z3151 127),(R Z6524 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4354 u112 112),Z7304,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1452,(R Z5192 u124 124),Z1452,Z1452⟩,⟨Z2541,Z5992,Z2541,Z2541⟩,⟨(R u63 Z3269 63),(R Z6651 u40 40),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4532 u107 107),Z7568,(R u15 Z730 15)⟩,⟨(R u106 Z1755 106),Z5539,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2739 113),Z6106,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3542,(R Z6782 u94 94),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,Z6820,(R u65 Z22 65)⟩,⟨Z758,(R (R Z4584 u100 100) u124 124),(R Z7633 u94 94),Z758⟩,⟨(R Z1817 u107 107),(R (R Z5575 u107 107) u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2793,(R Z6142 u40 40),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z233 65),Z3765,Z6931,(R u65 Z233 65)⟩,⟨Z1145,Z4825,(R Z7731 u94 94),Z1145⟩,⟨Z2010,(R Z5716 u100 100),Z2010,Z2010⟩,⟨Z2969,(R Z6424 u40 40),Z2969,Z2969⟩⟩,⟨⟨Z401,Z4032,Z7117,Z401⟩,⟨Z1317,Z5129,Z1317,Z1317⟩,⟨Z2362,Z5831,Z2362,Z2362⟩,⟨Z3197,Z6559,Z3197,Z3197⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4406 u112 112),(R Z7345 u94 94),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1507,Z5461,Z1507,Z1507⟩,⟨(R u49 Z2596 49),Z6023,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3341,Z6706,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,Z6839,(R u1 Z40 1)⟩,⟨(R u20 (R u18 Z879 18) 20),(R Z4675 u107 107),(R Z7653 u40 40),(R u20 (R u18 Z879 18) 20)⟩,⟨Z1896,(R Z5604 u112 112),Z1896,Z1896⟩,⟨(R u127 Z2837 127),Z6234,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u86 Z281 86),Z3830,(R Z6990 u94 94),(R u86 Z281 86)⟩,⟨(R u88 Z1218 88),(R Z4859 u100 100),Z7756,(R u88 Z1218 88)⟩,⟨Z2083,Z5744,Z2083,Z2083⟩,⟨Z3018,Z6463,Z3018,Z3018⟩⟩,⟨⟨Z455,Z4148,Z7136,Z455⟩,⟨Z1366,(R Z5152 u100 100),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5869 u112 112) u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3234 63),Z6592,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z669,(R Z4454 u112 112),(R Z7380 u40 40),Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5498 u107 107),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2653,(R Z6058 u94 94),Z2653,Z2653⟩,⟨Z3417,Z6730,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3683,Z6861,(R u1 Z103 1)⟩,⟨Z969,(R Z4720 u112 112),Z7675,Z969⟩,⟨Z1934,(R Z5649 u112 112),Z1934,Z1934⟩,⟨(R (R Z2884 u24 24) u40 40),Z6271,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3873,(R Z7021 u40 40),(R u15 Z308 15)⟩,⟨Z1262,(R Z4900 u112 112),(R Z7797 u40 40),Z1262⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z5764 u100 100) u112 112),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z3092 u44 44),(R Z6503 u94 94),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u76 Z499 76),Z4314,Z7160,(R u76 Z499 76)⟩,⟨Z1401,(R (R Z5179 u107 107) u112 112),Z1401,Z1401⟩,⟨(R u113 Z2528 113),Z5967,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),Z6628,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z702,(R Z4500 u112 112),(R Z7446 u40 40),Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5523,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,Z6080,Z2700,Z2700⟩,⟨Z3508,Z6766,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3738,Z6883,(R u20 Z160 20)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z4766 u124 124),(R Z7702 u94 94),(R (R Z1045 u17 17) u22 22)⟩,⟨Z1969,Z5677,Z1969,Z1969⟩,⟨(R u49 Z2920 49),Z6312,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z349,Z3978,(R Z7071 u94 94),Z349⟩,⟨(R u18 Z1293 18),(R Z5105 u100 100),(R (R Z7828 u40 40) u110 110),(R u18 Z1293 18)⟩,⟨Z2319,Z5791,Z2319,Z2319⟩,⟨(R u127 Z3162 127),(R Z6532 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4362 u124 124),Z7322,(R u79 Z555 79)⟩,⟨Z1465,Z5422,Z1465,Z1465⟩,⟨(R u49 (R u18 Z2545 18) 49),Z5998,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u63 Z3273 63),Z6662,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4539 u112 112),(R (R Z7581 u40 40) u94 94),(R u15 Z741 15)⟩,⟨Z1765,(R Z5543 u100 100),Z1765,Z1765⟩,⟨Z2750,Z6112,Z2750,Z2750⟩,⟨Z3559,(R Z6786 u40 40),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,Z6826,(R u65 Z26 65)⟩,⟨(R u15 Z766 15),Z4602,(R Z7640 u94 94),(R u15 Z766 15)⟩,⟨Z1834,(R Z5581 u112 112),Z1834,Z1834⟩,⟨(R u86 Z2798 86),Z6148,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨Z244,Z3774,Z6972,Z244⟩,⟨(R Z1154 u24 24),Z4838,Z7739,(R Z1154 u24 24)⟩,⟨Z2028,Z5722,Z2028,Z2028⟩,⟨(R Z2986 u42 42),Z6440,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4042 u124 124),(R (R Z7121 u40 40) u94 94),(R u1 Z421 1)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5137,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2369 u42 42),(R (R Z5855 u107 107) u124 124),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3201,Z6564,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z621 15),(R Z4414 u124 124),(R Z7350 u94 94),(R u15 Z621 15)⟩,⟨Z1516,(R (R Z5469 u100 100) u112 112),Z1516,Z1516⟩,⟨Z2619,Z6028,Z2619,Z2619⟩,⟨Z3375,Z6712,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,Z6846,(R u1 Z44 1)⟩,⟨(R u20 Z923 20),(R (R Z4688 u107 107) u124 124),Z7659,(R u20 Z923 20)⟩,⟨Z1901,(R (R Z5613 u100 100) u112 112),Z1901,Z1901⟩,⟨(R u127 Z2847 127),Z6244,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u86 Z285 86),Z3847,(R Z6997 u110 110),(R u86 Z285 86)⟩,⟨(R u88 Z1228 88),(R Z4867 u100 100),Z7767,(R u88 Z1228 88)⟩,⟨(R Z2108 u42 42),(R (R Z5748 u112 112) u124 124),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3025 63),Z6471,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4158,Z7144,(R (R Z481 u12 12) u42 42)⟩,⟨Z1376,(R Z5156 u100 100),Z1376,Z1376⟩,⟨(R Z2477 u44 44),Z5874,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3241 63),(R Z6604 u40 40),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z684,(R Z4462 u124 124),(R Z7392 u110 110),Z684⟩,⟨Z1622,(R Z5505 u112 112),Z1622,Z1622⟩,⟨Z2659,Z6063,Z2659,Z2659⟩,⟨Z3456,Z6736,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3699,(R Z6866 u40 40),(R u65 Z116 65)⟩,⟨(R u20 Z978 20),(R Z4732 u124 124),Z7685,(R u20 Z978 20)⟩,⟨Z1944,Z5655,Z1944,Z1944⟩,⟨(R u88 Z2892 88),(R Z6280 u110 110),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z317 15),Z3879,(R Z7032 u110 110),(R u15 Z317 15)⟩,⟨Z1268,Z5089,(R Z7802 u40 40),Z1268⟩,⟨Z2203,(R (R (R Z5775 u100 100) u107 107) u112 112),Z2203,Z2203⟩,⟨(R Z3096 u44 44),(R Z6510 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u106 Z503 106),Z4322,Z7171,(R u106 Z503 106)⟩,⟨(R u20 Z1409 20),Z5184,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2532 113),Z5982,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),(R (R Z6639 u40 40) u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4510,Z7458,(R (R Z720 u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5530 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2712 49),Z6090,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3517,(R Z6772 u40 40),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3745,Z6891,(R (R Z190 u84 84) u100 100)⟩,⟨(R u86 Z1053 86),(R Z4809 u112 112),(R Z7710 u94 94),(R u86 Z1053 86)⟩,⟨(R Z1974 u110 110),(R (R Z5703 u112 112) u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u49 Z2929 49),(R Z6336 u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3996,Z7098,(R (R Z376 u24 24) u40 40)⟩,⟨(R u18 Z1297 18),(R Z5111 u112 112),(R Z7832 u40 40),(R u18 Z1297 18)⟩,⟨Z2341,(R Z5807 u112 112),Z2341,Z2341⟩,⟨(R u127 Z3166 127),Z6538,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4370,Z7329,(R u76 Z599 76)⟩,⟨Z1491,(R Z5429 u124 124),Z1491,Z1491⟩,⟨(R u49 Z2549 49),(R Z6003 u40 40),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3299 127),Z6667,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4546 u124 124),(R Z7587 u94 94),(R u79 Z745 79)⟩,⟨Z1783,(R Z5550 u100 100),Z1783,Z1783⟩,⟨Z2774,Z6123,Z2774,Z2774⟩,⟨Z3578,Z6791,Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37659 ok37659)
