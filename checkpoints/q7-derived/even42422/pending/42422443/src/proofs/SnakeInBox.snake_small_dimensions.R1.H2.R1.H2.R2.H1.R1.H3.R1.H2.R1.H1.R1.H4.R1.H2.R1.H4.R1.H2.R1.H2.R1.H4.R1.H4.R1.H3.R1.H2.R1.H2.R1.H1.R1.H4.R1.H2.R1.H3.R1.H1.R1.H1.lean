import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s32946 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 6936741473815424745508) (lf 57349)) (node (lf 10805813393) (lf 8855301925681393827856) (lf 10805813393) (lf 10805813393)) (node (lf 47834058006599) (lf 9150566962934502342742) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927751) (lf 945864779774967878) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476770955) (lf 3277139) (lf 765703203366191142) (lf 11476770955)) (node (lf 59927477723179) (lf 11543314476) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092016033906830) (lf 936825694683004940) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952529) (lf 765702099425329160) (lf 17248952529) (lf 17248952529))) (node (node (lf 82814444134824463330082835) (lf 107212047974416) (lf 9002956961756329164850) (lf 82814444134824463330082835)) (node (lf 33538661834773) (lf 123159932829786) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038939215052822) (lf 936838888822538276) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17249018073) (lf 6936642381429482881036) (lf 17249018073) (lf 17249018073))) (node (node (lf 51129237069845) (lf 138551552344136) (lf 972891874627551300) (lf 51129237069845)) (node (lf 68723839311931) (lf 963875879145439284) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101304989) (lf 1004421476105519154) (lf 15101304989) (lf 15101304989)) (node (lf 1958111) (lf 7453223277486374420500) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1204363) (lf 3408183) (lf 7969795170742057713700) (lf 1204363)) (node (lf 1466531) (lf 8265123208911926280208) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 122606552645640) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549855972) (lf 990902981514461258) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 95118293049483) (lf 3342685) (lf 9002812842170206535722) (lf 95118293049483)) (node (lf 846771849111306380) (lf 123156980039726) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16174948559) (lf 1004393986301149204) (lf 16174948559) (lf 16174948559)) (node (lf 16309182643) (lf 828760191729549320) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312403) (lf 548916) (lf 101162318069816) (lf 10537312403)) (node (lf 1499191) (lf 1080958476085526572) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 860280998456541222) (lf 15101272279) (lf 15101272279)) (node (lf 16846250171) (lf 9002749775282748817420) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572230797) (lf 1135030264486920288) (lf 972886378411655238) (lf 121506572230797)) (node (lf 106115557187741) (lf 1135039055815114804) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827023) (lf 105015709368376) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 765693307761541140) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 7969840206738331500580) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 783712100559470620) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14698537163) (lf 122609103093768) (lf 14698537163) (lf 14698537163)) (node (lf 16846250187) (lf 990907373118521426) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301723143) (lf 3342701) (lf 936842188229836842) (lf 5301723143)) (node (lf 7583686701) (lf 117659958689846) (lf 7583686701) (lf 7583686701)) (node (lf 14698602707) (lf 936830092729516052) (lf 14698602707) (lf 14698602707)) (node (lf 1135043461982863588) (lf 1098979471933243400) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429642887) (lf 16643981347) (lf 936852081955340348) (lf 14429642887)) (node (lf 1515577) (lf 9150548925446248644652) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 105014501408806) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067049149) (lf 7453313345080875483148) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8117414155484147122316) (lf 119856431841296) (lf 9003002018643323879512) (lf 8117414155484147122316)) (node (lf 532543) (lf 9150548936441364922432) (lf 532543) (lf 532543)) (node (lf 843877) (lf 103361341284412) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 7969822183543728963604) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133315338245) (lf 3244363) (lf 7674755351953225105444) (lf 40133315338245)) (node (lf 129204361732267) (lf 9298023790048298139676) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535523139599) (lf 1004384090159480844) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175194347) (lf 134153237332076) (lf 16175194347) (lf 16175194347))) (node (node (lf 5435957261) (lf 3187075) (lf 7674692309255023198258) (lf 5435957261)) (node (lf 92487031301390908245950482) (lf 138551351017536) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832836757) (lf 860285396368900132) (lf 14832836757) (lf 14832836757)) (node (lf 9150697582724241866934) (lf 972886377069330440) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1946378259) (lf 117660831105076) (lf 936852083834486844) (lf 1946378259)) (node (lf 94905178124558541550600218) (lf 8855301942174068244526) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605853) (lf 990885382885965866) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007679) (lf 7748569336651822268428) (lf 1007679) (lf 1007679))) (node (node (lf 1564827) (lf 9150359758868735950864) (lf 1564827) (lf 1564827)) (node (lf 1153027620231151776) (lf 1135026961187029064) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892515) (lf 115455096930372) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 9002902902068126203924) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 90119) (lf 3227943) (lf 7674611236765148987428) (lf 90119)) (node (lf 1581217) (lf 1008885487811231760) (lf 1581217) (lf 1581217)) (node (lf 98531217785703672605851654) (lf 9298167939321234718810) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 990900776048754758) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624369291) (lf 3473751) (lf 846767996659007526) (lf 13624369291)) (node (lf 7315234853) (lf 123156845821996) (lf 7315234853) (lf 7315234853)) (node (lf 44535523123217) (lf 972854491702034444) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679251) (lf 90164517175304) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161191059) (lf 878301993364799516) (lf 990889781804892210) (lf 14161191059)) (node (lf 64324987412501) (lf 131956428636256) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061571270) (lf 1004418176631062564) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 666609717912698892) (lf 2056315) (lf 2056315))) (node (node (lf 33537050976269) (lf 981902379597906006) (lf 1098993765584617540) (lf 33537050976269)) (node (lf 35738221977645) (lf 113254932742196) (lf 35738221977645) (lf 35738221977645)) (node (lf 2072797) (lf 1098983324385181746) (lf 2072797) (lf 2072797)) (node (lf 8658067577) (lf 738671709997269012) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1089541) (lf 3211577) (lf 828752495953510436) (lf 1089541)) (node (lf 10773348923200854310916) (lf 95667980976156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852101) (lf 122606955347976) (lf 48933703852101) (lf 48933703852101)) (node (lf 16644964582) (lf 1099000918181838922) (lf 16644964582) (lf 16644964582))) (node (node (lf 9731940485) (lf 3440993) (lf 7748461266753439596586) (lf 9731940485)) (node (lf 103365704188044) (lf 12214255668) (lf 103365704188044) (lf 103365704188044)) (node (lf 132505178595473) (lf 1004400583371014164) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727329300533) (lf 936846584397053960) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1286293) (lf 13087801408) (lf 7969885253729721565240) (lf 1286293)) (node (lf 101717107957927) (lf 864785691287486508) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272279) (lf 1004403883113906214) (lf 15101272279) (lf 15101272279)) (node (lf 68727732084845) (lf 6789167508031340363788) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121506840682645) (lf 702640710196887568) (lf 7969930299621600002122) (lf 121506840682645)) (node (lf 139100906021021) (lf 1116994970222919738) (lf 139100906021021) (lf 139100906021021)) (node (lf 106390194929471084095537232) (lf 105015977476156) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17249018049) (lf 801722102096216084) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 891802890871013412) (lf 1006706695)) (node (lf 819750800901554310) (lf 963856087936040988) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478159274122) (lf 122609640030216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68726792478765) (lf 1098993770618060882) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11745239183) (lf 3482023) (lf 9002983978956046925866) (lf 11745239183)) (node (lf 4362444817) (lf 105565599039546) (lf 4362444817) (lf 4362444817)) (node (lf 14698569875) (lf 972882532805312532) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 936852081955274760) (lf 7986798679) (lf 7986798679))) (node (node (lf 14564139159) (lf 783720904101576748) (lf 103361341325372) (lf 14564139159)) (node (lf 66524816023605) (lf 819750793317351470) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003407855819) (lf 1099000915765919782) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664395965) (lf 828739304498331660) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 221207) (lf 138548129792016) (lf 221207) (lf 221207)) (node (lf 1581247) (lf 9298167925027583557696) (lf 1581247) (lf 1581247)) (node (lf 942183) (lf 1098981670956818492) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 7305757411287486660628) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188989884648439812) (lf 3440975) (lf 7969930278730879074340) (lf 1188989884648439812)) (node (lf 6862972516324592599178) (lf 1008892084880998428) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100949364644900102929465358) (lf 860278797688422412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 828739301008310280) (lf 16040943823) (lf 16040943823))) (node (node (lf 87970662170764) (lf 3416479) (lf 9002857882564526833714) (lf 87970662170764)) (node (lf 133603213631667) (lf 15033172040) (lf 133603213631667) (lf 133603213631667)) (node (lf 120960776290452) (lf 846766894127480868) (lf 120960776290452) (lf 120960776290452)) (node (lf 13872528070710259515448) (lf 972888576092618760) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6107389979) (lf 963877534855512118) (lf 9002983988851651575868) (lf 6107389979)) (node (lf 103916399583387) (lf 8265105211006091182126) (lf 103916399583387) (lf 103916399583387)) (node (lf 12839492374438441861148) (lf 860288695843356722) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105595) (lf 9002956940865608237068) (lf 2105595) (lf 2105595))) (node (node (lf 1826967) (lf 819734300642934800) (lf 1826967) (lf 1826967)) (node (lf 581699) (lf 1135043453861691464) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 120959097602116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440925) (lf 936830093601931284) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 9002776810074652622884) (lf 1106053)) (node (lf 15101075617) (lf 7896134284241535614992) (lf 15101075617) (lf 15101075617)) (node (lf 118211393151111) (lf 12818571332) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892519) (lf 1098987168514957382) (lf 1892519) (lf 1892519))) (node (node (lf 80999653353768227677749252) (lf 3359067) (lf 891803992932794406) (lf 80999653353768227677749252)) (node (lf 33538124849165) (lf 11677368366) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192777) (lf 76973062479884) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577896691) (lf 90167201529864) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161240211) (lf 1008913529384468508) (lf 7674692312553558081592) (lf 14161240211)) (node (lf 31339638464533) (lf 138554572243056) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 990882084351082532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 6789140486433576091660) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280084) (lf 1117010368419266646) (lf 134148204101700) (lf 85837127663781805736280084)) (node (lf 68723839311917) (lf 131948912115764) (lf 68723839311917) (lf 68723839311917)) (node (lf 1826911) (lf 122607895085112) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 6936723450620822208532) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 7969822192339821985828) (lf 4630585349)) (node (lf 125355869642914) (lf 10469572636) (lf 125355869642914) (lf 125355869642914)) (node (lf 12101460473106039095364) (lf 103358321360904) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 8255283307) (lf 972891875097378896) (lf 8255283307) (lf 8255283307))) (node (node (lf 10537246853) (lf 3539297) (lf 7674692304856976687146) (lf 10537246853)) (node (lf 131403384971431) (lf 13825065012) (lf 131403384971431) (lf 131403384971431)) (node (lf 132506252353681) (lf 1004406080929234964) (lf 132506252353681) (lf 132506252353681)) (node (lf 13724936103172250566708) (lf 846777889042399240) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5838921751) (lf 13826023502) (lf 7969903268128231079992) (lf 5838921751)) (node (lf 135802102669479) (lf 927836086473392172) (lf 135802102669479) (lf 135802102669479)) (node (lf 2040025) (lf 122606687125542) (lf 2040025) (lf 2040025)) (node (lf 68727329366077) (lf 801717704049704972) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914386137229) (lf 95667175669776) (lf 9002983996548232970314) (lf 103914386137229)) (node (lf 139100905906333) (lf 1008911876090298432) (lf 139100905906333) (lf 139100905906333)) (node (lf 123709890961617) (lf 891816086688284732) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162371) (lf 7969795161945964691476) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764852231) (lf 3162439) (lf 90167201792036) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 1134992876326256668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832771213) (lf 122610311200776) (lf 14832771213) (lf 14832771213)) (node (lf 13429734148749317144620) (lf 118760074477656) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11745222791) (lf 3252619) (lf 828760192534904882) (lf 11745222791)) (node (lf 1369129474180087824) (lf 136351925076026) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 8929206034056095482002) (lf 81371108990996) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 103361341259784) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139169) (lf 963877534318641198) (lf 7748524327043827548220) (lf 14564139169)) (node (lf 16711622839) (lf 1080959575597154350) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 1004403883382341674) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139548161054572732) (lf 846753703007846412) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 86441664369572614215221262) (lf 6862963493724590800912) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1581121) (lf 1008919572671742024) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 111063492804676) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 9002857866071852417044) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2885787659) (lf 3178833) (lf 945846088949710884) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 8265123215508996046876) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858300559) (lf 1004403881369075724) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040714415) (lf 76973061799944) (lf 16040714415) (lf 16040714415))) (node (node (lf 114359947894926) (lf 3359103) (lf 972875381953036338) (lf 114359947894926)) (node (lf 1089971177395601554) (lf 123159127523406) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1761367) (lf 105014366863396) (lf 1761367) (lf 1761367)) (node (lf 13872528070710125068344) (lf 114356457701384) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 14698127515) (lf 963877535123947578) (lf 936857579513495620) (lf 14698127515)) (node (lf 138001260109995) (lf 837769590141796404) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218715) (lf 105015306387506) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105535) (lf 1098955282677858316) (lf 2105535) (lf 2105535))) (node (node (lf 1318945) (lf 963849490866274320) (lf 1318945) (lf 1318945)) (node (lf 1663171) (lf 9298122896727891165262) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 7248535620) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 9002983966861419020308) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3162419) (lf 7305712384087305895972) (lf 1597573)) (node (lf 417827) (lf 9150512881256066826256) (lf 417827) (lf 417827)) (node (lf 1035945575395639430) (lf 81370235961352) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 1004418179181199434) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887652997285959254020) (lf 3178845) (lf 972868786225610790) (lf 9887652997285959254020)) (node (lf 103915460059301) (lf 11677532206) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396716473473078771784) (lf 860277698713649172) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16577880275) (lf 828755793682972680) (lf 16577880275) (lf 16577880275))) (node (node (lf 1243022086335799314) (lf 11543273516) (lf 891813885987291192) (lf 1243022086335799314)) (node (lf 64325524299813) (lf 7084333445201925619756) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526426882121) (lf 122606553235492) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980598971) (lf 7674584201973245181964) (lf 16980598971) (lf 16980598971))) (node (node (lf 86322065875085) (lf 1117012567442522202) (lf 936857581392625734) (lf 86322065875085)) (node (lf 68723570810909) (lf 1008923970718318644) (lf 68723570810909) (lf 68723570810909)) (node (lf 778319) (lf 1004417078461595704) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 6789167512429386874900) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 7305757420083579682852) (lf 2483200005)) (node (lf 56628003266567) (lf 131951865233436) (lf 56628003266567) (lf 56628003266567)) (node (lf 12175256455500754599946) (lf 14965833736) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255266891) (lf 1098992666073096272) (lf 8255266891) (lf 8255266891))) (node (node (lf 1171471) (lf 3195245) (lf 7674737340853250474026) (lf 1171471)) (node (lf 1071961176664260750) (lf 16643981364) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12470404365078690807826) (lf 891794096455729172) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104933028069) (lf 936849882931986440) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1761431) (lf 15033983072) (lf 972878681830260792) (lf 1761431)) (node (lf 9076653869361651925158) (lf 1116987273641525292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398278171) (lf 945847187588923430) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672121417788) (lf 801717706734059532) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6936696433977169445004) (lf 105562780467216) (lf 990906274479308880) (lf 6936696433977169445004)) (node (lf 9298023808194401632412) (lf 8043708263219759530048) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8302034753247350751392) (lf 1004418178241675324) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3285391) (lf 828743699860488212) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3342663) (lf 7748524313849688014884) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 9297996768450533867548) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14765654156) (lf 134148203995144) (lf 14765654156) (lf 14765654156)) (node (lf 1957999) (lf 1099000919121363032) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 3449251) (lf 7969822200036403380274) (lf 1187857)) (node (lf 32439284441139) (lf 119859653066816) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443482323) (lf 860278799299035172) (lf 16443482323) (lf 16443482323)) (node (lf 16577880247) (lf 118753161936904) (lf 16577880247) (lf 16577880247))) (node (node (lf 118759605059732) (lf 13086818356) (lf 7674755365147364638780) (lf 118759605059732)) (node (lf 33539064487979) (lf 8264961095818015064110) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 122606955561002) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 76973062258700) (lf 1056879) (lf 1056879))) (node (node (lf 1564833) (lf 7895981161854204739600) (lf 1564833) (lf 1564833)) (node (lf 141300197728441) (lf 1008923970718318664) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 114355585286212) (lf 1876131) (lf 1876131)) (node (lf 3391763) (lf 81371108769812) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2885902347) (lf 3342673) (lf 9002983975657512042532) (lf 2885902347)) (node (lf 3020251149) (lf 11543150636) (lf 3020251149) (lf 3020251149)) (node (lf 8781650092566125297862) (lf 122604942295052) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8657969261) (lf 846758097832804360) (lf 8657969261) (lf 8657969261))) (node (node (lf 5570207763) (lf 3539327) (lf 891810590002561074) (lf 5570207763)) (node (lf 31339638579237) (lf 123159664394326) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254343) (lf 1004411579561197604) (lf 65426915254343) (lf 65426915254343)) (node (lf 17249018101) (lf 120953527566344) (lf 17249018101) (lf 17249018101))) (node (node (lf 14698111115) (lf 117660831105096) (lf 1098987168514752580) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 963872580610506804) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353243) (lf 1004413779524010034) (lf 16980353243) (lf 16980353243)) (node (lf 2056383) (lf 6789140490831622602772) (lf 2056383) (lf 2056383))) (node (node (lf 4362346513) (lf 864770298124697616) (lf 4362346513) (lf 4362346513)) (node (lf 11953940559313576148996) (lf 9150593980134220103758) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2007269) (lf 134155384815684) (lf 2007269) (lf 2007269)) (node (lf 3178789) (lf 6567788577942053109796) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90117) (lf 3326245) (lf 765702101170208804) (lf 90117)) (node (lf 12953329821) (lf 9150449830861283524624) (lf 12953329821) (lf 12953329821)) (node (lf 47834057990151) (lf 8855446079352376918102) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449927719) (lf 1004418178912763974) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624254603) (lf 3293523) (lf 9002812839971183280166) (lf 13624254603)) (node (lf 59926403964941) (lf 113261241024556) (lf 59926403964941) (lf 59926403964941)) (node (lf 1712209) (lf 945860934504169484) (lf 1712209) (lf 1712209)) (node (lf 140753663541456) (lf 801730896981164040) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10134659219) (lf 963877532305375248) (lf 8117540267814424346674) (lf 10134659219)) (node (lf 64325524299827) (lf 131956025983066) (lf 64325524299827) (lf 64325524299827)) (node (lf 119311441748167) (lf 1004417077119418404) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249018041) (lf 7305577262904345001996) (lf 17249018041) (lf 17249018041))) (node (node (lf 33537051025421) (lf 963883583041880142) (lf 990906273405468740) (lf 33537051025421)) (node (lf 33539064504349) (lf 981890277923356724) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980386013) (lf 990889780932476978) (lf 16980386013) (lf 16980386013)) (node (lf 1958079) (lf 7674584206371291693076) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335443) (lf 3424567) (lf 801730900873592868) (lf 1335443)) (node (lf 1351717) (lf 8855446040869469945872) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 105014500835336) (lf 48933703852103) (lf 48933703852103)) (node (lf 136355549855972) (lf 990902975072010314) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 10537246859) (lf 3318163) (lf 828755794488393770) (lf 10537246859)) (node (lf 103365704237220) (lf 131953073193006) (lf 103365704237220) (lf 103365704237220)) (node (lf 14027448465) (lf 860280997248581652) (lf 14027448465) (lf 14027448465)) (node (lf 9224480056519836713138) (lf 846774590507466760) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220755) (lf 12215148598) (lf 1098979471933341752) (lf 1220755)) (node (lf 31339772796967) (lf 7084369473998944649260) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885015) (lf 860285396503117862) (lf 16711885015) (lf 16711885015)) (node (lf 16846119099) (lf 6567788564747913576460) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730843) (lf 1135043458626453624) (lf 9002983994349209714758) (lf 121508719730843)) (node (lf 139101174472891) (lf 1008906378532159542) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843297) (lf 101162318291000) (lf 1843297) (lf 1843297)) (node (lf 17249050817) (lf 9002776801278559600660) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 8117414159328276348964) (lf 11074183301)) (node (lf 100617059360903) (lf 837755296490618908) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772278987) (lf 114355585286152) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 115455969452114) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301985295) (lf 3285391) (lf 9002947950159027896362) (lf 5301985295)) (node (lf 4362461201) (lf 123157516910646) (lf 4362461201) (lf 4362461201)) (node (lf 16309215443) (lf 1004417076045676564) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 103358656905224) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 16644333688) (lf 945859281344299068) (lf 14429905047)) (node (lf 35737953558581) (lf 8265123224305089069100) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733439179) (lf 122606687453222) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719069) (lf 7674674273965792755724) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117414157133615890572) (lf 123154966773776) (lf 1098997064119713880) (lf 8117414157133615890572)) (node (lf 516155) (lf 8265123235300205346880) (lf 516155) (lf 516155)) (node (lf 876645) (lf 105015977803836) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 828743702544842772) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188959098322862084) (lf 3260747) (lf 7748542328248197529636) (lf 1188959098322862084)) (node (lf 102815948431499) (lf 927827290380369948) (lf 102815948431499) (lf 102815948431499)) (node (lf 61028197556295) (lf 860277698176778252) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194343) (lf 134148204101727) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957257) (lf 3219847) (lf 7969840214434912895026) (lf 5435957257)) (node (lf 92487031319405306755432466) (lf 13825065032) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443449493) (lf 1004400584444756004) (lf 16443449493) (lf 16443449493)) (node (lf 2039929) (lf 108858899480584) (lf 2039929) (lf 2039929))) (node (node (lf 1946378251) (lf 123158389325876) (lf 9002947960054632546364) (lf 1946378251)) (node (lf 103916399648939) (lf 963865983540854830) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057693) (lf 1004423674591936554) (lf 68725987057693) (lf 68725987057693)) (node (lf 974943) (lf 7969930265536739541004) (lf 974943) (lf 974943))) (node (node (lf 1826971) (lf 783705503489703952) (lf 1826971) (lf 1826971)) (node (lf 1153027620231119008) (lf 1080987063388209224) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990891) (lf 122609640030276) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 7748542319452104507412) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155655) (lf 3309863) (lf 7748398213060121411620) (lf 155655)) (node (lf 1843361) (lf 1080943082922901520) (lf 1843361) (lf 1843361)) (node (lf 98531217821732469624815622) (lf 14965792776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958119) (lf 1004423676470984774) (lf 1958119) (lf 1958119))) (node (node (lf 13624500363) (lf 3178841) (lf 936839987327434790) (lf 13624500363)) (node (lf 4094009357) (lf 131952938975276) (lf 4094009357) (lf 4094009357)) (node (lf 62128917192783) (lf 990868890211549196) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852679219) (lf 891802890870751240) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 107212853280796) (lf 1098976173398786098) (lf 12013723795)) (node (lf 33538930286629) (lf 136354475212896) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191327264458147414166) (lf 972882533879054372) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615707) (lf 9002677717688710758412) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237020685) (lf 1008923975214694486) (lf 118754504278084) (lf 51129237020685)) (node (lf 35738221977629) (lf 117653516124212) (lf 35738221977629) (lf 35738221977629)) (node (lf 1810589) (lf 1099000916571226162) (lf 1810589) (lf 1810589)) (node (lf 8658067569) (lf 9002749779680795328532) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 872488965) (lf 3359035) (lf 7305739405685070168100) (lf 872488965)) (node (lf 10773348927598900822020) (lf 10469408796) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120437257) (lf 122607492284424) (lf 44535120437257) (lf 44535120437257)) (node (lf 16644964580) (lf 945870277333106768) (lf 16644964580) (lf 16644964580))) (node (node (lf 10537279629) (lf 3473761) (lf 7969822195638356869162) (lf 10537279629)) (node (lf 1433647) (lf 12482723892) (lf 1433647) (lf 1433647)) (node (lf 16175079633) (lf 860288693830090772) (lf 16175079633) (lf 16175079633)) (node (lf 13724936103172250681444) (lf 972875381952888840) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1220741) (lf 1335368) (lf 891813888537444408) (lf 1220741)) (node (lf 101717107957911) (lf 7600923344060025405484) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885015) (lf 1004406082137194534) (lf 16711885015) (lf 16711885015)) (node (lf 68727732084797) (lf 7674611223571009454092) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 103914654638221) (lf 8264843985735028801552) (lf 936859780415881290) (lf 103914654638221)) (node (lf 106115557073053) (lf 8265123232001670463546) (lf 106115557073053) (lf 106115557073053)) (node (lf 106390194929471084095537184) (lf 103360468910140) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17248952545) (lf 7305712375291212873748) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1543577607) (lf 3260741) (lf 936838887815807012) (lf 1543577607)) (node (lf 1035927981531652258) (lf 981870486713958428) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14832771275) (lf 118753631862792) (lf 14832771275) (lf 14832771275)) (node (lf 68727060930605) (lf 1099000918718709842) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892722831) (lf 3178869) (lf 990885383758381098) (lf 13892722831)) (node (lf 7583834157) (lf 12482838586) (lf 7583834157) (lf 7583834157)) (node (lf 133605361377491) (lf 1004421474092253204) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986798647) (lf 945859281344233480) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416458901) (lf 1008900885470511148) (lf 1098981670956597308) (lf 12416458901)) (node (lf 1405189058732695604) (lf 837765192095268910) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 120410684874907) (lf 860285396771553322) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975708) (lf 7305757406889440149516) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 221199) (lf 6420241635954756255760) (lf 221199) (lf 221199)) (node (lf 1564859) (lf 9298239982621621616704) (lf 1564859) (lf 1564859)) (node (lf 942187) (lf 1099000917242314812) (lf 942187) (lf 942187)) (node (lf 3326217) (lf 7674692292762348781588) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188989885118226436) (lf 3457359) (lf 8117504231320823922724) (lf 1188989885118226436)) (node (lf 8633913991695816810658) (lf 1116978477548503068) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 100949364644900102929432590) (lf 860280996711710732) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943791) (lf 846753699786227720) (lf 16040943791) (lf 16040943791))) (node (node (lf 936836693155233932) (lf 3441021) (lf 891810587452407858) (lf 936836693155233932)) (node (lf 133603213598867) (lf 16107044936) (lf 133603213598867) (lf 133603213598867)) (node (lf 134154915823764) (lf 860290893927120932) (lf 134154915823764) (lf 134154915823764)) (node (lf 113643749955258445950812216) (lf 111057922768904) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537361555) (lf 981891933365026870) (lf 990895279363031100) (lf 10537361555)) (node (lf 138001394393259) (lf 9150548926545760272430) (lf 138001394393259) (lf 138001394393259)) (node (lf 1567320846287716380) (lf 1004403883919212594) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2105591) (lf 972854492574449676) (lf 2105591) (lf 2105591))) (node (node (lf 1564815) (lf 864770297587728400) (lf 1564815) (lf 1564815)) (node (lf 614467) (lf 8043744299713359953998) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 120952655151172) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 9002947938064399990804) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3211569) (lf 6789203550022498926628) (lf 1138821)) (node (lf 303139) (lf 8043708236831480463376) (lf 303139) (lf 303139)) (node (lf 1035945575865442498) (lf 105012755791880) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911047) (lf 1099000917913403462) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887580933094851559428) (lf 3391835) (lf 7969930279830390702118) (lf 9887580933094851559428)) (node (lf 59927477723173) (lf 100067235512366) (lf 59927477723173) (lf 59927477723173)) (node (lf 53331750363153) (lf 1098983321835044876) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846332147) (lf 1098968476816801800) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161436819) (lf 1116999920441557020) (lf 7969840217733447778360) (lf 14161436819)) (node (lf 64325255864357) (lf 138555109113976) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777753) (lf 1004423674189283364) (lf 1777753) (lf 1777753)) (node (lf 16980599027) (lf 6936714439023520940044) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736280076) (lf 1135024766928781398) (lf 7969903275824812474438) (lf 85837127663781805736280076)) (node (lf 68723839311901) (lf 138546787188788) (lf 68723839311901) (lf 68723839311901)) (node (lf 794719) (lf 891817741928415288) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 747678909252026388) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 828752498637864996) (lf 1409392645)) (node (lf 125355399856260) (lf 117658213859356) (lf 125355399856260) (lf 125355399856260)) (node (lf 12101460473106039095304) (lf 122608163454984) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7315742795) (lf 990906273606893648) (lf 7315742795) (lf 7315742795))) (node (node (lf 11610988677) (lf 3162467) (lf 846770195682263082) (lf 11610988677)) (node (lf 131403384938639) (lf 14362001460) (lf 131403384938639) (lf 131403384938639)) (node (lf 1080987069898670224) (lf 105013293121556) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 139104933028083) (lf 101159633616904) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237139) (lf 14362632278) (lf 7969930289725995352120) (lf 1237139)) (node (lf 100617327796375) (lf 963864884029227052) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950553) (lf 1004411579695415334) (lf 16711950553) (lf 16711950553)) (node (lf 68727329235005) (lf 7305712370893166362636) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572181645) (lf 9664102416) (lf 8117540284307098763344) (lf 121506572181645)) (node (lf 864795044787617948) (lf 1080969471201968192) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 141302345474265) (lf 1004411581171810364) (lf 141302345474265) (lf 141302345474265)) (node (lf 3187075) (lf 801722104780570644) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 1098968476817063972) (lf 4765048839)) (node (lf 1400875) (lf 819740898920677404) (lf 1400875) (lf 1400875)) (node (lf 14765654218) (lf 12818677768) (lf 14765654218) (lf 14765654218)) (node (lf 13429788193594314407980) (lf 118754504335448) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13892706439) (lf 3375481) (lf 7305739413381651562546) (lf 13892706439)) (node (lf 1369155863667130412) (lf 12885491776) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 14832836819) (lf 122605479493652) (lf 14832836819) (lf 14832836819)) (node (lf 16712130775) (lf 1098981670956531720) (lf 16712130775) (lf 16712130775))) (node (node (lf 101165808402580) (lf 1008913530592428078) (lf 7969885255928744820796) (lf 101165808402580)) (node (lf 16711688377) (lf 1135002771930906670) (lf 16711688377) (lf 16711688377)) (node (lf 8191345281055680184474) (lf 1004406082405629994) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609204125884) (lf 891789696731480076) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1319067) (lf 7084324422609508073488) (lf 1319067) (lf 1319067)) (node (lf 4362575929) (lf 1080977167783411784) (lf 4362575929) (lf 4362575929)) (node (lf 1925349) (lf 111057050353732) (lf 1925349) (lf 1925349)) (node (lf 3260685) (lf 891794094777991188) (lf 3260685) (lf 3260685)))) (node (node (node (lf 5033271307) (lf 3211601) (lf 9002956954059747770404) (lf 5033271307)) (node (lf 1417261) (lf 9298167905236374257692) (lf 1417261) (lf 1417261)) (node (lf 131405666967751) (lf 1004406080392364044) (lf 131405666967751) (lf 131405666967751)) (node (lf 8855513644349823500462) (lf 738671705165299720) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114359947894924) (lf 3383707) (lf 97863783186482) (lf 114359947894924)) (node (lf 1089973376418857106) (lf 131955220676686) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 48934106587207) (lf 90166329376804) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130805) (lf 1098992666072973320) (lf 16712130805) (lf 16712130805))) (node (node (lf 12550627475) (lf 1116999922454822970) (lf 945864778902454340) (lf 12550627475)) (node (lf 138001260109979) (lf 963870381587218484) (lf 138001260109979) (lf 138001260109979)) (node (lf 1810651) (lf 97862910771250) (lf 1810651) (lf 1810651)) (node (lf 2056439) (lf 6125057704176870785044) (lf 2056439) (lf 2056439))) (node (node (lf 2214830097) (lf 1008885487811067920) (lf 2214830097) (lf 2214830097)) (node (lf 1728707) (lf 8265123242996786741326) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 14966161476) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 990873289130475540) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 7453286336677250744356) (lf 1138823)) (node (lf 1351843) (lf 8043744265628499492880) (lf 1351843) (lf 1351843)) (node (lf 8486466157489704943750) (lf 122605478772744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 972888583004946506) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887652997286160605188) (lf 3244381) (lf 9002983976757023670310) (lf 9887652997286160605188)) (node (lf 95119232770189) (lf 113261375242286) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502259728) (lf 1004392886789505044) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577880243) (lf 846770192460890120) (lf 16577880243) (lf 16577880243))) (node (node (lf 1243022085866012676) (lf 13087637548) (lf 936849882932084792) (lf 1243022085866012676)) (node (lf 64325524299797) (lf 8855220876281263800364) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526963769417) (lf 1098983323445657636) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846315739) (lf 7748371178268217606156) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914386186389) (lf 1135026965952036954) (lf 9002947965552190685254) (lf 103914386186389)) (node (lf 68723570745373) (lf 1008926169741606964) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843423) (lf 1004418177973239864) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 6936741465019331723284) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 7453331372673524531236) (lf 4630683653)) (node (lf 56628540137479) (lf 136349911810076) (lf 56628540137479) (lf 56628540137479)) (node (lf 12175328513094792527882) (lf 108858027065352) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7181262891) (lf 1099000918584492112) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301739535) (lf 3244397) (lf 891806191956049962) (lf 5301739535)) (node (lf 1071961176664227982) (lf 16912449588) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12470512451469747699730) (lf 1004411578487455764) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980582645) (lf 972878680487821320) (lf 16980582645) (lf 16980582645))) (node (node (lf 12282159251) (lf 16107044899) (lf 9002983986652628320312) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 8265069181109560524844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 67626072694859) (lf 1004418176765280294) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792886373586534460) (lf 9002812825677532119052) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117288054694580748428) (lf 9664266256) (lf 9003002014245277368400) (lf 8117288054694580748428)) (node (lf 1135011022429847708) (lf 8265069192104676802624) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 9445746397716005191840) (lf 972882535489667132) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293443) (lf 7305739396888977145876) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3424585) (lf 7969885242734605287460) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 864776895194464284) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 134155384815624) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 120953527591004) (lf 7449927759) (lf 7449927759))) (node (node (lf 1140957193) (lf 3473785) (lf 828760195219259442) (lf 1140957193)) (node (lf 32439150206995) (lf 123158187999296) (lf 32439150206995) (lf 32439150206995)) (node (lf 14832787605) (lf 1004393987374891044) (lf 14832787605) (lf 14832787605)) (node (lf 16577781975) (lf 7248314376) (lf 16577781975) (lf 16577781975))) (node (node (lf 118759605141654) (lf 113262784528436) (lf 7748542341442337062972) (lf 118759605141654)) (node (lf 67623924949035) (lf 9150404811357684154414) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810525) (lf 1004411579963850794) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 7674737324360576057356) (lf 1056863) (lf 1056863))) (node (node (lf 1826977) (lf 8043555114444149587984) (lf 1826977) (lf 1826977)) (node (lf 869299194305118368) (lf 1135024762163740744) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925351) (lf 122609505796164) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 1098959680724041748) (lf 3178773) (lf 3178773)))) (node (node (node (lf 5033517067) (lf 3162451) (lf 990882085223497764) (lf 5033517067)) (node (lf 7315234859) (lf 100067101294636) (lf 7315234859) (lf 7315234859)) (node (lf 8191291231262545068174) (lf 1004411577950584844) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194641) (lf 936830091722391560) (lf 7584194641) (lf 7584194641))) (node (node (lf 5570224147) (lf 123158389325859) (lf 9002902918560800620594) (lf 5570224147)) (node (lf 31339638579221) (lf 131955757547606) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106488855) (lf 909832139095752740) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114393) (lf 134148204101640) (lf 16712114393) (lf 16712114393))) (node (node (lf 14698373275) (lf 119859854393416) (lf 936859778536783940) (lf 14698373275)) (node (lf 1548349) (lf 1135009369000722484) (lf 1548349) (lf 1548349)) (node (lf 14832853149) (lf 1004417078058942514) (lf 14832853149) (lf 14832853149)) (node (lf 2023663) (lf 6936714443421567451156) (lf 2023663) (lf 2023663))) (node (node (lf 6509830161) (lf 7600923328666862616592) (lf 6509830161) (lf 6509830161)) (node (lf 11953940559313576148996) (lf 9298167932724164952142) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876133) (lf 1004413780866187334) (lf 1876133) (lf 1876133)) (node (lf 3195173) (lf 6936723459416915230756) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 7305676355290286866468) (lf 155653)) (node (lf 15100813469) (lf 9298023783451228373008) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768226848834) (lf 8855446081551400173658) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986798663) (lf 972886377539240006) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476787339) (lf 3359063) (lf 828753595465138214) (lf 11476787339)) (node (lf 4094009381) (lf 117659287601196) (lf 4094009381) (lf 4094009381)) (node (lf 53331750412361) (lf 945832893937762316) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 828752495148040200) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 13087506460) (lf 972875383295377458) (lf 10403094675)) (node (lf 29140480991253) (lf 136354072559706) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415303) (lf 945860936114782244) (lf 135804250415303) (lf 135804250415303)) (node (lf 16711884985) (lf 7674512144379207122956) (lf 16711884985) (lf 16711884985))) (node (node (lf 18143888187405) (lf 1008919577168183374) (lf 114356457701444) (lf 18143888187405)) (node (lf 68723570860085) (lf 1008911876090232884) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101304989) (lf 105015306715186) (lf 15101304989) (lf 15101304989)) (node (lf 9445859000902036996286) (lf 7748371182666264117268) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597587) (lf 3506487) (lf 9002812838871671652388) (lf 1597587)) (node (lf 10773132750418740527108) (lf 9150593946049359642640) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120453641) (lf 91265840758792) (lf 44535120453641) (lf 44535120453641)) (node (lf 16108011748) (lf 111057922941002) (lf 16108011748) (lf 16108011748))) (node (node (lf 11610988683) (lf 3375457) (lf 7305739408983605051434) (lf 11610988683)) (node (lf 95119165653132) (lf 136351119769646) (lf 95119165653132) (lf 95119165653132)) (node (lf 132506252353743) (lf 1004396185324437524) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007157) (lf 97861098684424) (lf 2007157) (lf 2007157))) (node (node (lf 10537312403) (lf 13087719478) (lf 7453376419664914595896) (lf 10537312403)) (node (lf 30239992635415) (lf 9150404810258172526636) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777879) (lf 1004400584578973734) (lf 1777879) (lf 1777879)) (node (lf 9298289549712696230074) (lf 7674593209172499939340) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 88521223348365) (lf 85771570872336) (lf 990900776921169990) (lf 88521223348365)) (node (lf 103916399599773) (lf 9298023806540972556346) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332555800657) (lf 122607895412792) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249018097) (lf 6789203541226405904404) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 90169886736517) (lf 3178821) (lf 846766897147379748) (lf 90169886736517)) (node (lf 127005875364007) (lf 864776894657495068) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893197963) (lf 122609505796104) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 122609640243282) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956875) (lf 3408241) (lf 9002956957358282653738) (lf 9731956875)) (node (lf 7583834159) (lf 131953610063926) (lf 7583834159) (lf 7583834159)) (node (lf 14430134419) (lf 945837291984273428) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 891816085010481160) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416376981) (lf 16643981379) (lf 972880879511175228) (lf 12416376981)) (node (lf 66524279136309) (lf 9150593961442522431532) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003542139091) (lf 1098983323579875366) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719037) (lf 7748461250260765179916) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 270363) (lf 131951059927056) (lf 270363) (lf 270363)) (node (lf 516151) (lf 9298140903429819285568) (lf 516151) (lf 516151)) (node (lf 942181) (lf 103361341546556) (lf 942181) (lf 942181)) (node (lf 3227913) (lf 9002839851673342902292) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740205138888510980100) (lf 3342667) (lf 909817291930681380) (lf 9740205138888510980100)) (node (lf 129205167038635) (lf 963856087936204828) (lf 129205167038635) (lf 129205167038635)) (node (lf 43435743043599) (lf 738667311078342668) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194319) (lf 134155384815724) (lf 16175194319) (lf 16175194319))) (node (node (lf 114908697059469) (lf 3375485) (lf 8117414167024857743410) (lf 114908697059469)) (node (lf 92487031319406406267060242) (lf 14362001480) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16443482261) (lf 860288694903832612) (lf 16443482261) (lf 16443482261)) (node (lf 70926621122649) (lf 1098987168514752520) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 3959660571) (lf 138551552344116) (lf 945859283089244220) (lf 3959660571)) (node (lf 103916399648923) (lf 981880382318772270) (lf 103916399648923) (lf 103916399648923)) (node (lf 1567320846489067610) (lf 93465736896554) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 909407) (lf 936825695555420172) (lf 909407) (lf 909407))) (node (node (lf 1237135) (lf 7084333429808762830864) (lf 1237135) (lf 1237135)) (node (lf 1597507) (lf 1117015860944044104) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 118753631862852) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 909808495837659156) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155659) (lf 3162411) (lf 7969759141945038684196) (lf 155659)) (node (lf 12953329809) (lf 1116971880478736400) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821735768159698950) (lf 122606552866852) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023655) (lf 108858899685446) (lf 2023655) (lf 2023655))) (node (node (lf 1155085) (lf 3211609) (lf 91266713419814) (lf 1155085)) (node (lf 7315365933) (lf 136350985551916) (lf 7315365933) (lf 7315365933)) (node (lf 53331750412305) (lf 1004423672578670604) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986896979) (lf 936838887815544840) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161207443) (lf 963877533110681628) (lf 846777889579302968) (lf 14161207443)) (node (lf 33538930286613) (lf 138553498501216) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571222) (lf 1004421475165995044) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615675) (lf 6272631652368769122316) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569877) (lf 1008923977362178134) (lf 1098997064119550020) (lf 51131384569877)) (node (lf 68723839311925) (lf 119852807815220) (lf 68723839311925) (lf 68723839311925)) (node (lf 16980353181) (lf 860290895269298232) (lf 16980353181) (lf 16980353181)) (node (lf 8658067553) (lf 6567788569145960087572) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 7674674287159932289060) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 102265050841116) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166948361) (lf 105015708942344) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 1004418179583852624) (lf 1925227) (lf 1925227))) (node (node (lf 11611021453) (lf 3490145) (lf 8117396148228301717546) (lf 11611021453)) (node (lf 3154468903) (lf 12885426228) (lf 3154468903) (lf 3154468903)) (node (lf 15101206673) (lf 1004403881905946644) (lf 15101206673) (lf 15101206673)) (node (lf 13724918087124272316468) (lf 97863783038984) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10537312389) (lf 1597512) (lf 9002902921859335503928) (lf 10537312389)) (node (lf 135802102669491) (lf 8855301941074556616748) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711950553) (lf 105014501081126) (lf 16711950553) (lf 16711950553)) (node (lf 70926889558125) (lf 765688909715030028) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121506840682637) (lf 9297861653864642740240) (lf 9002947967751213940810) (lf 121506840682637)) (node (lf 139101174472877) (lf 927847081589669952) (lf 139101174472877) (lf 139101174472877)) (node (lf 106390194929471084095471648) (lf 122608163520572) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17248952513) (lf 7674647256766074994708) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 945846087204765732) (lf 2617319431)) (node (lf 1035923583015338118) (lf 1008892084880834588) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027415693) (lf 122610042732552) (lf 14027415693) (lf 14027415693)) (node (lf 13429788193594314408036) (lf 990910678095855704) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11745222795) (lf 3277173) (lf 1098971775352274986) (lf 11745222795)) (node (lf 7583670289) (lf 123157785346106) (lf 7583670289) (lf 7583670289)) (node (lf 120410953375891) (lf 990873288258060308) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 972880879511109640) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563942549) (lf 1008913530458210348) (lf 7453376421863937851452) (lf 14563942549)) (node (lf 12953526455) (lf 864786790262145070) (lf 12953526455) (lf 12953526455)) (node (lf 138003407855771) (lf 1004400584847409194) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606975676) (lf 7674692288364302270476) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 778267) (lf 774698304234946576) (lf 778267) (lf 778267)) (node (lf 1564855) (lf 963883575726948424) (lf 1564855) (lf 1564855)) (node (lf 876579) (lf 108858027065412) (lf 876579) (lf 876579)) (node (lf 3178765) (lf 7969840197942238478356) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1006739467) (lf 3490127) (lf 936838889694953508) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 1134992876326420508) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912858300615) (lf 860285394758287372) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911055) (lf 936825693675814920) (lf 16040911055) (lf 16040911055))) (node (node (lf 114358941237388) (lf 3506557) (lf 936846584397201458) (lf 114358941237388)) (node (lf 837769598262853778) (lf 16643981384) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134155184259220) (lf 846766896274964516) (lf 134155184259220) (lf 134155184259220)) (node (lf 13872496543863466033208) (lf 972891874627551240) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10537361547) (lf 1008913531129298998) (lf 1098981670956924988) (lf 10537361547)) (node (lf 138001394393243) (lf 8265123225404600696878) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101305051) (lf 860290894866645042) (lf 15101305051) (lf 15101305051)) (node (lf 2105583) (lf 9002983962463372509196) (lf 2105583) (lf 2105583))) (node (node (lf 1826959) (lf 79169669464080) (lf 1826959) (lf 1826959)) (node (lf 680003) (lf 8265105228598277226574) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 122610311200836) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 945837292856688660) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 6936777502612443775012) (lf 1204357)) (node (lf 319523) (lf 8265069165716397735952) (lf 319523) (lf 319523)) (node (lf 963883583311200390) (lf 76972189384712) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911015) (lf 936859779543466058) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887652990688889487364) (lf 3490139) (lf 936839989206581286) (lf 9887652990688889487364)) (node (lf 59926403915789) (lf 102266258800686) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843385361) (lf 1098955282677751820) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662547) (lf 828753594659684360) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 1135014318951071772) (lf 846777892263657528) (lf 1220629)) (node (lf 64325255864341) (lf 783720896652492844) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348809) (lf 105014367191076) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980599019) (lf 738667309266403340) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663780156267462668) (lf 1008926174237950042) (lf 9002920943954426413126) (lf 85837127663780156267462668)) (node (lf 33538661785629) (lf 1008919572671742004) (lf 33538661785629) (lf 33538661785629)) (node (lf 778331) (lf 1004411580903374904) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 9002758786880050085908) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483134469) (lf 3277117) (lf 9002839860469435924516) (lf 2483134469)) (node (lf 1026915284114751620) (lf 119857237147676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 12818350088) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 1004423677142073424) (lf 7315742763) (lf 7315742763))) (node (node (lf 11611119757) (lf 3309923) (lf 936842186350690346) (lf 11611119757)) (node (lf 855780147877691534) (lf 15033172020) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728595) (lf 81370236354580) (lf 1728595) (lf 1728595)) (node (lf 16712114419) (lf 891813885987192840) (lf 16712114419) (lf 16712114419))) (node (node (lf 1237127) (lf 14362894422) (lf 9002947957855609290808) (lf 1237127)) (node (lf 135801968418983) (lf 1008900880974020652) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 1004413778718703654) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 7674647252368028483596) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121508719730837) (lf 100065222246416) (lf 972891875969794128) (lf 121508719730837)) (node (lf 1135012671898730668) (lf 1135012667535720512) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 123709622460577) (lf 909830485197799484) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195139) (lf 9002812830075578630164) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3227975) (lf 7453376408669798318116) (lf 11208351879)) (node (lf 32438747504683) (lf 7084387479601361141788) (lf 32438747504683) (lf 32438747504683)) (node (lf 13960298636) (lf 7248535560) (lf 13960298636) (lf 13960298636)) (node (lf 13429788191944845590572) (lf 1098997069152944216) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13892968591) (lf 3408249) (lf 7674674294856513683506) (lf 13892968591)) (node (lf 1369155862459154448) (lf 113262583201856) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 16443449555) (lf 1098983322371915796) (lf 16443449555) (lf 16443449555)) (node (lf 16712130743) (lf 108856349327368) (lf 16712130743) (lf 16712130743))) (node (node (lf 118757994446996) (lf 4832264227) (lf 891816087560699964) (lf 118757994446996)) (node (lf 136352328261814) (lf 6863008546213539004462) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029675162) (lf 105014769516586) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 936825693676273676) (lf 1056891) (lf 1056891))) (node (node (lf 1319063) (lf 774698305577123856) (lf 1319063) (lf 1319063)) (node (lf 96718788228421268288241696) (lf 1117005965339246664) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990885) (lf 122609103093828) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 936830091722784788) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2885804043) (lf 3244369) (lf 8117540260117842952228) (lf 2885804043)) (node (lf 3020251173) (lf 9298239962830412316700) (lf 3020251173) (lf 3020251173)) (node (lf 131405532717255) (lf 105012756250636) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 801722100888010760) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 3408255) (lf 1098976173398458418) (lf 1204243)) (node (lf 8929061901273685835922) (lf 136353267253326) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426915254355) (lf 122606552907812) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712130777) (lf 118754504278024) (lf 16712130777) (lf 16712130777))) (node (node (lf 14698111123) (lf 1135014320964337722) (lf 972886377069330500) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 864793387331960884) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353243) (lf 122607492431922) (lf 16980353243) (lf 16980353243)) (node (lf 2056431) (lf 6272631656766815633428) (lf 2056431) (lf 2056431))) (node (node (lf 4362346525) (lf 1080943082922737680) (lf 4362346525) (lf 4362346525)) (node (lf 1459221259681833026) (lf 8855419053356566134862) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7852564517) (lf 134153237332036) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 9003001981259928535060) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 7674647265562168016932) (lf 1204359)) (node (lf 1368227) (lf 8265105194513416765456) (lf 1368227) (lf 1368227)) (node (lf 44535120453701) (lf 105014366601224) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712081639) (lf 972888576562495562) (lf 16712081639) (lf 16712081639))) (node (node (lf 86321394720907) (lf 3277149) (lf 1098969576329019430) (lf 86321394720907)) (node (lf 103915460059277) (lf 117659421818926) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396716465226540187664) (lf 860278798225293332) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16846315731) (lf 936842186350477320) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182836931262867980292) (lf 11678277678) (lf 945857082321043512) (lf 10182836931262867980292)) (node (lf 64324987297813) (lf 819749693805723692) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549291054346977352) (lf 1098968476817285156) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16846315707) (lf 7969732107153134878732) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506572230805) (lf 1080987068958376032) (lf 9002956972751445442630) (lf 121506572230805)) (node (lf 95509714816837451367415836) (lf 1080987063388209204) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1827035) (lf 972882535221231672) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 7305676346494193844244) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 7674692301558441803812) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 138548935098396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175328519691862294538) (lf 122608834625544) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943819) (lf 972892981051457618) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239499) (lf 3260781) (lf 9002902914162754109482) (lf 3154239499)) (node (lf 4362461229) (lf 105565330604086) (lf 4362461229) (lf 4362461229)) (node (lf 12470512453668770955282) (lf 909808494965243924) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712114405) (lf 990893079265738760) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642899) (lf 16107462768) (lf 1098979471933669432) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 8043744281021662281772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104575551798932480008470554) (lf 1004421475300212774) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067245789) (lf 828739301813977100) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8117414157133615939732) (lf 113259361976336) (lf 1098992666073202768) (lf 8117414157133615939732)) (node (lf 1135012671898615964) (lf 8043744292016778559552) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 9445746397716005126304) (lf 1004421476776607804) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3318163) (lf 7453313349478921994260) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3457353) (lf 891802893421166628) (lf 13356032135)) (node (lf 102816082665643) (lf 8043645193033766928412) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535523139655) (lf 860268902083624972) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449927727) (lf 122610311331932) (lf 7449927727) (lf 7449927727))) (node (node (lf 44531361882121) (lf 3506553) (lf 9002839868166017318962) (lf 44531361882121)) (node (lf 63225878454323) (lf 131954281152576) (lf 63225878454323) (lf 63225878454323)) (node (lf 16443400341) (lf 860280998322323492) (lf 16443400341) (lf 16443400341)) (node (lf 16577781943) (lf 134148203773960) (lf 16577781943) (lf 16577781943))) (node (node (lf 118759605141652) (lf 117653515960355) (lf 7969930291925018607676) (lf 118759605141652)) (node (lf 94905178124558541550665770) (lf 9297978763947629002798) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057755) (lf 972882534281707562) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 891789699281633292) (lf 1007735) (lf 1007735))) (node (node (lf 1269911) (lf 8264916043329066860560) (lf 1269911) (lf 1269911)) (node (lf 1153027620231151800) (lf 1008926169741606984) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 115454224400447) (lf 1990887) (lf 1990887)) (node (lf 3195157) (lf 7453376399873705295892) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9597722763) (lf 3195219) (lf 9003001990056021557284) (lf 9597722763)) (node (lf 24741897609229) (lf 102266124582956) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297806) (lf 909832137485139980) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380161132323242064) (lf 81371108376584) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5570256915) (lf 10939924496) (lf 7969930286427460468786) (lf 5570256915)) (node (lf 64325255864371) (lf 136353804124246) (lf 64325255864371) (lf 64325255864371)) (node (lf 47834326425623) (lf 909817291058266148) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114361) (lf 6051198665889813790732) (lf 16712114361) (lf 16712114361))) (node (node (lf 8043618171440365453450) (lf 123158389325896) (lf 945866977925742660) (lf 8043618171440365453450)) (node (lf 35738222026805) (lf 105557948629044) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843421) (lf 1004418177570586674) (lf 1843421) (lf 1843421)) (node (lf 2023647) (lf 738671707312914452) (lf 2023647) (lf 2023647))) (node (node (lf 6510092321) (lf 8043645186436697161744) (lf 6510092321) (lf 6510092321)) (node (lf 1459221259480481796) (lf 8265123247394833252438) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443547813) (lf 936857580520210502) (lf 16443547813) (lf 16443547813)) (node (lf 3227941) (lf 7674593222366639472676) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 286725) (lf 3211559) (lf 7453250307880231714852) (lf 286725)) (node (lf 1319057) (lf 927820693310603280) (lf 1319057) (lf 1319057)) (node (lf 98530627489893313900199942) (lf 9150593986731289870426) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986798631) (lf 1004421477447696454) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476885643) (lf 3424599) (lf 7969822193439333613606) (lf 11476885643)) (node (lf 3020201997) (lf 119858310889516) (lf 3020201997) (lf 3020201997)) (node (lf 62127843434569) (lf 972882532268441612) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986913395) (lf 846766893925957640) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013707411) (lf 107212853116956) (lf 9002983983354093436978) (lf 12013707411)) (node (lf 64324987412517) (lf 138553095848026) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441649815) (lf 945846088077295652) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812229816) (lf 7748299120674179547148) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 51129505521685) (lf 1008919579315667022) (lf 1098992666072973380) (lf 51129505521685)) (node (lf 68723570860061) (lf 1080969471201902644) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218653) (lf 122607492759602) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105473) (lf 7969732111551181389844) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 6936804524210208047140) (lf 7158066364012550996100)) (node (lf 10773348927599370608674) (lf 94568469331996) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 48933166964745) (lf 122606686879752) (lf 48933166964745) (lf 48933166964745)) (node (lf 16644882660) (lf 1098989367538212938) (lf 16644882660) (lf 16644882660))) (node (node (lf 86321394720901) (lf 3408225) (lf 7453313361573549899818) (lf 86321394720901)) (node (lf 103365704237196) (lf 138550143057966) (lf 103365704237196) (lf 103365704237196)) (node (lf 123709085573265) (lf 860285395295158292) (lf 123709085573265) (lf 123709085573265)) (node (lf 68727597867061) (lf 891810587452260360) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10537312389) (lf 12886237248) (lf 7674737348549831868472) (lf 10537312389)) (node (lf 93696104730989123407855638) (lf 8855274919476792344620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136904298930391) (lf 860288695038050342) (lf 136904298930391) (lf 136904298930391)) (node (lf 2072701) (lf 747674511205515276) (lf 2072701) (lf 2072701))) (node (node (lf 103914654638229) (lf 6346382602065745772560) (lf 1098987168515063878) (lf 103914654638229)) (node (lf 139100906021037) (lf 1008908577555415098) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010313297) (lf 1099000916973879352) (lf 70925010313297) (lf 70925010313297)) (node (lf 17249018081) (lf 6936777493816350752788) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1105927) (lf 3195205) (lf 9002857874867945439268) (lf 1105927)) (node (lf 127005338427527) (lf 85766739230748) (lf 127005338427527) (lf 127005338427527)) (node (lf 15772377291) (lf 115455096930312) (lf 15772377291) (lf 15772377291)) (node (lf 1126030764498567338) (lf 1098993765584617535) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 9731956871) (lf 3457393) (lf 972870985248866346) (lf 9731956871)) (node (lf 7583686673) (lf 136351656640566) (lf 7583686673) (lf 7583686673)) (node (lf 16309248211) (lf 1004418175557320724) (lf 16309248211) (lf 16309248211)) (node (lf 8121147447) (lf 909830483788398600) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563860629) (lf 16644595832) (lf 990895278289092668) (lf 14563860629)) (node (lf 66524816023607) (lf 9298239971626505338924) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139083) (lf 1098969576328912934) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224522429) (lf 7969822179145682452492) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 270359) (lf 136349106503696) (lf 270359) (lf 270359)) (node (lf 516143) (lf 9150593972437638709312) (lf 516143) (lf 516143)) (node (lf 876647) (lf 1098983325056270396) (lf 876647) (lf 876647)) (node (lf 3260681) (lf 846758098370002964) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740205138888510980100) (lf 3359055) (lf 9002920925262728740900) (lf 9740205138888510980100)) (node (lf 129205167055019) (lf 981870486714122268) (lf 129205167055019) (lf 129205167055019)) (node (lf 100948774286038799349235726) (lf 1004392886252634124) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194287) (lf 738667307118723080) (lf 16175194287) (lf 16175194287))) (node (node (lf 114909770817677) (lf 3391869) (lf 846774593728774194) (lf 114909770817677)) (node (lf 102816619585683) (lf 14630469704) (lf 102816619585683) (lf 102816619585683)) (node (lf 134155184308434) (lf 1004403882979688484) (lf 134155184308434) (lf 134155184308434)) (node (lf 13872528070710259515480) (lf 936859778536783880) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 6107144219) (lf 107214598111286) (lf 972880880853516348) (lf 6107144219)) (node (lf 138001394393267) (lf 1135002771931070510) (lf 138001394393267) (lf 138001394393267)) (node (lf 1567305453124927516) (lf 1099000916034355242) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 115457138689183988937637950) (lf 9002947933666353479692) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564823) (lf 8855220860888101011472) (lf 1564823) (lf 1564823)) (node (lf 565315) (lf 1135030259721961544) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 122610042732612) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 9002920916466635718676) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 765702103854563364) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 1134986279256653840) (lf 15100813457) (lf 15100813457)) (node (lf 127008023109831) (lf 122607492390962) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892551) (lf 122608834936902) (lf 1892551) (lf 1892551))) (node (node (lf 24740957921293) (lf 3277145) (lf 7969885243834116915238) (lf 24740957921293)) (node (lf 7315234829) (lf 138550008840236) (lf 7315234829) (lf 7315234829)) (node (lf 62127843434513) (lf 105012756578316) (lf 62127843434513) (lf 62127843434513)) (node (lf 7718199347) (lf 972867685371379720) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013756563) (lf 981891931620196380) (lf 7305757431078695960632) (lf 12013756563)) (node (lf 64325524332597) (lf 136355548954736) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798002144061472918) (lf 990896932388569124) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255266907) (lf 6567779557548658819084) (lf 8255266907) (lf 8255266907))) (node (node (lf 51131384569869) (lf 1080981571400237142) (lf 120953527566404) (lf 51131384569869)) (node (lf 35738221912093) (lf 123151745351732) (lf 35738221912093) (lf 35738221912093)) (node (lf 16980353181) (lf 1004406083345154104) (lf 16980353181) (lf 16980353181)) (node (lf 8658067521) (lf 6789149498030877360148) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483101701) (lf 3440955) (lf 7748461263454904713252) (lf 2483101701)) (node (lf 94569074278532) (lf 105563585773596) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852041) (lf 122607894986760) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449976939) (lf 972891881539829840) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049477) (lf 3514795) (lf 9002839863767970807850) (lf 95118293049477)) (node (lf 96218744414351) (lf 589876) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948497) (lf 860290892853379092) (lf 16174948497) (lf 16174948497)) (node (lf 13724936101522781798452) (lf 1098976173398310920) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1237015) (lf 13825761358) (lf 7748542339243313807416) (lf 1237015)) (node (lf 101717107859607) (lf 9150449846254446313516) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843417) (lf 91265841004582) (lf 1843417) (lf 1843417)) (node (lf 68727329366109) (lf 6789203536828359393292) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719763613) (lf 94567664025616) (lf 9002956974950468698186) (lf 121508719763613)) (node (lf 139101174472861) (lf 963875879145504832) (lf 139101174472861) (lf 139101174472861)) (node (lf 106390194929471083827036192) (lf 891816085010505788) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17248821441) (lf 7748434233061047418900) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 972867685371641892) (lf 4764803079)) (node (lf 1035927981061849222) (lf 1080949679992504348) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14832722061) (lf 120952655151112) (lf 14832722061) (lf 14832722061)) (node (lf 110016824881924623630630956) (lf 990910671653404760) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13892706443) (lf 3309941) (lf 6936804531906789441586) (lf 13892706443)) (node (lf 7583834129) (lf 131953878499386) (lf 7583834129) (lf 7583834129)) (node (lf 133605092909203) (lf 105013293449236) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130803) (lf 990895278289027080) (lf 16712130803) (lf 16712130803))) (node (node (lf 14564139157) (lf 107214061240366) (lf 7674737350748855124028) (lf 14564139157)) (node (lf 136902151184567) (lf 1008901980485484590) (lf 136902151184567) (lf 136902151184567)) (node (lf 138003407790235) (lf 860288695306485802) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606779068) (lf 7748479264659274694668) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 188431) (lf 6715389541134645952528) (lf 188431) (lf 188431)) (node (lf 1564847) (lf 981897974504865864) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 122608834625604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195149) (lf 846758101054357524) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1812045835) (lf 3539279) (lf 9002947946860493013028) (lf 1812045835)) (node (lf 8633913990596238000266) (lf 8265069172313467502620) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405666967755) (lf 1004400582834143244) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040911023) (lf 972854491231649800) (lf 16040911023) (lf 16040911023))) (node (node (lf 936836693155233932) (lf 3539325) (lf 945853783786160178) (lf 936836693155233932)) (node (lf 1089973376620322978) (lf 16912449608) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134155184308372) (lf 1004406082002976804) (lf 134155184308372) (lf 134155184308372)) (node (lf 13872528070710259286072) (lf 990906273405468680) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12550643867) (lf 1135014320695902262) (lf 909835981346619460) (lf 12550643867)) (node (lf 102816351084699) (lf 9150593962542034059310) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305051) (lf 1004406082942500914) (lf 15101305051) (lf 15101305051)) (node (lf 2105567) (lf 990868891083964428) (lf 2105567) (lf 2105567))) (node (node (lf 8191210140627507527822) (lf 927820693310439440) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630403) (lf 8855401038958056620110) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 12818677828) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 972858890620960788) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3326257) (lf 801730898189238308) (lf 1335429)) (node (lf 352291) (lf 8855364976076177129488) (lf 352291) (lf 352291)) (node (lf 1035941177349128326) (lf 122604941836296) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 945866978798223434) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887652997286160605194) (lf 3539291) (lf 9002947947960004640806) (lf 9887652997286160605194)) (node (lf 59927477723149) (lf 105564793733166) (lf 59927477723149) (lf 59927477723149)) (node (lf 62128917192721) (lf 1099000914021089292) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662515) (lf 91266713174024) (lf 16443662515) (lf 16443662515))) (node (node (lf 1243008891726479364) (lf 11544059948) (lf 9002857885863061717048) (lf 1243008891726479364)) (node (lf 33538661720085) (lf 6862972516317008347180) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769431) (lf 90167202013220) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599003) (lf 7305649320498383061004) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736230924) (lf 1008926176385433690) (lf 7969930297422576746566) (lf 85837127663781805736230924)) (node (lf 68723570810925) (lf 1080977167783411764) (lf 68723570810925) (lf 68723570810925)) (node (lf 778327) (lf 1004413779926663224) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 6567806583544469602324) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 846766894463025188) (lf 4630618117)) (node (lf 1368103) (lf 123155772080156) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063694914) (lf 6375899144) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449960523) (lf 114356457824336) (lf 7449960523) (lf 7449960523))) (node (node (lf 6346382602072256233604) (lf 3178861) (lf 93465736675370) (lf 6346382602072256233604)) (node (lf 1071961176664260774) (lf 16107044916) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12470512453668972421186) (lf 122605479165972) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549875) (lf 909828284765110280) (lf 16980549875) (lf 16980549875))) (node (node (lf 1499287) (lf 15033720928) (lf 8117540271112959230008) (lf 1499287)) (node (lf 7010591510958326464662) (lf 1080958476085690412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626206978131) (lf 945860936248999974) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792889672658288700) (lf 7969795157547918180364) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121508719730829) (lf 102264245534736) (lf 9002983999846767853648) (lf 121508719730829)) (node (lf 1135012671898730652) (lf 7896134310629814681664) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 9445746397716005191888) (lf 1004413780195098684) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3219847) (lf 6936804515414115024916) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3260743) (lf 7674737337554715590692) (lf 13355835527)) (node (lf 90068884532267570048622626) (lf 837755297430192156) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 14765605004) (lf 14966161416) (lf 14765605004) (lf 14765605004)) (node (lf 13429788193594314358828) (lf 1098997064119607384) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 7600842263877932630150) (lf 3424633) (lf 7748461271151486107698) (lf 7600842263877932630150)) (node (lf 1466419) (lf 117660629778496) (lf 1466419) (lf 1466419)) (node (lf 14564352149) (lf 1099000914557960212) (lf 14564352149) (lf 14564352149)) (node (lf 16577880279) (lf 114354578554888) (lf 16577880279) (lf 16577880279))) (node (node (lf 972878685320429716) (lf 4832387124) (lf 9002902924058358759484) (lf 972878685320429716)) (node (lf 1531963) (lf 7084369475098456277038) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 93464864260138) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 945832893065232396) (lf 1056887) (lf 1056887))) (node (node (lf 1319055) (lf 7600833256674315042832) (lf 1319055) (lf 1319055)) (node (lf 106115557171361) (lf 981902372551442504) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876163) (lf 114362027737156) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 945837291111743508) (lf 3326221) (lf 3326221)))) (node (node (node (lf 5033287691) (lf 3293521) (lf 972867686713983012) (lf 5033287691)) (node (lf 4094009387) (lf 95669054717996) (lf 4094009387) (lf 4094009387)) (node (lf 113813078204559) (lf 76972189843468) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211025) (lf 828743699054886920) (lf 7584211025) (lf 7584211025))) (node (node (lf 3422724115) (lf 3506559) (lf 7748524321546269409330) (lf 3422724115)) (node (lf 33538930286643) (lf 138552290541646) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106587159) (lf 891802892548751396) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130745) (lf 1098997064119549960) (lf 16712130745) (lf 16712130745))) (node (node (lf 12550627467) (lf 113262784528456) (lf 108858899480644) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 102259413696564) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853149) (lf 1004411580500721714) (lf 14832853149) (lf 14832853149)) (node (lf 2056415) (lf 6567779561946705330196) (lf 2056415) (lf 2056415))) (node (node (lf 6509830173) (lf 1134986279256490000) (lf 6509830173) (lf 6509830173)) (node (lf 1459205866317692932) (lf 8855446074954330406990) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 6778560549) (lf 134148203995204) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 1098959680724369428) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 7748434241857140441124) (lf 1335431)) (node (lf 1400995) (lf 9150548910053085855760) (lf 1400995) (lf 1400995)) (node (lf 48933166964805) (lf 90166329114632) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712081637) (lf 1004421477716131914) (lf 16712081637) (lf 16712081637))) (node (node (lf 9731940491) (lf 3293533) (lf 801734199408476202) (lf 9731940491)) (node (lf 103915460010125) (lf 119858445107246) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206735) (lf 747678908379611156) (lf 15101206735) (lf 15101206735)) (node (lf 16846315699) (lf 93465736462344) (lf 16846315699) (lf 16846315699))) (node (node (lf 1243022086335799300) (lf 426019) (lf 972878680487919672) (lf 1243022086335799300)) (node (lf 93091568025198314593337364) (lf 864785690750517292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1549304248486510664) (lf 1099000915631702052) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16846250203) (lf 738667311950757900) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386186381) (lf 1117015865977405536) (lf 8117540278809540624454) (lf 103914386186381)) (node (lf 106115557187757) (lf 1135030259721961524) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827031) (lf 1004421476508172344) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 7748398204264028389396) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 7748479277853414228004) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 8855211860285916020764) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 111057050353672) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 1004421478253002834) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723147) (lf 3309933) (lf 7674755355251759988778) (lf 5301723147)) (node (lf 3154485265) (lf 12214403126) (lf 3154485265) (lf 3154485265)) (node (lf 102158438020456222074355730) (lf 1004413777510744084) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980549861) (lf 101162317971464) (lf 16980549861) (lf 16980549861))) (node (node (lf 12282159239) (lf 16107044931) (lf 891816085010546748) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 8265105209906579554348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 990896932522786854) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245757) (lf 7305739392490930634764) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8117414157133615939724) (lf 117657408552976) (lf 990910672525819992) (lf 8117414157133615939724)) (node (lf 1564735) (lf 8265105220901695832128) (lf 1564735) (lf 1564735)) (node (lf 9445746397715736690848) (lf 990895278490615868) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3326211) (lf 7674674278363839266836) (lf 3326211) (lf 3326211)))) (node (node (node (lf 891803995751956615) (lf 3162443) (lf 9002902910864219226148) (lf 891803995751956615)) (node (lf 96218878664843) (lf 8265006121918684200988) (lf 96218878664843) (lf 96218878664843)) (node (lf 61028331806795) (lf 666609717040283660) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449731119) (lf 1098999263142862940) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214731789) (lf 3539321) (lf 846774591044419634) (lf 2214731789)) (node (lf 92484965266054652776169490) (lf 136352327729216) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16443482329) (lf 1004396186398179364) (lf 16443482329) (lf 16443482329)) (node (lf 16577650871) (lf 936857579513495560) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 117653516083252) (lf 8117504244514963456060) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 864786790799114286) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555816989) (lf 1004421475568648234) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007711) (lf 9002902897670079692812) (lf 1007711) (lf 1007711))) (node (node (lf 1269903) (lf 8855211853688846254096) (lf 1269903) (lf 1269903)) (node (lf 9445602264933595545760) (lf 1117012562409111624) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892547) (lf 115461539381316) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 891794097328144404) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10403029131) (lf 3227987) (lf 1098968476817391652) (lf 10403029131)) (node (lf 59926403964965) (lf 105564659515436) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125265038) (lf 909804096918732812) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194321) (lf 1098959680723648520) (lf 16175194321) (lf 16175194321))) (node (node (lf 5570453523) (lf 107212047810576) (lf 9002947954557074407474) (lf 5570453523)) (node (lf 33538661834789) (lf 138552827412566) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003799) (lf 1004413778584485924) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641107641) (lf 6789068428839538032652) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1286173) (lf 136352529055816) (lf 945870276460675140) (lf 1286173)) (node (lf 35738222026781) (lf 927847081589604404) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980386013) (lf 972882534818578482) (lf 16980386013) (lf 16980386013)) (node (lf 2023615) (lf 7305649324896429572116) (lf 2023615) (lf 2023615))) (node (node (lf 1319069) (lf 8265006115321614434320) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 8855419057754612645974) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1004417079401119814) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 6567806592340562624548) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p32946 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x924127861505711fc63f881d0a66f00ec1fd533581f24bea3f0c8a30fc2046a999c5f90c464cc62ee86c090472364411532fa64a1ab2996c20701e14cae0b781b8a653062473853278d5a0fec992c84d119d4c8e07b92faa643080c1f0531f84120f8298ed2b9119d0ace3c282b303dd4c6e02e861b08354c6606880cd004d0fee1f383faa62f0f3436a813706754c562c9879b0b554c4e1e780c924214c460fa837f02ca0642987c1f7116206443f6c8430fd94c3698689af05962712986c2c9059e2a2a985c20702a516be2c985aea613184431353078cc619842f45305879a04dc19b53038dce4c0645488d791b2235a97fc6110c454bf63b587730e954bee1f3803b02364ad41fd52f987e613aa97bc16d014206e297ac79f0e994bce3cf926925d217a2978c3f10c8a17a21bac3cb06e94bbe0e981dd02a54bb60ed81e902a54bae3b6874ea5d3186430a878485c3086417052e783fe054a972c71906e949a63cf92688f93228c3e452e3840e056a970c13706794b7e1f7860f082d4b7610e861104950dde1e58376a5b70f2c38c8376a5b305bc0df52d78f121a9c39b42bb879e0aea11ac21b0bfa08d296ac2b725a719bc33585e88a3f13cc28f52d1842e01c412d47b385061eca1f1c7af07c511be224846f08b14b3e8f987cca59b03840718e68a59704e428652c9806e4b02963c1d303ba0552962c21700f6096a95bc21b053e4ada961c69509d14b062f783fc8f6717bc31a83e7042e01c401b87b2909b228c42652bf83a607740ad52bd8bfa1b0295dc0f900720c74913921fa43e046a95cc8a30fc108be020822ea56f010411a52b5909e1f8e41b87e2a3bf186c8ef52b38f461d3a958c7af04220f821d7c3af0f460f82957c78f07a94ab610683e087f30f9c2f783f8a46f17b40179236a3e317b48f852ab8bf64142954c67b20954a9e34580f702360b84952c0f30fb54a8e93f879d0f0949ee107927a8b7f1ebc2df52a18dee1c0c3c2481980f60962079c8e1103103b607981d701d94a7e10d8043046516fe2cd82110b7d4a7610380cb01d54a6e94d85f50be2464294dd0510bda414a0aec15d230a17cc8de415d8bda17bc8c3415982b207540ae529982261342193c3c5064d4a5e01883f9252b0194949c7c3108d4a462fd91e6a51f00c41fc528d87de015c06a841aa51717ec944c29b250f01048f35285914e4a0e47487e6a50304e40ad527f8e2a1c4c2f4527d841a49ee06480f0849b087412651df843a477a93cc3c907c549de2fc86fd0c4549d60b3854088fb168406a847ca4e703240765271907e22b645788aca4df00fc0818026a4db1c440b4835ea4d70f2c39092698cc21e12933c59d07961c8c3c252658d42044c17841c38192083407441c18382074c0e152498b9e492432a5263861203dc08e52618c12014c205525f84524976033925b8ff61f0e47187c2a45b199c34147bd8f7a48b291bc21305270c64149822c8f7b20043de884d223e17ec1f39031007a17ac1fe522da23e17ec818803d042617e489d91390bd617642e98229045609cc13f922d246d49660278068a4af1c643c252558f3e1d2a929c65324a322ec3fe524f8e5e1952926c8511089492e2e79249916e238445952478e5e1aba922c213006a0a5411652438c661942920c635050619423efc7310ca51ee642587b90fbe045a0ccc0b7033206940f7523f86d207ba91ec3f90caa48ee42488bb91a222ea91bc293060e48dc8555239855a42aa918c7310d5d2036918880ca46f09bc889836321b148d63dc88cd0d5d1ece12d880d0f6621141fe52338dbe050c19d485f90be48c64708844a45f036c75d522d84fe0a5485580811e8d48ae2f9803b07f948a607c811ca44f17d418e822ca44b1b7c0a1850ca44707dc0e885ab0fde23cc452522187da1a2407c84bca43f1ffc90ec8c30fbd486e42f88e10f99486637986f90f09485e0c5809aa42b1284909c6650d05484633382baa41f1c5c2aa520d8bf608c2733ce6705120a1c7384e679cce0a3c748520b810202da904c59b0b7d481e37a87010f09195e308832f00b2093a329c6570b86194a902c14b028a07ba901c6330ca948062f486730d261e12081c105020607ba8ffc27b000d11f6338847ca3fb0f3c15c47538b4219c424047518ea21da43a951fb8a66056a8e9c22123a547e62d0847ca3ef47840f751eda3da20328fac8e110bd21463d98850a00f18d43199006a3e723844064007800e000c31a8258a3e31cc432a4881827207ba429c7b911011ede3db8852a3df217c8f6c8e1116d47ae2fc9052856b0f3c15a4807900e238c40751e98bf63c52402c8e11009479e10d8234a3cb04f40a08026a3c704fc09d8026a3c304d4099802687c30f241f051df80ba093a8eec3a104060f828edc10705e12b1e8ed834906862b1a8edcadf068a2af28ecc289050e09d479651d7a0ee0a3c78e51d5a0fe0a3c79051d3820e1a5c17851d183aa07740df51cf83fe04dc0ad51cda39a473c86a83032269473e18782f721fd4736870911105fa458a8e5c1d703be06fa114c2130451433e8e590cf239a411c17c90e8a397472c18782f7061640928e6c2fd06264052867d0cf2397472c18183192025472e81a82ff21b9433e81390cf060e445a8e4c05500b207ba1fbc3e707ed471e01680330072399a8e2c1fd07a9) (ReplayFast.packedGroup 6 0x1dd41bb53c98e1a0d82440c59f11014d1e3d59346a78f230c41d53c590ba22aa9e1c1270242009a9e0c79f24294efe4438500a77b14a494053bb82e24df29dcc4c125954ede058812d03754ed63d0858326c94ece15a82bb0cd609ba9d8c5f7007a0fd49d7c22b275b200c42753ab83ca054a9d4c4ab24594e9e10585baa7131e7c9c453a584c2191a9d1d1e306794e86061846aa48f1c8c2ac46cb8a2a100436681310a01197638681650786158c3c681f70b262294453882b2506230c1b0835f0322064c39c8737248e01c431a868b01ee194445b91f301e6173c12c82e10d9619743fa539f840e03a29cec13706754e6e3d593998afa4d92175c71d05d54e5e06380f085d705cc1758378a72b09748fe5393a4ca15529c8c44908a91c463f688ee82d305a43888360a71f1adc3a5538d83ae07940aa538989564e229c5c61104994e262c19387841616f29c2c5830b794d1e1029346a707183c23c40eb83be03aa9c0c1670ac21c2c2a0537f852a49149288654a6fb07fc09481baa6f705ec3918556a6f303248fe53778d7e1d2a9bad28503254dce0b38192a6e303249af536f826e0d529b6d2710b594dae2fc8626a6d31c5c2ab53678ab64d9610784ad0b794d8e06480e8a6c31004219535f8cce47f29aec67123f94d6e29785baa6b310a474453578c1e189a9aac29f045d4d4e429884aa6a31c2c29f534f81761efa9a6c1e502b54d2e2d587392693230c45343e387920f8a9a3c5850b794c9e42687f2a5e7010c970c5fb04654b563df88a4a583082493c52bb83a21fda957c66508fd4a9e2f99326a52f028c013528f8f1a158c2d552758cce0ada419c833116149a608986a105e5493e333829d056d491e39b85ed0e7148f610e92f285670f3c1594199807e0662237c3f108dd488e2c99222a44f0f9c91e42b9843a0ae290bc3cd25c147161e792d491f3086495348f787ce4a5a47ac02d023523ce019921691e317b492348e98bda493a473c71524d1238e1e092ae91c3084c95d48d987ce4b02468c3e7251d206631d8818919b1eb434148c98b2a49d2457c039244d228e01d926285bf086416f42258426089212bc21704ad096e10b825a84b3085c12c443f87d610fa2d6c5930b5910161f4840488170fa42054241842a090211fc215047d08f610a823c88770fac21d435d87860d72115c2130455089e1098226845b084c11642e584320b92171c21905c522561e091c487ab0f041ea484380760fda1fac3e707e90ff61f383fc89770fb425d440787d2101a204c3e9081110361f4840c896f0fb425b44bf87da12fa25cc3ed097114f62ca853c8a8316542a044698b3211a23f7c8430fdd210642188409067210c41948279086209a0e8c8af03a11fae45787ea90db22bc4364837915e2252007c837001d205e41b8816900720dc40147d7906e1f5a3e5c8370f951eee45187ba913f228c44f4877914621da3eac8a30fa9220e4518882918f2324463486b919221aa42ec8c910b9207646c881c910f2364443485b91b2216a080c8e90201230e47488e6912723a4449482d91d220b23fac8f30fe91efe47987be912323cc448488591e62212433c8f310cd20ae479882a903f23cc40f48b59186233244ec8c31139223e461888e906b230c41a489b91a2226a43ac8d110e921864688860902b234440a47d191a21f42446c8e3111921ce47188729053238c414481391c6204a2e7c8e10b9d1ec647087b090f7238443d476791f21d9a459c8f50ecd1fde47b87668feb23c43b345cf9166173a3f9c8b50b9d07463fa81d08fdf1fdc0e847d98fe607423dfc7ef03a104063ec8100801f1efc00747bb8f76003a3dac7b5001d1ec63d8800e8fcf07dc2c985ad114e23a43f381650322239c3868737114a23cc415830906bd4d16224846d08b10a4e10985ed05250d7e1e1835e86c30f0c1b0453f8b2a14fa280c5970a01119e2cc846688d71664235443987d610e221ec3eb087910de1f58436897b0fb425e45ab8b2616aa2d4c5930b514c560fe9314a41f167490743e384220f8a975c77525d54b2e2cf92caa5e3087c97852e587964b92117c21b045d4b1631d92c4a5331a8494c522b87ce48aa922c5f1248949b61e1926ca41b086c906526187d24982908c3cf242147ae2fd91ea856f0f3c15b4233843608ca118c21b046112062d0848084d3087c134426d843e09b2135c21f04d515462ce855088930fc422451db8442476a23dc5a108f511e62d0847888ff168423f4339879a0ce219ec3cd06790cfe1e6833e86f30f2c1bc424f843a093a125c21d0495094610e825084df087c13742ed84420bb2178c22105e113461f984d084930874124441987de1062288c59f0a21143e2cf850e8a1b167c2864337879a0cda19dc3cd067547761e591dc85eb088417a42ef84420bba179c22105e509c610f827088370fbc20d441787de105a209c3ef082510561f784148a13167c284450b8b3e142a1eec3c907b90f7e1e483de87b70f241ed45bb8b3616ea2acc59d0ab115562ce85548aa716742a945578b3a155a2dcc59b0b7116de2cd85b68b7b166c2de531b87de4c6a98bc351262d4d0e2fe929e875f080c1d752258b3e4892932c22124c948ce1e692328caf087432b534191d2239c39b533f8bf21b0299ec0f705c24a9408e533b81e24ce602a824c8573)) (q (ReplayFast.packedGroup 6 0x7640ad54a98e6a52a2a67c5ef1a29533601e80311839392607c83cb079a524417a86971c91532e2109258a99301c40398d552966374258ad1f304b527364e68b1505862c7a128c3cb079a0f3c135825104d1531e3e49258a98b29dc1618a7ea98703fc3d854c1820e0bd2a5fc5e30d8152f6a5783faa9770f2c1e68df5255e35c2a5cc08104e152de0db82a2a96b01c404a54b387960f3ca58c645011609c2a57c84f0f9601a2a56c63b087552ae4298856a4b7496c11442518bb6006c12854a98be208b49289202a93f01cca4f53fda7fa08b2a53c07b0c7610f2a52c84d07f9528e90f822ca943004c138549f90021f5404c549187960f3498ec1130d420bd2690c3cb079e3482356c11b263a1ab2a47c1b70e952d465c382c316a14abe34b82ee96f70dfc5bd4d458d161aba6a0c071013134de06d80949a5b0d6431a92d09a4f079c0ec81549a4710b41fd4a43948a290c1c08a509a4302041344cd980721bfa64ec60f08312dc634780ff09751bfe90f822a84ab0f2c1e686ff19b22dc469182ef24ca50bc95786971a6e327412a8d4504e62382634d49f0459308e45a87fe96e31bfc66c83cd0792523c6934255879a0f3c6118b4907962dc437f8cd9163a095469082690102350414a8c689a4f0f346118aa88dff308c1e686ff293a348c6968c231a8a4bcc64e8d270076524434587e185c21f8440d549d87960f3417782ed0baa525e00a8232a9234abc1848d228dff1bfc5544d3f8a260552693c3cb079a03d407b82ed1a45308e1e683cb03b2527469f81e702aa50bc6918d2718461bf46a2868b292e33642fa802f0dc65244115949f8ffe22d4356549d9a7e1c146934d3f9a4e1dc43bf8d3f293714c43834d3fa93652443b881d9293a34fc55a84e50b7534fe693949102521aec2728a2b1576158c69f549d8df6349aa4dcd2703ce076437d8156a92f349c979949703ce0764a4cc70502a9525e979949583ce07640a94d27a9220f341e48ab906aa349ca49c347155952469578d232922336437f8d4506124bcc64e5491a55e348c1e683c9291f0be41838d271a8a523637e83548dff4abc69181e703b20f341e49343193a0bec69383550dfe0552a45c5fd04654abe1e583cd05de0bb4a1785d50d2e005464e82331a8a0c7466c4be389524aba5e9c38d11c528261e1870d0fe9123e5e98be317a2123c5044be3892e122c5034bd394162f4c2468be2a91300f41fa93ad0451133e2ee8417099d521e10f821d056d133e26785108d371a7c34d54859f7e44d418e902ca823009c98c9410a9071eac10784b10b794d2610581390b761dac2874ba5841e12c43d59208910b162c52a858911092dd60ee8558911304e40aa4885974a0e645ba486b8aba1c2c3c681f727a60e649a4475981762224442886b114a11ac3ac9462a90308241ed547f809a00c4034947da5260fdaa3dc17b0e461552a3cc79d0d761c1aa14c78d285151de3d38706a8eb03140638026a8e7082c9c2c7a1270951c60b2870d06bd51be36e833ea8db1e342ae85aca8d708142dd54698f4e15f42dd54678f36518aa32c3ab07c1518e0fd84930b5d51861cd8387164d517e2b18192905f208c417545d8bee0feaa2dc4d50a2149be040821f24dd4dd60fb81670abe4dd42d55459851e0a2478854579e920a1c81951d7a3ae0a241438f6aa8ab050c28854538d8a1baa086c111021a07baa28c3cb02de07baa27c7690d0551360948154a86b162c9db9435004d512e33880d508fd507e098941e97ab50bc867482d905a20ea50cc26d010a02040774a0d941a28945fc848917c928365ea8a19090a28325eac493091a2f52315c16f25c918a631485d10c5551262248456a88f04c436681d1104a0c9aa22c0d104860aeaa21c1230256009aa20c4c10a1950e6a1c817505d94a5e3389296a87f079419f5439a4ca50e4177543d8c8609baa1dc70b0e7120c64188190a8731a7c2aa543790d622aaa1ac16b024a06eaa19c2d924d950c616c835e904f04c4413542f820e0bb2a16c1430a1d50ae09c850ea85316ac9a4d3490e6d209e2cb83c30d9a0b6419388270ecd509e26884eca1cb0b648725425a6320aeaa11c3f307e2154aa10c0b50252070294bc0d5057504ce2c581dd026a04cc9be93b7252d507e3668326a83b22942d65419888250629dfd3bf10d121be3f7886ea837149428754198ed21db42ab941783be47e2a0ac711032520c63f58830a6b715f49ad5413807e02da3f3c5630fcd504612f91fca7274e4c1bc540f89824892a06c61b00ba10629e7c39f279d4d7606a935ca8170254a04c7d7109d1eee3dd8810a80f077c0785405906e059c38581d109ee14faa01d28303254fce09b815684c7098c9f95401815a03b29ffc1930fd620fa9fed3ad07f54fee3d5922ca7f31e7c91653f78f5a4c7a9fac24327e70b9c01353f18bf6189a9f7c7ad25594f260b293c8a7db05ac0b68026a7930e1c9e441bf82e206fa9f5c76b0ee61d3a9f4c7d711814f9e36b87848d371a6c3c253e584064f8e3d683e0a5b3080c96c53e1808608d29efc04323cd4f763b682baa7b720fc45685aea79705bc9e553d98c8609c29ebc4c10aaa1dcc28652db84ba4e540ef92daa7ab07cc9e9865d870e19729e9c5630f1a16b29e8c7a3263d4f3e98f93cd84ba1da43b6837703be4e529e5c25d272a) (q (ReplayFast.packedGroup 6 0x9e4aa7c0e129691fb63f68766aa9b1cbc355554b87ce23a491d92c890130ab4404554987fa502404c55479096223c28f5545829e339aaa1ccdb263633e2aa0ca6b0abe2f92437c86f08d154fe2cf85a11a924c6c709550f8b3e1674a87553d8a6a523aa9dc6972a73041c17954d38bee534aa9bc5cb0879545ea8b80668813014c3048408aa6b4c04377405180a21ec2a99c85f11b154c6319887f10a62184425843d00062362a97c29f2a3d54b63198535086d48d691a884aaa5703e408b48e9850623a2a94c5e309a12d6e5ad884ea7c30a9c9f055278b3a1684a92c08b0c8a1122a91c69705e5118e23284632575548600d80b6818302fc06087b0aa3f17f4943551d8b3e167494c551b8b3e16742d08413082a176c00d8448a9d300f4a7455198a3a223442355178fa21f12a8ac8d9281253e20e3c1c70b5d544e0fe879b0e1615741c68bd3278e1cdaa88c2ad047d543e08484d099471a2c07b83fb108a213c42580f30fc6328a94cc3f3253151ae18e822a8b0f1e842c3946aaa1b18cca78c5ef29e14d1e2559346a54b08241a99278a4af1e7c92b42e381ee1a2c184811b254a0b8a075c1d301d5542e029823eaa13189431386652541541e3828626aa0b1844a7a48af852a22ba73ace75060e0c247394e759cea0c74741411d823a540e90e87d2aa030c64148822ca9ff1c5c2a854fd87620aa2a7dc0db29f301cc04a54f782a205240f7523186c60bca914c0730c6610ea467c31b2462062446792b924514b4631a828325a153d6194824ea9e71c643a654ef86520bc2a2ac6df28a9534e01e822ca99f03fc17f82e329da08b2404c23f05aa2054404548d879a0f24a4654cda6a60ff2a5dc3cb079206d4a5d521f9002213466ac03d0bee0ff237fc2f71906487c37f8cd51b120bfc1828cae99ab17dc01e8ca71ada0c5ca694ca3916a0b8c45183870d5d1bfe90f82f719061bfc66a8d888dff17dc01e86ff29c6328c6c4c5f718bb00f4a6946ff98da317407b83050dfd36163ca83d5110a1baa66accd5194e0c746c44ca39946333c1828d84994717dc01e83fd109e200ca668ca7194609fca6754cd860a352c13f94cca43f0bdc6418d7119660c1401c921f045617c46f7521f9ae232cc07b83050072487aa76c0f30ff153ae6aa82ad04a9534ea69822aa9c70a746904cd5860e0c1466a548f81fe523aa67c5f7007a0f341e4822d05f2523465554cd8bee00f41e683c907fa213c401822d062252346b454bb8e920edaa47c68f0979337615688189933534c11648df8c6a1952442c84111bd0bde6418ce118c6523c17b8c9919d60c04678825507960f3c4428cdd06b252ea442cceb060203dc44242f7990633c417b94cd19c952ee1568b4a910b348413994dd1a2a18b42f78884a91f320c6788c6307960f24a4783b3036252ec64c548f85ee3394a668c990076318ca4794cea99b34542f7814f1a16095460e94cd009a10b4a5e54bba97622fc1e583c9299e34841da8cdd0e4e34542f7863504f61952a67c8bf07960f24139829d1a2a33742f78635016a0edc3938654a97700eca47c84d11b234526e3c3091a0b17cc01d8d051a37213c1fe4d0581ee2d6e3f1811a85ef533c17b481b8a6a12f23f0c0f700761f8217bcce11036318c64c8d0504aa0c8c1e583cd079e0f2417b82fd19d6346c0d883b707660a7466e82ad16ae0d2435d8b5a9a0b095419183cd1551206e67082550646206c68282fb007603dc08a834103ce076408d87db02ae03cc170868b09aa346a40dc2fb007603dc12a83230d1e0b84a52881a9907320c6e3949d291e318a442c03b07960f241fe884f10921f8c45d811d0caa06341c98387110a343aa47d49119e20f2c1e683cf07920bb4a1782ef004232642f1869704e2346c66e94bb291e0edc1da81b729c6343c3978d14a91f346c6788c990ef20f2c3b883c90e4e538ca4783b2a9c709cc68a863529c353ac45f8654a9770f2c2f183cf04e2337468d8c9904aa33ac18d82ad07960f3c1e48b4b169a13b41c0837f16a616345204de9879e0f241868de8a75f0a6c6904e61900a08fa6f4c3d31699371e6e385f30bda37ba6e3c3cb079a538c2f792af1cc1320e16b8c830bee17d4a5d4c83a9be37a46e394ed1bd2537c6e38c5d2922320c01e94e09b8f53bc01e8dc7063a4ebc9154dc7807a0ff442787e3100653946e34e498c6a19426e3ce4907960f241158229062e09cc6e383b302fe045aa78c3fd24761942a77c3cb079a0bbc2f194dd194600f413a94e89c9303d472454eda9ca324aa75c84d245553a6a698228a9c30c74a70822aa9cf10ac47b54e587960f349574de9a9be31d46f48cb2a9c303e490f4de9807252446ef82d729c209cc11487fd117653946aa829d29ba36a46f7862d062e375e32a87351bd21144a59867b1bad48c63449230a9cb095401c82d72922377ca70827304521ffc45a880125721fe443d91f301f2085415688191ba2538c18e868924521abc25e8561089e37a2a71c2d7297553866908d5504ea2384a5d54df87960f34a1742d3855a0b4aa6ec3cb079e52e2a6dc295045123a631a88e8a967089c63ed2510ca1304e6098031005631d2609cc35006e304a5b0c2bf05922d82635cc6b296631f2a6cc8bf0faa52d2a6bce3d29ab03e408d4255879a09541e792dca9a7529440054d183ce) (ReplayFast.packedGroup 6 0x11cc02e8416ac0714a4a1556019d26108482f55ff9d1e413c210905aabfb108482b55fb884223daafcc05d25bd57ce210902aaa2b2a0caf98a80a78b4f142d7527b841e174c2e8927b2a29539e07194e6abef0da404393b2abeb0da413755f388022a12591c34506922c8aaf8c57d2b3557be0fe8cecabdb07dc67655eb83ca4784af4c081056914062008500abc329fc1628a76abbb07f428d92acab43081c324c6492a6b0794074527da4fa545607880cb0ce54f6e064932ca62b4c54938d27111294ab63cd93db112941f62bf874a9ff7083493c4f13809e23da51fcebf01b63d224e9c021016d272e2c4874a8e531ca416382c513a51ca658c82cf13950e5e05583bc81371dd43b68397013617ec2fc874d255a0a3414590370bf2411c3ba876d0e9a2c44397904308a240f4575842b1d0d026e1cb85fb15161db404d83dd0eea1ca42fc874d147e2a3a676c51b19d354d42d74a3f8bf21cc481a83d314fd1ca63b6809b0eea17e43a68a8f206e17e4823876d07ba3c4a04dc5f901351a1e3ea94f88c93174c2e88783179603a4ad080c90ce5026e3ba876d0e9a17ec3438648812f026c00180968d0f0a343b68a3f051a1db4547873123d64c7c33d828d151e1cc4837873520fa5774228844b1e42545483346498bf61dd43b6874d0682411caf0828b0eda4ab432483e1041a3a1c58889c50e5e038c8218451207919263b692ad16221db4956827b2002174c040826d05623fec10a828f206e0f9c6768ce90bd61964324872d0e5e1ca456e930d147207d41ea883f10721fac3fa81970d0e181c993922aabcf0b2456e52ad85960b3432589c9255a2b82af2c57d0965578654795e11515578e2289042abc340dc3b6931f1e2719ec81e95dd0e5e410c228844b1e2640eca8ac0372a29577e4d795dd859e29faaedd29311a1574698085ae872f17e41cb546181920ad21cbc7750eda1d34aed94610bf60e5c145876d261a5742a30c7750eda1d34aed95dd28c22a3aaeec76d263e29faaedc5fb20892c6e1618b1aabb31a9c1a49116a6430ac43394bcb83a6077c0744ba182160bc25c3d55900cd29d606d89ae949f08040dc406b8062213c3e5806a872f29d41cb83910736293c9908b8694eb2e841ca838914ea4c845e555d78ce256baaeac4732b5d574e01b950c8517574c146828b1e3d574e789828f2089573e2e985d12b9d574616582cd2aca0f8410689c907362692ab2cae1073628baa30c38d14f14a460219290968f03dcac64b27951e289c1c98a7e96430ca4ab294f4947f2d1c5938b21071a0e6459691dd147d2c9e5a38b2728c20e049908b2cab9f0ac4126801b04d9518651f9461168d56962ea85d1065253d400e82f4a61b02ac986932115ba26e41668a7ea99f00bcad254b38be252caa34c68f299d14b62969468a823521ca0854478b2e511aa27c775289d4fd611093f488df18f423752278bde489aaa6c5ed2a99573601d83fc919f17b4467475989121d62ae5c5f72911517e0fb945e8267075409947e7870a1f9a47cc30911f15716ae288fcab3f07dcacf55918abe5642a6dc03529b555ee01c957aa4af0f2c92b48af842622ba901c03707f934b62f7920285030a0469653cb874a4f2a9dbc58b276d57262c49376aaab17dcaaa55c185065702ae3c7ad24f14d262949348a8e30e1ca3853d383ee4f4a9dec20b27794b261f392c89033085c40c48958f3622522dec49f0b792f8e0658be2ab8b0afc48b55c3924e0af448b4017802e00649834c998bee3262ae0c0710c6a0962adfc5f31a4550b636f942cab7b17e437d9308ab77182c3068784a8cb080ca324a178aee285a193c6c7064d56e6040807d23f956de2d6943708d5285e26095b4891f285c24755b582e21552a26c1ff289956ce18883151d253b8622484529db33b64215842522e93b66770841d1db12fde0ee81d50375133e00e813d099d285e50b95b3091212545fb55b3942e28542438a22ab6318f42244a17892612442428a16ab5f184c20b55ad8f061dec2cf81410a1e56ae02b81ee97772eec2448bb088cf02ec24684669cdf56ac07180e11cdd56ae77680db1ec53eb67d68305063a43fa7d6cfeb060e3eb2ad4d5a9060e0c147f055a99f560c7487d55a7a2f20c1c87555a5a4b6018a8e4d2e92392093aad1c69b05e556862d080cb03dd567e2af85aa90ff226c43f559d8cd217a22dec56f088250642de81d303ae155c3ba91f8ab3708443d785ba993300f464c5599810209baacbc76d0eea1d2a952c7a925490f7e10183deab2b12bc341559182ce5642ac9c1f7032156460fb8192ab1f38a4a938d66ab1b1a2c1704be18b3616745ee8a670ac62f82ac5c31d0612338a40dc0f9103556262798b70ab0f03e407b8d7c8ec314fc3b087beab0b167c2ce95838d2a1342ac0c69729dd55fe34b86c0aafb0a648fe557b862208aaabcc79326e955de0058116aaeb03dc08b557380020feaab8c36323f955be2ea8232aadb00b492c4d3f83d2076c69f55438b3e1684aa1556b83d2076c0aa55698362504aab3cb09090a2bcaab2c01d05e155762cf85a12ab9558e611822aaac31aec1de47dd8f861f72aafc039023555766bb931b1a49556e2cd859d150e2a242af8a26aab320143e04cdd842e09dc66e5557810209b2aaac03d07f532fe65f95271949554e1788378aaa3)))) (q (q (ReplayFast.packedGroup 6 0x3a7cae78e96832b026cb1f8161255206540e2846904ea0a2410380c90bae1e0c3c0809f0152160c07881cb15d511a613a82890596081c06485d70f061e0404f80a908d208dc2c14469819217440788ad303963a5c403908d084242420e5c5d12b9e581474f90b7084242ea0e2d2a90ce20a2414281c5161228e40e587750eda1d3c8b585631621072e228956722c1071616581c515b628bc8b084510eea1db43a7916b0ac62b820e2c2cb1e3d06861118e751cfe0c147574197895a49ea0cac0ab2c7d0586b1f809b15161db40cb8ffb02c2058e3b6939882c357843388a8314fe1e640468a8903fa05840b18a2726ee4dcc45388b1250621040d0837b032a22541888a7883431dd43b6816b8d7e1d320b1d5e10192175c2e887830f02080404e80a702d6058c0cf83a903de3a049d94163abc2175c2e887830eea1e043b6874f034207bc74095ea82c357843388a831512122c53f81fd0f32246404682130bae17ac3ba8659151e02ac5138b270ac64f4c94288a5114e00e4433928304525644a2f87f9150e072c0af816102c656dc23487b1086a011c2018559150a133404f8b2e832f0234b1f809b24e202ac513930d1512065c9da8a8e832f29e43b683d1151603642e985eb0ba2065c11487fd102a0b4415596190ce5065e9b3820d07c20dec1a0803906a62a343c58195832a07140cb478b8d4e1e2c3f487eb11ae23b496b86e98eba1ba2986d63f24e2026c055876d0eea572498653778eea1db49b2c55b26ed4c360468a270eda08341f0837b07a22a2c06c85d30bd61744547930d0ce6032c25180f0a61b07dc155867105a22a0c409848b0ff64a1401c82288fdb164c3f6945ea4e30d04545808d2c7e1db453f95e10f3219c4541927106f64c341de8a2703ea0f5441f88ad0fd64d949b9c6bf2c894c3606485d70ba21e0c3c08201033e029cb0595eb03dd49c653c8a8b14fe1e641a0808d2c7e1db49868a2703ea0e2c1ea883f115a1fac9b28a7f144e07d4af0867115061e643ba876d091649c42d6855b0e9d4d9654493650ade156c9b98a86ac8b122c2d693d30ab6565c547530d8eda4c320b5c7830f02478ca2881ef276605ac1218026a4e3289c53f8a8f164e49c49e9564387fe143ab20c6a727a64c04374563fab4258f69528628ac770a241438f50ac730c7464c560b8eea1e043b6877b2c160acaaf8c52f2be14a162b193d3250a065ab04c8d30dd1577e54082cd1375575e5d9960915155686af395df15151f9e3c687e6a8c3105c06882b4a583588402e95d6a3ef06dc1de4583a51a47da04dc58328c21db404d92c12b42579ab19c5fb1e19400e2ad84588137160c3b692c10135279e191868b0fc127964f382cb059a0b044f24f1f95aa122c56d4e8180b2093a04dd4612bce4aa4064809b0bae1e0c3c096070bf6081c0788f1f0ba2573cb028e8120061084b194f1fa51a07bc05495ea9e1b3c3478f563786123dd2b1ad05f1efe0c2480c5003a0064142b19d00504f64172500ca0105960b344fc561180fe5842b18d269067d58b6b169050ac5f05b40bb83baac5b0a3c78a562b851e41725d9cbb3059a0b044d855e7abce0b2c16689b8a3d341b41478f18a00709ec8014583813651842fd91e90b0558a63c98cecac4f131401356238af21d2a9acd6232c4e10bc9ac5627a09610b474656239d1e41a4215904ea553588c16582c1152d47a62e985d10c521c1495491e90ce611ccaff8aeb05822a628f4c6290e0a4aa48f483532c0f2bac1658ad2a3d31744b0395ff051e581440380e723d14aa62e985d101da4f6c339955701963a04b0d900d01e210bc1068aeb05964aa4569562582f60de2b11cadd057a2a8ab10c05d0499559eab38aeaac170164b054583813651842fd8582a3d3399c8eb842d23d1160e2c1961f0ba2579c5d983d715d618a4aff834f23be201a806d07704f64032954d2a90cf6581a2c1c2c1059a0b2cb0f89b9136226ec33889bd090e4aa425996072b36160c32589c8a55341a4746906d085a4aa2b0fc7050c513c7e80782791e3d57a606695e89d033a4413d8e809e1b0a3c13d8f0cac3b39d4749561ba0da09ec80455f7abee0f52afece8d2bfa412aafbc8850ddd4a360ef95f7056948fe0bd817107752ece4e282bf1545141e02d850708312d861b282f29403282c1648bb293cf2d8450082bd13cd201e403923f2519579eaf389c4ac1b15cc26084e6a51b19c43c1878108364a3400d960ca0fb1dd43b6907c900f19c4403523f8ce21e0c3c085072b5e006c068923eac33129c93d56178f121a9c37556158cae07baa90c0112a415186a308a8a965f02a40134b25a0de0bf480e4b2396462c941a18b2ea8c351842fc876d0ef6526c31455f3a05257cc742561386c65662b08c19f016d5186ad69460a4fb174c2e8927cac1f48ec46c560d80b648fe9d9923f056956b61a98628900f56bc209801b01a256b49d98369056908fe403823eac170cbc1275609935e0b1c53b5461813617ecaef86290e0a518282bc41f20ad518654095e10ba2581c33d96092c1a5184affd5ff2c163a2420f8e8aac17109cb055461a8c20324338841325be006c9d98369040e56b2b06d5e10ce22a043bd86572c0a143caff95151d16582e2169048ac133a34954842d20d1581e9558e91085a41da913c031244d4ab60fe92acac0b) (ReplayFast.packedGroup 6 0x26c3378624965704dc1a892e294330c6c83c475786124082378c6f1168a14545a046f18a36146459f46eda3ca143a1e3c4c3259505ae37887570dd9026e50c816b078e026c3339385273649f250cc09b078e199c0b58a8927364e12375c77b08264b2c26d888887135314b0d416b82d60f1c04d86670712187ca854389813605ac30f8a8c82d70f1c04d86650cce05ac1c48f0d057a2d9a1c4c09b0cca0f1c0b583890cce28621c4cb2b090a2ca20b5c3890136199c3758b5f07120af4164816b0136199c4f14b5f8712026c3338b5f0dd7081c3754b5f871205ac1e3809b0cce2d3415f89ea90db05c40dd438994f205ae1e3809b0cca199c1c4816b057a21b450cd4cf090a2b52436c09b0cce4764103816b0dd7174c25786eb143256a20b5c09b0cca3c344368b5f02d6146c540416b86921dd43b692ad06f605aa436c09b0cca0e2432c877b16be0d245b195dd112a4ab4598883f0a26145c4368b33274204e4b214b63871a2a3a5afc3c714fd2cb606b81ee8b531a9c3c985a887130f1c04d86650cce425c5b28b6716c62cb43c987750eda2d7c0fe8389112a20fc45693650b592d9ea67848515352d963338349152d2d8e3bd866716c62cb628d8b2d152d2d8e5af8b670692573c35385130a2e544c5b193b916c947661e3809b0cce4e1284bc09b0cce29da573c5f92b2d0f1e3b683c7104f1dd4ae443c7904e026c33392a5078e2b9cb0e939b16152b9e1e388270136199c573939927362ad2573c09b104e0f1c3338ae7161a4e6c9bb4ae7904e026c1e38ae7057e1a9c8ec91dd104e026c33385d10eda082493c834d04960f841bd83410cca174c2578a190bf217ec84b923f0ab6559c21491eb051246428eec2bf2be2270a8eccae9273626ea573c6672be22a82375c5d3095e28642fd961a878f026c33392a5104e0f1cb0e876d0cca174c57a8aa516262bb406186eb23b228ea375c78d090a19643bd856303ee56dc1ff840103962bf21e3c8270eda082493c834d0682026c33286670ba6582c1e39399155e2ac455d80c30dd6476451546eb890a1e4c32c877b0ac607dcadb83ff0802072c55943c7904e026c3b6820924f20d041a6960b057e199c2e986eb23b2026c3b6820924f20d041a688272c160afc37583c70f260f841bd86650cce174c32c84af143248fc2fc85fb0ab615cc46a808d15ce2bbc51e8b070a364dd2573c7930d4e559c28d8abf14622b9c363870b02ce1fb28ecd1dd04d602ac8ec96328dd71e4c2c986650cce1db432c89bb26ee26f44da851b090a1a9c36386eb11ba234c4568a0927a65862b05c7930b261994333876d0cb22a6c54c8a9115262a9c28d84850d8e1a9c37588dd11a622b450493d32c15587655282bf138d58664d291dd136d582e51491dd1529209e41395f11511209e3b687752b92209ab02c1390a4a5102413c09b0cca3c3432c92a50eda082493c8341069a164c1f0837b151a29e45478793104e581451391dd2c15209e54785a30eda158c2ae8a2723ba1dd432c8827142e2a1ab05ca7b14fa1b1c3868a0911ca4b5ab02c76d041249e453c92a5151a1e4c1f0837b06824f4c45388c325ae1d74b2055ed8d8e4e4e3c995ec8b5357ac2d4523f8eea114c22c8083015656c41dd923f2725275e4eb848513a957ae45488a711ae230c375875d25ad5786042826c95ef2bbc586848515ed531614495e0a01b531480655e981861b3609886ccaacf559c39d47118e16059c39b87110321559e1449566abc3430413a906c8e771e2439d86f0ab9f0e44956527da4fa2a82ad4c27505124302ab3d1d504f6555c808527d857a2b6a366c4010d9a49f2a85caa5057a2b7aa67ca99057a2b4aa62c2750512431a786ca83090a2a0246ad1d91e191cee46a873aa8bf0d8c135543b8f2616baa0dc021003a035a9c2d385135e26c415e89b8a70b531416482bf152d0846255821127094efe1cc9284a73326cc15f8a90a6ef2a9c15f89c8904f2a3c53e8a7b15122a14386878d104d425e86182ad212d4dceaf493b2a61f4c3c2d6536d8f262c3a7d6cfad20de3e0c184901c83430684b0e53678ade16da986c1d30aa949f69df846aa4f7158c1c99314a4e315f42db47b580ce1f0c3da4b2d87124ab258dc79b26da225246ac8c311a92796ad4963493bf14bc2bf85ba8e53279439489df16362cb204dc5d90135468601e83fc95172a2c77850bb87164c5285cc60908193c7e15688189ceb0134a674e6182860cf25b0ce610ff12cbe2279182964f0ea43a74007916e23048f98803000e08a2545d1850842466248cc6092a15192688d8eb90842449a0b0d0b52172108474e409bac7e026c3248160900f0d4c7fd4649841a19223f4c10f16c11e660fa839311c5160e449883a82c305840cb41cb8272506a0e2c58b26f9065e95495e11515058e10784ad01dd0586b1f80c9273e026eb1f819702c658fc04d816104ea0a240e5876d1ff6174c2e881c50ce6555c25190c115d642dc214961f218d072e0b082c12c7e058c04d82750512174c2e881c50ce6555c55084a32182124454c41c5819202a404f876d041a0f8406c85d70f061e0493e85830bd6174411b95cf2c0a072c0e290b71e2642ea0cac167282a50ea0b1d63f02c606523c5c4cd1dea3b8c20f8eda899b13348bb842723151336210842d234111a62169148838b)) (q (ReplayFast.packedGroup 6 0x5abeacd814f07c55ab6a0682bb0ce25912299d44506a905b63d385330b75049e0938121079e4c640f7816d27855aae1678b0e95cb2b94577558389de560c27456a9826e054a59bc49f08f92ca63078620940317842ec86208a031b1428c850093ab27545008b2893ab2cdc50089d4966f0b3c5008b36ad4b02d40558585268e5a94acd95a0ad4f1774b1a4ae5955e2b9457689bb2cce2b4ab52d3470a6618a2b51c3b10ea14f461d693d0ad4316243a85631828650b4912862b2c615a7e05a81c0ad3b52e4151569b8c3e187493f5699826e0cfa904c20b0a661e9c904411f8bee03e466c4119823e001408c56978c1e1892b4aca2914720b14517567781f203dc8775621945e2b841c38ac89787297c5e485611785348e0168d22919f00cc46753218c7e4c82253c793094d133e36b84ceab7f00c4adf54db8be2536a1e3c6d7078d398636f8e608c57186cb1043a9875218aaa02c595280921be2cc886eaa131684a8452c18076543230ac61525815876b0e96768b571e4c2d54c23a4760fd2358cc230d6115560ee8554ad270ff4b48c5651137226c424568f8112152c0be53fd807a4ff2b46c03b007a3e0a45cc8731172194ab45c8730f9d5a2630a824aa643185499056878c1617ec31250a78c6618d485356858bf62d9aa9ad53525c55a0ea9a8154ad0307f40fb8a2ea95b01eca56567f843e086c151567da3c24c2a97dc0f90be64bea9d6d4d3275a5552a98c6150499523ea98948eacf71a243575679857a2a6ab3bcaed15d2145c572561dac3a146428d8af8aceb0ac4b195673a3c2056a035c06b11a14246027804d212159c678a84211e2d4a76251929cacdf17bc94d51e9a3d20a247b2828723d159b646a891a8c271dec3098b452c8959060b3855f2b254f2638581670ac214fa0b1c0ad02c52d8e9e98833279111ce105876d0ef614a4239435f878e2d8a193c12925cd072619381c906bd585eb3689ee975b12345d64885910a585a966d2cd1e86036c75c475d8ac60e649e988a711864b5c3ae878d2c8159b624289eca8ab49a4a2a566b80a609025b7d4b1054929861c1838514c1129e3ca84a6944b2dbc512566982ce21a24efc20b13bd599e353878903f20d245e9888528a5599618b8fea94bb157452e45af83fa16bab31c3ad0b124aca674c7930d8a145c67456618ae21d2ab2fcec10842448ab2dd5fd0626466e8c3919b08423bcab01c3b7054557b636383472bd957be36383472bed42e602990b899db07ec67655ed8f2a57ba676c793092633b24d6c9ad071a0e4c4d449ad935a0e2c4fb49f5890a57b24f1c9f513c52d465a882cf058e2d324fac9f5058a27aa8d1c421234511ceb01847324112f1e0fa965a96df2dbc1618bc6a4b7496c034565d8ae613442754bbb977627fab2dc38b2bed59660a584eeacaf0424273439d8e6a0e729c7c7750eda4e3ab2ac2c716d94f1631994b2894f1e245e440ef841e032c25380ee88674f1421956538f2a0f5287fd0ff05fe41ba870d03d21c20c1c8b150239f120c2481156518d2e0bc2b27c0cb08f559361838fb2abef1e54afb525f818e017a92ec02f24bd0896017925d0449592e2f78f12a11f013c026908eac93131428644cd899a3bd2b23cb93171e15745c650f1a31a0c1c8784ed99db23bb48c08421232d59163098412aa6b0754a9a4bc594c2157c5e246ed96821bb252cc37d07160e3452c537583aa4dd2b21c21f04360a924bfc97f12fb25f4b21851712f125fe4bf899eac87146c4be497f932214544bf497d931a14644be4baf8a36145c5d7528583ee4a125b9c6c516e557662f788f6a7ff0e34aec486983ea0e2c9ff94c488d70de41db41c7880211ac4348867110e22940e3850080fb01fc03e81eeabbf577c575563f8022004c06b49bd938612144de563580ae105a15fca99057e26eab19c63f04d95876585851515f9586e04381ee8dd71db43bd85292c0616ec30986eaa77f07dc9df5619851242ca911c5170262488ab05c2f3067d57ae28d9020a80f074ca0355e987e6139aae7c5730aa1488e2af816724454ece00d80d12765516614482871e11515e020920a9e1b09ec8004b3fa8b2515a4a4c7750eda1d3248dd5b70cc6198491f8b3f01361db43bd92a5270a25245408b5f151214c41e386b5150a1c1c28a835112352d7e2998ba49237198c33286590ef6245c48d8a8114f63c345428b5f260d56de91f8b3f254a065a9d0c48508024e842d754378c1618929adc20b26b54e86a1b93a0ab53124c4eb401f8cc619943bd83c7027214945a0850f260e007c20b46cd818612143664f0d951229dc5418f0d2bd156767d681a1084a2792ab3c4ab241153160fa838b07a948fe91f86630136189a4a4c91b0bd2570c4a453b9907a235c0b550bb869242ea91ed28701d947ae3c187750f021dec983923d043e08848f5537786760ce409f824c93971dd43b689caa6eb079407851eba3d60cfa9b2c1d307c140863c49020a47f026c5b3502183ee40828f5c1dd06f147762c581c0a3b308741108338a12f18fcaab50218732158c35395eb0b5520c6a38838702ca20c25b3c60b0c4119b6336959c878f14941e34b658d661d2a5afc52316bd2d8e2f4813907e60fbc2884b5f89862d1628685090282105a5a0c3f307de14224a6c22107e61a842f4494b929625342f44b3f8cce) (q (ReplayFast.packedGroup 6 0x1444307847513161b5e36b8b449317164c2cc8057130e26142cb8bed098612642d985e908ea131e22395ce88eb13042614057898611d426085970b262f64261844100ae165c2c9848317f5015e24c84830c1e106402b84c688eb130c220847488ef11dc6f2842b189511de2178429186d11d623a84c30932120c23b855903be131e26391f888ef120c26185970b2611d44c5898d09321dd49c185b288eb130c2888483286e11dc3bd877508ea2dd428644778906130c23b81e5248d11de2418511286e130c286877308ee491e22091f888ef077c23b8558898714442cc85950b2e164c24184c3282e2ff45f98bdd248e589cb27850d01961dac51084950d063012923d417248d593e2c994170b2a120c28884c30b2e2ff42cc8bf3286e103c4ca8997093247e4b13850d0dae300ab13c5950b26165c09c8bfca86f142c28481e50ef611fa261c4c3282f144464ec4830afa5b6a261c5110b3216542cb859309062ff45f98c9d0822130c0eb80cf08ee505c22a803f1111505e2c98595132a165c5fe83f32c4d130e2cc85950b262fcc241924723f2165c5fe8c9d081e26541f98499088617a42ca85930b2e130c5fe52478b2a164c2cc8bf309321994a1b4c9d8b2616542cc8bf30b2e2ff41f985110906327423f877b285532762c98595132a16645f9859717fa144424c848303ca5b5c287877b0dae11e4601c4430bd12fee23c964f0cca287424a8c0297f315442a98775282d2d9e0bd92468a231494288471b8b2a165c2c9852517f914462cb85930a5e120c288859917da126426391f908f2034c64e44c78b2e164c4c5859917da16545fe898d0eea19b426395ce8b671c6c38f85e88a2316642cb851116ce11042c9852f17d91446290851116ce11042cc85930a462fe2288c49907e22d9c22385930b32110429489852de61b8c2d996ed0b225bfc5fd87170982483c0ee81e10a22183c31089cb0f3e1e12b7fc593088216643538b9496cf5bfc29485990b2a164c5f9970509325bb42418bdd16ce164c2ca8c072e0e30243538b9aae0f164c2ca859927822fca5b3cc0516ce188424a860f1442032c23f57058a565bfe2cb85950b2614bc5fe45b38b3216542cb85930906149422796ff17d62ff42d98bd72e0a2ffc24a80ef14355c162ca85970b32484c5f556ff8b32165c2c9856f08822fb2b7bc5f32e095bce30686d70bd148c63cf8682988f16642ca96f6917322742b3489f8632326203dc5990b2a01ec31d843e90f300340484877adfa5bcc91b48718b2a164c2bd858517b9126624c8c472dda227c2cc85931be221dc43c88712dfd21e68fa96fd089e374a43bcc471be25bb463b889f0b32164c2fd8cf310f232d4457880110ee038424d48798bf633cc44f85d501c200d414a85990b26126c43c87d7100652d492282931aae0c1c6d58d73020e48c224ccc472dda227c6f885fb19e637ac39785990b2619ec14488b909315bee439849aadef21544288861108a10e400183faac2716642ca96f6988f5bb444f85fb2e0e2114427961323ea200cb7d8c55183e5bf401e9701187e311c22784db182a22bc60c56fb908e21cc2cc85932df55c1e2f588d118aa307c01e83f8ac27212c44e961318aa48dc62756138bd6038cb09570587f64d4cb81c5950b2e1a2425b56138b32164c24d887507e921fe2ca85970d1248dc43f84b6a46f16542c99702913f5c1444f8de11be217ec67985d30bd630dc017970918ee5c1c3fc9237045208ac6d5827304fe0c1c6ab96131ae55c1e34485950b2e5c1ab84c02f0d1216542cb80dd052a536c3fc880110f61f5425f800d01295c1e43d84b6913f5c146f885fb19e6227c6f2842f186d227e2f585950b26135c65a831d0072134c1158deb10021cbc44f8564ae0b10ac2148c55189617ec2ca8593183e00f4b808c4709ae3064915884b113a134cb818c4eae0316542cb86892e022362b81c72f0ac95c069a984b6adff19ec24c56fd8b3216543198436adf7038c24d56f9911e1472b7bc07308715bd62ca859701f212e2b79d1f511315bb6b768df6ade31eac2db56ef809e101ab76cc590062038cb7685990b26126c439884707f2398ab76c42b1bed5bae34782e0ad47163cb5156e98f460f72b73c63308795b962fb8228adc700ac03356e18a565ac258dc1fd16355b7e1e686d50f095b7625480c92bf24842b6dc20b0b715b6630f861d0bd1026e04d8682adab5b5418e83071f515b5e36d850ea87b0daca1e56d59efa0c2480b56cb8cce4844b6582b6ada7176c2e98626ada31a6c1774c698bea31a2b67ceab1d4e107c7525615ac2a4842b66c01b019a093c90846998d3a1a643c256cb819a09bab64c29924195b1e96f860f2c6a017490856c58c22093a43ac87510911a4634986910f095b0e38c8378ad8304940969318905b20b41ae56bf8f4a48b26cfc53128f136766cf8d9d03dd5af636886cf0bd15aee1a89216ad73079423f521ba9f2486c91456b78f523feab1bc79d0e953c3e77e83091e1d3ffeb1b8ffead6b194c9f48096ad6706ec04686fead631b4c2874aa3ad622a8c4e282c315b95a962ee85d50c41185e20996450c2e1e12b2fd5bb0c41468e2c296a50a5e081409491a296df2dbc22b51a3a58e06ea896d18d23463bda5a8d65f2259278e5a889e2ad635ac416782c513615ac654b82c71371) (ReplayFast.packedGroup 6 0x50a2628c3cb07920eda457ce1b113e3954a5d8e4d09ba38f429a948e913f17bc1f383cb079a0f3c6288d5d2962386c44f8c87006e4b240398845109e1f8c4018c75199222bc6858c8d06120c6c6bf8dbb05de0a642f1945e991b18cc12a8c8d1afe5244a6b4c8d81e6085434580f70b9e1ec411d958c98eb200c63a92f31a1531d61e583cd248a0c1c63a489f9a42538c9d782731b76227c6854c51993a32346288e3c993b332467892c9196632746bf4cf19992320c6e38d7e99670c2407b8b5b80762d6a646ccb3191a321a659d54b09b63932646cc8d1a1617ec2f78255196622dc45f91f3109a0ab48ff83fc98a332346858c9d1afe1a2c2f7825501fe314467883fd2592321c15691ff23e622dc6594cf18c6a17bc1f38255042a211442491f30b9e22ec6598c8700e2570411c80370f6132ce31a827b23e24adc6dd4c9d8c6a17bc1f38255042a537ca488c83199238f401b8071259203e434488450f6247cc2e782392b8132361e583cd04fe326418e8307199231d6a178d7e98a30f2c1e685d30baa17ec6858c5119320c1c1778d7e98a30f2c1e7827304fe09ac6ae4c358b3e4f9a609c451055130462ee85d50c4d1ab63d584ab0d05126610184988aa71a2407c86ac899305d42648552969b0f9cae6868f264d0d961b282f4948317d4a8049858bee480a3b3c79324450f763d683dc8e1f1c649594679875a5ba2311c7ad1ff507261c281c887bf1ea41ef426984d20214b0d453d8eea1e043b695bb24ed10ee29f853d0e1e10ea303c5db0bc60bcc9bb460381fe53b4b7543bf84465b5487a83051fb50d6e2ed85d30c450c96a16862b1cc10c7e1e787ab0cce1e1203cc349071a1a9c18f40758daa0cea003c3cb079e300c6288d5529d6304c63a8c831ae2323412a8c35009a304c6418d7118ea37bc6288d550c6a53ac601827318220f2c1df83cf079233c437f82a30be2001c01781b1130a08a41a283b700f201d43fc86070c061c9c8f988050c9e095c11e867906b60c9416c876714822d340fa87ee991b0a7c6d483591529304e6288d551bde53acae088110faa53240468c0304e630d46098d3698a3314463a8c8d01b630d2646cc5118ea0f3c1e594b11ba2300c1398def191a33c4a6d80350d0f1a1c4004c8d879e0f2ca588dd11bde314463a8633180609cc14c8da9193a35c46098c8d29f237d43eb88c123e132761e583cd263a5394a6f8ddf1bea233c6594c8d879e0f2ca588dd118a231d4a6483eb180609cc12a8215186a304c02694f90f9a1ec407f80f71bbe13746594c5198060a6c67894e31b5202346418d7105fe09cc6f785f1044e1ff445d83cf079652c46e886331bad300e3c18771079e0f240cb9595270926166aa825529d62612600c6fb26d52ffe93c87ad0c512d869f48d40968b00c494a8842943739746f68a1b1a2617ec5b085ef17fe3234020867b168a212445d91e71436344c139829b1c92358a5a2cded0bde2d144688c5097ff2d84241808d08b12d165b08483168a37b25b0cb611c692fee10b80710f612d865b08a1b1a2617ec119804108ad2d866f68c5100622d84a93844d1ac6323472e80710bde0a0c5fcc0db16e91f7608d87dd00d12ef62cf85a108e9286e6f68c5116c217dc50d948896eb502c4684b618b3e168421084751c152d1671a842b18a12cf62fa95632cf5286e1448e5c932b00f401d8f76931717dc2169488930b26142e185c1047f08fc12c498584520d143fc85c723e609621a2cb61045107261a282d90d8e1c343c486a72c12207c41581c88d7b18ac06a95f88d6b158c0fb94288b731af435a85e888ef0f3c337878480af015c297898488eb183c209405780ae16642ca8477179e26141058483130a15bc2dc417982f211d24c2c5970b26166402b8bed17a2149423b471b80224b7a24cc3ab27c5103e09c83c783fe05520b1d4150e6d015e24183c700ae15cca0c405782c6164c2ca83c700ae1c6c24c89950b2e2ff4371876b2856103cb69835e8f5f08341ed42cb8bf218820b1c3c70b2a165c3d587af130a2ef45ff8bd7092a286c06582cb02c62cf24c2c5291939015e1e3898b0ed6015c24189850a525b6c26c92ca931716542cb859317fa1e9c6004985878e1dc43b6876900ae16542c885932432301a2dbc737278e594a288c76b25950f1e28883c70b6d14462888573130914464c285b70a22015c2ca85910b26120c4cb899509b2137ca1b840f093219b42f4898b0ee61dfc36992132cbd262e28681e503ce47e43208784930b16dc28885950b2626144cb899513162d1420783c70932300a5a2c5b7078e14442db89850b2a164c24c898b132a265c02b84830cda11fc0f284430bd21b6ca2d96d69317120c22949858b6e120c22084c117f116de2db85110b26165c2ca8bfd0906110422943df869e0f7a2dbc5110b2e164c2ca857317f914462be8483270d05ee0bd872306e9130e1a983dc893317e402bc4830a22130c02b936709061444261805709321dac2b6944103aa16e224cc4830a22015c26185990b2e12642b685b70b721eac1078bef142212545e6449980ae16f4261447582ea009a02bc4c30a2212642cc85970b26015c5f68985130e11d42b984c10db61b5e2d984cb0bd2111c2a844758a22164c2cc805708ea165ca158bec8997132c36b44758b26166402b859717da))))) (q (q (q (ReplayFast.packedGroup 6 0xfbc87590191f5626542fb95cd256a5352a76c3ef07e643bc80f90f7083e4ec2a75c1e30f09533601e85f7299a54f203bc5f30bda462a028c07700a112fe2cb8595097d53a62fb94e894b30c6418b8ff0847308e452c50d9a1b20c1c89d54d7825213a28bac6fd2afd2d061a882f0926300bc2f88c7d045113361f784cd22ea175c2ef892d1db2189431384a1168224c28c9c60906891336266892c9dd3036c03985ef16e9133600c84cc926324d42008930899b535c1f795ff0bae177c1f886250cea13341448ee9084254348c94ee987e2543477454e589d61d2427447a78f4e4e9aa71c4e508ad535e018803d1d1d00662eb8019046553262f788d0a97f49341fd54bb8ee61da438354b38c1259aaa54c1390a4a142aa48c4211eb5505625083ef07e25052a1dc0ad054115c62b8943a913f162422b4835913e20d2a47c331049d52362418454a913483446a5479816a0aa2494d45f125151a62eb85df0c4d517e2eb85df254a189aa2dc5d70bbe1892a2ad2b1096550ee1f883f329fd4d969e987e70cb94b963d183a326ca4b92a1bc1390a152d063698b40a7531eac9d454298f42277aa0cc20b02d9505e35d95e88eb319c4a0b46cb88021b2c28a8758a82f0fbc1f880d50901505633284788ea703543a95409aa4649a4087920e86731b5419c861126ed49b60b281f70f26145cacf88a9114a229c46b882b250649b40c882fb0612514a9f9c35127e54fa68ef92969ff73fec4e153e794fe4f86546834914f14f1e0ff945096f71af48fe4239872608e252cc23914b22dea9d7c2090f5a0d3493c486d83fe21b29a9d35309794e1e89a906f0616458a416c70d1059327664e9269262d4e0e7e79045063a45b29bfd37f063220d29bfd37f1f160c0c7bb537f86020c6c8125367894657e243ac87509394cae12e9327876e0aa298ad50d19f54b2e56982c315314b0e55082c315b54a5628d83492559491e1d2932aa3db47b45845239a4f628c2565cacb03922bba2dfc5290b7d48ce0fb855f261d15262a484ec973b12145ce43bfadaa0efa8ffd1ff1559488e4df8ad7059e2bea8ffcab7058a2a428f6c9c3058e2a82664ccc9032d3fee1648ada924f49ec4d248fd924e23f4161891c965b01f45964fa7955a26cc1618a909aab35541f04cc9ab4248fc6644e559caa2ada72ecff11f0e0c1c7d84e55955a0b3c4d94e5186260c2c8b44e4da62a270a1c0cadf15a20e045894e3d85922b7a71ac6d528f138be2af93149c37174ca5f43d9a87a0f643c24e0b9c9247b440c4df585120a2a35cc6d32c911ace35986b90bd137be1cf953a9bdb125c3f34ddf83fe049c0ab4dd7954a0b1c4e34dd1827a14326ddc3b7054d36a63d194f29aff4b2401b940a8fbf0a343ef4d718b1213ba6b1c6d30a193576a048279006e553a409c5e3102535560eb82ba9a3748e48434d13acba13ba685c2a901020a8a678c03700e202543e687d723e6213c12c85c307f5332606482ba9967032c33284a923f1327609c86d30a561432646c1f70abe16b2643c1fb287531d629796da98a304dc7404b5d86f60a1414543bf877e414a5acc2092d5120be132872106f1204e13091c4901f0e1416c9433105e507a2bfc57f0f4216ea16ac80f10260b525aac46d2bf12d3630f96bc94c35be442b4a55849e4b7402a91fc820304043f84a438d1231a2457c46d082d227e1838319063a3e9a41ac835060a0c5c87448359fa20bfc7da45858daa5aea0cac5610329130e3d484c2873b515491942dd93920b3c57042dba5861b0211cca4314b2298452a400f800e39441e583cd113e395400792af1afd003e44f8e550472003c68585fd05030104119400f847202340078d5d0bde088c01e827f0dfe0a0411687ff106a0b6c0bf81b1036636ec726835907390b6e0078d5d04fe17bc01e8281045a1ff445d8239011a088c37f889f1caa237c13f872718a236ec1ac88ae8503227c72a81e703d607640f082f9291a367211cc00f1aba18d42f783e704aa321c01b828300e21614685828102fe35043e687d523e6200496895c1047208b2140c00f1aba321c2c28d0b050236ec0388283006e18d42f783e704aa0f2c1e48b5523e64b44ae08239169a4dfa11cc21505ba0b6c2e782390f612d561e583c9116e237c5a6c727076d0a0614082ff23e61fe49224585990e00dc0078d5d113e39542f78b4d02fe16146dd818927c233222c2c28304aa0f2c1e483b70e4e237c2c288b6969b0a0c12a8d410f9a16168f9811d855a5702007c00f006e00f464393af1a15003e0078dbb079e0f2ca588e1b113e39542f7811d0b0a321c5a693431a152d3603982970c660bfc922937f10021f5404c8387115f1374a348e3c8b0b003c6dd83cf079652c470d8633275e3484685827305fe52a472694b30cf61144717411d801e36ec1e783cb2962386c66480f706020474046823ba75e1bfa08ecc87052e01cc0c4811c801f0f3c1e594b1113e3954a71800f18a21d2422b400f913e39541e783cb2962386c12a821529c622bc66486330bde003c5a68e3d03b2078426c81ba823b047404c400f879e0f2ca5888af199203dca718c8706f6227c72a825508ae1d24628800f047608e42c2400f879e0f2ca588e1b00e600dc2f783e704aa08540078d1a8b0b156c1e583cd079e0f245aa8b5d16ae16143868b5903fa) (ReplayFast.packedGroup 6 0x1cc0c481830a2a07dc2cb83f309f213ec080878d07320e6c1f28037275a0fdc8398845254e47d4a9b43e580e60fcc8268ddd231200d43958a4118d21fe42e591f508c610fa080c3f3020241348c48319006a17d43588a40820301cc2cb83e507e600dc1fb8845109647d445a843d0872170c2e585cd0806119435587b11c8e040222fc18907e63f5c7c2843b85224eb4162c38b1251064628a83ef07e618ec03981cf006e0fdc422884b23ea21ec45a843d2dce170c2e586370c7245940fb85970ab613cc27a84bd1b5e03e407e81911f921f9427287f522ae1e3435541cf87de0fcc0e741d18ae6265a0e7d14309e644fa019c1cf0066261c3ac895312525054162899c8067073c2c089290066260c05ec75912a20fc405e890319660b144c740bd8eb20b0c4a8403380f216040e789290a2a25fc01989770eb2253a019c2c300660e2c230895b017a032c47f40bd8f3a1aec1f783f109021dd43a640338a2a117c05c80bd012a1e6c0fb81670ab60fbc1f882bd058a13dc4488033261e120c23d89768067156c019409587de0fcc7a584f31e9d00ce0b38033012a1f343e987cf0fae47d490e8873109e10ec24e83f703a240da27bc8a50fca3234ac884f72c81117e22f863b0a2a1e6c1e081f702ce165415e82c50fe21efc94188a52b225904646807309ef00cc04a968b0939117e1f783f309ee13ec8a841cf8b0201e42ad858908be24a428981cf132614fe29f848512f114fe1c9879b03ee059c98785ad022a229c97c88c30d4a1aa20e8c79b03ee4c3c58d831129a9073e3cd83c103ee059c2ca83ef07e6118431d81cf0a7e454427b853b0f7e0744a0e453f8ec21174a0e41cf8c760fbc1f981cf08ca14ec8a8446187260e2c4b241cf839e14543cd83c103ee059c2ca83ef0c760744232930f163640e489f83112761117e0b383e507de263447d89a10e1624a41e081f5072618ec22f87eb106e50140c881930a7e119401980f9207244fc06088451309117e1c9878f0bce175c2f285df11da1ce41548df51295074631d83ef07e6117422f846122a2074427a87f68c770fbc1f883f3229a13cc8ad45818a26405a03cc513202e01e212dc6d50e0d01e628985e70bae096c371807925f21d24360407984b606d403c890d0a2e43aa03cc95904b6517c03c427d8b12264a03cc1b5022a0dec2ad892906921e540fa83d5107a20fc40e87eb00f2208440f8517104618ec4cd425b92b20dec2ad83f107e6096c1a0827d022a06d4494858106a2244c406883f0fd64c44410897316ce2662406c8950f3253144cf89a30f0e277a2c0c1b5101a04541a085811269207e1f883f3262220844b88b67131116062c0941f12491606494837b0ab6209440f87eb10722254411858110422412411c37b0ab61d1c4ef85751222265c410c1f502ce0642406c353128d09f612d83410a26179c2eb92f90e921b0413e9317101a0d4c2c0c37b125218ec4c4899b12d6507c40f8839112a1e644cb8581121d20364ac825b0a264be435287490bce175c360827d262e0d041bd89291042208c4c9880d283d208e2ad95130d5223ac47788231082507c3cc898d10d7160448648218ab625bca8986a912da23bc2c088410f322422406c55b1042207c4618839112a1aa42be89a08d531c2c3c787368c770fc41f98b670aee0eda13ec51325f2179c2eb87490d8200945a0425b92b20dec28985e7004a0fc41f9858b0d520bc41798b6704b6264448689891c6a1b544c9827d25f24fcc352820b131a5234435427d931224340b383f1022a139438394770f0e2634a46923284b7179c01282f306c60d5c1f7899509ca203412d863b12c62c5413e8f3f06223c0a58ac3ef07e23f74188912492c742941888f9c8c770fbc88c83111fa5096e28983ef07e23dfc8249055200a3c5c01d80730c7609e412d8811109a57fc1fb480d87e613cc406896307e20fcc1888f071fae3f8c13e8f9e932b179c01282f306c60d5c1f883f3132a2c5427991af1ed241cc862827d23112c561f783f1232a3d7c8bc905f217a09f603980350bee09f431d8b1507f926561f783f1132a3cbc2fa8313224a3cfc852911900e6480c13e863b162b2c544224f2f87de0fc48249055200a3c5c2f99203108a47cc13c92c4932b0fcc279880d0626258e8268f1b20161ecc838480d87e20fcc897902f1e8a42a488e807304fa18ec12d841f101a5552354c95907de0fcc35489951f5613944b183131f5d258e1f783f3220213cc87d46a98b12144c4ac899112c6139498b896907de0fcc4c98929068643748688f2f21a6435c3549203083e551a4b1d2f90e92264c3528962932b0fbc1f989951f560c447d7d0d309e6435a7d5c3ef07e6407c2799018932b0fbc1f98faf09e63eaa4b1c3f10b1615f42b98455121a26344c4848310d52566289899512b2258a875c57d1221258e80b896092b3144c2f3802521d60bc44ac85190a2a2ae44b183510daa51da3b0c8910b2e13cc27d8760a1d7256487583ef07e6146420f901921ee3ccc87d85f70d124cbc90150eb87de0fcc87784f321d5405e1f783f3286d26562f380250bae1d2427286c1132a0bc41a88f318a2605624cac3f329da53cc2798995202e3cc47d480352cee53543ed887b0976171466c4995a9da53cc4ca841f29fe4ec47bb54ff883e535495a83f6a9e7)) (q (ReplayFast.packedGroup 6 0x1b5a2d9c0190b65243e00c96f282f300640bc490d80325b02485c01927d9242600c969a920f0064b5e41278032049a482c0192745240e00c96d892030064b3948ff803259f2131c01904c519b600c866c91f700648f548ef80325042476c01928e923ae00c93c291cb0064a2148a7803250d244ac01924dd21ae00c92d282670064099486980324fd241bc019260d20c600c91c4905300649514825803249fa411c0192401208600c91e2903f00648f0481d80324792013c019004d17a600c85e88fd71fac8ea480d8cf65432404cf0f1e41151634e854509a1201e00c92190c8616e23fdc72f0ca51fde15882a52cd91fb614382891eb11fae14382891ee10ea634583a88f7f15f463a47b9a41e0eda3d3c1e129d508e61e882388ec30e9c96d475986f64dfa39cc03707ed14f63c1853c8997177426544738e2e588a22fc20b08e5074628a81d082e705cc22f4737807a5b9235cc5230d7116be3cd85ae86cb043c1b2472b806a2902390c5f324051c463d6922c8dd70d345ac431f8b360c7a0d9c08103651b3602b8cc08d63015c6ec46ab80ae310a354c0571c65193602b8d008c77015c640463980ae38da31bc0571c29179e02b8e2a8bcb015c71c45df80ae37f22ebc0571c61173600c82ab09f24c620e3c485038d11ce23986ea8b470d245e3458784e6577a012c515004916061e294468aff17bc3264577889e32ca2b8c78d0fd915660b8857726f914fe01b8d408583086c160821f05461186ae184f8858314fc2308917058214fc9f7893c85830b0427c41bf840606fa29fd67f2b8a13e227dc1392dc113e648e84f5843a087c93a84f489ef5b0c1d944f58bb2178431244cd81560eca25ec2752c311196786904488c702b4b2144618436087ca1d445f85ce0de221ec9c7137e145c4e1443b8a065032201c04f0c1220221f9cbe714d215845ee43f180761ee41fd43ef9db20e6e1cd838f0852107c76f43e580321c7439096d887530c1c634439b871e3b542118ed6871f109c217842d22e10b1631a9226852307dc0fa81f313fd09f62f983fa83a3197c36641cf8f4a201a0d9c29d2879006600c84cd0a6251a20d6c8290ff5064636a833c830712bc918416d8e320e9c97a415fa35a1cc48ac410183fe06e205ec3830abe49b204ccf751f2e0c1c7d14095871a0d2444a403389ce053c27640258cbe4e8200cc513202e00942898019012a1e9c49c40258b4625fc0198515004a242c05e809912520e2c0808964817b00cc28a80190a260fcc05e810109ce13a435281151302157c0fb878d0e21040600c8513282d02f608080bd0f3624a2080c0190a2657a205ec6bb0066145400c851307e613a408080bd0ac62602080c0330a2a25ea05ec1150d4a0fc41f98b6728461544a9d815f0e124c5cac987e50fd620ac476873712ca25d4a18896e8067009400c851307e20fcc48684e709d21a9408a8961006626340fb80950d76264c2b1878d07321c444c48b6712e254ec418931705b225a204ac97f00670fcc289801909ce179c2eb820b02da15fc36040258032144c1f994d68033160400c81830a2a24b200cc929003202342ad851312c202544c6879b004a26441a480bd121a06444348033132502f62f385d7036616340804025812a26344b080190ab6144c2f38025017a06b41788969039e0df41c58971075224320d6c51306a238d205ec98d12c2156c2f3802507e20fcc4c9838d017a260c0e78969262e0bcc5b38989035a14fc48641ad836606b49f941cf817a260c1a18979090a2c6a04ac9610032025400c808d0ab6144c4c887950692073c2c38571121a59a44c441cf93220064046855b132621ac0c8c38d0d4e0d243ca83f107e607d443485b702be059c384855913110256228920880f307740ab403382ce15d44c44019803201e40c1851528b615f42cb84f100660b5c1f8897f262e16242c5857312ce2604485897b078a04c43c6845502ce07dc24184a1095e32344bb80951201060e2be893881330e4c4944095a69e2292049c2a9054a0e7c13840798b0201e42be897e80f3162c48680330ab624a413e82d712c201e498b896880f31e3c1c983f107e60b641a189710f322d9c41f883b13121fac461870b10420c2439b40338b0200cc03c858b121901e601980790b16162448a4079806601e42be80930b16060a049c1cf012a00dc31d80730b16244428a83f7109e24a43eb80990592024a0c1c929071a241a080c6c125f100ce01985810afa25f2019c57d0b02156c28983f107e600cc080898d131207dc5b3857512e2264c38694710f1a0e1c418882b022a239497c86a50e6d0406019807907de0fcc0e88515020202540c1819109e63c5c18c83171ebe139478141919e360c6418b8f6909ca3c1a0c1c3f3032213cc78d81831ead06461f78f531e2e060e9d6838f1251040628a83ef07e20fcc0c8818902020a44162818322fa13cc8b742c587de0fc41f9905509e6418a148c3f107e60a4427990631fc60c6427291ae85230fbc1f890551fba0c6427291948203062428a83ef020213cc14884e51efe10ec7e9429189e60fbc162904922f20c64148803514850b1603983ef006e0fdc422884b23ea22d421e85c30b960e6c82f8291058a4ff21cdd2a707321aaa080c51507de0fcc22f84e50202467482c91730632060e14893ac8203) (q (ReplayFast.packedGroup 6 0xfd4422885100661bf41a080c11a7a2f7ca3f8b5a818317dc1fa884f0f9600f435284e309aa030492c8c26818317dc1fa884f0fc62114428803d07ce084c2cd85910b3a4984204947f1816306c624899101f213f40bf8181030e03043ec88d702d62f1a1cac051177a0d16699947f1879014601986fd00a2166c2cf961c80a300cc5ed839509c62ef40288d31196e373c61c80390c12014c6f985f10c660a241a28e75058e24c2028cbbd00a234cc2108c2680a300cc5ed839509c613545de803d0bee468442787e300a226442108cbb2a56380a4c8cc1b2a563122028c5f72342211401e8213068231744c88997084201441828c1a932f32ec1828d76932317dc01e91a1109e200c114884504260d0416b80510512383a028c87b100a0fac21094b31836312407c8181030e14d425c80510b0115ae61984211b650e5621a80331482156c6f385f7234200f4422884f109647d4401889d17be13a44c8899712e654eca53872718ba08a46af856b06c60e546de4bdf8bee547426e8d8119960c1462e4bdb80661bf42ce85a117b62f845ef8e3f2b0a0084b69844897bf546c01984d517be380a5f0ce1f09aa38625edcbdb177a2f846ea8dfb084231025f0cbbd0066138c1f682132a4e2f7c6998cbb1b9e30f46ad804d007203e42fb91a1085621146ff87b1089a01c463d4bdf8066138c520855b03b6078c40d844d03762f7a201c4211a62356463c80db08052f7e40d844d17bd206e40d8ddb084231125efd527054a2354aad4bdb9bce387ca8d8e07084231325e3d54117bd28d62ae8a3496cf54ec0dd4b5b989a309c6248b5989e649824cfc55b13061a1472c8de7133e34321f9c59b0b3a0fcc5f0855f0aba29b25a6c307063235ba4c3cdf9130e325a4c6cd7518de261e143898a903710742128c388b9f16742cf89892532263466340338b3e16842e7803308ea384a019c5cf006608562cf85a108ea373a019c5cf0b3e1684019872f08ea383a019c2150bea468442588b50b9e156c40d80331107167c2d0951d08ea35da40dc5f5060e35122e7c2151036156c1f48883130e17d42e7814f196e328427691a10c1212d4a8e8b4d0d1632a22e7c3e90ab6139c4c184b52a3a1a142e786091a8634c4692803d11970c1c4ba45cf8bea084c5a691a11be635d418386af1196173c31986351baa549c6ac4b4d8bea084c422884b0b9e22d4357830716b218cc31a8b672a4e35324c3ca41103608541f482130ab6352466b8e651bf21824b3791a1108a053c4c18685130d220e40d8b4d1106335a5a6c81b0e5e334c441c14f11052d066fc872f1be5220e520821507d2084c2ad89830d0a220cb37872f1a9237e430491a1108a261e2e786330c6a563a441c55b042a139c25a8e651be62d642fa830718b91fce28d851717b5085640d8a410682347c66d8d19193617b45a68215178e261c67f888307d61fcc4268bbd19f233d41fa841f1335261e68f8d190e5e2d342f6952719be261ca8d8cf8930f2f1c10a83e90c1209ec924481b94822d6c68f8cdb1a3217b410a8bc711e2206c67f951b19f20fa430487f3109a48ac67a481b9a3e23c410a8d191106206a478c6890d162d0468448838b3e16842ff8609082633e240dc3eb178e347c2f687f30b9e220c465881b11e23424a8e8986978f18cc31a8cff2a4e337a5adcb5b0be217d47324b5b822a29045ad8e65178e54744c482892a3a362c07b803929452f1e08a855b09d92d6e08a855b16b612d42764b678b3e16746bc92991c312d6e18e803904561ffc3fe88b511762d6c3978b5901ee33625adc6af0b961a2c5ac82890ca92d662cf859d1b0e4a647224b4d8d0a1a24a878d08968354746714b1596b648aa521cdf91cca4b047144a41a5e617ec2ad859f0b3a16841198013002a0104ac187052da651224efc1e903b6056a4d1c6fd0c51099e13383b29343156c3bb876f0e95267e2f9932f234122160fe85170d8a22124cecd7d09e635da4c9c9931cb1266e6869545193526666de8d0d063239624cbce1f0a6a38fa4cac28f0cf9264e1838d80932334346f38d811c7e533470f498f9b0e0c24732498d9c960c746844989930e335c64d83071951261eac58d8b060a347a4c1c4ef2a1e139a4c0cb0d0d4e2c2a2a4c5890d764bf22a3c5470a9125fe3b48773293525f641b868292f721ac4894979a0460c74b2641ab853a06ac9054553862a154a4bbc0f9097525d62f9872f246a23624b9c5f922e923f65268561173517662ec92a511f925c618e8fa492db12944b6496f816a071203cc1ff26fa04a403c45838ac2160a4b6c7ab242525ae260850a91fb13e415588fc92d31eac9ad496783c20764b594965903e055202dc05b2b55258e045864504d925860ff92ef0371254e4a98a9c92b7411c184901492b3034c0134953858626fa4a8c37903de0abc99c494f87a2533c16480c91375160e0b393510b061e62343c62b08fa57e22f0c2892b950b5614380db005e1a1ca6d427984f20b54ae045d98bc21764313494b9dea462c21591b4928f1784308860f00be009a49cc39d2bf2398249ac56d0a4216ec0ea9440925b0ec40e049298c22087440349258c22189248ec5fd292e548a48ac02d00d122161a4888517a5006600c8dde8d670064359491380325092488c0191699204e00c88128b7300642dc46d78032) (ReplayFast.packedGroup 6 0x78c3d887bb06ee17ec9068233108609cc008801500821604a918e1319ae392c64b8d6718b637e41f4804f01f2062429fcbfb0f9a14fa3ddd28b04a615ac97985fb241a08cc421827300221604520958f192e316c6fc8e65130e3ba23d8c56b25e600cc50d81e903b6277c6e5456ba5e6167c2ce87b1253215aa3d8c2131ade0c6c654456b8bf608cc00885810082483413992f310861ec418d8db9186636b46398db30ad60fb407c85f3009e0fec422884f0fae2fec6a9952729f636da3d8c5fb046600442c0920d04e64bcc4218cb1183632dc65d85f308420fec42488bb19a617cc3988d2d11be32fa17fc98d05fe369c3d88d8f06320c6c67392f319591ec63d880330b12286a3d8c98d1b4a1ec467387bb1aa209d43b781db24f200cc50d82ff1b4e0c7465681b5077a0a946c88451089e00f46cc880d1b2d1eee4c682ff1b4e1ec4673831d195a084c6b583632a4e365c0198a1b036a1dbc0ed927907660a746388da505aa30ba3d8d6c9131a30bc1098d6b132232b4016859d0b3e4a646cd80f90bf64adc63883ed0f0207b46a88da523fa0fcc694861111fa08ca1f9c071042e01343dd42ff83d2076c3d88a4b02ad084e109830105fe0c0c1f988b519ad0fce0198a1b09be07a40ed83f325e605521f9c0331106286a109c1e903b60fcc08a83090426372c525815484270fcc182830905ae26340f681e903b6078c3be89890676369c67385fd149636741098d2914cb5b140088232842726346178033143613646cd8bbd04263652525c03309be286a109c427042526264c483f293274a4c48a49898612045416b89890bf64834b6492b7046609cc00885811482264c64b4a418066286c0f481db13bf137c0aa4993822a210c4c78d671bf2316c4c385ef00e22fe24c4c11505ae00cc4c48a1a87e70b5c4c6803314360fcc4c98cad12ea26264c4874913431bf44cfc5f9132f304436049758f0207b40ed85fb241a5b2460d92b712ea47f46528c6101d20ab406d89b08f771eec08e49938066286c2728997116a4bcc4c992f30066286c26d8d09184233d4adf884510f656244cdcbbd19f1265e1838033143613944c68da705ae10240198a1b09ca053c72c8e650512262c6fc4993931a266a1f9ccb113260fcc9798cee93271ec4658498d868226344c8c033143607a40ed8982931b0d04976498798b637e42108e12930713840ad49758bf61e040f68ca11962184414c823323fa23f6008824c9197342427995429107139464d47d99bf2572c20f8bbd1c251ec601984e514350b7e1849322830304540a9403385be30e40c087d909c637e426b8de3006636442cd859d02521ec467a802f06262cf447e85630aba292a3d8d2f30fb10b7e0c087d909c61ec444189a105be10849798c20916b4bcc68f4883910606043ec84e30f6217dc01e91a1109e1f2c62e83132996316a441c033185e1ec421081810fb2138c0198da70be6234442787cb006249643d84843908600ec0188c1a908732dc0168c388fb300cc97647b183022ef40198d951b9e1ec467c87d909c6135465d8e03007603e4421884f0fc6046c08b830d031636cca978c7a90872ef465d803b11b2383a3eccbbd0f6233e46e780331b2a156c70987d909da32eca8e83151a0a35da3ecc5fb03022ef426b8e030d121f6442189751c1d210e5de803118791f660198d95061e4f7c6d992b7053231ec6ad954b1c1d1ec60c08bbd1b9e00cc6ca85f7007a0ff442788032af6317465d831309c6384a2c0c59f0b4210521cacc3918ae30a43d98c16842713cc5ac94ab16e1061e1448930830300cc4ef4051872a31342108de68067084c2cf85a100664c6c70781811c26061c028855b1b9e139c4c1803d11061a1446544fd86a60eda1f9cb4d1b960bfc6c542df82520fca109c033030201444d08213030e156c273951d05be264c1ca83f3081213f46c582ff1b9606c44c344fd969a0c1c0d8898c8813316c1838c2a85bf00cc0c0805113420b7c37181870446166c2ce9647133e0e56213841f18710b7e019818100a2156c608898284270144019855b030213ba0c3c2df030e084a16fc1810065084e028855b19ea4bcc2774187806608dc2ad8051030e13bc4c185d5253e550c686841f1a3e17cc1fa884b116a1a1460886e32a9a34620c3c18700a200cc11b821d0c22290426e86950bf21bf464d95431a1a17a436092ff083e210c31687270cea212468c88bb0afd061e02880330ab6139c0c0c6110bf2030637e8626817f54a42244051806656f411b855b0f021ddc0f6876f0b36167c2ce85a10e0a18440a7930918225b4c2f595c90bf613b425a951d09a2173c07a8021003a1124127824d08ae0c84b2391fd00a202fc5a08aba817f32648d08273108a213cacc80f30fc60d5caaf82df19510146aa18c21084233d2019c033148233d466d8c21177a33e4210947e806700cc1a08213177a0144060839509c6135465b8d311b9e30e46f1803901f2014c1f492590f821f1c42888050f6248749308409296602fc08b955f0302061c1828580872b0e540608de6872b03040288bbd0066144c0f4859b0b3e076c2ce8155289a13746f18dcf09e62f5c5ec855f14c9030602880330dfa17e40f481db0bee0fd44228851072a0304289815509ba2d6c027947f1a76189c27985ff081503061ca85f700a2)))) (q (q (ReplayFast.packedGroup 6 0x380c17f8cba823f078c0ed811f03d210845de8c7a83d307a40f1c0fd0302078c0a78cb683c7076c08f80fd18f237cc028924510024ae401780331436134ca6a8de283b730e408f8c1700a226144278803050e534a08fc0331436076c08f84511889047e07e81db030208540198a1b023e1144681411f8066286c28f814f177a01440198a1b03c6108465d84d3023e380a0f1c5f7029e078c66180510066286c99a8e2d09b2547471d82df1af5078e01984511435076e2418215177a076c61c8cf51b9e013c40d805101c608941448df283b72ef4241821500a2076c6108c3d10364ec20edc21501c610ac5de81db19f2013caec8d1883b710ac0f440fd81fa08543ec40fd83b6085461080331436078c35281ed187200f407e84db18921a2420586e307e503f635281ed1872306c27584b505be03f20f6c1ed1871078e0198a1b18b6139460d8c3903c607b620f834483c7085461085f70066286c62d84d906ee31220edc1e303da076c1ca808d01d2036c02889ec872b078c2048395080614ec22e84f318f114ee0198a1b18f2147e2288dda89e700cc50d844f1ba9102602885a11711100e0c081e307e61bf4371821500a200c42018d1f11e24a9a201c1e303d10fce028859b0b3e2e2c5c7851715710e565de81e3042a014467c93b11b9d07a602893b083c7109c1a2418183d2076c0c08033143607b40f481db03c632b41ca84e11b390b7e2f982de842b08540198a1b03d2076c4c192ec872b07a40ed851302b50dde028933485ff03e458a42158bf608cc008858100820054009920d25e60ddc201837b12ea5b24520805109e62ae417f827310861e043b7859f0b3a168431496d3182219d4341844909a2147c5218395090608541789587162a31e461c8d5907e637ca10ac34103d21df4b05834d06ae10247078c7b042a373a28fc051155d13ce0ed81e92931102e0288c39254e316a201d2f303d2076c0aa876f03b60f842fd823300824bcc0f6878106ee0aec07480110b020d0402881e90b3e1df42ce870506aa0cfc94c89e300a22ae4289876f03b60f840f680e90066286c3c086830906137c2c48403130e10246d98c7b1c0632ec4678e0e881301442cf85a10812102c5c0840116fd102e028859f03fa33a4559440980a2166c2cf85a1172a10045cc44038b3e2b921cac4091a850dde2fd92f32ad6084e382930880a3084c02892f32ad5084e02885fb0426014411981db03c64eda17fc3e707d2373a10ac7b31ab5084e028920d04260ddc0288299053e09cc9798bbd187a383c63d8d5b1b9e210c03880db28164b22109c51305fe0ddc1bd805125e625d42b582130066286c0f6859b03b61684382920d2d9217ec139829f108608cc0748015042a12cc60893090cea112c2c48395275e0bc46ba898f2a1a35e21cac1db03da03a41bb859f076e0d5c1ca840315c91026698950d1a69085602885fb0466004c1bb920d053e1e043b7859d0b421a0c1ad939081fb167c2ce8c2b25323122028c2ff00a2053c2b580fd1a3e102c4218cf5184217cc027842107f6213c3e580650066286c07180db1a06114463340fd881610242fa8215108603f40278421297910262b58cd70072102c1ff80fd0bee08544c384088817266c5de856b19760c7470942158ad6316c18e8c1a81fb15ac6fc831d196d01463ec853f0ad6085402880fd0816347c6848cf5184217cc01883fb108a213c425885110f61f2c4478b590b59102e0f481db02aa014428f8c391bc6013c017840b0f622162205c4f306ee0bfc3c081ed16b2102c69885ff0652092cab8942e8a3f17dc01e81e903b6055402883fb108a21441bb82ff0f0207b428f8b5b065250bc8ed83630bba47f4125451f8bee00f4204c7bb07f503f610a805107fe1f6429f856b042616446c58ce3181e35f42048d75133a1a24017804f2b7e2114427884b10a221ec3e5888f0816101c25d84b700ca147c28e86010c0a02ec07d80fd03f61234372886f0a764aea10ac7d90ad6084c4418345116a08542048d7528fe557245acdf918b651fca9f4345977a30f42168dce842b08542fa82ff068a00f41fd884f10061f2c023803d00d2315c144873691071f642b58d1f19ea3084aa180312b7e10b402694ae868b1604a8283448fb334343ec8bbd1c0d1f666f38c4d005e0144a2e87bb909e1ec63e592588eef0a54ae5456b86ee00cc50d874913420bfa1bbc56b06ee0bfc109803314361ddc671858912e51dde2b580331436139469f856b0066286c26f84e51b7a0c5c665456b8ad60ddc68f8dcb050a0c5c3bb87d91cb11dde66b814f05fd15ae1bb82ff0ad633bc18e8cb10eee053c6de47778ad636b42b58c33085a56fc42787cb06ee33bc017859f0b4217f4695931b24b236ca2fec02f0b9d15ae18c83770ad633d418d8c9b0a7e00cc50d84e113323084adf884b111e213c3e5884510f6214421680310b5a173e02680688b5b303434480330b22550c465804f0a3e12ec203851d00ca1b9407d80fd017612340fd92d50b5915ae1bb853f1a12392c18c8db88a7f00cc50d84b509b2136c2e74377842600cc50d856b06ee1364a8e8d8a86ef15ac10983771b1635f46b785fd18564bcc1098ca9005a03e41f6920d046635d41398011008216046378d7703121084027853f1a9a549c6bc8ee91b0d0dde2b592f30eee) (ReplayFast.packedGroup 6 0xa1c7a8809d0092452406483cf0bee3b44210842b085a45548b091672dba017421d961f0d32459488a8fcf01f20c4466c4049813a17f4144828504ea42cc1438f51229203642fb8ed10092012c78991548097184415880c9079e5b7402e86990f0a185c16540499da217dc15880c901b2458407881f1169a116c8fc847f281a13c42fb8dc11b8a113c2d2955511ee45ac8b38845108e002c0258049087621ec43991650936127425c84bb0b4e19dc29b85390d1a4aea2d2c44f2aaa45ac42385a52df517f6144828504ea42cc1438f51013a09cc2fe891922924a5c7688421085610b48aa916122ce183c20b96c70a0e58d400893b30966482c2da840892330f3c1578ed1229218440408421085610b48aa916122ce57e428381991f9e17dc2508c5d2c3e2d022fec289050a09d485982871ea202741558273167a4a5c8448b5b1da22754b6391551232202c3e485fc96b745848a490890bee3b4402680e311ed2cf61e782af056245249d88081167a06943c286170bf24c225acc0e313752756a2a89d4969b23dcafc804f22a92d1e157932c96830c4488a41a5810206640d2805908052cf605b9413002a3f3c9c18311060a4454ac090e6929f253c5694b3983fe2202591d117063a3eda4c7c107131125d656982c913751ebe4c7916284f7453c7648421228109de4838344818748fc15d40a78f46355204ec0c3013a09cc145827b04ee0a348078d15014d09ee061828b013a09cc675904504f6029c800465fa8fa019a25ec277051a403a061c287051209d4142809d04e642cc6e18f51014f425caab85db0ba6190c1bb8626813b029c139865f2aae190c84b84bd013a3a1c67580c30f5e533cb6985a1206e10b4820465f851612f606187af014e027414484bd1da209ccaab8643212e3484a6796d30b42452421691668a7f124c5c244bd813a58ea15ed67915a9080618a9046814f027423284bd013b0a1413b828d201e09cc4b1828d014e0f4c1428b5d1a2a425caab80810ba6190c06182010f5e02749548a9719661e945d28ad503da14ec93e86d3157a2b5c0e894ce8403030c2d0809c818709cc9c283dd1765027605383d30f5e027495495650f3e25d2053cb23050a0a34819409d84021ebc95482c10d220f340618e61242e1dac3b982bd095214fc04e80a703be031406388eb0371029e10080e8813b0f3410080a7013a0394410805f0963242c0f442bd8f5e485c36e876b04e64aa404d8626838f041c01340c38402030c308933a81871ebca8580c3152e0d2454840c38f5e4aa4258927d299e18ac5f186912a160af456a865f0186071c4218ad6838f1e4c28d86c5038d2c8e81382892229058e0b3870b02c52c7e412874a963b16cc4c34ac796462c7458f83471571275e56389d6966b50ac3784b33856e1ca2598d6b70c4618a22a8c5b30aa12cb63b5877b0d052c560be81e8867b0c4418a906e8323064419e860d0c412bc639a873323792b8e9529384958f2b8c5638b3095c756a42448b3a93af275c4ee4ac7891a2cd254ec5f5007251aa525c5f10bea3fda521d209091d290633d87fa80a3014455c4a1b8b72078a4efc7ad0c4e182c34149bd8cc21a0a4d0d069236e0c1c87e499d8c52266e9528aa293330b0c54e4991ac2e27ca4c7c31d1f95263618e91689313102c178448ba42e16143068626890f122c4c48487173926262458b9709222e524c3c641089115362a687a68a9315241a24985937612345714983975a27e24bbc371054d0fae31983eb0bda1a24925924292eb189cb6984f3079609c24adc3cb07ca07b24a8d26926f64a62028c0510a3614645cc492987921eb427948fd83da1d2c1e583b691e3397418e8305220d122e5c88b8909162e3a378c6f116722ccc28b8b3491cf26f4244849315e1237eb5f93088bc310ac2f048cf805634da465cecd0842454a45ac4a9242522560eb93aa91070f3409b81e890df081c06481e8906b20d44ad8f7a8997104c265952490871494a1644c78982131a414c2af03d1208e1b1926890371494a07480780b201540f447d982261a84a7747bb8536547a3d9c41d05bd1ec634489768f0b4e0c9d847818be64cda3bec309168d1dbe45192b504f91b9630a8b7b0c5514ae369852b0e0d1ad604381e88d371c341c386b48d33039c20142278be2089a348cac71552524c55c40338066254202dc03300b5185e01989288c0b00cc403460180665b422ffc033165916b601993c687b300cc1ec4019806600622d0c033240d167e01994f684d300cc1344477806611da2cec0332b45166e019965e824f00cc09345918066585203ec03300f9160601986988ad700cc348453f8066185a29dc0332dbd147e01991c889e700ccadd445d8066495a205c0330d3510260199450880700cc44a410d80660432159c03305650666019819887e700cc473439580664ba21bbc03325410d16019882885ff00cc90c4225806649aa10ac033240907be0198822820700cc08141ed80661e120f4c03303dd078e483870683b700cc02d841683030e4c58d411fa4a2490a07ec5dd0baa1892028cb8f0a2e2e2a019c98d042a047c67a8215023e308407e8181177a33e4210814f193601440198a1b09be134c68f92fb1a11047e07e818103b6078c08f814f03d2014414393ac83d301440198a1b0842137c2698bbd130e)) (q (ReplayFast.packedGroup 6 0x252ea1f9210916b0f3c15d82b70b420334a1e4847879e2e4415b471b88aa1164323c56f2a49133636e833e89371e4c98194628833149437083978ad6211a1b4c04b04e60a244a5868103850af63d5820b2acd083632385e88387485438d849a8307149420c40e982664b9a025c04b01d203240e180ed030609ccb0395b70576184431285fb26ce293a074c04b16820af40c1804904e64aa410696b701d2483437b80c511aa58cc1ec42bd8c52060e0c180c900964e7a0c1c04b009209cc0c1861f0f4a22d49528b5f24fa533c15e848506d219fc11888d5168e2d041bb85a12a690e2644a939e86d3012c139923d23d1060eb698207009609cc07495e12911012e02592a50c5209cc02592a51759012e103804b04e601240c192a9178e0f3c91f835b19924de4acc86110cae06cc1b483630065060e103804b009209cc0c183cf01924dc4333859101022cc41b4848e830709cc230804b045e01240c187a516be1bdca6788b524fa0af4242838912b613321c4c2730cfe425c1c4418384e648fc0c18396978f56dc598c3cf26f226f60d983768fdb13cc93b4105a61251ba025cb31009209cc08287ed079e012c3088c5125c618a4adb8b9726f1012e064804a91ff00fc0ac47ed840e03241e793712626199c3088c5103d2060c3f643b98c3a256c1a283b8820b4aa41398461009202a405584af11fe2f1c0838105077a0ecc3cf89bd2aae5b0a5e3c8ed265923fe13984610152027c47f4bbd8be617dcb37907e976717e42b586c0975b48fc25788cc949f293c7334ba7818e23925d1c9e5077e10840d04b9d8ad61604275488191021b825cbc1b3010259d42d04b9183661682144d5ff05121e2a3b6c77b0eda1c1a5c5c60f2dad2e061e581ed0e3b089438e494ba6b20a24217c94b085e3b6c2148ef0885f10b4217918496f72dec7598b7f88523ae25bdc42d085e446a5adc77316b5293e34c8421149e1a64210967105123d725b8d1211d7e10848954b5da09e107482d45878b0e09a252ec56314b92d1e3218b4696b7191c36e4b598e4658921cbc04904e60e5a5a6ca030a75106e02d841a968f0dac1354445888a47e2439cba7174621cc5c74b4183b207ac074441980b6106259ec0112c22201a527c2872c55283e3b98367067d1d1e3a08746940b1b740f64a038ee60d9c19d49ff879e0adc8fe8055123127f602a824e93f740d480983091ef127e6b0e8ad315de48e457449d595a64ab4574494f8f3a14ea164caad059226ca483c667055613e41e787a5120e07b248cc395049d23c60fb81f313851c7638e85e88db730d436d85e88eaf3974478875720f116a650289ff13d6280c4fe855d0b5121ce0e48be48bfb17f40d048478b0213b22a1c5432a492026a92889e8e8f1d1c0f647ed86d2067c1dc46dd8dba1b642f447858c8207b234cc7ed2c591a3622884ee8cef114497e428fa8b23bf41478f888bfb036c40445a583da0de420586e08b0f0da40f44049809214e6139920c8a6b58d415d427b84f614d4762841d1d8514d6212842b227d126e05b801b242a105a232ceb1221a108488742cb9cd23cf42108f3e851b3ac4886842d22250a160ec81eb01e109d604280d683e3258c22a411b828e05340f440f99796293a073cf4d01c2036c76440c38c32523a04ec79d0e99012602481f1051a3a1c139809d009209d407380f9023607c41469037252e10b4210849b20725b1c3078413096658d429380c283e301247488273013a01241428465010209d407380f90236414494b842d0842126c82e96c70c1e4b7c25996350a0e00449d985b5081202da08dc0e704e609d404e80f9252e275490881d727c625d207cc273050a09d423280e7009202741e782af034a0b2c0f880f9208a40dc01d8e87085a108424d903908762d54afc903f2076116c46c884523ea54b4af140f983e209cc04e83cf050a039c23282af034a0b2c13a8049051a414401d8e91085a108424d905d08762d54a0695f920e2419425080f909e2587c819830d02361f6c228887b20f614d425c41f1809214e4139809d050a119415780e71d0e07c413a9045206e17bc1e781a5059600ec25083fb2bf2213c81c87cb2ad914e6139809d079e0a140738465055e0694165827500920a340f8853927ca114483d818d146114e6073897483e3161c073c273013a03240f88275095e039a1f0c24f121620840f440e784ea012407383e11d0e40dc210853887c3039c13a8049051a3a44828842126ce4172073c28504ea039cb0383e10f5218a229cd367207114de06481f0891f5b4c13742758b4a027413a8537091e48443888539129d123e04e9297091e4ac4af345a5809240f4146906c8a6f4f6c04e427588ca012404e82b10a6e1a0c388879f0a72169413a8e8716b240f213ac28d1d2241b407182748a73012429c8e9120da10ac82845a78bde21d446845378092169429b85868b4b11945a3809c8a6f14dc29cc28d1d0e40f421590368a6f1844748906d0856109421792ab20ba41dc3108523281912f65dd848513f512760ef81d70379126e0249077051a4102232c049097a11921c8cd2307e2213c00587cb12290b2e0248f89051a3dea0d2c081034a504a145c33d1f050a16024828a84eb283c1c889f88093027413985fd019201240f8d313009756dc15d40498bfa0a2414282752166) (q (ReplayFast.packedGroup 6 0x24062548a4683eb07d4af795f70d8a2b0247fcac3161a2ad458581c9159912a62548a6a84f30ab413c44cf85da133c177487390e62f9a45ac5e30c86207614581ec8c472074286420d906e0832257c2c112121bf497a44a994ae29b40e48a52890b29ac5f487e71751118e0438270821b13a4086958281d7118c075428f851e13ba0e7c4af039d100e5238b7d07262e4a11cc2392c41073ea0080eb839e03ac311803314fe121401980eb0c4629fc0e7879b080512165448b5f27c1100e24293e1026e0f3401980eb0c4629fc0fe82070f4a161454088b509522a0cafc84fb150a009453b93710192090c437939f08064bba45ac901245a4e2a242c03301d6188c53f81cf14f60d0c53c41cf895e22d43cf803301d6188c53f8a4f27822a0c0e78a81151a07f4242962901361b1c984848b14f522d601988b500662a045478a4f151a03ac3118a7f11fe29e2527c4af00662a045af8a890f4a081c07592151506293c24284fb2a2a449a53ed5f90c1e39842094a4fa72e4b7a4dec42522311b6e36d81ec92eb24241bb4901846e0954a03880681d703ac2578033123648c20e7d3b5151103ae01980eb151e00cc9f78a79039e2a341a68a7b039229f41d08a2706822a04af588b5a7362a22075c4af116a0d040198a79151e0d5453f8a8d0d4e0f341c68a8111fe2a24a418ba50f5614a426f92132a2a03ac07691f722ad23fe353851b2772025245ac34100661e945af8a8914f22a3c53f81fd17a620fc4568a81116a48545138a83090a4f4a45ac4af015603b2440c5890e9f1e7c3a7436786ce0bba43ac3670b39211e232873116a11fae11289028f1b1c5c0f6451fa9b24902075d4830c1e147c07546e58a262cd227bc4f707791a6634b88368b5b109482445a98bde308c32845a7a2423264819457795ce15da1cac255072915de9c7883688372bbc57485631461083e3c6934a81df144c27740eb841e03ac077841a8aaf0f2c0f445538856169a2a4c8ff1201151601685528a7321d41fc451f8aee104a23bc42522ed108e5ae8423085241221ecd05720950ee61e685e90dba102c9bb43698c8607b219ed0cf00a10b8e5578ad306862afa16fcab315522a4455a81d115610b268b691491f9e0b7c87342bf8a4a2222147c54509d50a2e30686e08513006c96f4287ad9a09aa0e1c42b2bb106de145833d06263faa0d5c07d2ad1067e21684272b4d060e36e833a81870824ae3404b8c1a184423b81b324e900ce02580332c7a579a024c1e50cae0aea019c539009209cc01983c904124a943d693af247e49e406196d31822060c46a8bd70b3e02141ec860d0a4a1b820c1c033254a09cc3d680c32da6082493c93af079201240c1819f01a25b1493a81b3125201240198183254a09cc91f87ad0d06030cb6993af0792082493c819f01a25b140a4807d24ea0f64228814f0831067e2cf8bd726bd060e1398033254a48fc3d68049018606ac1049279029e4ebc1e4853900964e6415f81830c1e24a45d183670c01060e29c8033254a09cc91f87ad01864ebc1049279029e012c15f93990792052403e8049035630440cf859f036e0e843008183174506de05b92152c7d067e0cf836503862e8a0d5c7ad079230045d9873f1251030e0d58033275e09cc024804b0bb214e406188d504121eb493c92a5247e2d0430696cd0ee6475c1e496d31822189c5eb8b310dc217e42c8851f06ae0d8c27887eb0d32035406896c7036e239414741b78a7200ec171922b108a21440db841f24c23c8c1438ff8836f3ccc14390188357030c29c827300664a9491f87ad00920f2410493af11aa2d1c49481ed2da63044af08bd71101030e1398033254a48fc3d6820924f20f240258049018656e4ab496d3271a4d7c5eb8590818700cc952804b04e65b4c15f95570a7240341398033254a1eb402580490512183c0e181b70362103cacd961c806714e402585d9009209cc9c283cf0cce00cc30e87a50c3e030c46a82c903561bd42d088b5077250f462882af03fe1ad2164c61f0f4a187437b834512b60ed20d5c2730092012c9c280330c3e187433383cf0bb22e449088c5102b607fc2a483bc8187199c1e795b92ad2030c3828847112a2e5c9af40c38cce56e4ab483cf271a05644de935e806714e401988d503560da40258273270a0f3c02496d312ea2f5c2cf80d52d8e293a019c1ab06d205440a78149009609cc9c28667079e14e402489750aae184459e8c012a0a030c019868103da06cc3728ba3059100cea2786830f3e0ef41da819f0065155e0258273270a4ea4024804b04e64e1493a81b32da65b2c94b928d12ea0da428981ab06822eb433383cf06f63fec2d695dd17b61a04228844d03da13cc2ab86c3180233b492a85a897b7012c139938524ea01241b181ab0cce1a0c3b58bc792960d522d6c04b11cd0da629c836923ae2eb402589750a360af47fd436984e6012402593850cce56e4ab481ab0a725b4c4ba938d26be4844acc86110cae16b41b441ab84e60124025938503562f1a5ebc0872be92f1e29c8699009625d413993851cce293c21596c7094247a25d6c04b1c7a271a5c8c1d7269906ae33395b92ad222549af92110c2231440a992e703560044b6281b32da6189cacc8363273a0ef43b595c896830f3c1ec801300360084b628912966309bcb6586112d99) (ReplayFast.packedGroup 6 0x73c88f8ebb0f7a189c63d842118cd2dee5bd8b912422030c5da4b7b82b24bcc5c89211018653440e78c112c3a048c09c8e6117160bc431385f916f619fc3408c7b192f3e9c61a842d21a240a4183912296f7030c0e78b7b18f5320675d9087009a325a5b1cab5157628ac5b18aaa85bf19d490a847505be1e2caff82f9030e5b3a34cc61f039e176430e87a52d7e2cb434192dd26ee1a643834c458f4a073c2ec94bb0e0e14ec4888c450495003e00787a5039e176433a856b1902240a64bd11f2272309e89980e3038524de61389371d65320600786f30a561e148558d1b0ece44c263dd2cb1375232e465914494fb128453e4c79ad3a0aa2639cadf05862a92630c04125c1049609288ee988b098452a4c3da85a311261cc6671225303e5698aaf06922bb25dac691064a5872571cb0b15b60d2455a471fa23e572c818434b987a30d42d4893120510ae688695cb204d065e00e8c60826b0d2c0cb820b02b604d45c892bf110653441f195a10a6e1c7c15c434b832e12ac5598196835b0d2c0d6822a930b26ec56982cf15d51fae32187248a9330e486a4347981e2ed2166c09f0a91074616689c683332614574419783320d1c57192a503a24d740cb41d1868e4a940cc8b9103a24e7cad041d1868e1fac5958207013e0742571c71f0fd70d1c95281992b4114ae10f860483330d1c5c8819926be14aa365c1cf0bb21e9498b86d50e0e54ec34b87ea8a57073c57141f18f4a056409c8d6309ba14aa0ccc1cf0bb20d1c30f87a503320f342c293170daa1c1c34c8616833305641a38b91039e066463981f10942073c01986ca83e35afc0f84c73839e17643d281392502358c29581d918921a5448146cb951229ec54289af15021b2c5414bff8ee61b3c10643478c520d1c5ff8b91039e4d7c9c24347868e18a238fc21f172205649cf92e3007e020440f434782b22e440e7819917fe4a441a391cf0e3e58748eb8a8d14fe2a1451386c518e3168c53c471f839e0c94a1696c700662a245468a81135e146c2508e6e868f05645c881cf03322ffc9488347027231c4241871f15122a3453f8a812bda29ea638cb2d0a1e477c90881f0868f2ffc0ac92910e3e31c45448a8d14fe29ec54289af090607e41a34199843e00fc0408d21103e0662638c71f15122a3454289af0a2e39ba5ffc20917fd0d1e1a38ce88e3f1a4459f467383da13cc339465d8cba1c7a637c47f01a64e2a634c4f30bd1319e307912894ab184452a4c61803605f44034c5d8bf6249262dd37725b9315e0188064989b00c401d8e76989318fc32182fe988b3a042874c43a85a186474084db25fa143a620c319222130f689e9033063a0c1c7e191db21b530ae00794bb0eda30aa61cd135060e40b261ace851d820c1c18e8ea1131e39da619c8072715181e9c5801d0c0d30be0e789b2985744ec86c853b063a102c17881071f8130a60e789ec8c3348948ef85090a1618647404c27885a107c75a4c238bf224920a0c325049218ac12581412dad303e7289041061e41e2591cb23204d2ed68189113063244ea536c10b05e5296e5368bb50732296a04cc099181e0c1418e90a097cf51ec5f34a6d871a0e2c5364c21863259923d7c7af20792e7e93481dc973743c48274a4da30e0c1c8764835949a2e6c5c28583173d07763ac883483ab07740ea4c1b835e068c0f44b5b8e7e13ca48bc033122d14de0e78537032d2b2e3bd8b5a89f31744998410b821613e250bc773142d2afe55f8acb15d9305e55692ad156925464a884ec981f3ffc8084c0d860a0c748414c0b97262ddc5b18a4697f34cac1524be99f02419c184901a962b1fa4179836f054d155e087810b0aae0bba1ebc3c907ae0e7c58a4be7ab6a0eda5f2c0332b951e363d1878c97c7258c1cf94b08f0b18f43c24be1aa4a0a920dfc3ab037d2f7e18183192039246629d891897b72adc4d982c715212f2653982f2940b0f345024bada7d2512a122c26104892ea639a818f2d692e962ed85d30c492e5e0b7846296eb15f4277454388aa150c22c428f851e0dda5afc2c715252d766eb8b0e968f21ac15d4b41a88a23ba122c2450bd1132e31985a883ab07540dc4391885a0e42128c5dd0995069612881a492b71e944ad4b3d809a539a53bc1372c152036019880c824f07fc09342d380660b4a3b7c03b0edd244ea4389129027174c409483189ea20c2168c03305a1010e0218a7686cf1a7c1b34b358536515a38fc1f7251d131e38f84c690df0f3c43746b980661cda09ec13d0d7103ae07585d8872b08dc1ca4b3180622dd22c8c3cf0b211d9e2f78e0a878b0f143b34aef8dbe58c2131c22104c5246e019891a862f0c5c18c8fc4841b073c2ec820c95cf0a7422a41b7836e5212561c45508922b062b9845895671eac93843d987b241a252bc6c70b45294e5298a57071a0e4c5264ab18cfe1a043d348eb867647644104337858223ac08041838306087419b4105820a189a554c2a514e609c253bd56f2a7129ce1528363055129ae6ae83f494af2e141cc8a5e94a729cc5e4838b173d16de3c485b6920b47644824a4f874e49a4a724937884e4462499c5810a1911ae14c846a925f0e9c13844f9821e07a20e8c5492502074427c4177804205dcaa9492b8d2223fc956892395be2af45648ae103922ab20e8c9371256248c49781d11265)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x211e00785131822030c33f84830d220bbc40ec6ad13aa16965d18c1689372d6c600436b81062254908949504c60dec00785131822030c33f86810906073c1db8c4309361694292836b1039126e73092172d522b94361820b13062b8c7d387590692126c4dc475998e6271a2d2c3b7292a2ecc1bd85130d2214bc2d28c7b182e1d6427945a58d225254977837b0a2614942978c7b0b4a305c3acc3671745098e041800f0a26039c061867f0d02120c0e7826325e60aa4255845103ea1d6427187508eb34bcc15496d3054653746088bb30eb20974a9c8239260a24aa3accc7b108e1a4457192170d862dea131c0832da6003c073867f112a484413187590c1a117463c8c6125c252841534759ada6189c60085fb02da31e2131c083112a4844b6980e70eb24c1409b848b0bf60aa41518a7d2972017c059826296f73e9c6228c730692126e24d86a715c1211e2328b7b2be51d6604180c30d22310ca4a867f0d022ecc44a9211001e3044b6980e704e6073c292828b03da1d642fd8c6125c20a9c009801504e2499c26884ed0896211c63d475985520a8c63d94b908ca0dc43ac8fa69887020c00781f58a4a07d24c1c92713065a040fc8ada94af4ab45704983924e31ccafb962915b5168e2b9845681cf039c2d1496188321e12499c03b006239e22d1c0c3001e144c2d1921700661b0c53f8a8d18e2289a2d1c03314fe2a345138a7914ae29ea0fac4a108e904ce27084588243016c0f481db019e009a073c1ff039e176409940e181ce03840718e6a8107020c0618c810d21020e041812119024b3406181cf001e144c97992ef03ea07fc0dd89610ab60dec9a3893283eb003c28992cd0186073c4dc89c7134a26d452b89b2836f4ef40fa4153903e017a090cc610107030c0e78c810d22054c041800f0a2604849668459055226e44da89c7136606d40db4121818632043488083001e144c0e780b5024249d49d493f904ba0a7449382391256038c7584121810602d40618c810d22054c0078513039e3e9c6088c7b23b60484a399231192e182c60085488243030c0e78fa7016a4cfc2a48969192d020e0618c810d22073c0418b3f1305020e0a981350186073c041803f024230e49c241538186320434881cf02b222542899211270a3e9c0a992cd08aa0a9415489b9136a271ca5883a5036f1b1c2d189a482a7073c0618895242232049c28fa702b2144c97786910bb2029405980b5103e054c1058c1118f6325c0db85f9106e310a64bc1cf11ce48543cf892709264b0a640cb2d242d31f600a82f298cf583c3294c45939226e49ff89c694a7294c24989ac98873044b69933f09be13546008453241e183c23f84489763207c97346b5810a1ad2041d41301062ec24e9c65324a2089a2d6c01513a5161e2c385ad1d11161e20e842b1d1502c6af08586814702c4051881e826704a40998152828f051c615c07d2825303e083859c97ff48bc7a3457f8e5e15fa5bdcb5106323e9a52dc91b0d0527ae52d8682924324dc75d8b7b223d14fe29f89ea8fd70dc43f546d18da22ffa48fc7a5039e17644ad859c8cbb2aec5558ab5123e248432e8a2a981710747724bb58c6a08b21cbc523072e509a5d8c4e108a528fe74b82ad1d3d15fe2bf88d8933326e495689c2924f26e44e18927139124ce72689b8908f19d44998999039e189c3078b71108e27224ccca3f01b62662499cf3d189a24ca5bdc4212251296e90995b0946b1134898440394b6100a4d6c9ad137126667598e692ba63ada4c1d2cd135d0da669083692b3109e64c189991d66421413c90a293334b2441788490c6a22ec85687fb215d260e7348f3d1e5200c436c427981b609e2499cf492a1a3d02417c03729e11b6631a94f08d97260c5d8419991ce066235bd23b07f51a660eb890d0375186638c83b28aff48ec2bf46058ac628d22d3c6b70d7e17a219ec2f5263a374215ec99915ad003e15e800e85c72e2c2f4890f126508b62f88c7d04590506760831d1ced003e09a815917225344007861102821b2c34c824b0cfe4d7c2958c4483e3494ca6d414182b2003c97980c3039e04d4095812302821a4416f862b05c607c42fc8c0f2bfe3e9c189912c85c704d40ac812b0246030c0a0869105be2ed20a0c141001e18443de862682830564091812b001e04d417182df02825872171c1f10bf217540ac8123001e4bcc3088c5102b607fc06194d1172204d48ef824b05e2199c9af939504a60b8c2418681067a11cc62184d100a20a2c27390cf0e8207b219ec13504e60edc86780510c3225ac55d84b50b4e20d44238c0a85c7030c596923128560edc19e42df8cce2d020f8d309001f1b64007815925e6030c36582e3039e176430e861f03e21e945c892110246286c31685e305e20b7a1a5c34b06260bf4741434b9d5e0be4749400f839e1b6430e87a5172248440618159026a09cc979834b223e44e464090311f4e19fc0078c2a8697056497981cf0bb21b6430e861f0d961e945c892110186534495f8675026a09cc0948123143618b42f1866105e220bc3028c9706962aba302c6050d76580a36ccb7b02b24bcc5c892110186073c2ec8675026a09cc6338691026e485c98286d9165a041ca9c8bc9007e303c24585f914fa017c3c595ff04c623947d383132192020c8c6909b23620ab43b34c678186) (ReplayFast.packedGroup 6 0x2ef494d4027843a017401342078e9618643a841c58df618a2055d503022d027e0e280ab013d071604f8bcb0389027e04f8c9b0a622caa04fc28f015a027a072cefb063639f2062cfd90636464205fc5ed29c1027e05f82c1051e081c65482cd195202fc160828f040e027c9ba932d050a055403e8ba6813f073cad68ca9013e04e41aa96b123be14da04fc1cf2b5a027a054c6bb2d41027e0e780bf19520a3c07280a908a20d54160809f11ca128c091812b028a03f437b87030dfa11d44a384d109ce497c125886f12361532054c28f195202fc160820702aa027c054881e817f0a3c05680c5039e02fa0f5c5250272055a078c9bd1d65032e7798e8d060e3aa2064d6cf2bfe28c46588307083e44b2063d009055a3ff2062c28f015a03c406280c70192245c47240c981e20794103828f02aa039406580c9018a073cad681eb03be0ecc1de85310b12114c4b184f724ca51ec27684492b621d142ed896081e30a3c10381cf01e21144ad68355077a0eccab08ca4851f0a3c1c482c1273e079406280c711ca4c2a1c4c28f2a6a152c14783890256048c659929d040e4d8c5e584e109ae115c36d8be305491b6e3dc8be08a97073c14780bf817e04d2147c54b051e048c0958353039e280436d454b851e048c095854b1967086c36d454b851e048c0958bcb0db6087c11082c1054a13da147c20719525a0a088c6fd051d02260888088817f14c431440898112152c05f47b9a8f61ee2658ce8b1d4e0c1c7724cada20647041839074995314c464d4ca58e3258da650c13702a9326e0e78628992f15842b18b0099032b3c54a82c7136d31e605982de978b499c196817a94bb452c86f83091f8d269e52e8bc4878b0f144d34623a16e01c47ac44c5804213143114b5f92361ca41e781ec95d3158c5af498995d226224e6c033139927669af89fd056d0f164e789db13ba27641e289e098e33bdc75583071d1d31167b68f37060e3c725f6c5930b2e16645f64c438dfa4cca620c2c3152530d606d8f0484eb0abc13a4c21840254e4867435f921e0d7a2c3c5872bf92f565ea8200968f13d45a348758ed221d21d0c3a125b11e361e4878c96670e8c6d4481389ea204a535c02f005600c478a41c78442071a49ec5d9039e24f220cc76b08310f8610e83e0916b17cc53544238c7e22d20b1c56102c50f6621183d890eb1dd443a4b05960a157c5854b238402476c867486b80e235049678258862f246c599430f90d647f2186d44504861dec4824201862e308418682011ef50c36187830d1f150c5e5918317206a0c6c7bc4c2d985a4e1c1878313207930b69c38c4120593086188830b06263f4252cc7910cf9286608582ec931b263452c8a191f0d26367e6898d2081294e158938a8d6f477c3a986b68807294c20140d388fa18ac0694bdf8fd206ea16ec2dd16212dee179837288f711ec1aa4b73802a2dc6a7785dd29e92d7e8a38d8920852d6e7e3831d22952936526904a95d30f2c1764ad384be2562222d14129d240f2067c027019e111253ec02f00c51b1e3638b7294e72a9c58882c713911346273898309a120769ae881c94af5ab406880d508290bae41882eb12b1207640e95f90ba25182518cedd060e3a92516c90f285527560eb85ba9307595c277498180224b820a9c153004d23b647691691fe20c0488349598b9a0ad2495c81d0c55249e5af8ac491db23b418d830921c523b67d883031f9904b60048b30824b04b409240a1814202bc013484786fa28b223dc6dd06e511e65c98b7d171e49ec52340d388f611e40699530903b4d74afc88312d4e0ad23d7c1df03ae06e23d3c5cd23f91b6e476939e86570cac19682cb0f4e07a235bc62b04925a2402a84808cef474c93284e88aaf26ec575849715d1124624984911389118e2c59420819f033c4ac41f5836e54e40fa4373ad320d520fac1f521c10dae0d4819d03d10b2e0f4837314d909e63b587730ef61b6a131c1112d1d08b601b8f1883eb2f7c87f41f18aae0bc20dbc7af184241bc18d8f82830f1adc32840e7955628ac1bf8aac810718cc116400f810614c40074083810604a4073411b81b6486a074c0db012d039e04181cf0bb203a2042c7932ba21e4c373408381ce09cc04180c30cfe1a042418675001e5b4c608851304c60dec13c92f306d61c9c1d39539260a1a440fa84e3010a0f3c08d818716e257cc0f882ca830f27545188ad3036e2bb2042c0c3039e02140038d93185a108463d4085801e030c042811b86f6003c28984830cea0a74255844d13aa305c5b895f3186a429c0c34085854a09c4231808502350dae13c92f304c60dec0418c11001e039c0618483039e4cfc1db81f506d6097493a436b822a144c1b593051cc2485c5398ae50d860234297898315c63e9c3ac8349145e4efc570436b8a261a442978c7b124e305c5a88c7313021a9c52b427984c6020c00780e704e6030c33f8681039e19d444a949524220dac2fd8c610532189c245860d0c1e1a4433b849b0e8e31ec13c8b708cef020c061836b0bf6122c34886270c1e2254908949504c60dec007867f0d02120c0e78bb318f62d447d387590d4e14bc4c0929515c10dae041889524225254131837b001e144cb6980e7018619fc340848306d60e9c24d81f50cee0a9413880210b3a4c14348881c8cef020c4238677242d)) (q (ReplayFast.packedGroup 6 0x19fc5d980d7029e263c091826d2da612ac90a81f1028a073c1dd80b111aa2d6402f81772c5e1dcc10a942b0dca02e41b2405f8bb2017c47240b1824604ac061814527ee08241e48829187202c202fca5511aa2d6402f84490172077c22b837909b61dcc28586e506cb0f1463880db188909b6b6984ab0f5a485433f84830792183c8ef8a3303b64b7c209801b2c1a024c136817d11aa0db451381ed0d862a045449393151907c69528c1081af0f243d6809b0cfe4fdc9d780c30412073c1b2860106ce26240f8840b06c605dc00e89ff242a035a1b2c3650f5a082490a8a3086cb4a941e487ad013619fc5d98ba3254a0f243d6809b0cfe2ecc1df828507ea213c3e589e5034200c492c409ba75e1eb4341866324264a949fb80c304120f240e78c110c4e4cfc2fd8abf06ca0fbc04d814f073e0bbcace4365ac8a076c22f836503323eb452680cb029e10b44d04abfa75e1eb495293f715320e7c52d4a99957e2aba51ec3131b110e661cc8ae115760e2c51e4039805e00e473d4963a05a53a488d492f855224bc15244918922155a30dd2970c36512a020c04112c63e2c54c8c5d1f292a6654c89631f163f6c73f85fb00821084b4b8fe09533258c7c58fdb1fee39fc2fd804d153217bc47b80db25123c2a54ccba912c63e2c73f85fb1f2a3e8c1568fdb00825a1c31282b70c1e335c54c4ba992c63e2c0208c5c92c7067c7ed42d5852a53a2020ce7f00823c2c7fb8fdb17523fd44b18f8b05aa17847f3844b1fd5258e33a8ff7006601047858e7f0056036c7ed851f1f4617bc0e789af05323f444b18fc517c204b447b4be1885a10847f88bcb1fc12ea633a8ff7006601047858e7f0056036c7ed851f1f462ea47e8819f2d923e2a28fc5ef0a3d292e027842717c101065258f8b0bf63fdc6698fe70c6601040198e7f0cea3f6c01885ef2486479c94488b7030e0a7c7d191f323ea10847e894ad1fc2337422d95f91f29334e5258f8b00823fdc73f86750bf63f6c8f38cd3089a3faa525cfdb1cfe00cc525802f04521ff445d8ff70cea17849218feb089a3f9a66bc4211fc1334e2f7827319a600c40c386351f460a6c2f08f8a99a710ac73f4ccb8b420ddc09a4cc9909a4b223a9c44b0ea5331e17c806a8dbb17740e785d90dba51bc22e82f2972b08e413d4991932212242498b9485130a2458e4cc383ca0cec4fe4cc1a716003a65fd18f1df210848d242198432530a38ac66b0e29249e49389b4997700fc9704b4b8f4a1c1a1acc359169532de04f8aa299670f3c1e48aa285ef300c97982f69963053c00742f784e6023417b4ca99f4e073c8ff417b82f608e42bd81c0994b00dcaa4435383fe14c409481550a6204a404f85d9194a056437b83531236256a1a9c129194a027c298815906a65682652c1ff013e17641d2924725ee02bc40f40a3813e17640514c9b94ae512a5e1cec1060e3a821f4c3e91fb107c620581f0934f269c5e14c978c86141c1a285b30a6e060a634c5fb17ad1ea63b5832d1311096e3d4834f04b5142604682a884f309e42844c2b83ae07940ab4be1806649725efd2df26ba4e2a5ebc6292612003a115c5f5005e0c4c115411f8be200cc08f86b880d701ac81290f5033f00cca744147809e1084b7140e9829a027c0a3406b80d64834139829f0532442c79d90a11d5e00ac06d94b50f9a47cc08e95c121060aac4c0406b80d6318479d406b9d5e43a407490dd2216036c87a85ef0bf6258c0cf806a930326049c5419f8842189430790fa81d33abc07490f5084210b487d8bcb220d03a69798eaf221603a487493551e764834b648273214243d403880db033d03a66308fb51d5e442c79d8297031243d42f788d1109e1f5c0744bcb8bf6183ca834bbd8bde10ac0c34ba78362052c0a28c2a87332e9c1cc839315592e9e515838d145d1e8e3d1879f2b412e363b587ad06e52d6e279862696a3201cb62439d9cc218ac1ce47158e2a4e92593c71504e1245e1d88b27016a5a8c9a1891696571d0c39e856b18d12c9e05a94fc9643513c97a4b07809a251a582c719164d2bfe5ef81c092c3127ca92489b91360ff2296c035293e2582195c52d096507c619581f095f317542e88b2080071a24006800326a60ff2523d26528f650e251bc8e5271928ce94b96c694630afc23a4797908a0ff23c8c7910f2e4db23c8cb090f222c2a500cf59085a39c2339c7850ce526f62c783b285ef001ca7482f680a7182402940a7875a029a302c605146e2c3457c84c1192d181630285630abe2bfc2608b068c0b28cc51e84c10c09261e3cf87510e9a1144a274963839e0dec1a083d307ba26e2457c60f115d24d638186810c5120a65eb8145029620a40584081836200fc040829d013e02da2ddc56d098224d42dd87732619258601a8228928f00bc92d46558e6a195248bc58f038121be40295108fd700cc51347b98b1e1d42234c4691da11ed65c78a4716fa38bc5c646db96b640da30cc4ef087613b22a5c4510ea108fe07b823e8a6f102c3f581ec87d306247ac423f87d2013c3da4053855a014c11f446b88d60ef227bc473130e1d2a0cfc5ef16610326aff819f01910e2602688f686972c1451d42cda3223bec21091a681e3161c16680f106260d2c17c842b21e903c65a880f1060e107486942cdacb61522147c979221641fc1828ff6850b) (q (ReplayFast.packedGroup 6 0x17ec5b8821f031a5b240f8841b090a3dc41c48efa890b548c1d389728713464484e90cd009a036c1c480650b8221bc3e0418d831a108c235d16d03123dc2211c21f0d2e25ccb2895230e861cf40f688fb0fd9106602f92e1002a004463092f308320dec0c483e906da39c450095bf16e2213c79387cb009a245220cc05f241a09cc9708029002a0044630846b2d92108c22f818b083239c2235c36d1da245247a8846905a62dc484480db0711108e02f920d04e64b84014801118c25b2422f841908463be222fcead21e63ce484f842d0be6036c03888f700ee013c5ef90f888475b2402f92f31a4e483413992e1002a004463081f116e2087c20c8edb1ce23a7c51f841b0f0222d44228ef123e620642258eea88371e2c21789352baa07b220cd2e1002200545b896c9241a09cc0148c6107da036c20c807107ad0fb67ac8a011e4e56fc026899287af106403b83d714020fb47934419a16e420421683ed8be60e2203bc07707af423402682ad00c61f048f9880504b2171ca884077885a17cc598405fa5e6349c9708015002231842fd8ef523163dac0c4818b22ce46fc06d805f220a07c45b89099009a0f5c8e1807711ee1e2c96f860f2a110f5e3a4897280bf31847b5818922ce3bd42fd80db031646fc0bf92f306820b5c1eb91c30e921bf43608c430d26073c1f6805f258e11aa1f6c9f70e762ae21ebcdc723150f165e59176878717cc65143bb8c4a18a430787050f150b268a4842d05910e5e28b85aa86f3013c3049510831b0de40c681891edd0de67a8818b22d50db687381891e710d9e345933c807318d401c436588b2115c2509524861f30449848105012607945a342d38bda17cc8a440bf85a6172c05f42d38bda1abc99292c8859719ec31a84290b5100e633d8bbc805b00e47c1802d1d1909d61e686df07e509b63aa86e884d71844418426980662a02124c09f133908661f68218800717cc00140e985ee03a2123c2f7174d09162f792428463005426241498ef2052204dc7a10135087e3bd87a8842b0e8c38742118a4216ea0fbc05504e907c63bc887483b7093c2ee821d0ba20c3c12441bf872e13ba0d5c5310831061e30392dc82fb1d1424d41778bde061a087c10f1629052634f82ca81af087c12240c98af602d40df40c39e22572c79e40b98d6658da05bc6bb2c6d026e38b96608127027c63d407d971e2e24243848d185101463d680930d06198c59693f701360e7c24c80b1016648541e4820900a204e403e81cf0bb214942629441285605f40ed40938f5a485404d849901864ebc952805f01264fdc1cf899f00a202e41e48ab90682073c33f96d318222abc05b80c92c1a1c940f686c319da23fa064c52500a102e625585be80a34ebc9fb87ad01864a9402f809301360e7c24c80b1011a09cc1bd834112d2073c33a8abb00a21964341848301722de44f88a491732257c4ae93d481732ae447f8ce903ee07ec4d4405195721b1c05c859700a102e65bc8a4917320f0c38681650ae101465558ab90f121b1c50488d300a21bba058c0b9016219fc35640b98162120c04d849927ee0e7c139809300be4a949d781cf0cea02e45c9895713da25545bb890127aa21ca05cc09b09324fdc1cf827301264a9402f8ab90cea2ad428d865c816f26a44f489ef13ea27ca058c7ad0d06198c91693f701364a9431385fb054a2f8c22a409b8066017c53c409380be4f440198a7880bf026c33f93f700be0e8c9d78093285e073c06183c927a22e9c0a2814f241a4a9410496d301725b2c13480b711aa137405888d515022a3428d8a8909b6566a05cc82914a902de952809b0cfe4fdc02f83a3275e024ca1781cf01860f249e88ba7028a053c90687ad041209a446a80b70ee6183431385f924aa112c44f40b7a7a24a941e481ed0e8e143439f96af0de202c66388a751889026e02f93d10f5a296a049d3f700be4a943d683c901261cfc2fc8b5a8127030c9fb805f27a20e8c95287ad275e08241e48a5b0cfe024c24786b5009204e4211826a8127017c1d793d101864fdc90687ad07464ebc1e4820914b619fc300803301261c9c95283d1039e19d452a809924ea026c228952101624bf490a821100fa4b7c0a486e50ead02c61e483d1275e1eb4952805f0e4e4f441d793f70746030c9068a5b012619fc30080b10066073c2289521016e4bf490a821108e658fc96f86e502fa167c3ab40b1839e19d4010801d0b5a5b1424780990137026c0358041060a17f204dc03312f217b431a864f1182205c169809b06120c1c7b9409b9ff230347c64093a7ee017c9e883a3075e0dec95287ad275e073c24180330fd627444f089cf285211cc4ee89db0f2650cc4198c8c80bf026c33f93f700be17ec118839f0f5a4a7c9aa92a507922ecc60896d30c4e24a439285470b45017e06b8129013612ac3d692150792030c9d7867f01ae263c0a2814f022a4a945d9848327ee0dec10481cf0bb2048c02f808d08a206ac0528273073e2394058960d02fa016c04980c9153102c623a8093019212a44398485250a1fca049cb9b195a53a4aff841a80bf035c091812b01364a94b6981f1018605140a783c90f5a19fc5d993f7275e08240e785d900be0a9435a88e50126034448982470b220f5cb0685730dc21534273405f84124ebc9fb92a501860d0404d83c90f5a) (ReplayFast.packedGroup 6 0x5b14a82832106ce3ab207bcc61241a0a9c0328ed118a6017c00b92e1002a4bcc2fd80f7014e3ab41808a2b03aa0f1a053c4232a4625cc0e080a681ef3b4426f81c100ee3ab4a918973014f09741b882150e9e5a5203bc301145501969708015241a17ec032870500ee527410f80a70846548c4b9848525d6117431440a7a5c2004403280a700ee00545b896c906d9029e0328bcb25c2004400a807716e2424463080a722da3d44169915501b657ea053cc61241a4b84008801500ee2dc40328bcb00be005c1398029014d02ae06d8a2b01f226ca053c0a724560c6c42787e30231029e8488f71059a036ca8b809680ef019438285fb2612019438285fb043618a4b69830e80cb017c00b920d04e64b8401492f30bf602ac08b8147014e01dc07b80db00c903de88288ed23861dbc06d8c2f077501de0558117028e029c1f3805f002e483413992e10052004463096c902f6083c07b80771146426486387db009a2fea107c45f220905ee8e1842d0711029e90685fb04361bf4053841b075a5b4c23d40a78dfa4834970801318c24bcc2fd821b054e029c107817b08f5083e37e92f31a4e17ec90692e10026318415380a701ae2e3498f417b8b12386a053c2db25d64fac1b992b3014e4b945934147822e4bcc693805f002e48349708029002a31842fd8147043e09cc06d80652386108ca918973090a24b49758761042a1174b4a4147a5c2005410f811701564bcc693805f002e48341398029002217ec2f980db00ca42640268b3d11ee46d43c583bb0c1e575448f8626822f02ac02f801725c200a400a8c611ed62804793804d122a0e443e087c70b8217cc402921d1ee2090408b832101ee594479c40ab80be005c970801118c24bcc30896c52a0a4e2c19081471ed6280479c876f01ee0fc47b885c524ee1f8433383011ea25b249c691fc80cb10b40bd80650012002c055809082f71f1c3e2921d0fa221e408b41478bf648349708029002e017c06d8273012e1f5c427922b07ee10b498486fd2385017e00b920d04e64b840148c6125e639f47ec8f0901b6025c3eb884f00be3fbc21683f680bf4bcc2fd805f04263e4a02fd2f31cfa01346308f091fb2005c906827325c200a406d809702f61f3c5e587c3028e3f7a00bcc6125e6005c73e8f0901b6017a06bc5fb04361bf424d405fa5e6005c6308f0900be3f3c0c78ff31fb239f4970802901ae3e4c026817b17963f7c21088f70be6137c020417b9fb23fbc216865e81af17ec97992e10022005c73e8c611e12017c7e7820f1f4248347ec8ccf2d8a54149c583211f66035c342817b1fbe2f2c7f7842d25be085c7f680ff0e72211407982e507060b8210bc6110d3a54220bdd2f3002e083c7d0920d0bf64b8400896c52716035ca82805f1f6639f46308f091f9e063c7f98fd9199e09cc01483ff009e108410b817b1fca01cc4678b310f9a17cc10c80410d2a3fb20bdd2e10022294c9c595050c22004c63092f30bf6086c58e952506ee112c2bc817b0e224bfa10bc7532895083e630805f241a02c612982a680bf318497980171e123f6473e920d04e64b8400896c91f42036c02f80b11fde10b4678418d81b60de4aac814681634bcc97080112d923e8402f8e7d18c23c2406d8fd9241a09cc5e58fdf084233c202fc2ab055a4e2c7c94017a41a09cc9708029002a004463085fb00be2f2c382820f002e5b2405884df090a4c24630818d1ce23d647968f271eba0de421094c7101506360c58ef9234a32fc8659109042e01c406d823e81633bec7b89191234e0b3486680db009e123c84e8b8706f1005e630805f0e0a48342fd92e10c524c246088017031a233405882a6831b017c38296d30bf64c2410792e1002a318410d835508f60f340c6420f80be1c142fd9309041e017c1e180b10e0a4b8400a920d0c5230449f88b2d289e0b24494825d16f502c638292e1002a31842fd821b0c5224d433f8c1127e25b4c30680b106aa0dcc502837114ed0f0e107805f06db318490682a70e0a4b8400a85fb043618a4b699275059207c4187c05108f50b262fd92e10e0a18a460880172da64fc45e5821b12520d540498a050d022a2c2158476841f017c3828bcb25c200540088c6118a63b6c73884871dc606240c581852d92083c7568b7103e218a49f8927509e624a40498681083a3bc2107c5fb1df25b245e58ee31db6314c382851306121ecc77885b10c5224d498493f124ea19fc51f860d09e62d3c3a38709041e2d4a02fd2e1005200449068c6125e6017c1b682d7061e1a941e182c92d9201dc6e38eda80ef0c2407b827311ea23e490e832110965b14adf83ed216e188c06d807685930b2424343c3861206241f48a0107850c3e630830f08d211aa24dd3330a7a0d6c5954469a5c21bf4014805f06da318424385fb261211a2243d3291da111a6243818901b642248a48469009a2d12243c0f71ea228047938301009a1f72187c36d05ae017c9068c610bf6121c7b88a010dfa106c1d6830f06a9121eb64836d05ae017c906827325c200a4008818b090e3bec8c890cd085a036c1c4848fa7160aac67844878bf6483437e841b075a1d241aa918f1df210b4187441b8dfa17ec4cb44198d0219fc5d9436d98c217ec20c841b00d63ce41b686fd031644243a4899688374bcc69392e100520054008920d18c2)))) (q (q (ReplayFast.packedGroup 6 0x1c1b543f7800e247a1f9c007181d0b8e00382e2837f001c0df417d800e05f2090c00702410fc60038c3287db001c5364197800e065a1f4c0070a550f9e0038c488217001c08543e1800e306a1ebc0070f090f3e0038918879b001c4ba410d800e04321e5c0070e8d0f260038b9c8357001c0d543c5800e2ce213bc00704ed0f0e00388068777001c1f0405b800e016a1c8c0070c2d0e2600385fe86f3001c2d04377800e167a1b6c0070b390d9e003859a86b3001c2c04353800e15aa1a2c0072a110c3e003840a8607001c1f94301800e0dda17fc00706890bde00382fe83df001c0f74103800e040a0f6c00703d907a600381e885d7001c3cf871709e50b96250817a85a75104260855485930b2416992090f4a1a0c9098adb15aa0b9423a8ad708021454298919685cb187c00f42d3ad7e024a166d2e100223302164c1cf0f4a484c90482b3856612f436542b38d96124c5dd42a1800e0ac430b428586260102140ca7f16362a220a4c5570922270c24a8b0881734c5c1a88149017254ec37d815881730a1405c84c30502001c04f93170b0a052438083510daa176430f82a12a72240c41b8895030e168432191fc8543001c48d840a850b02e426183510daa2d2c14041498172130c36a809f0bb2246c4ad828081734a9409b835101720d4c50183bd1236253a05cc1370b0a4c5c1a8809f076a0ecc3ce858f03fe05240ef805501721dd414296a88173001c3ce86d50bb214ec1ca82b30e9602e433485ff16cd0526003879d14da05245b24285800e2d346074281813e568212cd69707dd09561808303008109060038cca847f1dcc38e4237802608da11dc00703fe12c211bc02115a5006609b80188303158c0c04233807e4c9a117c0330e3d087e00384f2816f02dc35d87170e26134210cc44d0419085e04f8fa700a22f6a109c05106a902fe18d8731017d083e14b91f083cf2be411941e191960784213841f1d85078689f842d1d89076607e8b47154505ee332944b18dd04f6a06813d004d045e7e38e790582067c7bd8117084210b42158fc91f9a3f2c3078bcb0bf6051c00785310c41051e00385fb1796183c62e8615281a1af498491df0c561a04282935f192e168208cc00f1545045e0198fcf0bde234442787cb0fae045c78080db119e002462b41179f9e17bc468884f0f9600c40cf8f7b0066212445d81170b9e3e4208bcfcf045e0a6c7cd8e4901f319d462e40f7809a5762072c27f1c91029e12e82ea800f039400380a68163027c25940a7980602c4053808d05ee08ea053c255046e03dc053811681ef4bcc15440b198060a9c04682f719061bfc05680f6814f029c28486fe800f046407c80b1000e095415680a7199e37a46d04119800e03946e140f98162001c12980e504aa0f2c0ec81e1079e0f2437f8033011a06e415087eb055a2c5c58c837f1b8502c660180e505ee02c2003c25301ca001c17b80f8800f094c072800703b2078408c82a30dfe00cc04681b90fd609541e583cf07920ab408e8b19162e47cc1bf87f90d7233aa08cc0a704a6039412a83cd079e0ab408c808d1906051c6578d8d1ada0c8c17d8b48828f095415683cb079e051c6558d6906020d620a3c255079a0f3c1e483d31bd22d5c1918ca68233039407cc2a71805039612a823701ca03e40538117813e003c65940f7814e352c07b8d4e81f3027c1e783c915460f3c1e580f90dfe023415294b1000e00dc019867529d24c5468a40f98dfe023404f80f908ae0f2c1e483b507960f244de40f9879e0f2439487830ee21a0c1e5844b12ce0eca07bc255079a0f3c1e48323157a31044da40e5a5e60bdc3bc83cb0ee20f3c1e480e501ee156c3a58b6f076903de01982f7013e0f3c1e481170cea03e44e682a504a603dc6478c63278a31aa07cc0e529be0bdc07c411781ca0bdc04f94df079e0f244f180f981ee31b46318307192503de00380e500660bdc1e583cf07920a1407b81b507660edc15287272962067c68a8cfb1a5a01cc45f87d5119e307207bc77907961e0c3b8877f079e0f2447e874b1a1e05fc1da852d054a52c471040e5a9be001c0198255046e1dfc1e494e919c2039437e837281cb09541e683cf079233941918a93157a027c16189b4818b0474055d4a51021029e0f381d9079a0f24979949906a9024631a817680ef184462d406585020a9a02fc09f1365005e9708c61241a004400a802904e6005c0328edb1eb201dcb6490b70c46036c04887cd100a029c8c8805f21e62dc484683d706f20f148c5405f80ca029c8c88c611eb248341398edb00ee036c9708029002e5b2431180910fa64874931805e814f31840328f59241a09cc76d807701b64b8401480172d92188c04887d3243a017c00a84852aea43ca03bcc6100ca001c02f801725c2005490692f30bf6452405581c1018a0394053807721e503168c7914923221d44062873314a1039663082a7241902ae032914918c2001c02f801725c2005497985fb01ca108c87983011eb202ac76d40e580ca45246308f591db6005c97980c50155019663080651ce2005c906827325c200a400880e52d923a7c0388d41194a1f342e191f304b20aac9c58a3e81cb01946308017241a4bcc76880f71df6039408b8a2b01f21ebc08c8e5517b64f74a324119893248447d3411780be005c97080290022) (ReplayFast.packedGroup 6 0xcc4678c36898301ec27184d5196a5bd46f042d38ed20b4a25fc4570237046c6f844a98bf21a0417b841d843e189a08dc1cb186e046c358420597b2127c5e6409b813632d40e58205095210746f544a98d6216642ca84a9093e15bc5e744a98b2a164c2b98bdc840b21c4358809b0b32165425f8205037605c425444bf813616542c9886d17b912a624f8bce883b062c2cc85950b26298c53485bd14cd026e358807b09ca072c04d81cb0b32164c22b846d17a212b450380db186d026e04d8dcc848f16542c9818f0e6a15a204dc09b10b2200c1238df08137026c61b424780f6536c9a18cf2839731dc20e85970b26072c28e888f10965554632824725e6317a0e5c1cb0839124634780ff097d1076644807b048e138c62f4247992231dc01d807b0b2e164c46c8845109621ec44796f5190a1354644851d18ee072e2168c14828f16542c9803b0bde5a4a053c5970b26109c530809b8b32165cb774089adfa374a03dc147011213cc0188491013e072c65d8527014e17cc04d844d07fa213c401822b00f6396c0c88e2280f7029c2f983fd1096227442291f50b2a164c20e85651c4a368c399807b1b8a359414e82468397051c04484f30062124404f809b014e16542c9850b0a56072c26091f510f65c0c22684a92456389472d884f109601ec401889d1aca159c0bf8b35153a345a295c08909e600c405385f30f2d149e0538d11083a345a285c0a7199a10746684089828e026c044850b014d13ce0a3809b0112029c279850b98ee37c46f588770a0f11346e944f38a0e051c04d850b1cb6149c6668cbb1a2200f42794527828e396c04d803b09e70644279450b814e142c01d85268a17142c2834527883a3152285cc55014e107401e8c191976307a283c089182913ce2268e22883b17cc20e44cf889a3872260c421097a49343c044a9814e17cc1fe884b113a026c0c892371c82388c704805b1c9d124605385f301123244645841d913648da183c0310076306213ec5990b2e164c20f851d1116223c428884b0839072e2cb85932b7e10b4a8c4191aa665bf20a3c09b0112029c228844b192231dc63f96fd10c647d442988452456317cb8184db1909026e358809b014e18e42f680890c76051c326803d03220ff20a3c0890c76026c0538639028e1b349158191908a47d4b7e844f0c6d051e0448cbb0c75026e0538639011218ec35486b1246e22744258cd52456193465d86cc81130224053863901361aa439781910d61026e04480a70c72026c2f3814709a6175a0a3c5ed0d6200dc1fe884b111e165c2c9851d085a1aaa04dc6b1006e5c02044c0a7011217b404d80372e020ff40a3884b113a48dc0e58e17089639020e5c09b014e02242f68147039609f422584db197909f601b85ed07fa212c44e9237109e200c42291f3199a09f4922872b060e36fc6c1926910460d5c9688d6084fb4bcc68841cb814e022404d80370bda0ff4425889d246e223c4228851028e124471181cb04f9124608a8573092216c45ba44918b2a164c580427d8b2e164c7278c4f085a14720e5c05b0896382425e8c4e813709f405380891ba6124413e8dd30112023405385990b2e12a46f5872f246e227445e88e91aae072c4b0809b088213045f841cb83961104262c4c117d9072e04586450b2a165c2c9934517fa302497e81ca895309f425444919bc221fc248427d811216649148865100609f4a6d8cf284fb029c04485992452218c44e92371bd610d404685950b26227c2c585730afa30245388bf30e6212842518dab180a09f45108b4305324d74b2a44a98896374a24dc5990b2e42e213ec64b011e288a044cdf1014e17cc01b80891ca6051c712827d1c1a126c62a8e43085a5bda13ec0a70b2e164c20f951904f9126e2cc85950c1e11b462a8413085a10562608bce8113029c2f9849b1c1a12a4721805b028e389202dc50308da10545f680890b6a016a254c0a72e06214c42587208937029c390884510a212f462a4491889637aa08dc44b0056374c2cc811a883b55cc20342899096062c45c41918b2a164cb488720828f12a4b0940a79cc631642f284f3028e389c6fb80a70322325406d80f7098906460a384911c4d051e6fb80a72dfa47d442294c918b1029e6fb84f30936347462c85fb043617942cc85ef006210b472b8bcb028e003c01980a71c4e18ccb7e91f5116e046c64a84511cbe19549aa8dc8823700cc08d40a78c1e188437a87010a0e06442cc859308da22bc1eb8413051200442f485030a4e10743518b3b014e133a284d6fd23de0912279ce1109e637dc2108c5889e713cc62c4505806e0fe2279c5990b2e013c2038851108a53246fb44c596aa351a24dcdf709360b5464a44bd8b32165c0278421080d126e2f284bd0ff247d4b7e849a897b316401785f1096300cc11444a9a3ea2114901449b889a389a24ac85f2df9124622685e4818708bc061848f01b61244814902b2c9640ca248d5cb224244642f88a4a891f3accae58e84890f580482941b9972e06e2242c1ff013e176497b896488ef52dc152416383e6058a211c91b23fa1ca2182c9fb08460104182806a88470c1c4b84007800e108a06bc00701ad1066003841888d7001c35a4469800e2caa13cc00704f1117e0038b50883b001c339441b800e14da205c00714310446003811086d7)) (q (ReplayFast.packedGroup 6 0x175c307807b0bf2015c31086750066142426740a78d02073c2ec80010c1e01ec2fc80570b3216542c9844d095648542a88bf28137000403d80058c1e3002000c07b0002015c2ef8dcd1c1a030467b952f000a36c465c80a70135030600080091c0a01ec06084d51c01030600080091c0a373403d8cd5108a21ecb7a84e31971029e39a814681133794004c07b00121bf4044860f26d5002600481151e6102260008c3b00020024044803b0b2e164c216851d111e212c1fd85ef1c1902260008dcd0c1e01ec2fc8009022a144c0608158801708244444009801232d4004807b09ba002c3588de10112218c4298491023635ca005c05708a21ac2004c07b00121374005409b88a23822005cc19085a002c00485990b2a10540008cb90d9a11b465e8cd1092a5322005c6cd0b32165c2c98204801300246628307183210b4005408f8bf22ca2004c08f001210b4355803d00ae113461f819118a9002604785970b260022005c5970b26002a047c5970b2600146838c1f006210b4005c51d0b2a165c445888f10f6212c25b85c507f50026a8c9554800b32ec02b4001800a00046f280a7186d000602b800b089a0014000885510c2002420f8e532dfa3872004c851108a002442a88610b32165462385c3086d002671285ef07e9000602b800b089a00142cc85950b2e12f4625841f080e101400480010b820fec42291f5087230fa005c0050d62175c31c85ef04f9001603d84d50016001402b807b2b7a390c69c849b10aa2184b7e844d1c2d022602b844d011237c202dc4d500f5002e03d800509aa179a002c00b000a01ec6f2805b09c632d202dc00b000a3794b7a887d0f6e126c69795bd00f500362288056801700142cb8593001621f4446851d084e30da005c00500ae16642ca8597097212dc006800b0b961724206885510c210fc28386b0800b16642ca8597011e107c04d84b9096e001402d409b8b32165c43e88530f6e212c20284070b8255ca047c08f108a214443d84bd2dea026a047c5950b2e023c25c84b7000a17141fe409b989612f460c84e300f5023e43e87b7093612f403d8c4b2b7a309202dc00b0b8a52fc2034057811e03e4225805700b6026c108805701f212ac256849f00b6566c2cc8597048d026e07c8057095612b424f805b2b3616642ca8bb917ea0b3c509405b8396026c2ca8593043607340f7818b0ace226444e887b10965bd4964808f01f2383402d8e4283df015c07c808f03de32e4236852108e907360e5809b03de01ec11a8cd12592073442242358396026c01b85990b2a165c2c9818b0ace2264450889d10a21f8c42592030b8255dc206421b83de333404d81cb00f6135472096f510a6212c9648e5a839b214424d95bd193d023e22b857d00af16542c9821b17ba0734538859917e607bc07c809b0396015c236808f031632e42108c1880af015c11a408f81f216542c9859904362fcc236809b089616542c9859717fa382420f85251c9d015e2ca8593039a086c53881cb0312062c03d86a50ebe1d6c44f805718124d0446240578b2a164c0e6821b14e216645f980f90396026c01b80570eca1d6c25184a114423014047867d058e2d0ca74819116da33f46da829926b9086e2b9821a846b07bc0e5809b006e32f40c88cd0843708d40e78675039a07bc07c809b039616642ca85970b2612845378a15011e086c13c92c9105e21142e5887b096e33140c58e4084f308d407c84a1098908d604f8234843707bc10d81ca846b03e422b84410965086e668818b1cb507362c580f904f2128c2ec81ef00f62fdc22b846d046a110c0e6821b0a1d07362ca80f904f2128c2c9844114421284602823508e207bc0e0837b02fe072c04d803700f61a9402b87650ec61d7c0e6875b0a260f140b78bab0a46301c37388d311b620ac463836114b20b1c4ca863510d509e613c85950b2616645f981ef01f2112c43642798b2a164c2cc8bf30af6115a0f7c1ef29c601ea10dc5f9121d07be0f780f900f61374271821b04f20a2423694a8851303e40f7807b09ba138c10d8279016214449ad421184221dac1694279846a566c07c85990b2e127c256824797de28441678bb6846b16542cb859317da11045fe421b81f208d410d824708822fb2123c4ab01f108d607c84ab039e176403d84e309ba07bc07c85990b2a164c2508bf3098e17e436b860f04f1086e2cc85950b2e164c5fe84a517d507be22580f8823701eca9d91d30b3216542cb859309ba138ca3d922517fa127c5f540f980f603e436684e508b103e60e5809b006e16542c9863901f21aa414488d881f301ec07c84d90bcd03e60e5809b2dea214c42592c90c71026e08d809b039613cc25f80f9113a214c6f586b10b32164c6f882471b5630dc06d850b19e607bc0e784a1095628520f7c07b0d6207bc2608dcc83df086c2fc88af0c1e11b420980110c421b4c11a86f905320f5c40e81ee8a1737c4a6d87f9100221443e4850a89e7046c22b861100f617e43588b55124a189c60084a109561bcc61e8bec8983109c2608de481f301ec2fc86b10f8e1ffc42b8863117a584c6e984f31aae142c3088b5525e237343498df100f617e435880f9124a294c25440f9806616642cb8047081a171c2e094db0ca203e4679450b8d6234bc24d8dcd115e011c61b802b01b6018a279c0710fa6) (q (ReplayFast.packedGroup 6 0x54347de40739cee01cc04e805b1ef20a642fd8c5d1f325a5c7c7818d1f75046e123898480e73edc14b85ef017200e47df844b1f7a01cc3198e7701b6233c59887d7085a23047e084df041e010207bccc9117d02e67dc8fc30bde03dc22b8eff006639dc06d80b9025a576205cce77017217ec7dc80391f7e10842168fbb1f82183c5aa846d001e11d4291862081ef02746308f78807300e47dc40dd813e176201cc0391f8502e604e8f78807319ec73b8fc300723e6405c8eff0bc24a2c7bc40399cee00cc01880391f8502e673b80dd085600dc05c8fbb1f8614e407b845b2bf23e3a05ccfc31cee013c06e81c2813b00cca748fb880b7016c952862900a2016e04f891b08c24e14ad0804500b61e8c04e96d30172002425486110e325b2a05cc05b0f460034103858900b5027602d87a32b424e14230891b001a187c30e890900ae09dc17b89ff04ce027202dd5a1270a118448d805b0172033e3d2861f0c3a09044ec823f0c86088202dc03300b604c408d8045090656840198a8d151e069406787ea834b00cc54781a504d22a120d2c1370066149440d9225150e12d42c1944d0fd504c60d2811b035600cc5638a8d151e2a1409881eb0fd609a68d18a89110a29e20f5c0450906568401981810f322a2441e84a5110e09a42808a82834b00cc563811b008a120cad081a50fd6033c54741ab806629ea0d2c12903fe0d540f5411b806629fa067c18109562a22022d3852b42046c52d87ab06c22cb41af8461123600cc31389d70bf6512c5d6929708fa326c02e81a5089e1494912823109b6011406741a5ab42296c3d5811b00664e144eb80d526ba4a5ca25835f06c2189c2fc81ab034a18621b0c0330c36275a1afd5a12d7e4e1208dd5a1270a5afcad08a5b0f5600cc08d835f068214941b0411b92364e141af804906825684230803314b61e8c3d58a7f151e2a240c087eb078e14cc08d436194fe26bc5468a89150a07e4674435fab42296c3d587a3270a5afc01981350a2629fc5468a8f151216bc4588841012a29e21a7c077003a0bca18bc6f307ae002212cc5fb04b1050618b81cb02810c5e74295b31ce50c1e15b82991aa90816102842b18150c0e2ae8ad885a746e439891ba8003500c000428992120de2143c09f0bb20d7c3078a2c850b4b0c4e142818066290213cd33f0bf21e7c4be426f813e05220e4d5d7073e249c5ae8a7303923202123d2a500a218a211ac753096502163628084844f317499082a4844b08943d281cf0bb219fc11a822724ea003c12086f707ca0da2113c61d04821dcc11380b913f908d611281cf00a24e12112c7a5039e176405a861d0cfe08d400483e90de61e94112830318c209ba11ac2350cfe029405a844d08a2318412382790daa1bdc13ed2dd001d09e63d281cf0bb2187c30e8b1f03da256c9ec826f854601441db424798c21e940e785d90c3e187458f824712b61c1c13782a313b20d3c1db426f839e17643d281ed04c2240c34e84e6848f187c0e785d91222098436842358cfe1c144bf8378830f092c0c383b8844f1e940e785d90cce47f44ad836884371e94007821b00ba1dcc1e74221850e09ba10dc61f0f4a003c383820d872224aa00fc01f2c89033e0e785d90942033a0c8c093041a145428d8191143e0b0c5b54219804255fa106c20d0a322892106c191143a0b0c5b44205a30e45e42128edc83df02bc02240e381c630d20e6c33503d9072e18882848383417482884211d2101f64c8807c8357128422c418b89562cb20a3c2f90c06089a09dc5f307f9049ead08aa304ba0a8a073c0e7024e28bc1c18ac8824f0e2c4234021824e00843a48676824f17e40938089066a0cb42454127923600841d3953b149d008604f86bf04421a5c39f87450e9204ec22b8021024e11640c58837028d062e3a4813b08ae1d1401082210e7e02241968697024e062c22c800f028d008609d874908b2115c34b91d3255e0bc452383a706c60e8c010846f011206ac23884a1084506ae22b802108de11242ed81aa83232efc5d78bc0827704ec1b181910e8a1cfc34b82210d7e20dc10f82190d050646006813b074e16b434b82f107461d1439f8191066a2d7a0c8c3a707460d8c18b418b8e8a1cfc1108395066a0f5c2d34147a85212ca09dc00d0d2e0bcc0a3844d0b5a0a743a2873f02761afc10f820c8277003434b82f3028e11342d6829d05de04ec00e87e90e8a1cfc11085f9043e2b2c2f480890e2a19b41c4820b0965051e34b82f30e92114c3a29409004227ac3a2873f0d7e1aec1b341278cda110c50240f9839e176441b400d801a245c04f83af123656843d186830952163448b809f0f462c1400686bf075e4e1409485d90e7e20940e0861101f1046e0a2812681f34dcc9d981e5024e1272000c0010fe1030600087ee814f0004459409b80021fd2044c7450e7e07b203dc1c711d5016e9f38a79017229fc1a18a7a801b04a4019800d122e027c1d795a10f720dec2ec91a300b624242c6963680b756843d18a5b09062a249f382810ab603bc9564057921214ea006c3af122e29fa004c5f906a617a2000c07b0bf20004307800901121bec358862100b6003405340098012026c729807b0bf2000430780570c4a01ec37c80090136175c33a81cf0cfe176425483531206190401985091c39015e00080090136) (ReplayFast.packedGroup 6 0x174436e43358a2628da088c70502210cce01d88f885070a0c28f42fd8bf211a2029c03300a50bee33389d8848313d44bd41d1813e01f20e0c2fd062a3dda098c04100d60bec182409da81a003a030c061161657c419a813100c301840198a8c80c302740e08b13147609045688061161e0ccc6f68ab880c3018404e8a3b04822b440e08b1304e625144a086750f5a07449b2406183822c4c1208ad1013a28ec1c38adf00c20cd2120c24106960cd40e7875886970904552809f138e0b1c0288b0e84830704589809d14764f3c56f8335072601820e0c34b151a09040e08b0e86970d2c9e88ade86970cccb558241813a28ec0288adf04822b441bf80608483016c38c83a7110107460e789c7090612349098af48383027c0e8409d80b6027419a81398756118a04ec0b509322b7c0e789c7001a250c639858b00c202749e58380826325a4585406182720f440e789c718e600cc4b48b0b0f3619d4576849328c64ab445488a50682216c43381c10262149457e8a5719362bd4200936108ce466421880612a1907064b48b0b0272073c4e3879b15da518c45288671152216c24992ad06820f4463980330cea128457a82410a4a2bf452b840108ce4d84218806129d22f5ca8685fb038104e61e881cf138e31cc4b48b0b0a262bb4b0e849306b2128409c8b1b04830d0400c413982725b1c120896b06950d665858b2d00325814120834106962c6a19acb0f15be0b3c199c09f138d0cbe1aa820b19410c3e1da800d07650afe2fa85f123790ae684a90c11e3e46aa14bc67f09510a4e31f864306010a3619782af03d109fe492883084cf027c72a425186021994ad740c3818600aa127c77314060fcc19d422d80b6097404941ab854a016a0c4c1ab0a9100d60c4803d006a3d520c4c22d2095060e45d828081ef3acc007861100b609cc07b8e691d7e062414e829b07ba3ac4742824f030618449b582a10125093e759803d0cea3b0439892530525062674c805b01ee39a431a8eb30bde09cc00786110cea392445f884d049e060c760922b19aa062401c424f84e619d40bb9555189a062665d8e84830730049b5802b044a2dfa07bc67501ee3a641398eb3006e1b6475f40f79d66003c33a81830bf60a647588ebf031219fc5eb83911d8203dc3ef41898306073c04692cd031226920c1c08d055209cc007808d049e01440c1424f9d7e3acc01b86752a1a3ada0c1c2470c22073c045864504a24b745548fa7030617e412742518c8a022c0e785d90cce09741db92310f3e1284225800909ed062614c8eb103124bcc01c424d87d21c1a125ca172c09011627a812b11ca048c022422f8bba175412684cc82cb0594a18410ba836042a10dc24b0e220d520c7c00f2d2d00860108972823b17ec9ab40ab826e2e82048d6810522297a015cebb223e04740488c5d210e013489c8c27023a00ac0c7829b0155063e08e802b0f7a4a1a055ca35227242ac048811d18ba346c88f85ef006200cc05588188123047488f8031006600ac33a821b251644e404890aa805700ac08ec21b045d00ae0199139026a3d1c5ff82672252447c08e90ab0532444c307802b0f7a09fca7c80972262063c978913704a2112c22d91330cf6154a13fc02b0fae213c10d83f884d30944978411d8056147ca5a86750f9a47cc62e811d210d099e0278bff223e1084aec421b9d761ef488f842b0842099c89991290cfe086c5eb42678f7a1084b4b912881872cfc49b80c2849f2f0c74242478c2231420cdc19b034e07a2108c56d04210816102919a848307fc09482be847f04e429293d68467106c391836c84432fdc973420f8552016a103c3790c4d07ae14e805a838709fc5da41ab8626331a0d2d1610e5e457a0cbc7050171049692a871706c9011623587a6808702d41524019839e049434087ad008a006409287ad008602e4348404384e604943cf87ad0cce00645c88159257e48449ca845f03fe0edc9798239051a0ae200cc667288a073c2ec8019024a1dac9ce879f0f5a2e440ac93950086041c1198b40831b2e4415d415b819a23946154131824a1e7c3d686810172199c09a8b9102b248449af93950c2231440ad81ff026231a409a8b91272a4c9a098c13519760a7411c8ecd2082459c8ae85e12289049609280b918d1049605c812d172248443088c5102b607fc105935f245a199c09a939500a2049409882a9031a112c44f83b6831b04d49168125017204b40288b9126be199c9ca92110c2231440ad820b03fe04c4154836508e60eda098c253026a120c14e8987219e2d8a096c5f917ad0496333830f024a04d45c88159272a5302092c00f026a199c199833503da049412e8a03054504961f981588173199c0e785d90f4a187430f96bf044a049450d80b90daa14ec4ad8b4b0c864d7c93a8cc3123a0a9409a4125a54a016c0e785d90cce0c0437b895b079a5afc11287a5024a36ec3218903076e0aa497983c8824b199c18096bf044a073c2ec812d288a0494098864326be077c0eb80cd114d04c60e785d90cce1bf43d2890306b213aa096c667060218743d281cf0bb22764321890302520f22067c197049d02e630f861d0cce073c2ec89d907d252ec4838261019d02760ef869880e72d8472440399f723f0c05c80391f7e01cc2288efe80e700dc05c80391f7e01cc33a80330896))))) (q (q (q (ReplayFast.packedGroup 6 0x9cc0548b1100022c2404f893f12760604551810f26ca2b3a087c34100b624f4080c53102024e54068815a820319ac3b6866f0b7103ee1cf84c28177000413740a980b6000458480a915ba02ec35d879d01f60dec1d88a3908e62c0c2af810081f7162405d86bb0ea102a605d805b075a02a205dc00d013e00040a4806116122bac28d8ab7138a1e44a3188a5105628e404d8add00b61624b318679042a1c241a68acf02ca2b1204dc38b25290006a1480012be22b72000c09f138a00045758b110ab60f448d18a390ac20d9ca0c837f00c2599c55b40018136468c51c94290002016a04dc09f2be22a8a000c2732be22b7458883930f1e0f0404f89c503e624ec0908b0302ce1c2c0878163032a064c3f2889127024f2421a8b3715e602ec04d80fb0001043e2be808d18ea127c5758af3021e2bec24f857d26922074a928456821f13c408741218afa08442de8afb15e62bac087ca570802506429780610a32467a080cab7013e50a4584810102922c6a080c34106920d0c0308ac50daa367a055c0110036090c482407d842602ac03e87750d5901f6958820b042601f44b681cf00b604041518137020a17e408781f711060cc4558831f1566053c0ee8fa6821f04dc0c5833e820301f4b6981cf0bb217ec0719309256211ea03ecc110426016c03e92e101c631849f880150f56087c4bb82f280fb5b4c02d8d0b054625a419680e7014201f413886810cfe2f1420d40ab8156038c02d82a901ce304499f82a301425b4ca5c81cf02021dcc196837503ba074c9f18fa68203038c02d82a900fa19fc15180a12da652e43408bc50156039c608933f083601440ee81cf1f4d02ae071805b055201f40738c11267e0a8c05096d32972342c226845126f601440a7835509a2210c36f80aa80fb0284071805b1a160a8c15496d329722cb403e80ab00a2053c1f7822c815704ac0e785d90c1e18ac028881f0296048c1b9836f024101f60738c11267e038c02d82a305520284b6994b90202183c0ea807d03ba0dbc0e785d900a202ac1aa822d05ce02d4059840302421b6c0a88429131901f60ea81cf00fa19944668fa68203039c608933f01c602840ea80e300b60aa405a805101ce038c02d82a305520284b6994b9039e05d207ac5e305d209c2071d2e10026004463080a100b6038c38282a7052609c41c0867f0cca56bc1f782a704e2014411640e3a5c2005463080a1130217ec97980e700b6073c2ec96d318224fc4360860d0c1e03d40b5835508f629dc153810f0202038c0bac40304f608b2071cfa7045a081413d831b135a038c73d416b814203d42fd89de81eb4fc430696d325c2004c63089810bf6016c34082a7083a09c41b8805106e50286073805b039e1764333819701421a04b6980f525c217ec9f88c61002a4c2420e860d054e3554119847a81eb0144069c0d3029e034c050816b00b60aa4151825d04a6120c07380f508a202cc0ba8c3909da044c0ee8b6282eb016c151825d032e3044b698667039e1764157837706aa511419881790e4a2ac207ad47900b5034e02d816b01420aa4346805b01420aa40cb816b025611444c182df06a902860508c9b0a4a028494b805b032e186c9f882a9245a4f3464d8bad01a64d74596816b0cce0124286844f016a098cb2c828c8143016c91693cd032e30440b582ab04e6073c2ec96c7014203d411b921104f2034419a8199236e41a47769093232e46d42f6802f211e464a07ad6c7165a199c02480a10a1e016c388819701ce18449f882a307de0abc07a801d002a0d040e785d9047627e207ac19700b618449f882a918f2086a050d6c701ea039c0cb8667009205ac388805b245a4f3430893f105460abc0ba82a9261256942898341039e176410d814f288a07740508b9508f105d630893f1261256942898341039e176400a801d06ee08ec0a7817503ba08e413d87b481eb016c91693cd032e3044388816b0cce039c0e7921101a2090413c82a9016623bc07a814f0472066408b903d036e0afc66c4279a5c231f45c64241816a0cda0b5c0e70bf2065c4cb40e7860e016c2578c1104f219fc24196d30f3e00341a081cf05520a8c120898708a2094c28986a50bf20a5c9f593090e121c64a5c8d5506e60b5c03080e702d6266446e88d3115a20ac643835d159909e60e785d904f22c82183c05b095e30443cf92e10bf64fc46308013002a03e420e93090c1a0a9c38c93d906da0c1c5e3424180b612bc60896d30f3e073c2ec82a90546261c05985f926d603e420e93090c1a0bf438c94b9048235541aa894b0226041c2744381839e176437b895a866f034406681df066d0c1639f841c83cf079c0088b728383111c2d341898a9206245924131860a04c418981c086ff027c2ad8513283250a4acd93a700c21eac28c83670ab64e9c3d591a32b36027c1b48561134a28bc1678a3886d3027c16e436786ce2b6458182cf13810d9e108922281371a242f683eb2486196c45b809b10f61b2425d40898df6300427c860d0c1602220d2c1a522c508fe28b945326020e5a0b8c171047d0d86204840a83ab06dc10b4155825207fc0aa8485015e07520d8c2a303620a921afc691005505961c18164850f1494143430d80220c32072c5f101c90a0e01b828286b300bc25842318bf64bfa011c0230461084629082108697) (ReplayFast.packedGroup 6 0x199cabe40838bf200e497986fd05b6268c0058355010609d414340838dfa17e44d1803925e60b6c963948b002a027c2ec958305d607049b4400b80724bcc9c686fd00160144375820901ae5a14b52933305161e340864073a2f6020c82540398df617e43148bd70df6022403e402b807201cc015808e8073030c01c80731cd23afc05f89210bf2183c31386250cfe083400740399d7e01cc01c40c380e6137c75f80398072115a047c45900e73acc019805b01664b84a748e84807339a4759844b00e6023c2fc8039038a033c490408f889a39a403980370bde3a6404780c51d29023e2fc821d0c22091c04785e90d2e03ec2fc877b12360a9419d8a64811f18442fc86410c7a0bdc103808f0462030a039c0370bf217bc33a868101ee003c33f835302fe1844019807325e23a6201ccebf0bf200e4340800f0cfe03ac5eb8611062d00e6019848f00663af47598505109e1f5c2fc8bd726864a9401c898501b223ca067c46d015102fe7598505109222ec42787d7108a47d401b844b1d6e48a422d803329f2091406c86752bc900ae07692cd1d7200ac33d8ebe8057033c7348eb300663b0401580392c723a1405f8ebe805700ac07b800f00b6091c0da836b0352067415382af07e100ae7598a0b0852138401540bf9d660a0c74c8039019e3b0405f96c91d61033e75984df0b1600ac07b8429141503263088627016f5a841d68075015a4b741a88629026a024a056c0c9016e01d4b5083ad0bf6245c139935d054a033c077812501e202b44c24125815a12ca077c07504e6245cb5083ad016e03242fd82a5019e18a43ce961f066241f48fe83cb13a9033e121833115f20d041bd85fb043a1e7c09a866703da56e41e587170e4e2394a1480ef0f6a068404c828f058a0efa064c075016e0cc4b50829d05620f2c092807506a218a205bd6a100ea0eb41aa91df09f61bdc38280c905620f2c05b40c980ea5b1400e80112d420eb41aa879d104e1e9a03ac0c900ea17ec0a440c980ea1e7c12396a10192175414e80cf0cfe2954228925525fa093c0ad833a819f4fe4596834f271501d6b5086290f3a032430889170282565c97e96370e0e1c5c03a96c5019e00740a681be80eb18a4123824f00ea056e93484ec82835a84314879d0e82056c04f814082b7477c30a853a8283056cb50862902820eb411a80f11309056e3148247041647ea064c3a702b6252459980c882b70e9c3a885fb182603c20a0c5d50f3a4e2c96e8339003a0bcc38c83a70e9903c609a86290f3a03c4a0691df00ba18541e78719193a18a2078c13518ba056c0a0801d026a0fbc31486f52c3e03f462e83a701e20bcc03b8163015a49ca0b1c3ad026a39520a0c13518ba03f41f7961f2716056c1d380f128960eb40b18141044d03c6102858701e20c4c18e95390071058e31486f5174a0de41e5871708b256e4770415b826a0fbcb0f82050b0e09ec18c82a90cf205060568e54827f1e7c2fc8305039e176448482f6826b04d40e785d90f3e1a0c33086630b4e04d43cf89cb0d0504d609a813f0282003c073c79f01ce11cc02b867f00b6084c09b815b054a16241b240e780ae5b4c33f81cf0bb21e7c17e817d0012003c02d80e705d60a9c4b0845682b75b4c97093f1002a0d2a0a0c13f026a042e255810b02fa039c007410b8942114402b867f039e1e7c4c3874b25fa06cc15b800f00b60eb41b981f102a2042a09fc05b00ae4c242fd813f054a04d43088c010f3e12842398808827f04d43088c0102da015c98485fb0a2619fc24181cf0bb21e7c22884ab0942113405980a5130e495497e95f906f60a741d68a55104204fc1a0814f2b4a169209fc8eb1272093c4a8413580ae073c2ec867f0282056c09a93090bf2016c0e785d90f3e114425080b3014a11cc97e95f90dda134209ac05b026a015c09f82970e7e01f209fc15b0a9619fc0ad829d056e05b402b813504262bbc0e785d902821e7c228847309a104d6007805702b631a400c867f0f3e19d439386110c564e2c96e936b026a57fc490878b027e09cc2289255130e274c127812082b7015cb69815b003231a40b1938b026a006c4974163801e056e02b96d3039e17643cf807d02b6483497085fb075a0054984841d03e211ea0adc12d00b605261528589024904b602b82970e7e01f409680578cfe073c2ec879f00ae0a2405c83cd04f905062ee85e30baa09dc6084123934a270c2b189c882430d040a081cb090e0c547bf84211ef9043e1058529111103ee00486f926d503263b0809281774d6446840a98c1e09a203cc47f089a1202000c001161201e403080fb019202a45888001161202ec03c80610412043c1a08ab70d4e1a6c56783db073e016a087c001161202a458880bb00f201848108ab681930004584807900c2032407dc51b15d5032605d80a916222b740008b090ac601e403090bb156d02ee02d8a3900f201840548b1100022c2409c8add156e1a9c1a488852a262bec1258b0280f302a458880011612016c03c8add017628e42c580c9016a080c1d583a123a2472c5818ab707be2b3c1b0855d158a0e1487240bb80f22b7402d80a91622000458480bb156e1f9c07d8ace80f3027c000814900b6000458480a91622043c51c80b5156e0e3403c8b1b0aba1564581407980b602d42c583410a6201e2087c3d100b6)) (q (ReplayFast.packedGroup 6 0x17e40e785d903560aa4010869704320f9c4814021965a0082026ce6d1eaa013478c921f1eaa013478c85f706b1013602680d725c2004c9068217252e204c561404d809a013c9798f0500163d9c9708015241a0c6c1848f4d1e6a4994176839f06aa1c14275404d809e39b406b8f25009a002c7b392e100524bcc7828f550642036418d8f4d2d923cac156823d10161f2442680692b7e10847b18bcb1eb5036602792f30dd6483404f8e55018a085a06bcf55009e4bcc782800b1ece4b8400881e72d8a3cd41908332809f013c7b380d925e63c147aa8e6d01ae3d840ac80e708763d6a027d2f3009d03669798f051e4a03647b38e6d1eaa00e47b1803b009a10b448a87cb109e0fec2f78f6481b303642fd848a81b33c947368f551e864bcc78280d91e6a035c9328f6081cf17cc21095db2ad9036618a89e681af3d0c9798f05062a3d542f98545266a1b8c08e9490819f0b9431440c382520882049c42d011f027c08d80510236016c04980c3011e03160cb8c1100fa4fc42fd829904d5023e08d80930186033c062808f02a2053c333805b0bb2065c1aa944501a607bc485828d0085034e02d921103be25ba062c05b27f2015c062810b01cd023e06180cf029e046c04986670556016c33a8033032e00e4b698355155e01f45fc83b72b720a741ab935d24ea4c2419485eb011e026414783bf0342112431a82570ece47cc5f487f906b1033e08d80930172033c08d807d0185033e049811b0172030c067936f2899033e049811b0172030c333805b0bb20d54a2280cf027e032411b8a372421033e08d80930cce02e40618355288a016c2ec8bf9076e56e451b93948187046c00780c30a62030c29280c300b6024c062851315c9031698480390159030e0498019023502fe16c834306fa20b45e940238a4a008a05bc365054901c601c906e80cf120c5214047ac3e096201acc2d157500be57882d2803f2fe41de4007825213f2002c0351dae001c155860f00b600cc40e8a5704ba001400f85eb0baa17e42fd9187209600bc1ac87f9100a019c31486e30da601c4afc84172116011c11e8321067a0ea48764071806a183c0038005003e17ec0338629230a17e48c3805b14ae027c5d6929701aa11f40a1825b015a0b7439787312306450422783e117f1019e01a8ed70c1e001c002801f0bd617ec82583590ff203cc2fc918700b6207412f809f0bb228cc00c805d23be01c44728fd4803f189405c8626800b001c02d8035103a097c52b80050a0645fc00f8bad252e10441908067209617ec62e96bf26ad019e8c38ed70066088c01785f504521fe4079806700e623847ea40738256071a033d1870d1243b452680ff05c1007e01a800714ae140c8bf805b103a097412f860f006657e4b6384172116189407e961f003a0c348c285fb05ea446c82590ed0646051a003c035013e007c1a0800700c718ac08c4007803e0d04003904b006a027c02d806306260c4418582f9230e3f548a08def21d9018e315800f17b5007e88d80072096002c0ae80351dae0d6440087c90c56422c02683ff013e00cc5838a7d003e4604218870510ba01844558c872c3e01440a7828512da043c23a401f806a18ac845800720963b5c005815d00662c1c307809f0a2609240288ab3289e0a1428d80610c3e0c041a2801e800f016c76b80632236001c10b4063806a17ec1a0862b031d014e5f18ae6806b00d404f80531546016c4cd93d116ba4ccc5398bdb0d4e461a029c035013e2cb4029918100a250ac55982850126064428a89530591014e02880531dae002c8c38035013e016c0a78fd51f4e001c18e904a80a700d402983ef00a2024a029c00f006a4e2c00d8b2d00ee3b5c88d8675230a016c0198039230e014c2e985fb20962aa4017831304561ff445d807280a7003c01a938b00360044596807725ba3b5ca27867500a603e41bc8bd680a7461401a803301ea42d497086351262412a01aced7006a018c04f805b18c23d5406d89b3000f001c8c392f31faa31847aa918506120c6c876914103ce0a6402990b480c700d404f8c611eaa3b5c06d911b13664bcc7ea8315230e013e01c8158806b019c88d8035230a00cc8b8904b1dae013c01785f10452251c40087fd07de1f2445d803900c6461cb2d80b70cea0b3c31486e3035902de01980738ff62cbc0394067a09645c48c285f11dae00bc027835910021f240338fd5029e0fbc034407186420ca43be90ec80cf3b5c8c29171209617c41ac800b230e0c7440087c9009e00bc1a0806907de0e6cb0f8051245a1eac069837b182d00d6825944b00b63d5401a807108b2115415282a90c8e0dec8c282ab29b620043fe87c9102a0d048b8809f1dae013c06d8067071e270c95682d080e301c488d8f55013e3b5c1f780db0072596c4d940719eaa027c4dd80db1dad014e845863500e2094c04f80db00a60ab48b8881d1361023e12e8b588113590c30887f7016e0bfa035ca5d04aa01aa032c065054501ae035831b1f51020e0e7812d052e4bcc2ec8693054a190c48184188043002c01c800f003201da005c6fd0c521bf4005802100f9002e02886fd06aa04dc2fc8104800f1bf401c92f300160cbc4d18083000e4af43a480e2800f268c2fc86fd00160d5409b948b002a020c003803925e64e34008920d013e17642f1822f00fa) (q (ReplayFast.packedGroup 6 0xa42038c09f087901be06e85b280db0374486406981ba2392032c09f137d014e04f89b0809f027c4da404d813e2692023c09f1371010604f89b6807b03742f4403b813e272201bc09f1355004604f89c080073b0c001803329d23a1a001c00325c24bcc00880151d86045c01b867f094212ac96f808f01c6078463480390dea3b4c1fb8dc71d4500de9798117013e18a4261803700721c147698eb1062a395201bc5fb0c4a183c0f0808e8007023c01d8003006e3a1c01e85fb0002003c59688df00ed00f66308069008d00ee764867b1da1000e01b8e8725e63b24761800300723b34214808e80073b0c499803b007a113c76189331da6045c7688ec9245600f421a884f0fae00ec2ad80371d0e17ec61882c11cd60384019867b2aa235fc04b94f11d3601bc03681850c5a18c402680c1112e23240018ecb0d42150c4a680410cda183cb5c404d9da23b4c08b8ec91d8648ac42488bb007624cc422803d006619ec329872d29e218c4317862d1cd603846bf806f086a21ec2ad80371d0e17ec618812f00823b2c3d8922109fe150444980a680831a84089894d09a62e2c689403d9da23b24761880d1d8d00ee7618ed11d923b3c01b8e871266236442488bb08b200cc33d82810db23b4c3dd8e9a806f3b24761803d1da200ec758800b1da600dc767813b0306212201bc0371d863b24768844f1d8e00f4406403b9d863b2401d8ed300723b342148be4807728f476140378446083a01ac1cf00a20a12018c34900c100be09a808e805b5b4c067844880530894014402b826e0c9a014cb4b01060562010c4ab0009005e03f80870549001602d8273000a53a400b802d20d9005e002802b0052016c13981cf0cea005c005802100720f7400c8063005e41ac1ec844f099600d2017c05b005200842fc829b00c9005e002802f00b609cc33a8031002e1cc463380372d1a318402640178052016c1398675207a045c00b829b00761b64858403180b609cc33a906f0082005c14d803b0db2430a017c02900b600bc00b82a8805f013c018803900b6001465d802b04e600bc46088030e6e1384835402f8052016c1398675048a194c017844f02bd013e018802b09c246e2018c0051976016c139803120da10bcae54031800a17bc018844f1976016c1398675006a091445f88c1109a200c39b800501763a3201ac05b04e641848d4898b1dcd00c60028cbb0056016c139906b2366262c777402b800a00ac2ad802900b609cc33a8031006a002c01794e901664b84b468c6720d900d6015855b0052013c017875118c200d2027c02900b60f74018802b0ab6073c35280390bf2513cb7880190e9e0a1405a9681024613a434a860501f20bdc6398517010900c6015855b0052016c1398cbb00620f740278039289e0a8c22996f100321d3ca5880b509ba11144b1947b07a6269a027c031005632ec2ad8029005e1d4401ac029006900c60158cbb0ab600a402d82730cea002c01794e920da3a340188c66805b3184015c05b002e0aa4014c05b04e619d4045802b005a0084014906d20d63a348378a6b0ff622fc426813b000900a6014802d805a067c002402d800a016c14e802b011609cc33a906d20d640242f786351c9222fc426906d0bde19d4746803111a215fc03893588057001402d804f053a00b42fb802b06b21fe43fe91f31176113c2fb805b04e619d4ae580a915161a1c15c402b80a600ac73d84e11dd9014e027802d0cea014c7788005089e047c773405380b600b4139898b0009013e014802d8056022c02d81cf1f0600b402780210356115402994b106c63e9c0c4814f26b2023a016c08b000a41b402d829d089e00b4804408b80b60a7c00b402d8c6a016c139867508aa0a7c74690610062031a015c11500b609cc33a808b053e0a74016844f000a00ac83690612012401c063c76702ee0aac063862b0b0d00ae002805b04e619d4b1c80cb1de23bcc74e800b00560c440e140cb800a17dc02d82730cea0d64ae587fd117602a48de8039085d022e00b808b20da00a601480048117005c8e380050042005c027804d022a016c13981cf0cea00a422a882f0db218b48048be301162aa47d68fa6805f00bc0d240a9a486039485f4029819602a4014804d05aa58e47f440cb8042013416a91bc8053013c026802900423bcc0658205085a18ac65891b681971ddc8de4029802e00a40548c990d4a035c06c8c11002e0c64065842d01b6053c4d040db820e005c5e4805a8197005c0658ec92a720d8c0d540d781ae036605495ca81af013c007862b0d4a005c02686491516596c14a8c988153005c8f4404f802e5afc388804f00b64fe415482a5001e11641578bf9048e0f82027d3fb0682199c38881cf009a016c047922d041e06ac918878706f6094c12e804f15b6270c5868acd03f2238c41c882b02d22b04580404f86f601841a081cf0a3657744cc80db01be33a4219821315ae0ffc4214029ad7e00a496e804f001d00a6014804f8e0a187c3d292130356115404780a907dd00a636a861f001e00a49c5801b003a0fdc0d580f501f1005e0278017059900a60078bd706724b7200bc675002e4b849068011005209cca27808f00d25b2406b82510239035e00286d902c101a690680e3054e25b438d404f80b617ecb5f80c517ad0086010800b00720064166402180b6) (ReplayFast.packedGroup 6 0x11c017803b002600e49ff8ca88027023c65b802f0026025c003806303c1004e003815500b50036003800300b601840298013154200340288001092e022ca40813927a20d04514875d018d0036006803b152e014c0098aa100060184047851b28ce22c442080951521003654b80131542014c0018061001a0054047849301362a42009c053000e4ac465b87ab011e01ec0104007800e085a008c519011d001e02d8007002232dc00083ab00250046003800300c20dec02d8051002a00341d291a3007600cc06f86a70e1a005c023803103fa22142db9513003a156c0b88010802f01440038015001a00ec02d83a500661c3400180610d4e468c06f837b03f6005c01888850b6e0b0ca89801d0ab605c454f401780a2000c030800d0076016c1d291a301be07ec25389230056005c1a080b5003a1564181823e802b28a451782c30099001e0038051002a001c1bd8029010e037c0018061011e009435381350075009600180610a3600d4012801c806b1494192835e804b000c030851b0d8a00940188d84804b000c0308793008e2a5c2498025000a128456a402992d2001a00ac015005200ec0038969000601841a080df2bd6023a014c003002a001c109834100c2016c1d38033271200d40438017003a145c05e802901ce156c2ba90bb15b100ee5708aa7058600ea019cac9152a0b0c0204029a462120c674401d857a019200bc52515dd005602880078006016c65b83ad073e0394063834d0006018435380cb000232dc1f1839d018237b4038869a8007001c00192a5196d004e51482c70099000e00181290006001c01492a50026005400e84ef035e016c00b825f03de01fa00ec03d09d5005e02d81b108ee13ba00ac0030052007402d801505324bcc00b938d0569005e32b944c802b000c9798c6123b9004e005801c80070074005805b000e4a940198003002a2fe414c85fb0025005600b80291ae1000e01980170052007402d82a9054e098438192e10bf600540018949009202ec08840038066016c0038017254a099c153825d005208e400184eb24d223b4049806a8067007400592a5000e099c00b8029003a00cc2758c61007b099c0718b9e806713bc02d8033053a0a7c059845109d600f43ab83bf051e02641658fac807b1f640898958802f007409592a50052001c02d801702120d440a581450b9a07a426e84db28321bdc979803d23be013c04f844d0d6e049201ed29712262564acb825d17f2098c0928452802f04ac952801d00b6002c37b92f3002e19c494b935d01aa097c027813d00f1005e00e814b003a00a41a880170c2600f200bc029003a027c0a292f30dee002c09592a500b6010c08181e9002e139c0788451009f02245fc4043819a0344034403da3be183c94b853480531c1400ed2a5005214c400e876d031900a600380290d760da2014c05b003a08dc0148039007a03440348c2a807b00a42fc801d000e0362014c7270052001c133801d252e016c07e8067007a075c10582b5057602c412e9687076e07d201ec727003a1614014800704ce4a5c02d80fd00ce037407683b705de4732014c531007a00743b68029057500f600e80070bf200e406c802983ae07940368156803b001c62e92a5003a001c611401d80b600f4152804302560294014801d0f4e14c43b640298c220174b6280730051010e02d803d054a013c0528042809f001c02d80751249010e003805b00ae099c01e804302620a941db80b310d25b1400e80fd05e1010e021805a807b001c133805700b6184412f826104ba0abc14e804f007a02b45fc8059026249a41f681af09d90166095819b034e01641dd4057800e016c261826700ae038c68582a30542308410090cf17aa1b3c09580ab038d015e0038c5c809f001c07e40298daa330a009c0fd04fd001e05c8531014e015c042803b254a089433f861f0c3a016c014834106020e041a8806f0082004c02f804f00220edc003880f081e0192042d2a5014e089433f80570c3e187402d80bf15c20214014834106020e041a8806f00262b2410b8abd15b20edc003880f081e2b5a014c0a700b600a436a827c810b029c33f861f0c3a1e9438286f5010a03840074013854e0aa400993d8814f1e9490980052412029a05fc7a5058602fc002807b011d02fe05f80b98a6202e205fc08f05862a441618531026a2a9c11280f303f218743d2805b0c3e19fc07482cd054a094c1f4824d01d61b541328a93017e2a52074c67f0c3e120c0fc82c30c3a0f441a0830111c601bc41f8a9f115a51b407440f387a232a41c5838d1452003455340e989564b0a03dc483091248b49098a9a80bb0ad48fe81db0ef601ea009c01325c100b60998531182204a40748051005e029465d814f001e053401c800509ae13843df806908a60f0c02e802d02f651ec2a78be71842074201bc1f9006d027e1f7808e80cf027c0334063813e018a06ec0dd020103c606e815281df027c50640ed813e0caa048c09f012103ae06e81e281cf03742bb40e5813e0722071c09f024d038606e818681bf027c142400981ba002206dc0dd1761036604f81d881af027c15940cb813e3202063c09f14e5030604f91ec8177037417140a9813e14fa053c09f0331025e04f89ac8117027c5ed4087813e23c2042c0dd1701020e04f88e680ff03744b24077813e)))) (q (q (ReplayFast.packedGroup 4 0x8e4232401783ae079402a80451129002602d80a500a200240348691002e0002004c02317ae17ec33f800f0c225b4c3408009094257e422880b512d20144047802f112a0484013829d15c60e645158ae91575009e9af80008047003c5968005011e25a405980a50046033c0414023a81a008c0134011815e0042012d2ad1069008600680210146030a010c00d064d00765be80a9003a0014133401d96fa2e14133837b011a29140178225076e2ae428d9579170611349bd401b8bf201d200bc01b0619004609480da800f001c006c0170022068c0ff805b001a03142c880d3055e11da00bc01702525a7c02d4017802e04a402881ff061e02d40dd801d04261c14963401d825207fc5fb93bb06a2304457f81050bf602da00bc12903fe05bc0de83a500b5005607781d10d4e2bda009c0772d0200dc04840018002001e0018628800300040038011800601f2006c001000e000c03e80070006016c65b835b0406003463092f303720a9a006c05b000e51e2000c00d00260b1c00082cd001a004c1638001005e001c02d83dd0586000c1518015155a304499f8b230402433c1b88011005a1a0433f81cd001d0046003800d00260b1c00083dd000601841a383250022007200ac00700b60a8c68580032da609c2009c0072902000c0308007196e) (ReplayFast.packedGroup 3 0x16c289800b0d0219fc2418c61068200bc024802306f6114402580b5053a12ac22680b3103a49d417d91fd0f4e0ca4121808f03ae1324028804509da2e8c00e84b50049008e00880230011005e004800b002219fc0008017004712ac050401788a213bc4c1803f01021e9a008c0110012005c382807c80230024017944f00a2001c008801700121c141094017811e0fbc0008017004657e40f5935c8047005c000924f00b5006694b8000802f002455980a1000100461de829d076e02cc0b982df00010026001800100b6199cadc80110012016c333800f002e47f414e802f011e199c0078017272a014400c8525013a)) (q (ReplayFast.packedGroup 2 0x14008813500a2001c1de400580a2023c0018213000e04dc0088135076e283c00b8019000a000c0088969000e004c1a0837b0012035c57b80ef03a200543ca83d5107a20ec46b88c304da400c96b4017826a000c0048681043e4fc45fc800080230044004820e8023000c03e8c68801300040088009002e) (q (ReplayFast.packedGroup 1 0x340288213066200440008667000e1174064830e801301440008011001200140018c692612001c00d805a8013162c01040078012007a002c00f011e) (ReplayFast.packedGroup 0 0xc31480090006001430893f10016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32946 : (runProg 6 (evenMask 217) (s32946,get4 s32946 0) p32946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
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
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h68 h76 h84 h88 h90 h98 h100 h102 h106 h116 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32946 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,Z7191,(R u1 Z3 1)⟩,⟨(R u79 Z786 79),Z4856,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1770,Z5855,Z1770,Z1770⟩,⟨(R u49 Z2606 49),Z6579,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3703,(R Z7305 u118 118),(R u65 Z226 65)⟩,⟨Z1085,(R (R (R Z5198 u20 20) u84 84) u100 100),Z1085,Z1085⟩,⟨Z2029,Z6075,Z2029,Z2029⟩,⟨(R u116 Z2902 116),(R Z6749 u68 68),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨Z429,(R Z4012 u100 100),Z7622,Z429⟩,⟨Z1294,(R (R Z5303 u20 20) u84 84),Z1294,Z1294⟩,⟨Z2214,Z6207,Z2214,Z2214⟩,⟨(R u116 Z3114 116),Z6890,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z678,(R Z4588 u100 100),(R Z7749 u98 98),Z678⟩,⟨Z1504,(R Z5536 u90 90),Z1504,Z1504⟩,⟨(R u106 Z2387 106),Z6432,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3260 127),Z7045,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3574,Z7222,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4894,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1822,(R Z5964 u68 68),Z1822,Z1822⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6614,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨Z281,Z3749,Z7422,Z281⟩,⟨(R Z1123 u88 88),(R (R Z5218 u20 20) u84 84),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u102 Z2059 102),Z6108,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2958 113),(R Z6806 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z486 76),(R (R (R Z4199 u20 20) u84 84) u90 90),(R (R Z7650 u98 98) u118 118),(R u76 Z486 76)⟩,⟨Z1341,(R Z5337 u90 90),Z1341,Z1341⟩,⟨(R u106 Z2269 106),Z6234,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u127 Z3165 127),Z6916,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z706,Z4720,(R Z7789 u118 118),Z706⟩,⟨Z1529,(R Z5585 u90 90),Z1529,Z1529⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6486 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),(R Z7080 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,Z7243,(R u65 Z67 65)⟩,⟨(R Z941 u20 20),(R Z5088 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1899 102),(R Z6000 u68 68),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2743 113),Z6659,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3817,(R Z7472 u118 118),(R u15 Z318 15)⟩,⟨(R u24 Z1186 24),(R (R Z5241 u20 20) u84 84),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u106 Z2110 106),Z6143,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3013 u90 90),(R Z6828 u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4245 u20 20) u84 84),(R Z7690 u98 98),(R u79 Z556 79)⟩,⟨Z1394,Z5406,Z1394,Z1394⟩,⟨Z2319,(R Z6286 u118 118),Z2319,Z2319⟩,⟨Z3213,Z6974,Z3213,Z3213⟩⟩,⟨⟨Z722,(R (R Z4779 u20 20) u84 84),Z7845,Z722⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5741,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2509 49),(R Z6525 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3351,Z7113,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z154,Z3665,Z7265,Z154⟩,⟨Z1053,Z5147,Z1053,Z1053⟩,⟨Z1981,Z6032,Z1981,Z1981⟩,⟨(R u127 Z2834 127),(R Z6710 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u24 Z369 24),Z3866,Z7581,(R u24 Z369 24)⟩,⟨Z1259,(R (R Z5267 u20 20) u84 84),Z1259,Z1259⟩,⟨(R u106 Z2175 106),Z6182,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3068,(R Z6851 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z619 15),(R Z4400 u90 90),(R Z7716 u118 118),(R u15 Z619 15)⟩,⟨Z1471,Z5461,Z1471,Z1471⟩,⟨Z2358,Z6335,Z2358,Z2358⟩,⟨(R u63 Z3240 63),Z7016,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4797,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1656 u88 88),(R Z5782 u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2533 113),(R Z6547 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,Z7144,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3501,Z7195,(R u1 Z8 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z4864 u100 100),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1788,Z5865,Z1788,Z1788⟩,⟨(R u49 Z2610 49),Z6587,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3721,(R Z7351 u118 118),(R u65 Z238 65)⟩,⟨(R u24 Z1089 24),(R (R Z5204 u20 20) u84 84),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2037,Z6083,Z2037,Z2037⟩,⟨(R u49 Z2920 49),(R (R Z6754 u68 68) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4140,(R Z7628 u118 118),(R u65 Z441 65)⟩,⟨Z1298,(R (R Z5307 u20 20) u84 84),Z1298,Z1298⟩,⟨Z2236,Z6212,Z2236,Z2236⟩,⟨Z3124,(R Z6899 u118 118),Z3124,Z3124⟩⟩,⟨⟨Z688,Z4676,(R Z7758 u98 98),Z688⟩,⟨Z1511,(R (R Z5543 u90 90) u100 100),Z1511,Z1511⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6446,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3265 63),(R Z7051 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z35,Z3582,(R Z7228 u98 98),Z35⟩,⟨(R Z887 u20 20),(R (R Z5058 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1829,(R Z5972 u68 68),Z1829,Z1829⟩,⟨(R u116 (R (R Z2698 u84 84) u100 100) 116),Z6628,(R u116 (R (R Z2698 u84 84) u100 100) 116),(R u116 (R (R Z2698 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u102 Z286 102),Z3760,Z7428,(R u102 Z286 102)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R (R Z5222 u20 20) u84 84) u90 90),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2066,Z6120,Z2066,Z2066⟩,⟨Z2983,(R Z6811 u68 68),Z2983,Z2983⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R (R Z4212 u20 20) u84 84),Z7655,(R u106 (R u76 Z498 76) 106)⟩,⟨Z1369,(R Z5363 u100 100),Z1369,Z1369⟩,⟨(R u76 Z2275 76),Z6248,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3182,Z6934,Z3182,Z3182⟩⟩,⟨⟨Z710,(R Z4754 u90 90),Z7798,Z710⟩,⟨Z1536,(R Z5670 u100 100),Z1536,Z1536⟩,⟨Z2475,(R Z6494 u98 98),Z2475,Z2475⟩,⟨(R u127 Z3297 127),(R Z7097 u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R Z7248 u98 98),(R u1 Z89 1)⟩,⟨(R Z964 u84 84),(R Z5109 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1923,(R Z6008 u68 68),Z1923,Z1923⟩,⟨Z2762,Z6670,Z2762,Z2762⟩⟩,⟨⟨(R u79 Z334 79),Z3830,Z7482,(R u79 Z334 79)⟩,⟨(R u24 Z1196 24),(R (R Z5247 u20 20) u84 84),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u106 Z2116 106),Z6150,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3035 63),(R Z6832 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u76 Z601 76),Z4254,(R (R Z7695 u98 98) u118 118),(R u76 Z601 76)⟩,⟨Z1407,(R Z5418 u90 90),Z1407,Z1407⟩,⟨Z2338,Z6292,Z2338,Z2338⟩,⟨Z3222,(R Z6980 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4783 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5749,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2515 49),Z6531,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3357,Z7119,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3683,Z7273,(R (R Z165 u12 12) u20 20)⟩,⟨Z1070,(R Z5153 u100 100),Z1070,Z1070⟩,⟨Z2001,Z6038,Z2001,Z2001⟩,⟨(R u127 Z2846 127),(R Z6719 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3875,Z7587,(R (R Z400 u68 68) u88 88)⟩,⟨Z1274,(R (R (R Z5273 u20 20) u84 84) u100 100),Z1274,Z1274⟩,⟨(R u106 (R Z2184 u98 98) 106),Z6189,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨(R Z3093 u52 52),(R Z6858 u68 68),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u15 Z634 15),Z4448,Z7726,(R u15 Z634 15)⟩,⟨Z1481,Z5495,Z1481,Z1481⟩,⟨(R Z2372 u38 38),Z6402,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3248 127),Z7026,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4813 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5788 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2540 113),(R Z6554 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3454,(R Z7156 u118 118),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,Z7201,(R u65 Z19 65)⟩,⟨(R u79 Z794 79),Z4877,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1809,(R Z5915 u98 98),Z1809,Z1809⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6599,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨Z268,Z3733,(R Z7368 u118 118),Z268⟩,⟨Z1093,(R (R (R Z5208 u20 20) u84 84) u90 90),Z1093,Z1093⟩,⟨Z2047,(R Z6095 u118 118),Z2047,Z2047⟩,⟨(R u113 Z2940 113),(R (R Z6762 u68 68) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4176,Z7636,(R u65 Z450 65)⟩,⟨Z1302,(R (R Z5311 u20 20) u84 84),Z1302,Z1302⟩,⟨Z2241,Z6219,Z2241,Z2241⟩,⟨(R u63 Z3140 63),Z6905,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z694,Z4688,(R (R Z7768 u98 98) u118 118),Z694⟩,⟨Z1515,(R (R Z5548 u90 90) u100 100),Z1515,Z1515⟩,⟨Z2401,(R Z6456 u98 98),Z2401,Z2401⟩,⟨(R u63 Z3269 63),Z7057,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,Z7233,(R u1 Z39 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5063 u20 20) u84 84) u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1839 u52 52),(R Z5985 u68 68),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u49 Z2705 49),Z6635,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3764,Z7437,(R u102 Z291 102)⟩,⟨Z1168,(R (R (R Z5227 u20 20) u84 84) u90 90),Z1168,Z1168⟩,⟨Z2076,Z6128,Z2076,Z2076⟩,⟨(R Z2991 u42 42),(R Z6818 u68 68),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4224 u20 20) u84 84),Z7662,(R u15 Z531 15)⟩,⟨Z1376,(R Z5374 u100 100),Z1376,Z1376⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z6256 u98 98),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3195,(R Z6961 u98 98),Z3195,Z3195⟩⟩,⟨⟨Z714,(R (R Z4769 u20 20) u84 84),Z7811,Z714⟩,⟨Z1546,(R Z5713 u100 100),Z1546,Z1546⟩,⟨Z2491,Z6499,Z2491,Z2491⟩,⟨Z3317,Z7102,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3642,(R (R Z7255 u98 98) u118 118),(R u1 Z101 1)⟩,⟨Z969,(R Z5114 u90 90),Z969,Z969⟩,⟨(R u102 Z1965 102),(R Z6016 u68 68),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z2776 u38 38),(R Z6682 u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z343 79),Z3854,(R Z7568 u98 98),(R u79 Z343 79)⟩,⟨(R u24 (R Z1203 u20 20) 24),(R (R Z5256 u20 20) u84 84),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨Z2135,(R Z6163 u118 118),Z2135,Z2135⟩,⟨(R u127 Z3049 127),(R (R Z6837 u68 68) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z610 76),Z4348,Z7699,(R u76 Z610 76)⟩,⟨(R u76 Z1430 76),(R Z5428 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2342,Z6304,Z2342,Z2342⟩,⟨(R Z3228 u118 118),(R Z6990 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z741 15),Z4787,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1606,(R Z5764 u100 100),Z1606,Z1606⟩,⟨(R u113 Z2525 113),(R Z6538 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3375,Z7127,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3689,(R Z7281 u118 118),(R u1 Z200 1)⟩,⟨Z1075,Z5183,Z1075,Z1075⟩,⟨Z2007,Z6056,Z2007,Z2007⟩,⟨(R u127 Z2852 127),(R (R Z6729 u68 68) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3880,(R Z7592 u98 98),(R (R Z404 u68 68) u88 88)⟩,⟨(R Z1285 u90 90),(R (R Z5288 u20 20) u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2189,(R Z6194 u98 98),Z2189,Z2189⟩,⟨(R Z3097 u52 52),(R (R Z6867 u68 68) u118 118),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u79 Z648 79),Z4492,(R Z7734 u98 98),(R u79 Z648 79)⟩,⟨Z1491,(R Z5509 u90 90),Z1491,Z1491⟩,⟨Z2377,(R Z6410 u98 98),Z2377,Z2377⟩,⟨(R u127 Z3252 127),(R Z7036 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z758,(R Z4820 u90 90),Z758,Z758⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5827,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2548 49),(R (R Z6563 u98 98) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3462,Z7166,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3553,Z7218,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4881,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1815 u100 100),(R Z5959 u68 68),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2635 113),Z6608,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3742,(R Z7390 u118 118),(R Z272 u38 38)⟩,⟨Z1107,(R (R (R Z5212 u20 20) u84 84) u100 100),Z1107,Z1107⟩,⟨(R Z2051 u38 38),Z6102,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u113 Z2952 113),(R Z6781 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R (R Z4191 u20 20) u84 84),(R Z7643 u98 98),(R (R Z482 u12 12) u42 42)⟩,⟨Z1306,Z5316,Z1306,Z1306⟩,⟨Z2250,(R Z6228 u118 118),Z2250,Z2250⟩,⟨(R u127 Z3154 127),Z6910,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z702,Z4704,(R Z7780 u118 118),Z702⟩,⟨Z1519,(R Z5573 u90 90),Z1519,Z1519⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6468,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),Z7070,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,Z7239,(R u1 Z43 1)⟩,⟨Z936,(R (R Z5070 u20 20) u84 84),Z936,Z936⟩,⟨(R Z1893 u38 38),(R (R Z5992 u68 68) u98 98),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2717 49),Z6651,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z300,Z3811,Z7454,Z300⟩,⟨(R Z1179 u88 88),(R (R (R Z5233 u20 20) u84 84) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2105 u42 42),Z6135,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3002,(R Z6822 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4240 u20 20) u84 84),(R Z7680 u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1389,(R Z5380 u100 100),Z1389,Z1389⟩,⟨Z2302,Z6271,Z2302,Z2302⟩,⟨Z3201,(R Z6969 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z718,(R (R Z4773 u20 20) u84 84),(R Z7828 u118 118),Z718⟩,⟨Z1550,Z5727,Z1550,Z1550⟩,⟨Z2502,Z6512,Z2502,Z2502⟩,⟨Z3324,(R Z7108 u98 98),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,Z7259,(R u65 Z128 65)⟩,⟨Z1046,Z5137,Z1046,Z1046⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u118 118),(R Z6027 u68 68),(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118)⟩,⟨Z2806,Z6688,Z2806,Z2806⟩⟩,⟨⟨Z353,Z3861,Z7573,Z353⟩,⟨Z1236,(R (R Z5263 u20 20) u84 84),Z1236,Z1236⟩,⟨(R u106 Z2168 106),Z6170,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3057 127),(R (R Z6843 u68 68) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),(R (R Z4384 u90 90) u100 100),Z7705,(R u76 (R Z615 u68 68) 76)⟩,⟨Z1452,Z5439,Z1452,Z1452⟩,⟨Z2347,(R Z6312 u98 98),Z2347,Z2347⟩,⟨(R u63 Z3234 63),(R (R Z6999 u98 98) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4793,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1645,(R Z5775 u100 100),Z1645,Z1645⟩,⟨(R u113 Z2529 113),(R Z6543 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3403,(R (R Z7135 u98 98) u118 118),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3696,Z7286,(R u1 Z211 1)⟩,⟨(R u24 Z1079 24),(R (R (R Z5194 u20 20) u84 84) u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2024,(R Z6064 u98 98),Z2024,Z2024⟩,⟨(R u24 Z2874 24),(R Z6737 u68 68),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u1 Z415 1),Z3886,(R Z7603 u118 118),(R u1 Z415 1)⟩,⟨Z1290,(R (R Z5299 u20 20) u84 84),Z1290,Z1290⟩,⟨Z2197,Z6200,Z2197,Z2197⟩,⟨(R u116 Z3108 116),(R (R Z6879 u68 68) u118 118),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4568 u100 100),(R Z7740 u98 98),(R u79 Z659 79)⟩,⟨Z1499,(R Z5526 u90 90),Z1499,Z1499⟩,⟨(R u102 Z2382 102),Z6420,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3256 127),Z7041,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4849 u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1735 u38 38),Z5833,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6568 u98 98),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3488,Z7175,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,(R Z7192 u98 98),(R u1 Z4 1)⟩,⟨(R u79 Z787 79),Z4857,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1783,Z5857,Z1783,Z1783⟩,⟨(R u49 Z2607 49),Z6580,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3704,Z7331,(R u65 Z227 65)⟩,⟨Z1086,(R (R Z5200 u20 20) u84 84),Z1086,Z1086⟩,⟨Z2030,Z6078,Z2030,Z2030⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6751 u68 68),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z434 65),Z4028,Z7623,(R u65 Z434 65)⟩,⟨Z1295,(R (R Z5304 u20 20) u84 84),Z1295,Z1295⟩,⟨Z2217,Z6208,Z2217,Z2217⟩,⟨(R u116 Z3115 116),Z6892,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z679,Z4628,(R Z7750 u98 98),Z679⟩,⟨Z1506,(R Z5537 u90 90),Z1506,Z1506⟩,⟨(R u102 Z2388 102),Z6435,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3261 127),Z7046,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R Z7225 u118 118),(R u65 Z31 65)⟩,⟨Z864,Z4898,Z864,Z864⟩,⟨Z1823,(R Z5966 u68 68),Z1823,Z1823⟩,⟨(R u116 (R Z2695 u84 84) 116),Z6615,(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩⟩,⟨⟨(R u102 Z282 102),Z3756,(R Z7424 u98 98),(R u102 Z282 102)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5219 u20 20) u84 84),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u102 Z2060 102),Z6110,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2961,(R Z6807 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R (R Z4202 u20 20) u84 84),(R Z7651 u98 98),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1343,Z5341,Z1343,Z1343⟩,⟨(R u106 Z2271 106),Z6242,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u127 Z3166 127),Z6919,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z707,Z4732,Z7790,Z707⟩,⟨Z1530,(R Z5613 u100 100),Z1530,Z1530⟩,⟨Z2454,(R Z6487 u118 118),Z2454,Z2454⟩,⟨(R u127 Z3294 127),Z7081,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,Z7244,(R u65 Z69 65)⟩,⟨Z960,(R Z5103 u90 90),Z960,Z960⟩,⟨(R u102 Z1900 102),(R Z6003 u68 68),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2744 113),(R Z6667 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3823,Z7473,(R u15 Z320 15)⟩,⟨(R u24 Z1190 24),(R (R Z5243 u20 20) u84 84),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u106 Z2112 106),Z6144,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3018,(R (R Z6829 u68 68) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4246 u20 20) u84 84),(R Z7691 u98 98),(R u79 Z557 79)⟩,⟨Z1395,Z5408,Z1395,Z1395⟩,⟨Z2326,(R Z6288 u118 118),Z2326,Z2326⟩,⟨Z3215,Z6975,Z3215,Z3215⟩⟩,⟨⟨Z723,(R (R Z4780 u20 20) u84 84),(R Z7848 u118 118),Z723⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5743,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2510 49),(R Z6526 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3352,(R Z7116 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3666,Z7266,(R (R Z162 u12 12) u20 20)⟩,⟨Z1057,(R Z5149 u100 100),Z1057,Z1057⟩,⟨Z1989,Z6034,Z1989,Z1989⟩,⟨(R u127 Z2837 127),(R Z6711 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u24 Z372 24),Z3868,Z7583,(R u24 Z372 24)⟩,⟨Z1260,(R (R (R Z5269 u20 20) u84 84) u100 100),Z1260,Z1260⟩,⟨(R u106 Z2178 106),Z6184,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3071,(R (R Z6854 u68 68) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z620 15),(R Z4408 u90 90),Z7717,(R u15 Z620 15)⟩,⟨Z1478,(R Z5467 u100 100),Z1478,Z1478⟩,⟨Z2364,Z6336,Z2364,Z2364⟩,⟨(R u63 Z3242 63),Z7017,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4799 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1657 u88 88),(R Z5783 u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2534 113),(R Z6548 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,Z7146,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3505,Z7196,(R u1 Z9 1)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4865 u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1789,(R Z5874 u68 68),Z1789,Z1789⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6588,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3725,(R Z7355 u98 98),(R u65 Z239 65)⟩,⟨(R u24 Z1090 24),(R (R Z5205 u20 20) u84 84),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2038,Z6087,Z2038,Z2038⟩,⟨(R u49 Z2921 49),(R Z6755 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4152 u100 100),(R Z7632 u118 118),(R u65 Z446 65)⟩,⟨Z1299,(R (R Z5308 u20 20) u84 84),Z1299,Z1299⟩,⟨Z2237,Z6214,Z2237,Z2237⟩,⟨(R u63 Z3127 63),Z6900,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z689,Z4678,(R (R Z7761 u98 98) u118 118),Z689⟩,⟨Z1512,(R (R Z5545 u90 90) u100 100),Z1512,Z1512⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6448,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3266 63),Z7052,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,Z7229,(R u1 Z36 1)⟩,⟨(R Z888 u20 20),(R (R (R Z5059 u20 20) u84 84) u90 90),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1831,(R Z5980 u68 68),Z1831,Z1831⟩,⟨(R u116 (R (R Z2699 u84 84) u100 100) 116),Z6631,(R u116 (R (R Z2699 u84 84) u100 100) 116),(R u116 (R (R Z2699 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u102 Z288 102),Z3761,Z7429,(R u102 Z288 102)⟩,⟨Z1129,(R (R (R Z5223 u20 20) u84 84) u90 90),Z1129,Z1129⟩,⟨(R u102 Z2070 102),Z6122,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2986 u42 42),(R Z6813 u68 68),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R (R (R Z4214 u20 20) u84 84) u100 100),(R Z7658 u118 118),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1370,Z5365,Z1370,Z1370⟩,⟨(R u76 Z2278 76),Z6252,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3184,Z6939,Z3184,Z3184⟩⟩,⟨⟨Z711,Z4764,(R Z7801 u118 118),Z711⟩,⟨Z1540,Z5698,Z1540,Z1540⟩,⟨Z2477,(R Z6495 u98 98),Z2477,Z2477⟩,⟨(R u127 Z3298 127),Z7098,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3637,(R Z7250 u98 98),(R u1 Z90 1)⟩,⟨(R Z965 u84 84),(R Z5110 u90 90),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u102 Z1952 102),(R Z6011 u68 68),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2768,Z6672,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z335 79),Z3842,(R Z7484 u118 118),(R u79 Z335 79)⟩,⟨(R u24 Z1197 24),(R (R (R Z5248 u20 20) u84 84) u100 100),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2121,Z6152,Z2121,Z2121⟩,⟨(R u63 Z3036 63),(R Z6833 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u76 Z603 76),Z4298,(R Z7696 u98 98),(R u76 Z603 76)⟩,⟨(R (R Z1420 u12 12) u20 20),(R Z5419 u90 90),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2339,Z6298,Z2339,Z2339⟩,⟨(R Z3224 u118 118),Z6983,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z732 15),Z4784,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5751,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2518 49),Z6532,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3359,Z7121,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3684,Z7274,(R (R Z167 u12 12) u20 20)⟩,⟨Z1071,(R Z5155 u100 100),Z1071,Z1071⟩,⟨Z2002,Z6042,Z2002,Z2002⟩,⟨(R u127 Z2847 127),(R Z6720 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z401 u68 68),Z3876,(R Z7588 u98 98),(R Z401 u68 68)⟩,⟨Z1280,(R (R (R Z5274 u20 20) u84 84) u100 100),Z1280,Z1280⟩,⟨(R u106 (R Z2186 u98 98) 106),Z6190,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨Z3094,(R (R Z6861 u68 68) u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z645 79),Z4452,(R Z7728 u118 118),(R u79 Z645 79)⟩,⟨Z1482,Z5497,Z1482,Z1482⟩,⟨(R (R Z2373 u38 38) u42 42),Z6404,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3249 127),(R Z7029 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4815 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5823,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2541,(R Z6555 u98 98),Z2541,Z2541⟩,⟨Z3456,Z7157,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3546,Z7215,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4878,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1812 u100 100),(R Z5954 u68 68),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2632 113),Z6600,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3735,Z7378,(R Z269 u38 38)⟩,⟨Z1094,(R (R Z5209 u20 20) u84 84),Z1094,Z1094⟩,⟨Z2048,Z6098,Z2048,Z2048⟩,⟨(R u113 Z2943 113),(R Z6763 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4184,Z7638,(R u65 Z452 65)⟩,⟨Z1303,(R (R Z5312 u20 20) u84 84),Z1303,Z1303⟩,⟨Z2242,Z6220,Z2242,Z2242⟩,⟨(R u127 Z3151 127),Z6906,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z695,Z4692,Z7771,Z695⟩,⟨Z1516,(R (R Z5550 u90 90) u100 100),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6458,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),(R Z7066 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,(R Z7236 u118 118),(R u1 Z40 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5067 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1843 u52 52),(R Z5988 u68 68),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u49 Z2706 49),Z6639,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3765,(R Z7442 u118 118),(R u102 Z292 102)⟩,⟨Z1174,(R (R (R Z5229 u20 20) u84 84) u90 90),Z1174,Z1174⟩,⟨(R Z2081 u100 100),(R Z6130 u98 98),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2992,(R (R Z6819 u68 68) u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4230 u20 20) u84 84),Z7668,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1381,(R Z5376 u100 100),Z1381,Z1381⟩,⟨(R u76 Z2287 76),Z6260,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3196,Z6962,Z3196,Z3196⟩⟩,⟨⟨Z715,(R (R (R Z4770 u20 20) u84 84) u90 90),Z7823,Z715⟩,⟨(R Z1547 u90 90),(R Z5714 u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2492,Z6500,Z2492,Z2492⟩,⟨Z3318,(R Z7105 u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R Z7256 u98 98),(R u1 Z104 1)⟩,⟨Z1023,(R Z5117 u100 100),Z1023,Z1023⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R Z6022 u68 68) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,⟨(R Z2777 u38 38),(R Z6683 u118 118),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z344 79),Z3858,Z7569,(R u79 Z344 79)⟩,⟨(R u24 (R Z1204 u20 20) 24),(R (R (R Z5258 u20 20) u84 84) u100 100),(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨(R u106 Z2163 106),(R Z6164 u118 118),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u127 Z3050 127),(R Z6838 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4356,Z7700,(R u76 (R Z612 u68 68) 76)⟩,⟨(R u76 Z1439 76),(R Z5430 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2343,Z6308,Z2343,Z2343⟩,⟨(R Z3229 u118 118),(R Z6992 u98 98),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z742 79),Z4788,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u24 Z1617 24),(R Z5765 u100 100),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2526 113),(R Z6539 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3376,(R Z7128 u98 98),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3690,Z7282,(R u1 Z201 1)⟩,⟨Z1076,Z5189,Z1076,Z1076⟩,⟨Z2009,Z6060,Z2009,Z2009⟩,⟨Z2855,(R Z6731 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3881,(R (R Z7595 u98 98) u118 118),(R (R Z405 u68 68) u88 88)⟩,⟨(R Z1286 u90 90),(R (R Z5289 u20 20) u84 84),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2191,(R Z6195 u98 98),Z2191,Z2191⟩,⟨(R u116 Z3099 116),(R Z6868 u68 68),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u79 Z656 79),Z4508,(R Z7735 u98 98),(R u79 Z656 79)⟩,⟨Z1492,(R Z5515 u90 90),Z1492,Z1492⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6411 u98 98),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3253 127),Z7037,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4822 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5828,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2549 49),(R (R Z6564 u98 98) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3463,(R Z7168 u118 118),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,Z7219,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4889,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1817,(R Z5960 u68 68),Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z6610,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3745,Z7391,(R Z273 u38 38)⟩,⟨Z1108,(R (R Z5214 u20 20) u84 84),Z1108,Z1108⟩,⟨(R Z2052 u38 38),Z6104,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u113 Z2953 113),(R Z6782 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R Z4192 u20 20) u84 84),(R Z7645 u98 98),(R (R Z483 u12 12) u42 42)⟩,⟨Z1307,Z5324,Z1307,Z1307⟩,⟨Z2259,Z6230,Z2259,Z2259⟩,⟨(R u127 Z3162 127),Z6911,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z703,Z4708,Z7781,Z703⟩,⟨Z1520,(R Z5577 u90 90),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6472,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),Z7071,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,Z7240,(R u1 Z44 1)⟩,⟨Z937,(R (R Z5071 u20 20) u84 84),Z937,Z937⟩,⟨(R Z1894 u38 38),(R Z5995 u68 68),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2719 49),Z6652,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3813,(R Z7459 u118 118),(R u15 Z309 15)⟩,⟨(R Z1180 u88 88),(R (R (R Z5234 u20 20) u84 84) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2107 u42 42),Z6136,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3003 106),(R Z6824 u68 68),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4241 u20 20) u84 84),Z7681,(R u79 Z550 79)⟩,⟨Z1390,Z5393,Z1390,Z1390⟩,⟨Z2312,Z6272,Z2312,Z2312⟩,⟨Z3203,Z6970,Z3203,Z3203⟩⟩,⟨⟨Z719,(R (R (R Z4774 u20 20) u84 84) u100 100),Z7829,Z719⟩,⟨(R Z1551 u90 90),Z5728,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2503,Z6514,Z2503,Z2503⟩,⟨Z3325,Z7109,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3654,Z7260,(R u65 Z129 65)⟩,⟨Z1048,(R Z5138 u100 100),Z1048,Z1048⟩,⟨Z1977,(R Z6028 u68 68),Z1977,Z1977⟩,⟨(R u63 Z2823 63),(R Z6695 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u24 Z365 24),Z3862,(R Z7576 u118 118),(R u24 Z365 24)⟩,⟨Z1241,(R (R Z5264 u20 20) u84 84),Z1241,Z1241⟩,⟨(R u106 Z2169 106),Z6172,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3061 127),(R (R (R Z6846 u68 68) u98 98) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),(R Z4392 u90 90),Z7706,(R u76 (R Z616 u68 68) 76)⟩,⟨Z1465,Z5441,Z1465,Z1465⟩,⟨Z2348,Z6316,Z2348,Z2348⟩,⟨(R u63 Z3235 63),Z7002,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4794,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1653 u88 88),(R Z5778 u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2530 113),(R Z6544 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3412,(R Z7136 u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3697,(R Z7288 u118 118),(R u1 Z213 1)⟩,⟨(R u24 Z1080 24),(R (R Z5195 u20 20) u84 84),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2025,Z6068,Z2025,Z2025⟩,⟨(R u24 Z2875 24),(R Z6741 u68 68),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u1 Z421 1),Z3958,Z7604,(R u1 Z421 1)⟩,⟨Z1291,(R (R Z5300 u20 20) u84 84),Z1291,Z1291⟩,⟨Z2198,Z6202,Z2198,Z2198⟩,⟨(R u116 Z3111 116),(R (R Z6883 u68 68) u118 118),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4572 u100 100),(R Z7741 u98 98),(R u79 Z660 79)⟩,⟨Z1500,(R Z5531 u90 90),Z1500,Z1500⟩,⟨(R u102 Z2383 102),Z6424,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3257 127),Z7042,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4851,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1736 u42 42),Z5834,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6572,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3489,Z7177,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,Z7193,(R u1 Z5 1)⟩,⟨(R u79 Z788 79),Z4858,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1786,Z5863,Z1786,Z1786⟩,⟨(R u49 Z2608 49),Z6583,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3716,(R Z7333 u98 98),(R u65 Z232 65)⟩,⟨(R u24 Z1087 24),(R (R Z5202 u20 20) u84 84),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2035,Z6079,Z2035,Z2035⟩,⟨Z2912,(R Z6752 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4124 u20 20) u84 84),(R Z7625 u118 118),(R u65 Z437 65)⟩,⟨Z1296,(R (R Z5305 u20 20) u84 84),Z1296,Z1296⟩,⟨Z2223,Z6210,Z2223,Z2223⟩,⟨(R u116 Z3117 116),Z6894,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z682,Z4634,(R (R Z7752 u98 98) u118 118),Z682⟩,⟨Z1507,(R Z5538 u90 90),Z1507,Z1507⟩,⟨(R u102 Z2389 102),(R Z6442 u118 118),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3263 127),Z7047,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,Z7226,(R u65 Z32 65)⟩,⟨(R Z885 u20 20),Z4899,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1825,(R Z5967 u68 68),Z1825,Z1825⟩,⟨(R u116 (R (R Z2696 u84 84) u100 100) 116),(R Z6623 u118 118),(R u116 (R (R Z2696 u84 84) u100 100) 116),(R u116 (R (R Z2696 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u102 Z283 102),Z3758,Z7425,(R u102 Z283 102)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5220 u20 20) u84 84),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2064,Z6112,Z2064,Z2064⟩,⟨Z2965,(R (R Z6808 u68 68) u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4204 u20 20) u84 84),Z7652,(R u106 Z492 106)⟩,⟨Z1355,Z5350,Z1355,Z1355⟩,⟨(R u106 (R u76 Z2272 76) 106),Z6244,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨Z3175,Z6925,Z3175,Z3175⟩⟩,⟨⟨Z708,(R (R Z4751 u20 20) u84 84),(R Z7792 u118 118),Z708⟩,⟨Z1534,Z5662,Z1534,Z1534⟩,⟨Z2465,(R Z6488 u118 118),Z2465,Z2465⟩,⟨(R u127 Z3295 127),Z7095,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3632,(R Z7246 u118 118),(R (R Z87 u68 68) u98 98)⟩,⟨Z961,(R Z5104 u90 90),Z961,Z961⟩,⟨(R u102 Z1901 102),(R Z6004 u68 68),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2745 113),(R Z6668 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3827,Z7478,(R u79 Z328 79)⟩,⟨(R u24 Z1191 24),(R (R Z5244 u20 20) u84 84),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u106 Z2113 106),Z6147,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3024 63),(R Z6830 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4247 u20 20) u84 84),(R Z7692 u98 98),(R u76 Z594 76)⟩,⟨Z1398,Z5413,Z1398,Z1398⟩,⟨Z2327,Z6290,Z2327,Z2327⟩,⟨Z3216,Z6976,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4781 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5746,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2511 49),(R Z6527 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3353,Z7117,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3670,(R Z7270 u118 118),(R Z163 u12 12)⟩,⟨Z1058,(R Z5151 u100 100),Z1058,Z1058⟩,⟨Z1990,Z6035,Z1990,Z1990⟩,⟨(R u127 Z2840 127),(R Z6712 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z383,Z3873,Z7584,Z383⟩,⟨Z1261,(R (R (R Z5271 u20 20) u84 84) u100 100),Z1261,Z1261⟩,⟨(R u106 Z2181 106),Z6186,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3083,(R Z6855 u68 68),Z3083,Z3083⟩⟩,⟨⟨(R u15 Z621 15),(R Z4420 u90 90),(R Z7721 u118 118),(R u15 Z621 15)⟩,⟨Z1479,(R Z5468 u100 100),Z1479,Z1479⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6343 u118 118),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3244 63),(R Z7020 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4802,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1659,(R Z5784 u100 100),Z1659,Z1659⟩,⟨(R u113 Z2535 113),(R Z6551 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3451,(R Z7150 u118 118),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,Z7197,(R u1 Z12 1)⟩,⟨(R u79 Z792 79),(R Z4866 u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1791,Z5886,Z1791,Z1791⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6595 u118 118),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨Z247,Z3726,(R (R Z7360 u98 98) u118 118),Z247⟩,⟨(R u24 Z1091 24),(R (R Z5206 u20 20) u84 84),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2039,Z6088,Z2039,Z2039⟩,⟨(R u49 Z2926 49),(R Z6757 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4168,(R Z7633 u98 98),(R u65 Z447 65)⟩,⟨Z1300,(R (R Z5309 u20 20) u84 84),Z1300,Z1300⟩,⟨Z2238,Z6216,Z2238,Z2238⟩,⟨(R u63 Z3128 63),Z6902,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z690,Z4680,(R Z7762 u98 98),Z690⟩,⟨Z1513,(R (R Z5546 u90 90) u100 100),Z1513,Z1513⟩,⟨(R u106 Z2393 106),Z6450,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3267 63),Z7055,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,Z7231,(R u1 Z37 1)⟩,⟨Z889,(R (R Z5061 u20 20) u84 84),Z889,Z889⟩,⟨Z1833,(R Z5982 u68 68),Z1833,Z1833⟩,⟨Z2700,Z6632,Z2700,Z2700⟩⟩,⟨⟨(R u102 Z289 102),Z3762,Z7430,(R u102 Z289 102)⟩,⟨(R u24 Z1130 24),(R (R (R Z5224 u20 20) u84 84) u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u102 Z2071 102),Z6124,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2989 u42 42),(R (R Z6816 u68 68) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u106 Z503 106),(R (R (R Z4216 u20 20) u84 84) u100 100),Z7659,(R u106 Z503 106)⟩,⟨Z1371,Z5370,Z1371,Z1371⟩,⟨(R u106 Z2280 106),(R Z6254 u98 98),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3188,(R Z6944 u118 118),Z3188,Z3188⟩⟩,⟨⟨Z712,Z4767,Z7802,Z712⟩,⟨Z1541,(R Z5709 u100 100),Z1541,Z1541⟩,⟨Z2478,(R Z6496 u98 98),Z2478,Z2478⟩,⟨(R u127 Z3299 127),Z7100,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R Z7251 u98 98),(R u1 Z91 1)⟩,⟨(R Z966 u84 84),(R Z5111 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1954 102),(R Z6012 u68 68),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2774 u38 38),Z6674,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3847,(R Z7488 u118 118),(R u79 Z340 79)⟩,⟨(R u24 Z1198 24),(R (R Z5254 u20 20) u84 84),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2122,Z6155,Z2122,Z2122⟩,⟨(R u63 Z3037 63),(R Z6834 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z604 76),Z4300,Z7697,(R u76 Z604 76)⟩,⟨(R u76 Z1426 76),(R Z5420 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2340,Z6300,Z2340,Z2340⟩,⟨(R Z3225 u118 118),Z6985,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4785 u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5762 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2520 49),(R Z6535 u98 98),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3372,Z7123,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3686,(R Z7276 u118 118),(R u1 Z195 1)⟩,⟨Z1072,(R Z5156 u100 100),Z1072,Z1072⟩,⟨Z2004,Z6050,Z2004,Z2004⟩,⟨(R u127 Z2849 127),(R Z6724 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3878,(R Z7590 u98 98),(R (R Z402 u68 68) u88 88)⟩,⟨(R Z1282 u90 90),(R (R (R Z5275 u20 20) u84 84) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6191,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R Z3095 u52 52),(R Z6864 u68 68),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u79 Z646 79),Z4456,(R Z7732 u118 118),(R u79 Z646 79)⟩,⟨Z1483,Z5499,Z1483,Z1483⟩,⟨(R u106 Z2375 106),Z6406,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3250 127),Z7030,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4816 u90 90) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5824,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),(R Z6556 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,(R Z7161 u118 118),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,Z7216,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4879,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1813 u100 100),(R Z5955 u68 68),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2633 113),Z6603,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3739,(R Z7381 u118 118),(R Z270 u38 38)⟩,⟨Z1095,(R (R Z5210 u20 20) u84 84),Z1095,Z1095⟩,⟨Z2049,Z6099,Z2049,Z2049⟩,⟨(R u113 Z2946 113),(R Z6767 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z459,Z4188,(R Z7641 u118 118),Z459⟩,⟨Z1304,(R Z5313 u90 90),Z1304,Z1304⟩,⟨Z2247,(R Z6226 u118 118),Z2247,Z2247⟩,⟨(R u127 Z3152 127),(R Z6907 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z696,Z4694,Z7775,Z696⟩,⟨Z1517,(R Z5562 u90 90),Z1517,Z1517⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6460,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),Z7067,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3602,Z7237,(R u1 Z41 1)⟩,⟨(R Z915 u90 90),(R (R Z5068 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1871,(R (R Z5990 u68 68) u98 98),Z1871,Z1871⟩,⟨(R u49 Z2707 49),Z6640,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3773,(R Z7446 u98 98),(R u102 Z293 102)⟩,⟨(R Z1176 u88 88),(R (R (R Z5231 u20 20) u84 84) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2083,(R Z6131 u98 98),Z2083,Z2083⟩,⟨(R u106 Z2994 106),(R Z6820 u68 68),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4232 u20 20) u84 84),Z7672,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1382,(R Z5378 u100 100),Z1382,Z1382⟩,⟨Z2300,Z6264,Z2300,Z2300⟩,⟨Z3197,Z6964,Z3197,Z3197⟩⟩,⟨⟨Z716,(R (R Z4771 u20 20) u84 84),(R Z7825 u118 118),Z716⟩,⟨(R Z1548 u90 90),(R Z5716 u100 100),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2498,Z6503,Z2498,Z2498⟩,⟨Z3319,Z7106,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,Z7257,(R u65 Z126 65)⟩,⟨Z1025,Z5127,Z1025,Z1025⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R Z6023 u68 68) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨(R Z2778 u38 38),Z6686,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z346 79),Z3859,Z7571,(R u79 Z346 79)⟩,⟨(R u24 (R Z1205 u20 20) 24),(R (R Z5260 u20 20) u84 84),(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨(R u106 Z2165 106),Z6166,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u127 Z3051 127),(R (R Z6839 u68 68) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R (R Z4381 u90 90) u100 100),(R Z7703 u118 118),(R u76 (R Z613 u68 68) 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5431,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2344,(R Z6310 u98 98),Z2344,Z2344⟩,⟨(R u63 Z3232 63),(R Z6994 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4789 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1629,(R Z5766 u100 100),Z1629,Z1629⟩,⟨(R u113 Z2527 113),(R Z6540 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,(R Z7130 u98 98),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3691,Z7283,(R u1 Z206 1)⟩,⟨(R u24 Z1077 24),Z5191,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2015,(R Z6062 u98 98),Z2015,Z2015⟩,⟨Z2859,(R Z6735 u68 68),Z2859,Z2859⟩⟩,⟨⟨Z406,Z3882,(R Z7596 u98 98),Z406⟩,⟨Z1287,(R (R Z5290 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2192,(R Z6196 u98 98),Z2192,Z2192⟩,⟨(R u116 Z3105 116),(R (R Z6876 u68 68) u118 118),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u79 Z657 79),Z4512,(R Z7736 u98 98),(R u79 Z657 79)⟩,⟨Z1496,(R Z5521 u90 90),Z1496,Z1496⟩,⟨(R u106 Z2380 106),(R Z6412 u98 98),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3254 127),Z7038,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4823 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5829,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2550 49),(R Z6566 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3465,Z7169,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,Z7220,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4890,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1819,(R Z5962 u68 68),Z1819,Z1819⟩,⟨(R u116 Z2678 116),Z6611,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z275,Z3746,(R Z7397 u118 118),Z275⟩,⟨Z1110,(R (R Z5216 u20 20) u84 84),Z1110,Z1110⟩,⟨(R Z2053 u38 38),Z6106,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u113 Z2955 113),(R Z6786 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4194 u20 20) u84 84),(R Z7646 u98 98),(R Z484 u42 42)⟩,⟨Z1308,(R Z5327 u90 90),Z1308,Z1308⟩,⟨(R (R Z2264 u12 12) u42 42),Z6231,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u127 Z3163 127),Z6912,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z704,Z4712,Z7786,Z704⟩,⟨Z1525,(R Z5581 u90 90),Z1525,Z1525⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6474,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),Z7073,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,Z7241,(R u1 Z45 1)⟩,⟨(R Z938 u20 20),(R (R Z5072 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1896 u38 38),(R Z5996 u68 68),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2738 113),Z6654,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3814,Z7460,(R u15 Z314 15)⟩,⟨(R u24 Z1184 24),(R (R Z5236 u20 20) u84 84),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R Z2108 u42 42),Z6139,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3005 106),(R Z6825 u68 68),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4242 u20 20) u84 84),(R Z7687 u118 118),(R u79 Z551 79)⟩,⟨Z1392,Z5403,Z1392,Z1392⟩,⟨Z2317,Z6276,Z2317,Z2317⟩,⟨Z3209,(R Z6972 u98 98),Z3209,Z3209⟩⟩,⟨⟨Z720,(R (R Z4776 u20 20) u84 84),(R Z7832 u118 118),Z720⟩,⟨(R Z1552 u90 90),Z5738,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨Z2504,Z6516,Z2504,Z2504⟩,⟨Z3326,Z7110,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,(R Z7263 u118 118),(R u65 Z130 65)⟩,⟨Z1051,Z5143,Z1051,Z1051⟩,⟨Z1978,Z6030,Z1978,Z1978⟩,⟨(R u63 Z2824 63),(R Z6696 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z366,Z3863,Z7577,Z366⟩,⟨Z1242,(R (R Z5265 u20 20) u84 84),Z1242,Z1242⟩,⟨(R u106 Z2172 106),Z6174,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3062 127),(R (R Z6847 u68 68) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 (R Z617 u68 68) 76),(R Z4397 u90 90),Z7713,(R u76 (R Z617 u68 68) 76)⟩,⟨Z1469,Z5442,Z1469,Z1469⟩,⟨Z2351,Z6330,Z2351,Z2351⟩,⟨(R u63 Z3237 63),(R Z7007 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4795,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1654 u88 88),(R Z5779 u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2531 113),(R Z6545 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3413,Z7137,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3699,Z7289,(R u65 Z221 65)⟩,⟨Z1082,(R (R Z5196 u20 20) u84 84),Z1082,Z1082⟩,⟨Z2027,Z6070,Z2027,Z2027⟩,⟨(R Z2880 u52 52),(R (R Z6746 u68 68) u118 118),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z3982 u20 20) u84 84),Z7613,(R u1 Z424 1)⟩,⟨Z1292,(R (R Z5301 u20 20) u84 84),Z1292,Z1292⟩,⟨Z2204,Z6203,Z2204,Z2204⟩,⟨(R u116 Z3112 116),Z6884,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z669,(R Z4576 u100 100),(R Z7742 u98 98),Z669⟩,⟨Z1501,(R (R Z5532 u90 90) u100 100),Z1501,Z1501⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6428,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u127 Z3258 127),(R Z7043 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4854,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5853,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2576 113),Z6575,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3491,Z7181,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3500,Z7194,(R u1 Z6 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4860 u100 100),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1787,Z5864,Z1787,Z1787⟩,⟨(R u49 Z2609 49),Z6584,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3719,Z7338,(R u65 Z237 65)⟩,⟨(R u24 Z1088 24),(R (R Z5203 u20 20) u84 84),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2036,Z6082,Z2036,Z2036⟩,⟨(R u49 Z2914 49),(R Z6753 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4136 u90 90),Z7626,(R u65 Z440 65)⟩,⟨Z1297,(R (R Z5306 u20 20) u84 84),Z1297,Z1297⟩,⟨Z2224,Z6211,Z2224,Z2224⟩,⟨Z3120,Z6895,Z3120,Z3120⟩⟩,⟨⟨Z684,Z4636,(R Z7753 u98 98),Z684⟩,⟨Z1510,(R Z5539 u90 90),Z1510,Z1510⟩,⟨Z2390,(R Z6444 u118 118),Z2390,Z2390⟩,⟨Z3264,Z7048,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,Z7227,(R u65 Z34 65)⟩,⟨(R Z886 u20 20),(R (R Z5057 u20 20) u84 84),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1827,(R Z5968 u68 68),Z1827,Z1827⟩,⟨(R u116 (R (R Z2697 u84 84) u100 100) 116),Z6627,(R u116 (R (R Z2697 u84 84) u100 100) 116),(R u116 (R (R Z2697 u84 84) u100 100) 116)⟩⟩,⟨⟨Z284,Z3759,Z7426,Z284⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5221 u20 20) u84 84),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2065,Z6118,Z2065,Z2065⟩,⟨Z2978,(R Z6809 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4210 u20 20) u84 84),Z7653,(R u76 Z496 76)⟩,⟨Z1364,Z5360,Z1364,Z1364⟩,⟨Z2274,Z6246,Z2274,Z2274⟩,⟨Z3177,(R Z6930 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z709,Z4752,(R Z7796 u118 118),Z709⟩,⟨Z1535,(R Z5668 u100 100),Z1535,Z1535⟩,⟨Z2468,Z6492,Z2468,Z2468⟩,⟨(R u127 Z3296 127),Z7096,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z7247,Z88⟩,⟨Z962,(R (R Z5105 u90 90) u100 100),Z962,Z962⟩,⟨(R u102 Z1905 102),(R Z6007 u68 68),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2750 u118 118),Z6669,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z331 79),Z3829,(R Z7481 u118 118),(R u79 Z331 79)⟩,⟨(R u24 Z1192 24),(R (R Z5245 u20 20) u84 84),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u106 Z2115 106),Z6148,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3025 63),(R Z6831 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4248 u20 20) u84 84),(R Z7693 u98 98),(R u76 Z595 76)⟩,⟨Z1401,Z5416,Z1401,Z1401⟩,⟨Z2329,Z6291,Z2329,Z2329⟩,⟨Z3219,Z6977,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4782 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5748,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2514 49),Z6530,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3355,(R Z7118 u98 98),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3680,Z7271,(R Z164 u20 20)⟩,⟨Z1064,(R Z5152 u100 100),Z1064,Z1064⟩,⟨Z1999,Z6036,Z1999,Z1999⟩,⟨(R u127 Z2841 127),(R Z6714 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z394,Z3874,(R Z7586 u118 118),Z394⟩,⟨Z1273,(R (R (R Z5272 u20 20) u84 84) u100 100),Z1273,Z1273⟩,⟨(R u106 (R Z2183 u98 98) 106),Z6188,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨(R Z3092 u52 52),(R Z6856 u68 68),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4432 u100 100),(R Z7725 u118 118),(R u15 Z622 15)⟩,⟨Z1480,(R Z5472 u100 100),Z1480,Z1480⟩,⟨(R (R Z2370 u38 38) u42 42),Z6348,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3247 63),Z7021,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4810,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5785 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2537 113),(R Z6552 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,Z7151,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,(R Z7200 u118 118),(R u1 Z18 1)⟩,⟨(R u79 Z793 79),(R Z4867 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1808,Z5902,Z1808,Z1808⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6596 u118 118),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨Z261,Z3729,Z7365,Z261⟩,⟨(R u24 Z1092 24),(R (R Z5207 u20 20) u84 84),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2040,(R Z6094 u118 118),Z2040,Z2040⟩,⟨(R u49 Z2932 49),(R Z6759 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4172,Z7634,(R u65 Z449 65)⟩,⟨Z1301,(R (R Z5310 u20 20) u84 84),Z1301,Z1301⟩,⟨Z2240,Z6218,Z2240,Z2240⟩,⟨(R u63 Z3138 63),Z6904,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z691,Z4684,(R (R Z7764 u98 98) u118 118),Z691⟩,⟨Z1514,(R (R Z5547 u90 90) u100 100),Z1514,Z1514⟩,⟨(R u102 Z2394 102),Z6452,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3268 63),Z7056,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,Z7232,(R u1 Z38 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5062 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1836,(R Z5984 u68 68),Z1836,Z1836⟩,⟨(R u49 Z2701 49),Z6634,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z290,Z3763,Z7433,Z290⟩,⟨Z1167,(R (R (R (R Z5225 u20 20) u84 84) u90 90) u100 100),Z1167,Z1167⟩,⟨(R u102 Z2072 102),Z6126,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2990 u42 42),(R Z6817 u68 68),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z512,(R (R Z4222 u20 20) u84 84),Z7661,Z512⟩,⟨Z1375,Z5371,Z1375,Z1375⟩,⟨(R u106 (R u76 Z2281 76) 106),(R Z6255 u98 98),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3194,Z6959,Z3194,Z3194⟩⟩,⟨⟨Z713,(R (R Z4768 u20 20) u84 84),Z7807,Z713⟩,⟨Z1542,(R Z5711 u100 100),Z1542,Z1542⟩,⟨Z2479,Z6497,Z2479,Z2479⟩,⟨(R u127 Z3300 127),Z7101,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R Z7252 u98 98),(R u1 Z92 1)⟩,⟨(R Z967 u84 84),(R Z5112 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1959 102),(R Z6015 u68 68),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2775,Z6675,Z2775,Z2775⟩⟩,⟨⟨(R u79 Z341 79),Z3848,Z7567,(R u79 Z341 79)⟩,⟨(R u24 Z1202 24),(R (R Z5255 u20 20) u84 84),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2125,(R Z6162 u118 118),Z2125,Z2125⟩,⟨(R u127 Z3045 127),(R Z6835 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4332 u100 100),Z7698,(R u76 Z607 76)⟩,⟨Z1427,(R Z5427 u90 90),Z1427,Z1427⟩,⟨Z2341,Z6302,Z2341,Z2341⟩,⟨(R Z3227 u118 118),Z6986,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z735 15),Z4786,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5763 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2524 49),(R Z6536 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3373,(R Z7126 u118 118),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3688,Z7277,(R u1 Z199 1)⟩,⟨Z1074,Z5168,Z1074,Z1074⟩,⟨Z2006,Z6052,Z2006,Z2006⟩,⟨(R u127 Z2850 127),(R Z6726 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z403 u88 88),Z3879,(R Z7591 u98 98),(R Z403 u88 88)⟩,⟨(R Z1283 u90 90),(R (R (R Z5276 u20 20) u84 84) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 (R Z2188 u98 98) 106),Z6192,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨(R Z3096 u52 52),(R Z6865 u68 68),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u79 Z647 79),Z4468,(R Z7733 u98 98),(R u79 Z647 79)⟩,⟨Z1490,Z5504,Z1490,Z1490⟩,⟨(R u102 Z2376 102),Z6408,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3251 127),(R Z7032 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4818 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5825,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2547 49),(R (R Z6562 u98 98) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,(R Z7165 u118 118),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3551,(R Z7217 u98 98),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4880,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1814 u100 100),(R Z5956 u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2634 113),Z6607,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3741,Z7382,(R Z271 u38 38)⟩,⟨Z1096,(R (R Z5211 u20 20) u84 84),Z1096,Z1096⟩,⟨Z2050,Z6100,Z2050,Z2050⟩,⟨(R u113 Z2947 113),(R (R Z6777 u68 68) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R (R Z4190 u20 20) u84 84),Z7642,(R (R Z481 u12 12) u42 42)⟩,⟨Z1305,Z5315,Z1305,Z1305⟩,⟨Z2248,(R Z6227 u118 118),Z2248,Z2248⟩,⟨(R u127 Z3153 127),Z6908,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z697,Z4696,Z7777,Z697⟩,⟨Z1518,(R Z5563 u90 90),Z1518,Z1518⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6464,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),Z7069,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R Z7238 u98 98),(R u1 Z42 1)⟩,⟨Z917,(R (R Z5069 u20 20) u84 84),Z917,Z917⟩,⟨(R Z1892 u38 38),(R (R Z5991 u68 68) u98 98),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2712 49),(R Z6647 u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z294,Z3810,(R (R Z7451 u98 98) u118 118),Z294⟩,⟨(R Z1177 u88 88),(R (R (R Z5232 u20 20) u84 84) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2104 u42 42),(R Z6132 u98 98),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z2997 106),(R Z6821 u68 68),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4238 u20 20) u84 84),Z7678,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1388,(R Z5379 u100 100),Z1388,Z1388⟩,⟨Z2301,Z6270,Z2301,Z2301⟩,⟨Z3200,Z6966,Z3200,Z3200⟩⟩,⟨⟨Z717,(R (R Z4772 u20 20) u84 84),Z7826,Z717⟩,⟨(R Z1549 u90 90),Z5726,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2501,Z6504,Z2501,Z2501⟩,⟨Z3320,Z7107,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,Z7258,(R u65 Z127 65)⟩,⟨Z1045,(R Z5128 u100 100),Z1045,Z1045⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R Z6024 u68 68) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨(R Z2779 u38 38),Z6687,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z349,Z3860,Z7572,Z349⟩,⟨Z1235,(R (R Z5262 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u106 Z2166 106),Z6168,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u127 Z3056 127),(R (R Z6841 u68 68) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z614 76),(R (R Z4383 u90 90) u100 100),Z7704,(R u76 Z614 76)⟩,⟨Z1447,Z5432,Z1447,Z1447⟩,⟨Z2345,(R Z6311 u98 98),Z2345,Z2345⟩,⟨(R u63 Z3233 63),(R Z6995 u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4791,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1644,(R Z5774 u100 100),Z1644,Z1644⟩,⟨(R u113 Z2528 113),(R Z6542 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,(R Z7131 u98 98),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3694,(R Z7285 u118 118),(R u1 Z207 1)⟩,⟨(R u24 Z1078 24),(R (R Z5193 u20 20) u84 84),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2016,(R Z6063 u98 98),Z2016,Z2016⟩,⟨(R u24 Z2869 24),(R Z6736 u68 68),(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R u1 Z414 1),Z3885,Z7599,(R u1 Z414 1)⟩,⟨Z1289,(R (R Z5291 u20 20) u84 84),Z1289,Z1289⟩,⟨Z2193,Z6199,Z2193,Z2193⟩,⟨(R u116 Z3106 116),(R Z6877 u68 68),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4560 u100 100),(R (R Z7739 u98 98) u118 118),(R u79 Z658 79)⟩,⟨Z1497,(R (R Z5522 u90 90) u100 100),Z1497,Z1497⟩,⟨(R u106 Z2381 106),Z6416,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3255 127),Z7040,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4825 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5832,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2551 49),(R Z6567 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3467,(R Z7172 u118 118),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,Z7221,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4892,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1820,(R Z5963 u68 68),Z1820,Z1820⟩,⟨(R u116 Z2684 116),Z6612,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u102 Z277 102),Z3747,(R Z7421 u118 118),(R u102 Z277 102)⟩,⟨Z1119,(R (R Z5217 u20 20) u84 84),Z1119,Z1119⟩,⟨(R u102 Z2058 102),Z6107,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u113 Z2956 113),(R (R Z6791 u68 68) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R (R (R Z4197 u20 20) u84 84) u90 90),(R Z7647 u98 98),(R (R Z485 u12 12) u42 42)⟩,⟨Z1311,(R Z5329 u90 90),Z1311,Z1311⟩,⟨(R (R Z2266 u12 12) u42 42),Z6232,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u127 Z3164 127),(R Z6915 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z705,Z4716,Z7787,Z705⟩,⟨Z1528,(R Z5583 u90 90),Z1528,Z1528⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6476,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),Z7076,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,Z7242,(R u65 Z66 65)⟩,⟨(R Z940 u20 20),Z5085,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,(R Z5999 u68 68),Z1897,Z1897⟩,⟨(R u113 Z2739 113),Z6656,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3816,Z7461,(R u15 Z315 15)⟩,⟨(R u24 Z1185 24),(R (R (R Z5237 u20 20) u84 84) u100 100),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2109,Z6140,Z2109,Z2109⟩,⟨(R u106 Z3008 106),(R (R Z6827 u68 68) u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4243 u20 20) u84 84),(R Z7688 u98 98),(R u79 Z555 79)⟩,⟨Z1393,Z5404,Z1393,Z1393⟩,⟨Z2318,Z6278,Z2318,Z2318⟩,⟨Z3210,Z6973,Z3210,Z3210⟩⟩,⟨⟨Z721,(R (R Z4778 u20 20) u84 84),(R Z7844 u118 118),Z721⟩,⟨Z1553,Z5739,Z1553,Z1553⟩,⟨Z2505,Z6519,Z2505,Z2505⟩,⟨Z3327,Z7111,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3661,Z7264,(R Z139 u68 68)⟩,⟨Z1052,Z5144,Z1052,Z1052⟩,⟨Z1980,Z6031,Z1980,Z1980⟩,⟨(R u63 Z2826 63),Z6699,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u24 Z367 24),Z3864,(R Z7578 u98 98),(R u24 Z367 24)⟩,⟨Z1256,(R (R Z5266 u20 20) u84 84),Z1256,Z1256⟩,⟨(R u106 Z2174 106),Z6176,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u127 Z3063 127),(R Z6849 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z618,(R Z4399 u90 90),Z7714,Z618⟩,⟨Z1470,(R Z5454 u100 100),Z1470,Z1470⟩,⟨Z2352,Z6332,Z2352,Z2352⟩,⟨(R u63 Z3239 63),Z7008,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4796,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1655,(R Z5781 u100 100),Z1655,Z1655⟩,⟨(R u113 Z2532 113),(R Z6546 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3417,(R Z7143 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3701,(R Z7292 u118 118),(R u65 Z225 65)⟩,⟨Z1083,(R (R Z5197 u20 20) u84 84),Z1083,Z1083⟩,⟨Z2028,Z6071,Z2028,Z2028⟩,⟨(R u116 Z2891 116),(R Z6747 u68 68),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3996 u90 90),Z7617,(R u1 Z426 1)⟩,⟨Z1293,(R (R Z5302 u20 20) u84 84),Z1293,Z1293⟩,⟨Z2205,Z6204,Z2205,Z2205⟩,⟨Z3113,Z6889,Z3113,Z3113⟩⟩,⟨⟨Z671,(R Z4584 u100 100),(R Z7748 u98 98),Z671⟩,⟨Z1503,(R Z5534 u90 90),Z1503,Z1503⟩,⟨(R u106 Z2386 106),Z6430,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3259 127),Z7044,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4855,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1765,Z5854,Z1765,Z1765⟩,⟨Z2594,Z6576,Z2594,Z2594⟩,⟨Z3493,Z7189,Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32946 ok32946)
