import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s31214 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326257) (lf 127550328602660) (lf 57349)) (node (lf 1368227) (lf 1135002774548742190) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 7084333443002902364200) (lf 15772278987) (lf 15772278987)) (node (lf 1941733) (lf 1004418177570586674) (lf 1941733) (lf 1941733))) (node (node (lf 79790579942186610048679940) (lf 3408225) (lf 9002893906963499352106) (lf 79790579942186610048679940)) (node (lf 12684976269) (lf 1008923977362178134) (lf 12684976269) (lf 12684976269)) (node (lf 990910679371776148) (lf 9298086850338686091310) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16712114419) (lf 1098993770618060882) (lf 16712114419) (lf 16712114419))) (node (node (lf 12013707411) (lf 136352529055779) (lf 1044938474622779448) (lf 12013707411)) (node (lf 16376103060) (lf 1080963973643681808) (lf 16376103060) (lf 16376103060)) (node (lf 1827035) (lf 9298239996915272777818) (lf 1827035) (lf 1827035)) (node (lf 16846315707) (lf 7748515291257270468616) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129237069837) (lf 864780749122306076) (lf 134153975529546) (lf 51129237069837)) (node (lf 12953559197) (lf 864793387331960856) (lf 12953559197) (lf 12953559197)) (node (lf 16040911047) (lf 9932890132) (lf 16040911047) (lf 16040911047)) (node (lf 17249018097) (lf 882786895388770324) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335431) (lf 3350935) (lf 15838576676) (lf 1335431)) (node (lf 100616656707719) (lf 1080971125167358006) (lf 100616656707719) (lf 100616656707719)) (node (lf 129755929673868) (lf 8855274917277769089064) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040943791) (lf 882810542942093372) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476770955) (lf 3309933) (lf 127550328602672) (lf 11476770955)) (node (lf 61026049777679) (lf 1135039060579942512) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798002144061571222) (lf 7896071254737473241142) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147447) (lf 7231790284410349322248) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220755) (lf 105564055535632) (lf 129756868476984) (lf 1220755)) (node (lf 1107989974220161190) (lf 1117005965339246608) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1153045214564909216) (lf 105012487716872) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 114852675792889672121417788) (lf 134149546344456) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719763613) (lf 878297596123529256) (lf 134156257230956) (lf 121508719763613)) (node (lf 1581121) (lf 1117024657037197336) (lf 1581121) (lf 1581121)) (node (lf 136905372803301) (lf 122608700391460) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178765) (lf 7305757411287486660628) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3424585) (lf 118758396264486) (lf 9463472261)) (node (lf 57727649128487) (lf 1080966176089964602) (lf 57727649128487) (lf 57727649128487)) (node (lf 63228026216531) (lf 9298122875837170237480) (lf 63228026216531) (lf 63228026216531)) (node (lf 132507124990184) (lf 1099000917779185732) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1286285) (lf 3342709) (lf 13556596784) (lf 1286285)) (node (lf 62126769446959) (lf 783712100156669968) (lf 62126769446959) (lf 62126769446959)) (node (lf 9224371956933029609626) (lf 8855446063959214129210) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926621122617) (lf 1062924286098178056) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 963870385950048390) (lf 107212852920344) (lf 972886384317087812) (lf 963870385950048390)) (node (lf 32439015923739) (lf 783712100156669976) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892547) (lf 1099000913752653832) (lf 1892547) (lf 1892547)) (node (lf 974911) (lf 846753699786424332) (lf 974911) (lf 974911))) (node (node (lf 1564833) (lf 1008913530189774888) (lf 1564833) (lf 1564833)) (node (lf 1630403) (lf 7600842270470639566876) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 134153237332004) (lf 7181262891) (lf 7181262891)) (node (lf 3424537) (lf 134150351650836) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208351879) (lf 3342675) (lf 120957419880486) (lf 11208351879)) (node (lf 15570641062) (lf 1116998271643877440) (lf 15570641062) (lf 15570641062)) (node (lf 14564352149) (lf 9150404811357684154414) (lf 14564352149) (lf 14564352149)) (node (lf 16443662547) (lf 1769567) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175854089) (lf 3383707) (lf 1098999263142838320) (lf 26939175854089)) (node (lf 12282388627) (lf 1080956277062172688) (lf 12282388627) (lf 12282388627)) (node (lf 14832853149) (lf 8855446067257749012544) (lf 14832853149) (lf 14832853149)) (node (lf 1153058410315284696) (lf 118756382998536) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 6107144219) (lf 117658683621400) (lf 115462009143366) (lf 6107144219)) (node (lf 68723839311931) (lf 1116985074618007576) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778560549) (lf 122605478903828) (lf 6778560549) (lf 6778560549)) (node (lf 9445859000902036996286) (lf 972885281047347212) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6509830173) (lf 927837191689322542) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489704943750) (lf 8265006121918684200988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639371844329750628) (lf 1099000916034355242) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3195173) (lf 97859890708516) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548869) (lf 3309875) (lf 13153894436) (lf 548869)) (node (lf 1315106069458231330) (lf 864791188308672547) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 14832722117) (lf 9150368779262130241576) (lf 14832722117) (lf 14832722117)) (node (lf 7584211047) (lf 122608700391480) (lf 7584211047) (lf 7584211047))) (node (node (lf 92368171745412) (lf 3514795) (lf 115460130095146) (lf 92368171745412)) (node (lf 12617859212) (lf 1008926176385433690) (lf 12617859212) (lf 12617859212)) (node (lf 1098999269854576788) (lf 8265123225404600696878) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16980582645) (lf 1099008064269221996) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013756563) (lf 13086425104) (lf 13288128568) (lf 12013756563)) (node (lf 31339772698647) (lf 1008908577555300368) (lf 31339772698647) (lf 31339772698647)) (node (lf 1585337444088922204) (lf 9298276029010826690656) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 9298289549712696230074) (lf 972886380290555912) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569877) (lf 963859940924637212) (lf 120960372670546) (lf 51131384569877)) (node (lf 139101174472861) (lf 927847081589604376) (lf 139101174472861) (lf 139101174472861)) (node (lf 15503777959) (lf 1062972117538930708) (lf 15503777959) (lf 15503777959)) (node (lf 17248952513) (lf 91269397528596) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597587) (lf 3473729) (lf 120960775323684) (lf 1597587)) (node (lf 6715398561535624495238) (lf 864793387331960867) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1695823) (lf 7896071247040891846696) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 909834889686761540) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624500363) (lf 3408241) (lf 1062952873400696880) (lf 13624500363)) (node (lf 91277957943849737030778894) (lf 95660598820880) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16711885015) (lf 9298023804341949300790) (lf 16711885015) (lf 16711885015)) (node (lf 7986667575) (lf 972858892499451912) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 117660831105040) (lf 108864268189756) (lf 1237015)) (node (lf 35737953558569) (lf 1117010363385823248) (lf 35737953558569) (lf 35737953558569)) (node (lf 827459) (lf 891817738707189768) (lf 827459) (lf 827459)) (node (lf 9445872513900345131228) (lf 990910674404868104) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117414157133615939724) (lf 878304193193394216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96718788228421268288176160) (lf 6862945485923151052828) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1117024664621465828) (lf 122609103093796) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326221) (lf 8117414150532183326740) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 3260747) (lf 1044926379994841126) (lf 13221601413)) (node (lf 31339370061861) (lf 1135014320964337722) (lf 31339370061861) (lf 31339370061861)) (node (lf 12470512451469747699730) (lf 9298140890235679752232) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1990771) (lf 1004418178912763974) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 3449251) (lf 14093533232) (lf 5301739535)) (node (lf 62125695639569) (lf 981870486713761808) (lf 62125695639569) (lf 62125695639569)) (node (lf 53332555816989) (lf 7896134310629814681664) (lf 53332555816989) (lf 53332555816989)) (node (lf 13872528070710259515448) (lf 91268592222216) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 31338296188949) (lf 95660598911000) (lf 14497120324) (lf 31338296188949)) (node (lf 94905178124558541550600218) (lf 981870486713761816) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 76972189745164) (lf 1990851) (lf 1990851)) (node (lf 2105591) (lf 1062926485121433612) (lf 2105591) (lf 2105591))) (node (node (lf 1564827) (lf 1080971124227833896) (lf 1564827) (lf 1564827)) (node (lf 1459221259480481796) (lf 8855220867485170778140) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726059) (lf 1004411579695415334) (lf 15906726059) (lf 15906726059)) (node (lf 3391773) (lf 8707854076080038838292) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 8707854085975643488294) (lf 13356032135)) (node (lf 1400875) (lf 1135014321366990912) (lf 1400875) (lf 1400875)) (node (lf 14161584277) (lf 8855274920576303972398) (lf 14161584277) (lf 14161584277)) (node (lf 16309182643) (lf 14967079004) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035172900632860393480) (lf 3506559) (lf 972885283597484082) (lf 10035172900632860393480)) (node (lf 16308920467) (lf 837765192095219728) (lf 16308920467) (lf 16308920467)) (node (lf 15101304989) (lf 9298239982621621616704) (lf 15101304989) (lf 15101304989)) (node (lf 2056315) (lf 1098953083654111240) (lf 2056315) (lf 2056315))) (node (node (lf 6107389979) (lf 131952334995480) (lf 129755660517446) (lf 6107389979)) (node (lf 1423205656265465914) (lf 864786790262095896) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16443613413) (lf 105013292957716) (lf 16443613413) (lf 16443613413)) (node (lf 8658067553) (lf 14496661516) (lf 8658067553) (lf 8658067553))) (node (node (lf 4362346513) (lf 981880387217866798) (lf 4362346513) (lf 4362346513)) (node (lf 7046995977) (lf 9298086840443081441308) (lf 7046995977) (lf 7046995977)) (node (lf 16175177963) (lf 103360468844592) (lf 16175177963) (lf 16175177963)) (node (lf 3326245) (lf 111055640854564) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 13288128548) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 927841589735833654) (lf 1368103) (lf 1368103)) (node (lf 14832722061) (lf 7896026211044618059816) (lf 14832722061) (lf 14832722061)) (node (lf 7449927759) (lf 778296) (lf 7449927759) (lf 7449927759))) (node (node (lf 1006739467) (lf 3260771) (lf 129753781469226) (lf 1006739467)) (node (lf 129754989936780) (lf 1135026965952036954) (lf 129754989936780) (lf 129754989936780)) (node (lf 12618104422856248672278) (lf 9150593962542034059310) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549861) (lf 7231754255613330292744) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220629) (lf 92363473354768) (lf 118760812396600) (lf 1220629)) (node (lf 65424633258007) (lf 927847081589604368) (lf 65424633258007) (lf 65424633258007)) (node (lf 1585337444088922144) (lf 1004384089891045384) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 70926889558109) (lf 972888579313844232) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 85837127663781805736280084) (lf 1008895937198424092) (lf 14765719644) (lf 85837127663781805736280084)) (node (lf 532543) (lf 1116998268757737496) (lf 532543) (lf 532543)) (node (lf 8121098345) (lf 12818186276) (lf 8121098345) (lf 8121098345)) (node (lf 3187075) (lf 8707628896098669903892) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 1098999263142838308) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 927843788759089210) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12322920488879339945998) (lf 9150449844055423057960) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 111225898279995991999184944) (lf 13154115652) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 15944059559941) (lf 3506545) (lf 118760409694256) (lf 15944059559941)) (node (lf 1071961176664260774) (lf 113254932348944) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1794139) (lf 9150593966940080570422) (lf 1794139) (lf 1794139)) (node (lf 16712130743) (lf 74770549080072) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838675991) (lf 123158389325840) (lf 120958896275516) (lf 5838675991)) (node (lf 66524279136297) (lf 1135026961187029008) (lf 66524279136297) (lf 66524279136297)) (node (lf 106994141370981130044981282) (lf 12818907144) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9335178535360133824700) (lf 8707854069482969071624) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 270351) (lf 878307491728326696) (lf 270351) (lf 270351)) (node (lf 1153027620231151776) (lf 8043537106642709839900) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1117024664621465768) (lf 115461539381284) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3490065) (lf 108861583835156) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 8117414160427787976742) (lf 1006706695)) (node (lf 57728185999397) (lf 963877535526600768) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430134419) (lf 9150666016837537234984) (lf 14430134419) (lf 14430134419)) (node (lf 7852679219) (lf 14966931530) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 3219847) (lf 15838576688) (lf 11745222795)) (node (lf 11216124826914795094032) (lf 1134992876326060048) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1567305453124927516) (lf 9298086860234290741312) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 136905775554793) (lf 765686706665242632) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330428900450345598996) (lf 107214597963800) (lf 134153572876356) (lf 10330428900450345598996)) (node (lf 138001260109995) (lf 1134992876326060056) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852597349) (lf 1004413776973873164) (lf 7852597349) (lf 7852597349)) (node (lf 2056439) (lf 9395634188) (lf 2056439) (lf 2056439))) (node (node (lf 1826967) (lf 819750800632234030) (lf 1826967) (lf 1826967)) (node (lf 6912860231) (lf 9150404801462079504412) (lf 6912860231) (lf 6912860231)) (node (lf 16846250155) (lf 118758396649510) (lf 16846250155) (lf 16846250155)) (node (lf 3522845) (lf 11140382756) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1677795335) (lf 3490139) (lf 118758664699946) (lf 1677795335)) (node (lf 12550791339) (lf 1008919579315667022) (lf 12550791339) (lf 12550791339)) (node (lf 14832836757) (lf 7896071250339426730030) (lf 14832836757) (lf 14832836757)) (node (lf 68727597867109) (lf 15839256684) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1204243) (lf 92369916026920) (lf 115460666966066) (lf 1204243)) (node (lf 16443220147) (lf 1008901980485435408) (lf 16443220147) (lf 16443220147)) (node (lf 1810589) (lf 9298140911126400680014) (lf 1810589) (lf 1810589)) (node (lf 8389615675) (lf 9127264264) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 756694358065217564) (lf 8560280150977884684358) (lf 14698111123)) (node (lf 106115557187741) (lf 1135002771930857496) (lf 106115557187741) (lf 106115557187741)) (node (lf 7449944167) (lf 846758098034458644) (lf 7449944167) (lf 7449944167)) (node (lf 8658034753) (lf 134149814779916) (lf 8658034753) (lf 8658034753))) (node (node (lf 15100813469) (lf 1080959575597105187) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 9298140883638609985564) (lf 1663051) (lf 1663051)) (node (lf 1941739) (lf 778288) (lf 1941739) (lf 1941739)) (node (lf 3309863) (lf 120952453464100) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 14093533220) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 981891933365026870) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906414733) (lf 9297978760649094119464) (lf 15906414733) (lf 15906414733)) (node (lf 16175194343) (lf 120952453587000) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885902347) (lf 3178861) (lf 118759201587248) (lf 2885902347)) (node (lf 26941189349391) (lf 1135030262339436640) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311441649815) (lf 9298276001523035996206) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 8117197971152999383048) (lf 2023543) (lf 2023543))) (node (node (lf 1243006692703223812) (lf 100066497314832) (lf 14764703800) (lf 1243006692703223812)) (node (lf 93696104730988573316399126) (lf 1080969471201902608) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1153045214564942040) (lf 105012487651336) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 68726792364093) (lf 14496628744) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914386186389) (lf 1116999920441557020) (lf 127558113624156) (lf 103914386186389)) (node (lf 1581247) (lf 1135026961187029016) (lf 1581247) (lf 1581247)) (node (lf 108807751488355205487820840) (lf 12818251812) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3285391) (lf 990873288056373268) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 801731996492890150) (lf 4630618117)) (node (lf 22542605918217) (lf 981886984287633466) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998050958) (lf 9150512894450206359592) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132188991536) (lf 990899682979577924) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1206980094371930116) (lf 3195253) (lf 13288128560) (lf 1206980094371930116)) (node (lf 35737416622121) (lf 131948911722512) (lf 35737416622121) (lf 35737416622121)) (node (lf 138003407790235) (lf 8265006138411358617658) (lf 138003407790235) (lf 138003407790235)) (node (lf 16577781943) (lf 945830694041714696) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 136352529055760) (lf 8117513251714218213436) (lf 14429642899)) (node (lf 66524816023577) (lf 1117024657037197328) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876163) (lf 118756383383560) (lf 1876163) (lf 1876163)) (node (lf 1056831) (lf 666609713886167052) (lf 1056831) (lf 1056831))) (node (node (lf 86441664369572614215221262) (lf 963877533915988008) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 581699) (lf 9297915703657241051164) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 122610311200804) (lf 7315742763) (lf 7315742763)) (node (lf 3293461) (lf 14496727060) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9597689991) (lf 3195219) (lf 111061815083046) (lf 9597689991)) (node (lf 57727649128457) (lf 1008913531800387648) (lf 57727649128457) (lf 57727649128457)) (node (lf 8929206034056095482002) (lf 7600878309163263246382) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 14093639762) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892968591) (lf 3441021) (lf 120960775323696) (lf 13892968591)) (node (lf 11289920815357227327522) (lf 864783491727163408) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 15101305051) (lf 9298122889031309770816) (lf 15101305051) (lf 15101305051)) (node (lf 136905641238745) (lf 846751500763267080) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1269787) (lf 105564055535640) (lf 8560280149878373056580) (lf 1269787)) (node (lf 9224227824150619963546) (lf 864783491727163416) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693637) (lf 1062954524816015372) (lf 7315693637) (lf 7315693637)) (node (lf 2023647) (lf 846753699786588172) (lf 2023647) (lf 2023647))) (node (node (lf 1318945) (lf 864786790262095907) (lf 1318945) (lf 1318945)) (node (lf 1035945575865442498) (lf 9150422815860589019164) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68727060930667) (lf 891817740988891178) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473695) (lf 846770192460890148) (lf 3473695) (lf 3473695)))) (node (node (node (lf 22541666230281) (lf 3293533) (lf 103365502009386) (lf 22541666230281)) (node (lf 15772115115) (lf 1135020366734786638) (lf 15772115115) (lf 15772115115)) (node (lf 16443482309) (lf 9150449847353957941294) (lf 16443482309) (lf 16443482309)) (node (lf 1675405039932162148) (lf 16375513183) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 5570224147) (lf 107215269134371) (lf 129754318340146) (lf 5570224147)) (node (lf 16376103090) (lf 864791188308672528) (lf 16376103090) (lf 16376103090)) (node (lf 778331) (lf 9150593984532266614870) (lf 778331) (lf 778331)) (node (lf 16980599019) (lf 972880882732335112) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618171440365453450) (lf 819744752848519196) (lf 14497169482) (lf 8043618171440365453450)) (node (lf 16980091067) (lf 1008906378532012056) (lf 16980091067) (lf 16980091067)) (node (lf 16040927463) (lf 1004411578487455764) (lf 16040927463) (lf 16040927463)) (node (lf 17249050873) (lf 8560280119092047478796) (lf 17249050873) (lf 17249050873))) (node (node (lf 303139) (lf 1116988373152940067) (lf 303139) (lf 303139)) (node (lf 12175328513094792527882) (lf 9298239962830412316700) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980517101) (lf 882810542271004722) (lf 16980517101) (lf 16980517101)) (node (lf 3359023) (lf 11945787428) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90117) (lf 3162419) (lf 882808885621522468) (lf 90117)) (node (lf 1400995) (lf 1135014320159031342) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 7895990182247599030312) (lf 13893197963) (lf 13893197963)) (node (lf 2072813) (lf 118760075051058) (lf 2072813) (lf 2072813))) (node (node (lf 92368171745412) (lf 3440993) (lf 108863060230186) (lf 92368171745412)) (node (lf 15906349227) (lf 1080981571400237142) (lf 15906349227) (lf 15906349227)) (node (lf 1098999269854691476) (lf 8855401021365870575662) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16980549875) (lf 1099000918718709842) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161191059) (lf 2349006864) (lf 13153894456) (lf 14161191059)) (node (lf 1499191) (lf 1116992771199516688) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 9298276025712291807322) (lf 1827031) (lf 1827031)) (node (lf 16846250203) (lf 972885280778911752) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129505521685) (lf 878307490923020316) (lf 990910678834053194) (lf 51129505521685)) (node (lf 16980123837) (lf 1080966172666970136) (lf 16980123837) (lf 16980123837)) (node (lf 16040911015) (lf 14966489108) (lf 16040911015) (lf 16040911015)) (node (lf 17249018081) (lf 9932406804) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597575) (lf 3375425) (lf 16375513124) (lf 1597575)) (node (lf 127005875314855) (lf 1116999922186387510) (lf 127005875314855) (lf 127005875314855)) (node (lf 129757137682572) (lf 9150422822457658785832) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040911055) (lf 12819333180) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624254603) (lf 3342701) (lf 882808885621522480) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 1135043458626453624) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9076798002144061472918) (lf 8265006136212335362102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986896951) (lf 7453151213295266594824) (lf 7986896951) (lf 7986896951))) (node (node (lf 10537312389) (lf 107215269134352) (lf 1062970465587003448) (lf 10537312389)) (node (lf 1107989974220161174) (lf 1135020364117164048) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 843877) (lf 122604673761288) (lf 843877) (lf 843877)) (node (lf 114852675792886373586534460) (lf 8560235080896750436360) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6936696433977169445004) (lf 819747502097350696) (lf 8707854110164899299410) (lf 6936696433977169445004)) (node (lf 35738222010417) (lf 1135039055815114776) (lf 35738222010417) (lf 35738222010417)) (node (lf 132506789388457) (lf 108864469516324) (lf 132506789388457) (lf 132506789388457)) (node (lf 3244301) (lf 7453331363877431509012) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3457353) (lf 990883183661023270) (lf 10000343173)) (node (lf 31338833174537) (lf 1080971125435793466) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033618214931) (lf 8265123222106065813544) (lf 50033618214931) (lf 50033618214931)) (node (lf 140753663541484) (lf 13289119814) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1171471) (lf 3252619) (lf 118760812396592) (lf 1171471)) (node (lf 62125695688721) (lf 819740897712504848) (lf 62125695688721) (lf 62125695688721)) (node (lf 9224371956382669815962) (lf 9298167921729048674362) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66528306077753) (lf 1098953083654012936) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13745439023113) (lf 92361661374488) (lf 111063828348996) (lf 13745439023113)) (node (lf 67623924949035) (lf 819740897712504856) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892515) (lf 105012755988492) (lf 1892515) (lf 1892515)) (node (lf 909375) (lf 882782497342259212) (lf 909375) (lf 909375))) (node (node (lf 1826977) (lf 1080956277062172707) (lf 1826977) (lf 1826977)) (node (lf 1663171) (lf 7895990175650529263644) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 134155384815652) (lf 16040960235) (lf 16040960235)) (node (lf 3473689) (lf 8117513229723985657876) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 127554489745446) (lf 13355835527)) (node (lf 127554691580040) (lf 1116998268757762112) (lf 127554691580040) (lf 127554691580040)) (node (lf 14832787653) (lf 9297978763947629002798) (lf 14832787653) (lf 14832787653)) (node (lf 16443662515) (lf 1827032) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175837705) (lf 3408255) (lf 1099008059235991600) (lf 26939175837705)) (node (lf 16308953267) (lf 1116985074618007568) (lf 16308953267) (lf 16308953267)) (node (lf 16980353243) (lf 9150593972437638709312) (lf 16980353243) (lf 16980353243)) (node (lf 1121531563521933528) (lf 990866690986606600) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3959644179) (lf 117660831105048) (lf 14497136710) (lf 3959644179)) (node (lf 68723570860061) (lf 1134999473395925016) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906709733) (lf 747678908379611156) (lf 15906709733) (lf 15906709733)) (node (lf 2105473) (lf 9002893890470824935436) (lf 2105473) (lf 2105473))) (node (node (lf 2214797329) (lf 927848737299611694) (lf 2214797329) (lf 2214797329)) (node (lf 7047012421) (lf 8855301932278463594524) (lf 7047012421) (lf 7047012421)) (node (lf 1639378441600868458) (lf 105015306240048) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3227941) (lf 3758489636) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155655) (lf 3326259) (lf 945863679390810148) (lf 155655)) (node (lf 10773348921001831055364) (lf 864791194952532022) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15906463941) (lf 9297942731852075089960) (lf 15906463941) (lf 15906463941)) (node (lf 7584211023) (lf 108864469516344) (lf 7584211023) (lf 7584211023))) (node (node (lf 11275411590) (lf 3539297) (lf 14496907306) (lf 11275411590)) (node (lf 15839232170) (lf 1080983768276009050) (lf 15839232170) (lf 15839232170)) (node (lf 1761367) (lf 9150566940944269787182) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 1099008066416705644) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161240211) (lf 89620666875920) (lf 118760543928376) (lf 14161240211)) (node (lf 65424767508519) (lf 1080966172666970128) (lf 65424767508519) (lf 65424767508519)) (node (lf 1585320401457348640) (lf 9298276037806919712880) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2072701) (lf 8117459179931387346952) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569869) (lf 963877533110681628) (lf 127557442535506) (lf 51131384569869)) (node (lf 1548445) (lf 963875879145439256) (lf 1548445) (lf 1548445)) (node (lf 1908841) (lf 1098983322371915796) (lf 1908841) (lf 1908841)) (node (lf 17248821441) (lf 7231889370199221420052) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 129756868476964) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 864793393975787578) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 61028197556295) (lf 8043645199630836695080) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 1004413780731969604) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 1098981670956531760) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 100059182202896) (lf 96218744414351) (lf 96218744414351)) (node (lf 136904298930391) (lf 9150512902146787754038) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130803) (lf 8707529810309797806088) (lf 16712130803) (lf 16712130803))) (node (node (lf 1677910035) (lf 119857706909712) (lf 111063291478076) (lf 1677910035)) (node (lf 35737953558553) (lf 1135024762163740688) (lf 35737953558553) (lf 35737953558553)) (node (lf 876647) (lf 1004411577682149384) (lf 876647) (lf 876647)) (node (lf 9445872513900345131196) (lf 1044953869933412360) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8117414155484147122316) (lf 864783491727163427) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96718788228421268019740704) (lf 7084306414808068325404) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9150666052579048063144) (lf 1564708) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375377) (lf 107762072190996) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221666949) (lf 3293515) (lf 7231970444888118886438) (lf 13221666949)) (node (lf 26940786647049) (lf 927847087293972544) (lf 26940786647049) (lf 26940786647049)) (node (lf 12470512453668770955282) (lf 8855446054063609479208) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986913395) (lf 1099000917913403462) (lf 7986913395) (lf 7986913395))) (node (node (lf 5301723147) (lf 3506553) (lf 1769520) (lf 5301723147)) (node (lf 62126769446929) (lf 1008892084880637968) (lf 62126769446929) (lf 62126769446929)) (node (lf 68725718605853) (lf 8265069192104676802624) (lf 68725718605853) (lf 68725718605853)) (node (lf 13872496543863466164280) (lf 8560036922513145774088) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 31337759285257) (lf 95668450738200) (lf 120959433146436) (lf 31337759285257)) (node (lf 103916399648939) (lf 1008892084880637976) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990819) (lf 882810539720867852) (lf 1990819) (lf 1990819)) (node (lf 2105583) (lf 91268860657676) (lf 2105583) (lf 2105583))) (node (node (lf 1826971) (lf 1116985074618007587) (lf 1826971) (lf 1826971)) (node (lf 1613957) (lf 9150368772665060474908) (lf 1613957) (lf 1613957)) (node (lf 16040943819) (lf 12819152934) (lf 16040943819) (lf 16040943819)) (node (lf 3440925) (lf 91262686642212) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7305658333200028598407) (lf 3539287) (lf 846770192460939306) (lf 7305658333200028598407)) (node (lf 32438747488267) (lf 963883583041880142) (lf 32438747488267) (lf 32438747488267)) (node (lf 16443400341) (lf 9150422825756193669166) (lf 16443400341) (lf 16443400341)) (node (lf 9224480056519836713138) (lf 15570821224) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035244966473436872716) (lf 3539327) (lf 108863597101106) (lf 10035244966473436872716)) (node (lf 133603213598867) (lf 864786790262095888) (lf 133603213598867) (lf 133603213598867)) (node (lf 16980386013) (lf 9298276011418640646208) (lf 16980386013) (lf 16980386013)) (node (lf 8389615731) (lf 972875385174114312) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550643867) (lf 131954482479128) (lf 134153707094086) (lf 12550643867)) (node (lf 1423205656265465884) (lf 1008901980485435416) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 15906676933) (lf 1004400583371014164) (lf 15906676933) (lf 15906676933)) (node (lf 8658067521) (lf 120955675049996) (lf 8658067521) (lf 8658067521))) (node (node (lf 6509830161) (lf 981891932828155950) (lf 6509830161) (lf 6509830161)) (node (lf 1477237857080344584) (lf 9298122869240100470812) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 16175177963) (lf 107764957872176) (lf 16175177963) (lf 16175177963)) (node (lf 3162407) (lf 393252) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 118760543928356) (lf 1106053)) (node (lf 30239724216359) (lf 927848737836482614) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906463885) (lf 8264961092519480180776) (lf 15906463885) (lf 15906463885)) (node (lf 7449927727) (lf 1826872) (lf 7449927727) (lf 7449927727))) (node (node (lf 2885787659) (lf 3309923) (lf 134151828045866) (lf 2885787659)) (node (lf 15839232140) (lf 1080987066810892384) (lf 15839232140) (lf 15839232140)) (node (lf 12618104422856248573974) (lf 9298167915131978907694) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980549861) (lf 76974940848136) (lf 16980549861) (lf 16980549861))) (node (node (lf 15944596496403) (lf 107213658325008) (lf 990902974870536248) (lf 15944596496403)) (node (lf 65424633159703) (lf 963875879145439248) (lf 65424633159703) (lf 65424633159703)) (node (lf 141302345474265) (lf 105012487553032) (lf 141302345474265) (lf 141302345474265)) (node (lf 68727329366109) (lf 8117477194329896861704) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280076) (lf 1008913529384468508) (lf 15571026024) (lf 85837127663781805736280076)) (node (lf 516155) (lf 1135012667535654936) (lf 516155) (lf 516155)) (node (lf 66528037642281) (lf 14965669924) (lf 66528037642281) (lf 66528037642281)) (node (lf 3219847) (lf 846758097833033748) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 765703199339659302) (lf 4630585349)) (node (lf 1384489) (lf 927848738104918074) (lf 1384489) (lf 1384489)) (node (lf 12322920488879339913230) (lf 9298023796645367906344) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13577312605488510992432) (lf 14966882372) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1206973497100812292) (lf 3539313) (lf 990899676335603760) (lf 1206973497100812292)) (node (lf 1071961176664260750) (lf 117653515730960) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398278219) (lf 9150666024534118629430) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577880279) (lf 882780298319003656) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691175955) (lf 131952334995472) (lf 127555966140476) (lf 3691175955)) (node (lf 66524279136281) (lf 1080987063388209168) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892581) (lf 9127583752) (lf 1892581) (lf 1892581)) (node (lf 9445872510601273245884) (lf 9003001974662858768392) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 221207) (lf 927833893154439208) (lf 221207) (lf 221207)) (node (lf 140750441922720) (lf 8264898035527627112476) (lf 140750441922720) (lf 140750441922720)) (node (lf 1117024664621449384) (lf 122609640030244) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3522833) (lf 7748524305053594992660) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3490127) (lf 8707709970787567370278) (lf 2617319431)) (node (lf 57727112224777) (lf 981890282822516800) (lf 57727112224777) (lf 57727112224777)) (node (lf 16309248211) (lf 9298239969427482083368) (lf 16309248211) (lf 16309248211)) (node (lf 7986896979) (lf 1062972121162809418) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892706443) (lf 3375485) (lf 16375513136) (lf 13892706443)) (node (lf 11216124835161333628944) (lf 783718697226534928) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1567320846287716380) (lf 8265105220901695832128) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 136905775456473) (lf 93467615510536) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10330428896601853558792) (lf 102265520603160) (lf 9002956971651933814852) (lf 10330428896601853558792)) (node (lf 7010609527555859234970) (lf 783718697226534936) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258181) (lf 12818939916) (lf 7047258181) (lf 7047258181)) (node (lf 2056431) (lf 118756651433996) (lf 2056431) (lf 2056431))) (node (node (lf 1564815) (lf 878301994572759086) (lf 1564815) (lf 1564815)) (node (lf 5302181895) (lf 7084387479601361141788) (lf 5302181895) (lf 5302181895)) (node (lf 15772246187) (lf 1099000915765919782) (lf 15772246187) (lf 15772246187)) (node (lf 3359007) (lf 1044926379994693668) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13745036271621) (lf 3178845) (lf 97867943788586) (lf 13745036271621)) (node (lf 11745452171) (lf 1080977171206242382) (lf 11745452171) (lf 11745452171)) (node (lf 16443449541) (lf 8043645202929371578414) (lf 16443449541) (lf 16443449541)) (node (lf 13724936103172250681444) (lf 15838576735) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1812111379) (lf 107214061027363) (lf 14496972850) (lf 1812111379)) (node (lf 16443138197) (lf 1080959575597105168) (lf 16443138197) (lf 16443138197)) (node (lf 16980353181) (lf 9298167932724164952142) (lf 16980353181) (lf 16980353181)) (node (lf 8255332443) (lf 118756383064072) (lf 8255332443) (lf 8255332443))) (node (node (lf 12550627467) (lf 878294296783290396) (lf 8707854103567829532742) (lf 12550627467)) (node (lf 139101174472891) (lf 837769590141796376) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047274567) (lf 882810540257738772) (lf 7047274567) (lf 7047274567)) (node (lf 8657969249) (lf 8707809035685718540300) (lf 8657969249) (lf 8657969249))) (node (node (lf 15101075617) (lf 1080959579020197934) (lf 15101075617) (lf 15101075617)) (node (lf 50033081278475) (lf 8855446047466539712540) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175177957) (lf 115461539381296) (lf 16175177957) (lf 16175177957)) (node (lf 3162411) (lf 127550328537124) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 1769508) (lf 1597573)) (node (lf 100617059377319) (lf 1008906383028650038) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906611341) (lf 7084387486198430908456) (lf 15906611341) (lf 15906611341)) (node (lf 16175194319) (lf 129757338239032) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033517067) (lf 3195245) (lf 103358120001584) (lf 5033517067)) (node (lf 26941189316623) (lf 1135030264486920288) (lf 26941189316623) (lf 26941189316623)) (node (lf 118211661586583) (lf 7084387493895012302902) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147507) (lf 8707493781512778776584) (lf 8121147507) (lf 8121147507))) (node (node (lf 1243008891726479364) (lf 107214597963792) (lf 15570108472) (lf 1243008891726479364)) (node (lf 100617327796375) (lf 1116998268757737488) (lf 100617327796375) (lf 100617327796375)) (node (lf 1013431976714764448) (lf 122604673695752) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 114852675792889672658419804) (lf 120955406614536) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88521223348365) (lf 1134996726765027356) (lf 129757136912476) (lf 88521223348365)) (node (lf 1564859) (lf 1080987063388209176) (lf 1564859) (lf 1564859)) (node (lf 136905372803303) (lf 14965735460) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293443) (lf 1062930883168043028) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 91263223595046) (lf 2483200005)) (node (lf 57727112241189) (lf 981891933633462330) (lf 57727112241189) (lf 57727112241189)) (node (lf 1071978770998018190) (lf 8265105207707556298792) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507192107241) (lf 1062957277017636932) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537246859) (lf 3228021) (lf 118760543928368) (lf 10537246859)) (node (lf 26941189333009) (lf 136347495104528) (lf 26941189333009) (lf 26941189333009)) (node (lf 9224371956933029675210) (lf 8855301948771138011194) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577650871) (lf 118756382900232) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 138549404860432) (lf 8560280145480326545468) (lf 12282159239)) (node (lf 66524279021593) (lf 1135039055815114768) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876131) (lf 1062954524547579912) (lf 1876131) (lf 1876131)) (node (lf 1007735) (lf 7231790286609372577804) (lf 1007735) (lf 1007735))) (node (node (lf 1319067) (lf 981877088682983464) (lf 1319067) (lf 1319067)) (node (lf 614467) (lf 6715398554930970476572) (lf 614467) (lf 614467)) (node (lf 7449960523) (lf 127556167467044) (lf 7449960523) (lf 7449960523)) (node (lf 3326229) (lf 120956211920916) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10134560903) (lf 3227987) (lf 8707773021182350671910) (lf 10134560903)) (node (lf 57728185999369) (lf 1080969474624847936) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832836819) (lf 7896026214343152943150) (lf 14832836819) (lf 14832836819)) (node (lf 111830139851395719213236274) (lf 14966997074) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 927837190347636870) (lf 3506557) (lf 129756868476976) (lf 927837190347636870)) (node (lf 11289920813158002606098) (lf 927833887449874448) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123709890977949) (lf 8265123235300205346880) (lf 123709890977949) (lf 123709890977949)) (node (lf 141303956185305) (lf 882780298319101960) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1946378259) (lf 105557613084696) (lf 8707854102468317904964) (lf 1946378259)) (node (lf 9224227823600260169882) (lf 927833887449874456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693605) (lf 1062972117002059788) (lf 7315693605) (lf 7315693605)) (node (lf 2023615) (lf 9395699724) (lf 2023615) (lf 2023615))) (node (node (lf 2214830105) (lf 864786796906020910) (lf 2214830105) (lf 2214830105)) (node (lf 963883583311200390) (lf 7600923335263932383260) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727060930661) (lf 12819185706) (lf 68727060930661) (lf 68727060930661)) (node (lf 3490079) (lf 909820588183601188) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1677860873) (lf 3342685) (lf 107763548586026) (lf 1677860873)) (node (lf 15771984011) (lf 1135020368882270286) (lf 15771984011) (lf 15771984011)) (node (lf 14832672917) (lf 9298023799943902789678) (lf 14832672917) (lf 14832672917)) (node (lf 1675407238955417700) (lf 16376389748) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5570256915) (lf 105564055560256) (lf 134152364916786) (lf 5570256915)) (node (lf 134153036513428) (lf 927841584031383568) (lf 134153036513428) (lf 134153036513428)) (node (lf 778327) (lf 9150666042126304673878) (lf 778327) (lf 778327)) (node (lf 16980599003) (lf 8560136001704948105224) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 878301993364799516) (lf 120959835799626) (lf 1286173)) (node (lf 12685107357) (lf 1080963973643681816) (lf 12685107357) (lf 12685107357)) (node (lf 16577798375) (lf 1004413777510744084) (lf 16577798375) (lf 16577798375)) (node (lf 17249050865) (lf 8707854071681992327180) (lf 17249050865) (lf 17249050865))) (node (node (lf 319523) (lf 1116988376039227438) (lf 319523) (lf 319523)) (node (lf 12175328519691862294538) (lf 9298275991627431346204) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1974509) (lf 1004410480989077554) (lf 1974509) (lf 1974509)) (node (lf 3178801) (lf 103358120001572) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155653) (lf 3195187) (lf 12616957988) (lf 155653)) (node (lf 1466531) (lf 837769597188259894) (lf 1466531) (lf 1466531)) (node (lf 15772377291) (lf 8264925063722461151272) (lf 15772377291) (lf 15772377291)) (node (lf 1957999) (lf 1099000916571226162) (lf 1957999) (lf 1957999))) (node (node (lf 9195012228) (lf 3473761) (lf 111062083518506) (lf 9195012228)) (node (lf 15906201741) (lf 1135024766928781398) (lf 15906201741) (lf 15906201741)) (node (lf 1098997070428668052) (lf 9150548926545760272430) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2007283) (lf 127557845188703) (lf 2007283) (lf 2007283))) (node (node (lf 12013723795) (lf 10938941456) (lf 118760409694264) (lf 12013723795)) (node (lf 31339772796967) (lf 1135007169977434128) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 9150666047623862812768) (lf 1827023) (lf 1827023)) (node (lf 16846250171) (lf 9002893888271801679880) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537050976269) (lf 927831143905607708) (lf 9003002010946742485066) (lf 33537050976269)) (node (lf 12953559197) (lf 1116994970222805016) (lf 12953559197) (lf 12953559197)) (node (lf 16577781959) (lf 1004418175557320724) (lf 16577781959) (lf 16577781959)) (node (lf 17249018049) (lf 990873288056274964) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1204363) (lf 3408193) (lf 990907372917112868) (lf 1204363)) (node (lf 100617059360903) (lf 1135007172595253302) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062970471896088716) (lf 9297996775047603634216) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040911023) (lf 1004418178241675324) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 3285391) (lf 12616958000) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 85763786211344) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798001593970114710) (lf 8855301946572114755638) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 81372987424776) (lf 7986798679) (lf 7986798679))) (node (node (lf 1286293) (lf 113260637044752) (lf 107764756545596) (lf 1286293)) (node (lf 1107989974220062870) (lf 1008923970718318608) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 876645) (lf 882810539452432392) (lf 876645) (lf 876645)) (node (lf 139105067245757) (lf 8707809033486695284744) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8117288054694580748428) (lf 878301994170105896) (lf 1062970472834891868) (lf 8117288054694580748428)) (node (lf 96718788228421268288241712) (lf 6420223628153316507676) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 136904835899561) (lf 122608834625572) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260685) (lf 7748479269057321205780) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221568645) (lf 3162443) (lf 97867675353126) (lf 13221568645)) (node (lf 57728185999399) (lf 1116999922454822970) (lf 57728185999399) (lf 57728185999399)) (node (lf 12470512453668972421186) (lf 8855419032465845207080) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 140753663541480) (lf 13288333382) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1140973575) (lf 3375481) (lf 990902974870536240) (lf 1140973575)) (node (lf 35737416572945) (lf 837755296490422288) (lf 35737416572945) (lf 35737416572945)) (node (lf 1810525) (lf 9298239979323086733370) (lf 1810525) (lf 1810525)) (node (lf 13872528070710259515496) (lf 747672308692598792) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 31337759301653) (lf 92363473354776) (lf 972888583340376132) (lf 31337759301653)) (node (lf 94905178124558541550665770) (lf 837755296490422296) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990891) (lf 122604942032908) (lf 1990891) (lf 1990891)) (node (lf 115457138689183988937637950) (lf 9395535884) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269911) (lf 1080956280485314600) (lf 1269911) (lf 1269911)) (node (lf 1728707) (lf 8043564128240474112028) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 122606686961702) (lf 16846266603) (lf 16846266603)) (node (lf 3490073) (lf 8707809040083765051412) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 129753513033766) (lf 11208417415)) (node (lf 127554691580040) (lf 1116999922857476160) (lf 127554691580040) (lf 127554691580040)) (node (lf 16443482323) (lf 7084387489496965791790) (lf 16443482323) (lf 16443482323)) (node (lf 16577880243) (lf 14765514844) (lf 16577880243) (lf 16577880243))) (node (node (lf 26940249612301) (lf 3441023) (lf 103366038880306) (lf 26940249612301)) (node (lf 12550824083) (lf 1134999473395925008) (lf 12550824083) (lf 12550824083)) (node (lf 1843421) (lf 9298167925027583557696) (lf 1843421) (lf 1843421)) (node (lf 1153058410315186392) (lf 1044909887320358920) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3959644171) (lf 119859854393368) (lf 120959567364166) (lf 3959644171)) (node (lf 68723839311901) (lf 819750793317302296) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443580645) (lf 1004393986301149204) (lf 16443580645) (lf 16443580645)) (node (lf 8658067577) (lf 108861046964236) (lf 8658067577) (lf 8658067577))) (node (node (lf 4362346521) (lf 963865988708352046) (lf 4362346521) (lf 4362346521)) (node (lf 4765294601) (lf 9150449837458353291292) (lf 4765294601) (lf 4765294601)) (node (lf 1639378441399517284) (lf 12818251824) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3260709) (lf 103358119936036) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 118760409694244) (lf 155659)) (node (lf 10773348921001831055364) (lf 864791188510081078) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13624713357) (lf 7084369471799921393704) (lf 13624713357) (lf 13624713357)) (node (lf 7584210991) (lf 122608834625592) (lf 7584210991) (lf 7584210991))) (node (node (lf 11275411588) (lf 3162467) (lf 120957688315946) (lf 11275411588)) (node (lf 15839084684) (lf 1117012567442522202) (lf 15839084684) (lf 15839084684)) (node (lf 65426781003847) (lf 9298140893534214635566) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114405) (lf 5460866824533992112136) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161436819) (lf 107212852920336) (lf 990900775847247928) (lf 14161436819)) (node (lf 30239992635415) (lf 1116994970222805008) (lf 30239992635415) (lf 30239992635415)) (node (lf 12987084341976450695200) (lf 860264503768612872) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727732084829) (lf 111059801817096) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 85835946946058649289785356) (lf 981874339434151964) (lf 129756465823826) (lf 85835946946058649289785356)) (node (lf 2072765) (lf 1008911876090232856) (lf 2072765) (lf 2072765)) (node (lf 66528037642341) (lf 1099000914557960212) (lf 66528037642341) (lf 66528037642341)) (node (lf 9482761497348356702400) (lf 93468420816916) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 872488965) (lf 3522881) (lf 1044956066809085988) (lf 872488965)) (node (lf 8486285992611741450374) (lf 864793387533336634) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 43435743043599) (lf 8265006128515753967656) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722695729) (lf 13153894463) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1155085) (lf 3457393) (lf 891820483057057840) (lf 1155085)) (node (lf 131403384971431) (lf 102258473893904) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711950553) (lf 8265105215404137693238) (lf 16711950553) (lf 16711950553)) (node (lf 16712130791) (lf 747672307484622856) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677910023) (lf 119859854393360) (lf 8117477222917199183932) (lf 1677910023)) (node (lf 66524816023607) (lf 1008926169741606928) (lf 66524816023607) (lf 66524816023607)) (node (lf 942183) (lf 909832137216704520) (lf 942183) (lf 942183)) (node (lf 9445872513900345000124) (lf 1062968268442927112) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117414157133615890572) (lf 864783498371137576) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115624304800) (lf 7600815248872875294748) (lf 106115624304800) (lf 106115624304800)) (node (lf 1080992019110461608) (lf 778276) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3440913) (lf 7748515297854340235284) (lf 3440913) (lf 3440913)))) (node (node (node (lf 882786900221427845) (lf 3359055) (lf 7453331373773036159014) (lf 882786900221427845)) (node (lf 57727649128485) (lf 927848738507571264) (lf 57727649128485) (lf 57727649128485)) (node (lf 14698602707) (lf 9150593959243499175976) (lf 14698602707) (lf 14698602707)) (node (lf 8255348851) (lf 13557555274) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301723143) (lf 3539321) (lf 14764703792) (lf 5301723143)) (node (lf 11215908654132681310224) (lf 1080949679992307728) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 68725987057693) (lf 8855365002464456196160) (lf 68725987057693) (lf 68725987057693)) (node (lf 13872528070710259417144) (lf 8707610875103090622472) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 84626873552489231146975240) (lf 95662008287256) (lf 127556503011396) (lf 84626873552489231146975240)) (node (lf 103916399648923) (lf 1080949679992307736) (lf 103916399648923) (lf 103916399648923)) (node (lf 8929278100447367282850) (lf 1004410478438940684) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105567) (lf 972870987395973132) (lf 2105567) (lf 2105567))) (node (node (lf 1237135) (lf 1116985074618228776) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 9297942725255005323292) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 11140849702) (lf 16040943787) (lf 16040943787)) (node (lf 3473693) (lf 91263223513124) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3359067) (lf 882798990016774186) (lf 1122313)) (node (lf 10994736874783047434250) (lf 981897979403911246) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14832836805) (lf 9297996778346138517550) (lf 14832836805) (lf 14832836805)) (node (lf 2007157) (lf 15570108511) (lf 2007157) (lf 2007157))) (node (node (lf 10035244966473436872712) (lf 13086515224) (lf 972886383109128242) (lf 10035244966473436872712)) (node (lf 8929061901273685835922) (lf 963865983540641808) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101304989) (lf 8265105228598277226574) (lf 15101304989) (lf 15101304989)) (node (lf 8389615723) (lf 846751500763332616) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698127515) (lf 136352529055768) (lf 1044953874094161990) (lf 14698127515)) (node (lf 12953559227) (lf 1080959575597105176) (lf 12953559227) (lf 12953559227)) (node (lf 1099008067021611204) (lf 105013293023252) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658034801) (lf 127552744914956) (lf 8658034801) (lf 8658034801))) (node (node (lf 6510092321) (lf 1008901984982138926) (lf 6510092321) (lf 6510092321)) (node (lf 180326886850568) (lf 8855419025868775440412) (lf 180326886850568) (lf 180326886850568)) (node (lf 16980484331) (lf 122608700391472) (lf 16980484331) (lf 16980484331)) (node (lf 3211559) (lf 115454224236580) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 13556596772) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 963877534855512118) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15906611397) (lf 8855256902879259574312) (lf 15906611397) (lf 15906611397)) (node (lf 7449731119) (lf 122609640030264) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033271307) (lf 3342691) (lf 846774590507466800) (lf 5033271307)) (node (lf 1433647) (lf 1080987068958376032) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 9150666020136072118318) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072821) (lf 7748263089678137262088) (lf 2072821) (lf 2072821))) (node (node (lf 15944596496389) (lf 95668450738192) (lf 14093533240) (lf 15944596496389)) (node (lf 93696104730989123407855638) (lf 981890277923356688) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890961569) (lf 860280996443275272) (lf 123709890961569) (lf 123709890961569)) (node (lf 68727329366077) (lf 8707773004689676255240) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736230924) (lf 1080953531236483100) (lf 15839461484) (lf 85837127663781805736230924)) (node (lf 516151) (lf 1117005965339246616) (lf 516151) (lf 516151)) (node (lf 7584161833) (lf 105015306240036) (lf 7584161833) (lf 7584161833)) (node (lf 3227907) (lf 9932505108) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 6936741474914936373286) (lf 1409392645)) (node (lf 26940786663461) (lf 963872585778118714) (lf 26940786663461) (lf 26940786663461)) (node (lf 1071978770998051014) (lf 8265069178910537269288) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577380161132323242032) (lf 945863686705791044) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1206980094371930122) (lf 3424627) (lf 1044942872669356080) (lf 1206980094371930122)) (node (lf 1071961176664227982) (lf 119852807421968) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 104576584825608357357961242) (lf 7600923351756606799930) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880247) (lf 909801896485879816) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 131954482479120) (lf 129754989428796) (lf 5838921751)) (node (lf 35737953443865) (lf 1117015860944044048) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925349) (lf 14966390792) (lf 1925349) (lf 1925349)) (node (lf 1056887) (lf 9003074032256896827400) (lf 1056887) (lf 1056887))) (node (node (lf 221199) (lf 927848736896958504) (lf 221199) (lf 221199)) (node (lf 1597507) (lf 8855193845887406506012) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 14497079332) (lf 1925227) (lf 1925227)) (node (lf 3178773) (lf 111060607123476) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764803079) (lf 3539279) (lf 107763280150566) (lf 4764803079)) (node (lf 31339370061833) (lf 981891934036115520) (lf 31339370061833) (lf 31339370061833)) (node (lf 14698569875) (lf 9298275998224501112872) (lf 14698569875) (lf 14698569875)) (node (lf 7986896947) (lf 1099000918181838922) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745222791) (lf 3391869) (lf 118761349333040) (lf 11745222791)) (node (lf 1466419) (lf 819747494782369808) (lf 1466419) (lf 1466419)) (node (lf 1567320846489067548) (lf 8855401031261475225664) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 141303956283625) (lf 801715503818473480) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10330428900450345598984) (lf 107214866432024) (lf 1044953873959944260) (lf 10330428900450345598984)) (node (lf 9224227824150620029098) (lf 819747494782369816) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258149) (lf 9396019212) (lf 7047258149) (lf 7047258149)) (node (lf 2056415) (lf 990868890009862156) (lf 2056415) (lf 2056415))) (node (node (lf 1826959) (lf 837765199141748782) (lf 1826959) (lf 1826959)) (node (lf 98531217821735768159698950) (lf 8264979100320919928860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444023324234301610) (lf 882810541734133802) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408159) (lf 1062940778772611108) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1140924421) (lf 3244381) (lf 11408965674) (lf 1140924421)) (node (lf 15772016811) (lf 1080977173353726030) (lf 15772016811) (lf 15772016811)) (node (lf 14564237461) (lf 8265006131814288850990) (lf 14564237461) (lf 14564237461)) (node (lf 13724936103172250681444) (lf 15839518828) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3422724115) (lf 95668450910254) (lf 120958225186866) (lf 3422724115)) (node (lf 16443220117) (lf 1116988373152940048) (lf 16443220117) (lf 16443220117)) (node (lf 1826911) (lf 9298140915524447191126) (lf 1826911) (lf 1826911)) (node (lf 8255135803) (lf 1044909887320424456) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111115) (lf 783715955829489692) (lf 9003056051943247773766) (lf 14698111115)) (node (lf 1548475) (lf 864791188308672536) (lf 1548475) (lf 1548475)) (node (lf 7047274535) (lf 1004410478975811604) (lf 7047274535) (lf 7047274535)) (node (lf 8657969217) (lf 990910674673303564) (lf 8657969217) (lf 8657969217))) (node (node (lf 123158188531868) (lf 1080959575597277230) (lf 123158188531868) (lf 123158188531868)) (node (lf 12175328519692063694914) (lf 9150593952646429409308) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177957) (lf 127556167467056) (lf 16175177957) (lf 16175177957)) (node (lf 3244331) (lf 129749620228132) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 14764703780) (lf 1138823)) (node (lf 96218610196615) (lf 1008913531129298998) (lf 96218610196615) (lf 96218610196615)) (node (lf 129757137682628) (lf 8043618178033072422952) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175194287) (lf 134153237332024) (lf 16175194287) (lf 16175194287))) (node (node (lf 9597722763) (lf 3244397) (lf 458800) (lf 9597722763)) (node (lf 61026184060967) (lf 1117024662070427760) (lf 61026184060967) (lf 61026184060967)) (node (lf 9076798002144061571270) (lf 9150422830154240180278) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 9002641686692668473352) (lf 8121147495) (lf 8121147495))) (node (node (lf 1243008891927830532) (lf 102265520603152) (lf 15838576696) (lf 1243008891927830532)) (node (lf 135801968418983) (lf 1135012667535654928) (lf 135801968418983) (lf 135801968418983)) (node (lf 9445746397716005191840) (lf 860285394489851912) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 114852675792889672658419772) (lf 127552476479496) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914654638229) (lf 1135014318951071772) (lf 134155183489116) (lf 103914654638229)) (node (lf 1564855) (lf 1117015860944044056) (lf 1564855) (lf 1564855)) (node (lf 132506789404841) (lf 105015977410596) (lf 132506789404841) (lf 132506789404841)) (node (lf 3318163) (lf 8117369114535909539860) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 846767993437683750) (lf 4630683653)) (node (lf 31339370061863) (lf 1008908582051905594) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092016033906830) (lf 8855401018067335692328) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419347177) (lf 1062972120760156228) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1155211) (lf 3277173) (lf 990900775847247920) (lf 1155211)) (node (lf 62125695688745) (lf 138546786795536) (lf 62125695688745) (lf 62125695688745)) (node (lf 8191345281055680184474) (lf 9150449853951027707962) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2039929) (lf 990866690986508296) (lf 2039929) (lf 2039929))) (node (node (lf 14429642887) (lf 138551552344080) (lf 108864805060676) (lf 14429642887)) (node (lf 1531963) (lf 1135043453861691408) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 1062972116733624328) (lf 1925351) (lf 1925351)) (node (lf 1007727) (lf 81373255860236) (lf 1007727) (lf 1007727))) (node (node (lf 1319063) (lf 1008898681950502947) (lf 1319063) (lf 1319063)) (node (lf 680003) (lf 6862972507520915324956) (lf 680003) (lf 680003)) (node (lf 8255266891) (lf 129755190755364) (lf 8255266891) (lf 8255266891)) (node (lf 3375385) (lf 127553281785876) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208302727) (lf 3277139) (lf 115459861659686) (lf 11208302727)) (node (lf 128104447402121) (lf 1080971125838446656) (lf 128104447402121) (lf 128104447402121)) (node (lf 14564352197) (lf 8264961095818015064110) (lf 14564352197) (lf 14564352197)) (node (lf 16577896691) (lf 1769535) (lf 16577896691) (lf 16577896691))) (node (node (lf 9346855575561) (lf 3539325) (lf 134154915053616) (lf 9346855575561)) (node (lf 11289920815357025861650) (lf 963862685005709328) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1810651) (lf 8855419045659984740416) (lf 1810651) (lf 1810651)) (node (lf 9445854497302812360920) (lf 891787497708060680) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1946378251) (lf 107215269134360) (lf 9003074065242245660740) (lf 1946378251)) (node (lf 1548349) (lf 1008898681950502936) (lf 1548349) (lf 1548349)) (node (lf 7852564549) (lf 1099000914021089292) (lf 7852564549) (lf 7852564549)) (node (lf 1958111) (lf 8560136003903971360780) (lf 1958111) (lf 1958111))) (node (node (lf 2214830097) (lf 864786790463569966) (lf 2214830097) (lf 2214830097)) (node (lf 1035941177349128326) (lf 7896071240443822080028) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788193594314408036) (lf 11409285162) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522847) (lf 11408850980) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2751602697) (lf 3318163) (lf 7748515309948968140842) (lf 2751602697)) (node (lf 102816082649227) (lf 981902379597906006) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443285653) (lf 8265069182209072152622) (lf 16443285653) (lf 16443285653)) (node (lf 1675407239156768868) (lf 1062964973599031378) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 5570453523) (lf 117660831105059) (lf 12616958008) (lf 5570453523)) (node (lf 16376021140) (lf 963870381587218448) (lf 16376021140) (lf 16376021140)) (node (lf 778319) (lf 8855446081551400173658) (lf 778319) (lf 778319)) (node (lf 16980598971) (lf 7305793433487435923464) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537051025429) (lf 837759151358033948) (lf 127556905664586) (lf 33537051025429)) (node (lf 16980091067) (lf 1116992771199516696) (lf 16980091067) (lf 16980091067)) (node (lf 15638257863) (lf 9932627988) (lf 15638257863) (lf 15638257863)) (node (lf 17249050849) (lf 9003074034455920082956) (lf 17249050849) (lf 17249050849))) (node (node (lf 352291) (lf 1116988373153112110) (lf 352291) (lf 352291)) (node (lf 99740291233317385788735498) (lf 6715398561528040243240) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484325) (lf 12819251250) (lf 16980484325) (lf 16980484325)) (node (lf 3211569) (lf 458788) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286725) (lf 3277107) (lf 990895278289027108) (lf 286725)) (node (lf 1315073083908046852) (lf 878304194132918326) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8634058124478159274122) (lf 8855220874082240544808) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211051) (lf 107764957872184) (lf 7584211051) (lf 7584211051))) (node (node (lf 92368171745412) (lf 3490145) (lf 8117477213021594533930) (lf 92368171745412)) (node (lf 15906349197) (lf 1008926174237950042) (lf 15906349197) (lf 15906349197)) (node (lf 1098999269451923604) (lf 9298122879135705120814) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980582645) (lf 134154915668084) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161207443) (lf 4496490512) (lf 1044942872669356088) (lf 14161207443)) (node (lf 31339772796951) (lf 864793387331960848) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843297) (lf 9298240000213807661152) (lf 1843297) (lf 1843297)) (node (lf 16846119099) (lf 108860778528776) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237020685) (lf 927848736091652124) (lf 14497235026) (lf 51129237020685)) (node (lf 16980123837) (lf 1135009369000722456) (lf 16980123837) (lf 16980123837)) (node (lf 16577781927) (lf 1062954525352886292) (lf 16577781927) (lf 16577781927)) (node (lf 17248952545) (lf 1062930883167944724) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597579) (lf 3440961) (lf 1062964968028782628) (lf 1597579)) (node (lf 127005875364007) (lf 1135014320695902262) (lf 127005875364007) (lf 127005875364007)) (node (lf 129757137633420) (lf 7600923341861002149928) (lf 129757137633420) (lf 129757137633420)) (node (lf 16040714415) (lf 1004411581708681284) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 3375473) (lf 990895278289027120) (lf 11476885643)) (node (lf 91277957943850287122137102) (lf 92361661284368) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101272279) (lf 9150449851752004452406) (lf 15101272279) (lf 15101272279)) (node (lf 7986798647) (lf 7748299118475156291592) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220741) (lf 113262784528400) (lf 8117450201319434911804) (lf 1220741)) (node (lf 9076653868811560468630) (lf 1080981565829988368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 1004410478170505224) (lf 942181) (lf 942181)) (node (lf 141304224719037) (lf 9002956938666584981512) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8117414157133615939732) (lf 837761900606865448) (lf 9003074078436385194076) (lf 8117414157133615939732)) (node (lf 96718788228421268288241696) (lf 6715371533333206204444) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136905372803241) (lf 111063492804644) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293453) (lf 972880883537641492) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000375941) (lf 3244363) (lf 11140530214) (lf 10000375941)) (node (lf 57727112241161) (lf 1135009371618508858) (lf 57727112241161) (lf 57727112241161)) (node (lf 12470404365078690807826) (lf 9150566937645734903848) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 140753663525096) (lf 14966898758) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 3154255887) (lf 3424633) (lf 1098989367538040880) (lf 3154255887)) (node (lf 62126769446953) (lf 864776894657298448) (lf 62126769446953) (lf 62126769446953)) (node (lf 68725987057755) (lf 9298276008120105762874) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643749955258445950943288) (lf 6936723444023752441864) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 31337759301641) (lf 107213658325016) (lf 115461874925636) (lf 31337759301641)) (node (lf 94905178124558541550665754) (lf 864776894657298456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925315) (lf 860280996711710732) (lf 1925315) (lf 1925315)) (node (lf 2105595) (lf 945832893064970252) (lf 2105595) (lf 2105595))) (node (node (lf 1269903) (lf 1080956277062393896) (lf 1269903) (lf 1269903)) (node (lf 1613893) (lf 8264925057125391384604) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 1004410480183771174) (lf 15906726091) (lf 15906726091)) (node (lf 3375389) (lf 990910675210174484) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355901063) (lf 3473751) (lf 134151559610406) (lf 13355901063)) (node (lf 15570641032) (lf 1135012670153392192) (lf 15570641032) (lf 15570641032)) (node (lf 16443400389) (lf 8264979110216524578862) (lf 16443400389) (lf 16443400389)) (node (lf 16846315699) (lf 14764728412) (lf 16846315699) (lf 16846315699))) (node (node (lf 82208726765350394861289480) (lf 3473791) (lf 107764085456946) (lf 82208726765350394861289480)) (node (lf 16308986035) (lf 819750793317302288) (lf 16308986035) (lf 16308986035)) (node (lf 16980386013) (lf 9150666030031676768320) (lf 16980386013) (lf 16980386013)) (node (lf 1153058410180968664) (lf 1062924286098276360) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 6107127819) (lf 123158389325848) (lf 127556637229126) (lf 6107127819)) (node (lf 1423172670715281436) (lf 837765192095219736) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 15638241477) (lf 1004396185324437524) (lf 15638241477) (lf 15638241477)) (node (lf 8658067569) (lf 115458116829196) (lf 8658067569) (lf 8658067569))) (node (node (lf 6509830169) (lf 963877534318641198) (lf 6509830169) (lf 6509830169)) (node (lf 7047012361) (lf 9298023790048298139676) (lf 7047012361) (lf 7047012361)) (node (lf 1639378441600868452) (lf 105015977410608) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3309861) (lf 107756703318052) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 990899676335603748) (lf 286739)) (node (lf 1315106069256880132) (lf 878307492667850806) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15906611403) (lf 7600878305864728363048) (lf 15906611403) (lf 15906611403)) (node (lf 7449960495) (lf 1564728) (lf 7449960495) (lf 7449960495))) (node (node (lf 1138699) (lf 3228003) (lf 127554758180906) (lf 1138699)) (node (lf 129754989936780) (lf 1135026963804553306) (lf 129754989936780) (lf 129754989936780)) (node (lf 47834326425623) (lf 8855446057362144362542) (lf 47834326425623) (lf 47834326425623)) (node (lf 2040053) (lf 630578717038575624) (lf 2040053) (lf 2040053))) (node (node (lf 7748434236364146507923) (lf 92369915805712) (lf 13556596792) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 1135009369000722448) (lf 65424633258023) (lf 65424633258023)) (node (lf 12987084341976450695200) (lf 860268901815189512) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727732019261) (lf 7748542312855034740744) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 85837127537679366701088780) (lf 981891931620196380) (lf 134154512400466) (lf 85837127537679366701088780)) (node (lf 16980091037) (lf 1080969471201902616) (lf 16980091037) (lf 16980091037)) (node (lf 8121032805) (lf 105014769303588) (lf 8121032805) (lf 8121032805)) (node (lf 3162371) (lf 972870987932844052) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1062970465587003428) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 878307492936286266) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12322920488879339946054) (lf 8855301938875533361192) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13577380161132323242088) (lf 13154902084) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 15944059559947) (lf 3482023) (lf 13153894448) (lf 15944059559947)) (node (lf 855780147877691534) (lf 105557411430416) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 136354476007638) (lf 8855446061760190873654) (lf 136354476007638) (lf 136354476007638)) (node (lf 16712130775) (lf 74770012209160) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691192343) (lf 123156241842192) (lf 14497054780) (lf 3691192343)) (node (lf 31339772715033) (lf 1117012562409111568) (lf 31339772715033) (lf 31339772715033)) (node (lf 942187) (lf 1004413776705437704) (lf 942187) (lf 942187)) (node (lf 9445872513899808129212) (lf 8560280116893024223240) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270359) (lf 864783491928686632) (lf 270359) (lf 270359)) (node (lf 140750441922748) (lf 7895963154052764991516) (lf 140750441922748) (lf 140750441922748)) (node (lf 1117020816129425576) (lf 1826852) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3457297) (lf 8117450179329202356244) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3440975) (lf 103365233573926) (lf 1105927)) (node (lf 31338833158153) (lf 963875884313002048) (lf 31338833158153) (lf 31338833158153)) (node (lf 16309215443) (lf 9298167911833444024360) (lf 16309215443) (lf 16309215443)) (node (lf 7852679251) (lf 13556768842) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301985295) (lf 3187075) (lf 15570108464) (lf 5301985295)) (node (lf 11216124835161333678120) (lf 1116978477548142608) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1567320846489067610) (lf 9150512907644345892928) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 13872528070710125199416) (lf 9002758780282980319240) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10330320810210796666888) (lf 107214061027352) (lf 129755526299716) (lf 10330320810210796666888)) (node (lf 102816351084699) (lf 1116978477548142616) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 909832137485139980) (lf 7315726437) (lf 7315726437)) (node (lf 2105535) (lf 846753699786522636) (lf 2105535) (lf 2105535))) (node (node (lf 1564823) (lf 1134999476013858856) (lf 1564823) (lf 1564823)) (node (lf 5839118407) (lf 7084369465202851627036) (lf 5839118407) (lf 5839118407)) (node (lf 16846250187) (lf 1004418176765280294) (lf 16846250187) (lf 16846250187)) (node (lf 3490077) (lf 846767993437601828) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13745036271623) (lf 3391835) (lf 11408900138) (lf 13745036271623)) (node (lf 10994736881380117200906) (lf 1008919577168183374) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16443482329) (lf 7600923345159537033262) (lf 16443482329) (lf 16443482329)) (node (lf 68727597867123) (lf 15571083368) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10035244966473436856328) (lf 107212852977692) (lf 111062620389426) (lf 10035244966473436856328)) (node (lf 12685041813) (lf 981880382318559248) (lf 12685041813) (lf 12685041813)) (node (lf 2072797) (lf 8265123242996786741326) (lf 2072797) (lf 2072797)) (node (lf 8389615707) (lf 882780298319167496) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 138551552344088) (lf 1062968272603676742) (lf 12550627475)) (node (lf 12953559227) (lf 1116988373152940056) (lf 12953559227) (lf 12953559227)) (node (lf 1892455) (lf 122605479067668) (lf 1892455) (lf 1892455)) (node (lf 8658034785) (lf 129751768203276) (lf 8658034785) (lf 8658034785))) (node (node (lf 12953329821) (lf 1008913530592428078) (lf 12953329821) (lf 12953329821)) (node (lf 180326886834184) (lf 9150566931048665137180) (lf 180326886834184) (lf 180326886834184)) (node (lf 16980484331) (lf 1564720) (lf 16980484331) (lf 16980484331)) (node (lf 3227943) (lf 14495907876) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 990902974870536228) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 981884785264377910) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832672909) (lf 9150404808059149271080) (lf 14832672909) (lf 14832672909)) (node (lf 16175194347) (lf 14497079352) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885804043) (lf 3211625) (lf 11945787440) (lf 2885804043)) (node (lf 26941189349415) (lf 1117015865977405536) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804250415303) (lf 9298239972726016966702) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007269) (lf 972854494452875272) (lf 2007269) (lf 2007269))) (node (node (lf 1243008891927830546) (lf 107214061027344) (lf 1769528) (lf 1243008891927830546)) (node (lf 93696104730989123407757334) (lf 1008911876090232848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 141302345441441) (lf 1004396184519131144) (lf 141302345441441) (lf 141302345441441)) (node (lf 68727329235005) (lf 9002920909869565952008) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86322065875085) (lf 1080971123422527516) (lf 16376332404) (lf 86322065875085)) (node (lf 516143) (lf 1008926169741606936) (lf 516143) (lf 516143)) (node (lf 8121032745) (lf 122607492284452) (lf 8121032745) (lf 8121032745)) (node (lf 3260675) (lf 118757188304916) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 8707628905994274553894) (lf 2483134469)) (node (lf 31338833174565) (lf 963877535123947578) (lf 31338833174565) (lf 31338833174565)) (node (lf 999912930287337614) (lf 8855364989270316662824) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577380161132323209264) (lf 118760410701892) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1206980094170578948) (lf 3178869) (lf 1098986069003108400) (lf 1206980094170578948)) (node (lf 8781505959233624260750) (lf 123151744958480) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584825608357357895706) (lf 8043645209526441345082) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781975) (lf 9127100424) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 136350381572112) (lf 134153036005436) (lf 12282159251)) (node (lf 66524816023593) (lf 1135030259721961488) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990885) (lf 118760074706952) (lf 1990885) (lf 1990885)) (node (lf 1056879) (lf 666609713080860684) (lf 1056879) (lf 1056879))) (node (node (lf 188431) (lf 963862690173468712) (lf 188431) (lf 188431)) (node (lf 565315) (lf 9150341751067296202780) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 120959097602084) (lf 7315742795) (lf 7315742795)) (node (lf 3277077) (lf 115458653700116) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3162451) (lf 8707745999584586399782) (lf 4765048839)) (node (lf 57728186064937) (lf 1008911880586788928) (lf 57728186064937) (lf 57728186064937)) (node (lf 133605361377491) (lf 7084369475098456277038) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332403) (lf 14094426194) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892706439) (lf 3416479) (lf 1062964968028782640) (lf 13892706439)) (node (lf 32439284424723) (lf 837761893560287248) (lf 32439284424723) (lf 32439284424723)) (node (lf 15101305051) (lf 9150548936441364922432) (lf 15101305051) (lf 15101305051)) (node (lf 141303956283609) (lf 74770549178376) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10330428900450345582600) (lf 105557411520536) (lf 1062968272469459012) (lf 10330428900450345582600)) (node (lf 9224227824150620029082) (lf 837761893560287256) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852630117) (lf 14966423564) (lf 7852630117) (lf 7852630117)) (node (lf 2023663) (lf 97865930522636) (lf 2023663) (lf 2023663))) (node (node (lf 8191210140627507527822) (lf 878304193596047406) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211393151111) (lf 8855274910680699322396) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941613) (lf 1004410480452206634) (lf 1941613) (lf 1941613)) (node (lf 3440927) (lf 93461709930532) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1677795333) (lf 3277149) (lf 118758664765482) (lf 1677795333)) (node (lf 12550758539) (lf 1117005970372755534) (lf 12550758539) (lf 12550758539)) (node (lf 16443449493) (lf 8855301942174068244526) (lf 16443449493) (lf 16443449493)) (node (lf 1675407239156768882) (lf 16376127604) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 5570207763) (lf 107214597963811) (lf 127555295051826) (lf 5570207763)) (node (lf 12617924756) (lf 1135002771930857488) (lf 12617924756) (lf 12617924756)) (node (lf 794719) (lf 8855446079352376918102) (lf 794719) (lf 794719)) (node (lf 16980599027) (lf 103363220307976) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698373275) (lf 878297595318222876) (lf 115462277578826) (lf 14698373275)) (node (lf 12685107357) (lf 927841584031383576) (lf 12685107357) (lf 12685107357)) (node (lf 6912794663) (lf 891817739512496148) (lf 6912794663) (lf 6912794663)) (node (lf 8657838145) (lf 1098997065730392076) (lf 8657838145) (lf 8657838145))) (node (node (lf 1335331) (lf 1080971124630487086) (lf 1335331) (lf 1335331)) (node (lf 12175256455500754599946) (lf 9298167905236374257692) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980517101) (lf 134153237332016) (lf 16980517101) (lf 16980517101)) (node (lf 3309867) (lf 134148203610148) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204359) (lf 3277117) (lf 15570108452) (lf 1204359)) (node (lf 127005338443943) (lf 1080963977066709046) (lf 127005338443943) (lf 127005338443943)) (node (lf 120959836651660) (lf 8264979106917989695528) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040943823) (lf 134155384815672) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403029131) (lf 3260781) (lf 14495973424) (lf 10403029131)) (node (lf 61026049810471) (lf 1135039058432458864) (lf 61026049810471) (lf 61026049810471)) (node (lf 8191327264458147414166) (lf 7600923349557583544374) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 666607514057605128) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312403) (lf 107214866432016) (lf 16375513144) (lf 10537312403)) (node (lf 855784546461073558) (lf 1008919572671741968) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1153045214564941984) (lf 1004400582565707784) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 114852675792889672658288700) (lf 129751499767816) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914654638221) (lf 783718705078321192) (lf 134155988795496) (lf 103914654638221)) (node (lf 1564847) (lf 1135030259721961496) (lf 1564847) (lf 1564847)) (node (lf 136904835915945) (lf 107764957872164) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293449) (lf 9932570644) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3375433) (lf 11140464678) (lf 4630814725)) (node (lf 26940786663433) (lf 1008913531397734458) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 9150548923247225389096) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 1098986074036666436) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1155205) (lf 3309941) (lf 1044943972181000240) (lf 1155205)) (node (lf 35737416622097) (lf 756690501989793808) (lf 35737416622097) (lf 35737416622097)) (node (lf 9224371956933029675162) (lf 9298023806540972556346) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528440393785) (lf 1044909887320260616) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14429905047) (lf 89620666875928) (lf 7748524331441874059332) (lf 14429905047)) (node (lf 33539064487979) (lf 756690501989793816) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 1098983321566609416) (lf 1990887) (lf 1990887)) (node (lf 974959) (lf 8707529812508821061644) (lf 974959) (lf 974959))) (node (node (lf 1319055) (lf 1008898686447255592) (lf 1319055) (lf 1319055)) (node (lf 1614019) (lf 7084333436405832597532) (lf 1614019) (lf 1614019)) (node (lf 8255266859) (lf 129757338239012) (lf 8255266859) (lf 8255266859)) (node (lf 3408153) (lf 129752305074196) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355786375) (lf 3293523) (lf 14496874534) (lf 13355786375)) (node (lf 11342758024) (lf 1116998268757737507) (lf 11342758024) (lf 11342758024)) (node (lf 16443449555) (lf 8855256906177794457646) (lf 16443449555) (lf 16443449555)) (node (lf 16846332147) (lf 1769663) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175854093) (lf 3359103) (lf 1062970465587003440) (lf 26939175854093)) (node (lf 12550856883) (lf 1008898681950502928) (lf 12550856883) (lf 12550856883)) (node (lf 16980353243) (lf 9298140903429819285568) (lf 16980353243) (lf 16980353243)) (node (lf 1153058410315284712) (lf 9127198728) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3959660571) (lf 113262784528408) (lf 111063962566726) (lf 3959660571)) (node (lf 35738222026781) (lf 1080956277062172696) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564517) (lf 105013292859412) (lf 7852564517) (lf 7852564517)) (node (lf 1958079) (lf 107761535320076) (lf 1958079) (lf 1958079))) (node (node (lf 4362346525) (lf 878307492130979886) (lf 4362346525) (lf 4362346525)) (node (lf 1035945575395639430) (lf 8043645193033766928412) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314408036) (lf 1004418177033715754) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178789) (lf 990885382684229668) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2751668233) (lf 3375457) (lf 8117450191423830261802) (lf 2751668233)) (node (lf 8633913991695749628042) (lf 1008923975214694486) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1098999269854691524) (lf 9150512897748741242926) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16712114419) (lf 1062972121699680338) (lf 16712114419) (lf 16712114419))) (node (node (lf 10403094675) (lf 119859854393379) (lf 118759872757816) (lf 10403094675)) (node (lf 134153036513428) (lf 1008906378532012048) (lf 134153036513428) (lf 134153036513428)) (node (lf 1843423) (lf 9150593986731289870426) (lf 1843423) (lf 1843423)) (node (lf 16846315739) (lf 107761266884616) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237069845) (lf 878304192388087836) (lf 129755928952906) (lf 51129237069845)) (node (lf 1581245) (lf 1135007169977434136) (lf 1581245) (lf 1581245)) (node (lf 15638257831) (lf 12819005460) (lf 15638257831) (lf 15638257831)) (node (lf 17249050817) (lf 846758097832935444) (lf 17249050817) (lf 17249050817))) (node (node (lf 417827) (lf 1116999921649516590) (lf 417827) (lf 417827)) (node (lf 14698537163) (lf 6862972514117985091624) (lf 14698537163) (lf 14698537163)) (node (lf 16980484325) (lf 945860937054306354) (lf 16980484325) (lf 16980484325)) (node (lf 3244337) (lf 14495973412) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p31214 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4822916c393245948ce2809232a3cb0e7c8f242b1873e0ac215bc39f056d10f6282843c8977140425d44078786101a21bc505086d10d628284348877141421d4321873a0c82192c39d06490c9e1ce832686b70e6c1ad435587360d521a9c39b06a508be100822e845708041154231840208c222cc3c508b108a6100822887bf0f041ef44a58a061292251c5030945128628184a0863f0e7418f4323873a0c8a176c20505d909fe101827e87bb0f041ee43d987820f621edc3c107b51276281849c893f140c24f43af87320eba1d6c3990759147627f851c8987140426144bf8a0212fa25ec5010979130628084c08a3713fc28d451989fe146228fc4ff0a3d0f861e083e0871307bc1c451ff8a0647fa905c39d24154a9645b8678a5470544950c8830f8323243e042b3845208bc2c182b28fab1f540dc4869911221a2407c8c9101d4a7694e8678a53f187431f529d906e22fa94dc7b9117d4a66030929704590f86034858907c14a5e06a80d100554a562a0802304593e6627b87770a193d567cc90a7030a3d52949c1df06be4a460af8190a51f158c2d7528d83c2222c0c887d1905e1f42945c1ed24f94a2637e83548a2313dc28852878afe16ba942c6190c2e1532941c6c524f3220c463c8c9118d2d5693c928316b20cb45aa528386720ccc606527986760cc419b8b7496fb49e45be5281878a0efc242527f8ef617e4395527d89ee1ddc2869231075149ee1e185d30a990d5e1cd8356a4f349e419a832b182d49e6618832f194d2df65be8b6106522e4293bc01b0046020a93ac05d045d49ce2c385830ec149c6138835485b707fc16d526f858631e2936c6fd06ad1e7e43e879ea4d726d44af8335149949a60218088a4cf0f042be83dca3b308042bf822a8ff347643fc5265818e0a9a1acc39b06b145b61cd86fd06b10ad61cf82b4a2ab0ac48a0c6250c4215323c5c78b22aa0f9c8a0478b87d20f948b643b38f160eca931d1d50f4149863b3871ea39f0eec2e091cf2379497e01c83c8a37b07f404d826e879315641e4483790fa20da42ec0f7007648048fb81188f7321f43dc420d8abe07e442e8857114a233c3f288b7041a0cec33c47bb90421eea3fac53d0a7e1c223f7c58923791ebe3c5851e8d471dfc397413383d61dcc27b860d072e031c19e887f110a238445787d30ff2237c3d788ad24b60a9c07580ed0c6a18dc134857500a6024c01685b90a9e09bc3fb87f510fa230c3cd888f0fde0044298821902661a8c0dc874502b21ba41ac525d8f1607cc1d8525b8c1a0e5c16180c7054922a646a88d711510e261c4877f076149663b583a68a1f13dc3b9850e912f155c44b5257a3aa1f7a92ad2450ef21d82290c78b0a41494e04d826c9007233c4015251857a0b1c575452189fe07cc290524fa49e453c2ae91a0a49f155c2ac9150a49b043422c4315872a0c52917c391245d41ce0fe81ff20e5492e47087f8a49313dc287818f248f22043e4c8d70f91491637c86f70a99490e7f59241a07e48fe11c8edea47b172c314422d840208b28dec201237948ee1cc8785076548e61cc83b2a46f058425b52358c1a0af431b44398a0a036421c52338dfe114c25f52319056221e4448886a45f07b41d5522d8dea05a41a341ad83e60eca0d5c1ab037606b290ec531243a1792915c55504191b9e30e86428dc71b9c3a486e2a4531dec3945227913a1f8a912c86311c21ef2911c7130bc94886126820aa43f14c490ec899119e223290dc62d0bc14866389867a841307e4104520983f2482290bc5b70bc148561db83c8a42716e42f052118e2a178a907c833113b230c44e520d8e2a19ea905c6bb027e0c8a107c1f9041d482601b820ea40f007400a8084908b211446787dea40b157401e83c8a40703dc08d52018abe083a8ffc6bb027e12828fec1e1037214343e988e110fd47ee1de864f01ee112a8fcc11b23ef1f943dbc8a50f6d47d642288cf0f4147ce36886d50ec147c60c380b8a3df04c434f815523db1b348f5c7c51112232a8f4c61b0c85479e0df81bd056a1d5c19251e58c3a0ad28f1c395025e1a8418b86cd011b203447088c481170234009808a8c8f13fc29045e78da61b6c3b045e38bce14942f146418c821d2c32351dd8b6e1792003c007000a47728f0c803119e22da21cc6270871477e1cf82b28e671414313843c8e631cc43a38732a3bb194416d51c98a0a10e23f9d1c90fe5476e3a2863711be476647088a69077233c42247918f2220ea8ebc41920413f6e2dc85b71fb5475646787f2a3a316e48e848978e2a17923ccc79910b91e4e3c98896900f1e64403483d8f2620f28e9c8471186216a3f6c7ed11a220128e8c8990bc9473e1fc91cd8f3a1fda8e5c5e5108a47264678898909723443f642af873e0aba3cec79d1095471e3b686c88fd7233c3f551c5910a470e45787aea38304e409e802a826f04ec09b802a87630e641d851bf8c86158c32251bd80d208ba8ddc81511c2234a1d4c391075106a60de81c5035146e63a6874b07820f0c21e51b78402008c2a082309e130f8c1f48f08841707e410551b3a366297449182c313bd46ce8d989f7057e24d28dac2c105962ba28d9c2c10596245a8d8c06100ca075a8d7c2c105962bd28d6d1ab235a00b40188f36a35b46ac74f80371d1946ae017803500763a3a8d4c1ed074d) (ReplayFast.packedGroup 6 0xc8a9c4c1c709814e1610d82b1055e1d5c9c25349886610c42b9934907f54e1e10d82b5270b073419253838b1201a41ef530586de4c1295fc0d9257d4e0605987a910714dfe137805326fb00443fb537b80da08442c58264a6f307c49995377808649c40155375a56214329b9c7c903254dc60bb8356a6df2194441536d90de22029b5c3a903264da63e7882aa6cf032407544b791ca12da929c60b0192494a9b2c78724014d8e3bd85f90dcd4c1699d8271076206ec0df9336900f1d4c9824797825a04ac16d88070f2d4d86134933582be0d8c99a535f825e05529aec59500fa4ae29adc7a911454d663b5836126154d5e3598760a6ab185421846658cca1d829a9c78907614d4630a82a4a69f1d2c15a534d90564d2e4438510a67305ac99c53498f3a1f6a9a3c05f01094d162e8827ea6871e3c3ef820ea2db09c498281c722d94d061b2876b07514cfe0ee92230c270d8c309533d8ed2143299dc2710e8e1d2c1ac81c7260948d644288ad238621fc92582c9018e183491a88e3048e03b2099c2c302654ce61389337a60a1d4c1ac53358de20d22999c7870a3d4ab63c392aca6631dac997c3a90e424cb645e8824a6570fbc994c84311094c9e10d8325039a4792992c86509254b369668634a64707ac03d93218a224a840aa52b38ee64acc953531f87e210c298ec06d0422098a98dc7c10f594c663f4883881df01ec07791c50a214b2e1d392cb02a94c5e09b8324a62b033c21953138e0e130a988c5f50a99479e1e786a9026a124a353c5fb0c81184e378815f072613343b481e109ee21fc44088150f9222f41a483470322064c390871f23ce024c2dc865101ea178444c91d51006223413682db0d4e184c448527d859649f296bc60b25ad4c3e064843307ce18da986c2bf018e4c2e1d492df01d54c26380816f05d60d6a983c4fd019e1e6a981c60d05824c0a982c27123bd4c0e97192cf0c694c0639092ff8fa2237297ec169096d4bee13f828ca5f309a414652f7a566143297ac57f04594ab60f892aca5e715f421a52f18c1610c2977c16109964bb637784b6a5d7156c90492e9a44e179296dc1e125b54b9e1ff8438a5cb0ffc31cc1770e0e1302319c6390e6e18ca971c1df25c31dd41d452df8f6220aa96ec77707511a462fe86910e514b6e95392d9a48e064a96bc0c908614b562b285aea5a722b431b52d18c160f3c21952cf905a22ca3dfc7c90f7d4b369628510a5971f1441552c9879e0fb2963c50d258b221c4585251a4a203b2961c84d0f554b0630e91dea57f189c8ef52bd8c2a0a9a95dc5670afa16ba95cc0ed24a218da95bc79910694a9642b92a4a56b1bbc25a52b38e424ac645e8880a55f471407643b387320eca956c4ed0a3d4aae448887ea5531e6c43f529983de48e2938c05900b6075a932c0110fb549660dc8894a4a703ac31a92518f6622ca924c6ef118548de06480eca4573f9c2ae8ff6a4471da4910c4cd0a19486609891e2a40317ec37351fd8c3a0ac28f8c81d1115479e38f85570e4104ce1cd8132a3c713dc8fe42b384020aca8aac39f22a9473e0f09248a353080494c4b7d806a47c2475c33323c523a62ab921891cf155c91148e58136473a471c39724c923861cf927091af2d545be48d5859249423d7c4ff0f5d23461c8925890bb07e442e43c9876e0f22467c5c124a523263c48642918713e491b48af8382479a0d6c7870359222601d920090fb07e491548718aaa4882103c1f9040d0eae1c883aa854b0e5c152426f83fa09ba136c1fd04d90ff61dd83fc862f0e5418b421983f6086210ac1fb0429085e0fd8216854f0e5c15343f987760fe218cc39506310d161c9834485530e5c15442a3872e0a8a16ec1ff05b90b660ff82d8905f0e448d443a787220e9a1d2c391074911261de844887ab0ee41ea4445877a1112223c3bd088d12de27c84b6886313f421847d7905e1f5a416c82f10592076417881c902720bc40947b3905e1eca0dcc88903711f3e44487ce90a722244294821911221c23d8c8890f611f1644487c49003208440047e990421fa23d4c8210f51202e410880a802321f4008487990fa21e23d3c87d0f4d217e43e885e915b22bc4564851915e2142421c8af1085196e464865a90cb232443248419192210245ec8d711a921be46b886e902f235c40b489191c222423cdc8e10f3521b6470886c90c72384431484d91c2213240ac8e110292036470880c914b229445e4877914a21da40fc8a5103d21d64618874908f230c42347ff91861ffa3d1c8c30f451ff646887fc911b233c446478f919e1e3a42bc8cf10ad1d16473874491bf23ac3a248b591c61d1244ac8e90e89224e47287449123237c3a2465b916a196a298c8910a61223e4478530911b223429847dd912a14c23edc8930a6106e63ed81b88fb31f640dc47d78fba06e23e9c7d703711e6e3e981b880231e6c00847978f2e00423cac79500211e3e3c78010868f0e4c1a3434987260d2225ac4f90969124627d8490892713ec249442f89fa10ba219c4fd08650fde1dd83f687f70eec1fd43f587760fd2225c3bd0895143627b850c8a1313dc284450b89ee142a7ccc1ed1f314a261cd9288876707cc1d95275840249d293dc20324f549b61cd926ca54f07ac287522f8eee48ba8dec5c123794936334924ca40b0edc90252098ab6)) (q (ReplayFast.packedGroup 6 0x51d46e58e87039e1f9c690934b1bff38bc6c5c7b91cbe11cc22e8d8b1d02052c6bbc0f70231348670e8d211c0e11cc70b41cf9d0e0e746e5839f23b208cca39934b04163a1ca3987e7106e073c6e5943b240a0f946bb41cf8fca2294717866d1b9615fc3af874f0eb6159c0e7846d082a1b8432185a8839f19b474381cf05fa507c24141cf873a372c1cf81cf0afe08c400f943b07361d6c22e84a528d21af433c864905da37faa34c74f0382147c2574e87873a372c1cf91d904ba34c474394690abe0e746e5839f23b208cc018820b28d200c4a3d8e870abe1f9c41b92151c5d51ee23a8e5ea8ef1c4ca1b54699b960e741cf91d904ba50ec6d194691b3e11d46da4e879b9615fca3b84750ace1d7c3a7875b1d0e1064321847d0dc216a2a3cc719286d3a1e1ce8dcb073e15fc118947708ea0074a3c82f51d0d51e61cd839f28cd51de717947728e751cc6e554779b9650eca3ac3e51c8551ce1ce839f23b2097469854718a8a09faa37c6d90b5151b607b946b87360e74a0f82ed0cc63a02a34c3e51a25365607a80f71b2a507c6d84e299baa514c714546785260a24705c5c904fd34861ce839f23b20974690943b07ca382a2ccc7930b3151961cd839d28c7040417653b5a3d605423fcc2c3276a1fe44715461914a19e2a2fc4770dc9517613f828aa8b7028413f5459812602caa2bd43b073a0e7c2b785730462017469454558a7a08c2a29c39b073e380e2e980a904fd37fe328864f1c0611746ff54518fbe0822a27c7b9023551362e083f8a69700c40178d5e90234d2c408544b9cca12cc72b4d7f9cca061c6bf544981c637baa23c2310a7e0bb2a22c0f72887193c224544189fa033c0dc543f95560cb4557543d90be1f9aa1dc39d073e50e62c48069046150de2ad820f244e4772a1ac03f0ac2485441c87e9041d4da69b48190a8670254a145431892a50be02f83dea85b026c2e083faa85720dc90a54298fce1e9c05b54278fca229433a5425873a0e7c1cc942398ae0ccc5b454218346105c0d3541f87360e74a0ec10d0cd20bb2a0dc89d0bc9506644e85dea82f081c3d180b2a82b339c1998ca4a827046494d8678a823153c90d540f812602da3d1c7a30fc550362958598a81700ec08c91f7041550262be83dea80f196407e8448a80b083c33c9403914a1f92a00c6510cf108a61ce839f00ba08a29dac60d27694ffe1c986f111214eae0df81c727554ff64068822a6171dd40f482cb26154fee1018201056119963338664a71f1bc43904cb785d2043c33082fc996b00ac94b938e945b00ec1034a29a3be0ad413a821f0a991d063a484a2896f1a7c36241438286139465c414389e22f4c3478cbd08f213143368a2d145207843b784ef09ba32fc65b81610dde1a1434b8b070e8232ec953888310fe220444288c7109a21b445e91c3118612d438d83f10bae12dc65a860b01920fcc2198421015a473c07480f7005e050c02a878f0f6a046225bd2a71106210443f8a2b145e10a425b8c652282036421e83cd0b220fb403d8b808e8313c45e984c50d1e1a1434b8b07197a1dbc0f0835d27f202b42868883110a2e0440791c30e814fe62fd8292a6ab033c9aa474183c24fe403d80e88287473c0a581430d921d048f153f9945e28ac94280c3018e31948f291df04ea08442a693dd044e326a9d7c1eb01924ebc28848678192219c431885110fe10cc39b93e6a7ef05dc38384bea5631da495853f58f061b829f9c4e90f064faa96fd2df07554fc60af86f1068d4fbe27593ee8f5f07cc3d753ef8efa180c1be872ea7db1da4263850ca7d707c428e53e98eee4f9a9b3c1eb26cd4f9e0f58510862f1aa409a8316a7cb13340c9449182621a7c24850bf8fd21f7285ad0bf07ca42d2980c2d50cda0bfa7f9c24f1fe542861b193009daf3b5c9f29001049642829f2c25904a63f8a76bced71dea093475853e3a7ba204e409888aa7c304dc01582e106454f7e22f84a48d8f1a8419986c6a5b307840b084c925b21432085c33302154f76199812f0d420c5a9edc46509854bf60af83630de24bf29ecc13f09494f5e2638b50a7ab1bbc97b53d383ce05529e7c69f0d91042e09793ce820f042c08381d6a7a3011404453cf8ede4c860f39320a79b1e2491c53cb87060eba9afc07b26bd4f2631380d908754e7609a939ca78f0d249e2c81710494b760f692dca5fb20541a445b38dea4bf22d8c5b10a6616ca9e1c0c903ba488c9e0d1c501d5494e3b981eb24a54efe06a822505694aa622684a08fa713dc09892a90a211f2e0af839303ba1f2c0c680df01c61f4c3e0814c8f971f2c3e387c10f3603840a653bd80a608629d1c62727454eee15781cd064d4ee603d8154a76f1bbc39053b5858618d29d9c7c510214e569ca8190a763010c04253af88624eb64288884a75703040d153a9827e128a958c50d25621c7a9d3c0c9018e31fa97bc76925ed4e9694b82b4897b0f141e184bca747036415a539d8d520c52992c3ff27391efe3df818c909f4c9442753a18fae21529cfc1350d524962961d2c301d94e763a3874b273713040e391c8a73348e43a4874b270d4e5e97f8192a5cb137497244b7a49621b425b925aa72b1f3c40d530182be1bc49808192a6374c6c07453938f821f4a9c8c2c900f24aba9c7c27323bd4e361c988150f360d1c094938b85aa) (ReplayFast.packedGroup 6 0xfe26cfc575277936763b593c5074d35fe3dd81189ae71d443a486938d261caa6acc6bb27b1352e04a85b723960fe268ec03700623a4213bc27702e60d4a232c03f0ac248520a1c1431b5615846ac41439b56050c0048df91a9635cc6ce80091afe03d401d85291c7e3474710820701ea1f7c3f388030f720b6c08d8659031238d42328e389a3b00ec07a80091a3a0852294c55f0ca2082c16d852390061f7a10ac5290fbe082c293852305b61fb410a45298fd6200c2944d1d850234726cec3051c0d36569a0879b1045363e0ef936a9adb03f46b64d8b8ac200fc1074d6d8cb2112a6afd4411129353e41688cc9a8f229444f480b85ba1f7640587dc9a87175c1454d3f8b721792692c4b3089534560f493588a5b15f4a184529842a14b416d414387360e7469f85291b3e350c6928dc105e6198c1788d5f05da375400b801f1abe36646ce81431b1e36646af8009073e0e6468a8d91052e0e8c5b44d15829602146894143807a0e6c1cc8d151a8e36f46c885b50746485441c88330f76227408d85e503120d8c0a18db69a4b34fc2948d43283e36c46cf8d2528ca357c6a78d8f050234546ce8dbb1b79353e69f8d9f0a52350c69294651abe00f41cd839d05da03c4a0f8db10c9e36d433c8d8b240a36f441c8d6d0f76046c08c81db1b963662692d41f1b62193c2a28d471b1e34946de8d4f1b17106c2098db71b4e026c2e084b30896474c1fd4d4f8a8a351c6c7941f1b62193c0028d951abe0bbc6cc8d9d242a20d445286791a9e3642692c5451a8e363ca0f8db10c9e00242dc8d25001a36546af82ef1b3a1c5433d88b723aa37641364d258a8a351c6c785b9283e36c43278d251abe0bbc6ce87150cf622ec44e88969a4b507c6d8864f1b1622fc33d85451a8e363c1748549040a0024108839f0e2636dc6cc8d91047a0a5c05e8d250082344c12f814b16a534960048d471b1e0a5c01e83b703f600ac0278d2501364df44674dd9852e364233ac8b70ce936ee6b68db59b1622fa6d1c7eb042d14a669f85290aba367a294cd3f283e0e6c1ce8d9f1b82198c17682f301e236c46af803d0aa615642938529001207ec1cd839d0cc60bb400f82f11b3a36ec6a18dbd1a2a363c6da87b510ae112424584131b4e026c3c780572812368a6dac11b031236d42378db69a7f002469f85610abe38fc17882f31c0e38846b982370076375451687e70f72046c0c48e3708de38e26accd211ab200226c3d215241e178269fcd871c5e002401f8d3e9bab03c4a364dcb8cda507c16a839b073a0e6419983391936057c24384c503261f1c40a834727e2193433d4d879c5e361c6904d8b906e4812690c03f1a41361e00482351bc935fe11a8dea9adb193c9064d59846a08dc6f24d53865a0ce45b24d4f80120e8c14b94249a8f0e6c1cf945a9a7f08dc690cd21041534ee36186789a53192433c4d21a8561f9a68ecdd5052e37aa68ac39b073e1724a2d42298b72239a0e7c09509660fea004cd15045200246d581cf0aaa372ca1d839d073e34747218e711bfa08243f387a71a4234a4698805d046214fca328d3b07c638ba69dc419082a354c6bf940e9a3b3474694c1cf1b9650ec1f38e429a3b00246e5839b073a0e7c68e8dfd1a6234a46ed4d1d8012372c1cd839d073e14f42a28231003e01741768d1c9a5309fc02e8025288d08a668a8d2928a6376c2dc82289a6f0824696d2270bc134a672685b70453073c6d5855504121f8c44e921b1bdd00266d581cf0aaa07e40048d290452103420b8d2d077215cc68a820b0fbe1f8c44e8d371c9a39942db91dd111a1c4c32c8e7708ce395a69bcd29045210647384d2d9b9650ec7214229845234560e78dab1b9608cc12682531a5908a60e78229001236ac2aa820b0fc622746f794110b7216dc6ed94531c9908a67388d5303a634a42058415001236ac0e785551b960e741cf91b70402072468a822900ba01141198231041614f43ef87e710761e9c69b80ab0056376c049940f1c9a35fc2e0810328960fea69bcd29082a00241cd839f050609fc0478d37016d34560048dab039e15541cd839f1a62094ca24820b0fce1e9ca2c80b31a2a023c7054d379cca062c7114d15839e372ca1d8dd907ce3452694cd291c5d34b61148d189a53073c6e5943b07c6390a004c0091a4336ac01f8e2f1b5600dc20c8d528013372c0e78dab0aaa34841148233041200246f74d219b5600c40e78dcb287634a2004cdab006e00fc0e787e3113a34b40048d211ab134b66d581cf0aaa38ec90d85b90b6e38a2004c40d001134a66968d28801339c400485b71c9900263f1889d0fbe372c0e78dab0062515c01d80090aaa07e444686510cb2486c6c38e8908d639f20e7c1cf1cd53486a0885b90b6e3482696c3e71a6134962088da69a43351ca298d4e9a1f01749d84d0d85860b2c5b441cf9b563a1c6e5839d073e4764119825d1a6e073c2b0855f040e1f9c6868d731a1e362c6b64d0d9b963a1c1ce839f23b2073c2af8d210ab61584294825d1a6e07e42bf8231003e013c3ef87e71bfe34fc6928d3b0f1e10642058d0d012a34b20e7c39d1b960e7c8ec825d1d0e34dc11981cf041534de01d934b1a1d073e0e78e871b960e741cf91d904ba1f9c41b8e171a1e00ec69b4d3f81ea03dca358d1c9a6f34fc90a8d2508e634da70bcdcb2876))) (q (q (ReplayFast.packedGroup 6 0x5146a288ddaaa0f12ac3725505810a017413055038eda23aaa80c03f0415368e6d187dea9ff007c04254fd8ede53daa7dc411229545a68b48f1ea9f3130458a5419a8321f8a8b4d14f07ca45a2a7bc1eb0a2247168e280e89bb715dc6ed54f5a2063bc41f29108a9e741ec84183e51da553c63fe87e1041553be0ef945986ca2342437c86f104951463f59450a2af00dc8ab9458a2df00dc00191578f46082a422c161272e4eda0d7cf2d22ae0f948b74157908a0fea0a9c157035e054a0cac4cd2446491c0ca54ed87ba035415754eb895e116c25254e986960bf2a73c7712595539688e862d2235538e19d8b8ea9c32d7c617832b1829537e12a823d1d594b2e0f292caa9bb016c25254db89c61ca2a6cc17706b55326034822ca3db1a848f6935ea7fb1dc40f293fc9a9f353c1d34f2b9d6e53248044d4f9a9e1b32273c7530e96139a784cf2b1e123c0a24cc06709320f7aa6bc62d229d53567df862d1f79534e350812f24b153467a280e31d6d533e3b794cd83ce1442a65c853119552f690783c8a02707b4a5e500d9d7640341f29012a9930f94808483f879e4b242498863107d531e177920aa7fb4f749fe83a6a98b1d2c3ab868d0b4a1b7a994d3290a2122ae3b688aaa987407c3169020a9830794a5e52a3a5461442a5fc3cf092520be7cc9231105d52f63bb934d105d139e2738728a9773dbc0718f1ea41b483428840b98f4e369a05ac6a10d99000e05c8003016952e602f9266a96f49e428854b582d60d5a455c6a10c5e1b3446388aaa9672214456862ea96330bc628833916bd52be1568628a95b017c1ee54ab8236003405b548181ea4f5a349c7530e961a4a69bc55b1a6d32d69fd8cb49453450451447d383ce1f4a077c1e301dd34ee2a88d3a8ce7155c33953d5898e4f523fcc60d0ff14f960f093e4a6bf078c9af53038eea4c0a986c1e92619515e2bc9480a2cf459ca2b496383c2258a9e0c1eb278150ae264942aa95300dc10554a78076082aa52c039242951061cb9440a6730dec99c469189de1a4293ec1eb24f9526e12e949aa8eb04eca3a53d98d764f626cfc2471b3d347601f8d1ca9470d8c9f853ef8dfa4fba9a0c1df2681488e0f09222a4bf0edc92f48cf83fa233a0d6c399035922260fc8888905f1ddc41753f3895a4fcaa50d4a12946291c1af899aa9470d841b2897ca94328ac53383631301527e76b824904ae3afaa4ec0930b7209b29a5c553007e4d2a9d4c6bb2751526e2b286d9250d52662bc857b0ec1525e0fc94958f1e1f7c10352b3899a4aca18ac6a10629524e1388e16a923028404e91dea91f14349d68432a91b07c428d548b808a0212a44c7570ea619ac94254878a8214e42d4548580ce0f6aa41c1c5037a06922e5c5cb080d52062e185630a9951fe2c083dca8fb018c0eb547584420c927f9c25504b63fcaa39d0cb28db3c640718f689dfb3bf4a36916707ce4532a36d4571dfd3bf6a3694571df951b68b3913ca8d70f8c8085469a2d60f8c8cf54658aea085a8b3c3e907ca459aa2bcf1d07c63c1a68cc009047208d468c545383ca05429ecd3d9027e117c2514963899214324b0c96112c61532a25c1df03d20794552485b90ea216a987c60b019220ac41487b110a622b498780ec8c3f187c2a6532589b20ffc992851f037606fc260875323914f0616180c727824a9aa24c0c90c1610caa23c7790db950c634786e2a8570584a08542583c20642a08c1e10325032e06480cb0f4202caa06c32d06562e729e7c76f279d500e01d8e6a9bc3395472b8de0a7af194416d4d2581ee34929e8c85708914ef63308458a743017404251f9859203b26dcc03b23f2082a6a2cd45030e36e29b5c863118937662598dd9039d495e0fc888924ae233a8fbd1f726a14d66a01820aa6a300ec08c534b84a2082a997c1fd052e233a969c05d27a14a962db888c9a0334045fc4e6f831602da339c7130ce5391e32786789a0334042648d0690e300dc4384e239cde0fa41f18e471c4634d23ced3a10861003e25983bb039e21243ce87990fb6003c225529d8c9e4a94936529b89fe140c257526d896635b2926c4ff0a061a3c2574e6b8c9e39ac90147958f2a211c1fc521b8ede1434906d2790d99474e94e9214a397194433d4e918262079c3b492a30a193a2619d91ee9d0f16dc42d8799108e20d41fd800307913a06029878e9cfb16dc25983f49c47140c2828e229cef02dc3d287b70239395e2808505091f02a42e98406885700f472b9204819b123c246842d08564962065c0cb019a1e3a738c5030a0238a2735d29b0cf53996191832505c637ae111854c973f049406081a4972f37ac5cf8b97099a2e625cfc4c909962e7a0d3c125034d395e6bf88389c9b033c9a84e439c52121a71fc773254e38ee96286369c734b4c4144e3780ba022271ac297042d38a61e2924c9c47017c1ed47238ed21c8a710c69f02621dc419c83ab104e1f0443288c702aa387624983e70d99385e383817706b1382e1b283631701381e3b586ef265d37fe2db8d878ab2361a32bc6570de20b726fec20104c137e61bc926c9bd72d249eb8b4a9bb7015c10b4dd98a5e112a6eac11b1b971edc3d24dc18c9e23a26decd6d1013217c4044dbb8df612ea6dbc38f0525177ea0685de9b6b0a546d8c28d05260dd413f4da7812a02ca1fcc0950b6e) (ReplayFast.packedGroup 6 0x2bf2b1bcb8f15720afc5b6563586ea0bfab19caf105822c5ab18d1af163558be3508d4eabe73c64af99116ac5b16e469b5629a6e249ea229d6290c361604257875f0ea61d743ab84532bc6099c149828d0b460dfc1ba95f903ea380cafd92f9077e007401280a5250a108c0eb868508c60504b15c2e30cd5114eb14861b0b0212bc3af87530eba1d5c32085a32bf20efc0248417017a1034b15837f06ea07d412f8201250a57f4b0195d9003e01840eb845302f158ae05e828b040657ec3a987570b4657e41df92850d0a0b9c17f84690cd558a6b1495ef095e57dc9c18262ac5312bcafc9627a706097ab12cb35167a1334567562387160a22b10c3bf084d55562d1955496872d1c1968b4296e72e041968b72ac3f56dc1968950ac3b0dd49b8561b8eca3392b0cc0372ae1288e532832b1445585e1e183bf084156ee8e095baa60f329c63c8cbd199e0e540af9306a6eb13349ba427786ea0b7c13b550f8ebe1d74082950eac2b0e2c1495613851a173499452fda5fa208a97cc0a72bf50aa697c82a8abbf4e344115329abbe18a42c1826087db4ca41f656118ee20e9ab07cbe119720d8c672560d9e3a18b478f560b8582354ab04c76f0ee233826a7c7711a9d581e16081e503be2d02b02c2971bb554e65bd832d171d5056a9c9414ac070194aec560188a21282affc1ed03c2079c5a355fda8ea4f82ad0c4fb2b4157ee2e6827eabf33c648a483e522c557de78c919307ce458aafacf1922920fa48c955f382963ee2af8c5650c4557be2b38622abdb005497d45818b020f62af5cce917c60d8c65d547f80d251fa66fcbe70992337aad6cb9116d22e245a38b8b0ede0784ad6527f871a1a0c93f46cfaafe1b3aaf4c4af2b771d5c25295bb078a4a12af3c28d05260dec13f55e5971a076c5f055e384060a320cac1e1032957862b18622abbf1d7c3a9875d0e96526431185350c5157763508cac99af335c667884f194d57663af87530eba1d2caec55db813e02740eb4f0980c60f72249c69f079e3c2424955d9a4e608c26fcc2df1bf2575e0e28322abab113c25755d3838e0d6aa6cc203040a294ca6c8a2aaba3137425d55cfab2e282aaa6c58b2a99573619c8e1cab970ecc5b551bba3764e3a435c1db162213f43a5875709ca563428f8b130376548c098923310d61f5c0b08b14ab931ef49af4c5b95ce3164ac78c5aab7b05dcade55c7899205848f155c580da0552ae1c4dd27ed57061e293f71521491e266924727c956fe2c89572ab7b137491955bb889e1292adcc33306723292a5ac2e7296949e61999278ab6f25741998a0ea777080c1008205277556d63ab9475241604fca3f9399094956ce3a9875705c619acad8c46105f956b61e795ad0a2156be2bc85acab5b4eb498a408d811a02d2ad5c20104bd56a63b895729c3b04c434f81e50ee20d9446892cb104e21944638e1cab4f06f428f537185ce4dc2116c323064204ec116555790ca124291ec753089a356425d858107fe48f293cc1e72aae49e43b78810ab4b113c25055a383760ec2ad0c69f27fd567e256959d8d1e4fd2acac1e70d421db4266850d1106231caca437782d60ddcacdc2df06ad566627881aa89cf1a5427355978402081419055958b221b32ac9c5790b555646a51836302be4e52311c5790b51187e311861eab1f078c912558d894e1272ac5c2e706ad5626950814eab0f1a049fa51eba3d6514aac2c16b1bf155ceab99522ab071d4c3ab844f0d0a19aa229c4530975560610d8264893b113c09ec4a1093a04f41ee557f878a0f0424e5399840a0f14334854ca6f702b421048afa732086c45748119022042c9bd80b4aafb0b8c191557b865a02d2abcc74b0eae1a0436f557783ce555caa78882aaeb1bd40b484b4aae71a7c43188c50d9955c62ad820a8e6b032442746cfa382128a365c6cf0e6a1b2aab7c36d075d527ea4f82551dad5526aa4850aaadb464c8a483e322c555ae067884f826a213a97fc6ef02c21c7c97f8190aad304c4965556789e2109a9bad375271d559619c94c0909f0f3c354884eaabb55742575563825e1da4990552ba23654ac884556181ee36e2aafd4ad04c5556e22e84a484830904aad555d889a3562aadd01f046a418a120c24d04823f42aacc131029d489603d9224a76b4ed436455578ede1442aaac5f30c81554e16f920aaaa304fc193472383b61d9426693750e45553e09787c1118e055412c80b4aa9b01b4131528da51a1432608c12f02623042aa5c1e703c62b7a923d2470a1955269239410aa8f0bb417e48ab8b2222aaaa2c05f086d550e3e288cb0169550616f82feaa7f06ec25f484f909e10caa9ec76f019253daa9dc7570e961b7aa9cc339065632caa96d52d203d48960989523244a0552a9bc4cd06ca20baa9ac11106ba0c02a99c1e72a2154c62728518aa1b04bc199950d016954be10d8260a107420c1f1907aa8d351a48a8552da8d64022a95c3e3220554a6253851caa4704c4a915527838a0c9a18ac12f062954963b78810aa470f3ca90c69f092520460f38810aa3f1dcc288551d825e0542a8dc7730a1154662c895109e1306dc219481190224f723c5c78b1e11540e2c89502aa2f158c1335515807e4852a89c6a106661b32a88c77329661442a87c10903ad54368f58154aa17122c25743d58aee0f52a84c13f0649)) (q (ReplayFast.packedGroup 6 0x554aa680b4a63b31dc5e48365199122ae30283330bae22aa664c6a10666353c2c5812f0666539c98e93fc990b332424e95e105252be657c8c84a8ff2dc415f8b92a8a750fc58b8b1f166e2bfc58481e509fa1a841b093ff10465842a1fc7712c354e8606480c718f94e7665182bf18b92cbeb188b34958b0d841b28ac491d704bc47580b50422232c5978262a6371a7c66a530784c2088c2a691b785c646da964c1e503b62b1a952c4e7057e325a93fd117232e1b0c8c951c586ea0d625efc4c717bd46de34282f899af07b4288449d99ae12743535121ac7a2c7266bccd70e96278a70ec5ff0a99335e24e8757287e3326133826100ba576257ccaf905964e72653c35d194b180c3974ca1aa1e00aa62dc26100824e825c8cbe5057e2f2a5c5c3870c0613bc3514b75a38a1432589cc99057e33aa34ec75324fe17e45899284833f067c0fa469b85822b0203ac07519962c1466940758ede483488e8ef122123ff434d869d0d3e01d41dc81f90ab6332410593af254a1f7a582c3cf22112bf68a8916b07ca3c8257cd6471949298678484a4893b1d2c24e89e386fe0eba49bc3752a8d23165f1886b85862efa3d6c7530eae0dd4348c2df2bae0d5a273cce9058631ea24ec49d0b161d5c46285a30c361a44273959720ee2b0c9428cd70f5a25745288a4d00f620fe34f8131107d1eb615f894f13c6279c19c958e89cf1a44462861b0c2e168c31d849d0af2162c05687530c0a24dca5a84e710d61eb4530895916ea2e2494280c915f2213c5c54af98eae5632530c58b057e07a45a08b6516e20d94482c6a1065a353a3d6c86b120a078c30d875714c20ccc62b95cf193e01ec063928501d21eb442092c92b1a3282530c1e30c361d5c03d8a610eca47bc8f695cf2c6a3282530c07b03c632a498d8c7a920b0afc19c861b0eae46dc62d89d12c6921ae30d875317224e9c53081e3250a21ac6678c79194e2f9427e807b072e04bc07487ab0f364c1c0ac83752b1521ae15f8bcb18c23264195812f00f61dac1b292ca8d23231430b85a30c7612742bc858b0ea61a444358aaf12122414a5a9285154a512c93f8abd06ca2b0c55791112c5e2aaa435c8c50d22186c2d1863b093a15e42c5875710d6565c83b8ac3250a56a419c892295871d2c3ab957d037a51fc323486b8c36185c3a98937296a139c5618af915d624845888ac7072a4a14067886a9587448430d8757236e24645828ac3250a3874ac68afca36f07943b8812f11d655ec10888cb04be2cbe3e295c4926f008c8db932304bd1a4630d86170b4618ec2bc87530eae2c6c55d893915ea2c8449b839103ca4a14a5a84fd019e49fc5678b3d06ca1dac59794530f36208c1d386912221514e094812f2afa2c0a597c16102be2cba462c5790b161d5c8d991af1a1a16a4af08b13118a1a44a9e94532c660b0ca7b545385960afc3b891ed18bd2316af095f1236612742c587570d2246bc6869121222e129c4624b13871a1a4a462d1af1a1a4484b1f963b1626139c465869f02621f14a298b1915d62314a8182d52a6b0e2c17c545383ca353ca9a9452aa870444180553d86720cccb23941487ab015c1ea547f8d0a56ca24ec5790eae1274a3a932328fe186c83b83dd095e57e41df8690a8ff1d5c24e943fa3661a42991c04101091a46acb80bd0d2141de2bc85a30c2e186cada4691817e57f224ec49d20ee46bc68686912c1656e2348cb271a1a46bc05693230d2141de25785790b46186c83b825f240e0104a56808500460084add50778c360804a3f96032bd11a462bc858b235e2c9c34885a8990b2be4aa18b008d231d4c3a580c10d22565224ec579015a08cc3a996490c5618ec2d186170c3650fc83b8c852a7a587ca5a849d065a0afc5b2449d8c3618143ab8959171a56b424e9284aa7b0ce41998c9f194601eca9e4c858c3618145c88a61190a58745119207008252b4add543fa22e4446888943f22430ce41998af8a2232c6c55d832b160541de3a991211ffe34dc2db85b9222241dc05185cb1c060a04b145649a35e343488b94152c17582c1998af92c8f0b0c62b531ba6be031c98d56458ed2523a906c1eb0ede483266bca65057e27fa642d3a7190a0afc66b4c85a74e318463f884f1909590e272841cab5324a44938923127256a44844a6194c20afc4fd5641963658944178b34ac7f1dc43b68b18ac0f24cc1608920ab2b3434b03963f16322b1c57c959516394e7615f8c5e918b1db4b1d88c5101a4e7457c954385822b9aa7bcce92a863292991c76f00f64c8c0db94f6ac7f58f41609537159952d61c594b5051558ceb198c76ac7b2bdc1608b3aa96b080ca2d94b50a99495e14b9256ac6b5634942561d80f63c62597cb0d2c3a2cbaaa1d35f0eca550ab19c2cb0eda47b462b550385821db45638af9163a076c0979503016a0a5c46588c50f8a203440a8151062a4cd408882d52c6a2c1ab03caeb15e62b045738af72c0e1a841b28d4ea4df18ecaf04cd599aa2c4e5898aec964f49bc5934cd5ac660b0c15f8cd4a4df49bc165963cac6731c41658c82964f58cc5994b1396260b045935637971a0afc5b5563199220afc6714b9197220afc5b7526f99c20afc64751afac6246bc67382bf192946be8d7926eac6358c459c4d0dac6e343455782c1155158f61618c74ac771b3405a96398d3e) (q (ReplayFast.packedGroup 6 0x4a9416584e6804f02d42fd8027093a58523fdc4a514a1009e05a849d004e17e42fac38d052501d67ad80e31de1009e05a849d08a6009c24e80b500ea555430c86170a9a4fe405a85fb158602d430b8375093a0a3413f9207003a576412f4027804e17ec149828d06ea57ea229c5fb2bc50aa6101828880eb1d2c4f1807482a7015c10c40758ff601d4b1b87fb00ea234c05a861b274223aca1f849d1156185c302875703c6054c65c8be119960e4c0af86f109fa534c9ce947508a6099c2fd95ed0109054e0f193a107220ce415f8bc718ce31f41b2815f0de213f4468882b104606e4097938d18b901d624e80b511d61fec455862b0ede57fc03a947f02a60afc5a38b8112b6255c99f4153968225244a68b67099a184c2864075abfe23ac3b7849d016a1fec455862b13fa0aa403a833302a61a9c229c75728ea02d430b849d0c7657b483b808508a5054e5e785f5190901d605a862b2bfe054c24e8605101a01d435348118bf60a3203ac75728ea186c30b82330c0a162c31d92672bda41dc0428074901b0e5c3b784f7101a2f4c5e786f10d424aac9f3480d8ede321444188c7102217d65068a090c26326a0a9cbbf13b227740a98c64855313dc30d86190c2e18143ab8cd1197e2f9c63d80c927ce0e4c0af87d310fe3364925884d0f3610cc094812f079a2034252920b2a124e6410885f5055127f619c82bf13fa54dc5de83612ac927f65e68a5f18d9234e67282bf1925203665482bf18c51fee47580b50c3618143ab89fd0ff62c5c55b8af1166e2b2c5848b1f28960ce4562945302be1bc427e80cf2bbe23423fdc9fd11d602d430d849d0eae1dbcaff87fb155e2a945548aad157a2ac456280cf0de2057c26684f711a654da3fdc76f0c5608cc5318155161e2b1c57582d316222c1c64284cd072e1fec067815f0de221fc8f1880325622054406812b27ae528a587c339105e13142fd8423161b380c1464a63963a2c3c5688a5f86720d7ca6049fd961a02d2475c0b50c562cbcaff88eb17222c4c3b484cd161a143452f82bf13fa27e43098c6a94bf297c531861319792c3624e88aa91d72cbc05a861b093a1d5c57a8b21019e22ac5868b3d0de22b3c0af8b1b0eee0d94b1295ff09ee5904469c50d222223169c6887e91570dd49fc481d871e1d4c3a584f3194902d605a849d07160a623e5c12503550a660929598816b1d2c4f180b482a7184c64240b5816a12748d988ab1a1a207405a81e3235e12743d68153254a1d943e595eb118a31dc65d82991032206c4328887190a2c9c46988eb098a132c66e923d264a3354a918ccc91d7078c0af87cf235e221c6428b2718ee031c1cb8191028a23aa469d1af03c61d9463b82991036221c6428b2711a613142658cdd247a4c9466a9225199932163b292208f971eb40f191b30eae0ce415f8bc918d20d944688823102a528c7ac82d502221f2a0a9c2cb09ce23140a9849d235e1db40f187ad05960b0c6328363199218146428d49098a132c639923d264a3354637883f80f6164441f4d4982be0d8cac8819105aa1f1c90595a119a932163d68c6503c646cc8d7849d022205147ac88191036219464284c5099631cc91e932519aa548c6374c858f9e057c1b183930326037c475c4e51cce06e20a9c49d235e1db40f187ad05960b0c63283631992057c3ab88eb0f960b54a51881910361f043e7818d01c6054a3e5d20b0646335409484fb0f9523ae3d682cb058631943788393235e1db48d9849d0c0a04447ac881711a61314265818718e6352491e931b1169234e2729118903b46cc05a849d103a22ae3ab838d0526565c2e185ff260e46dca2b481d9a1a02d489092c9235e58fc3d68155103a2c645668af316160ce446893c5053120763d68155259246bcb1f849d0c0a32141c986f111d63324455833915d60a6440a8817103a234c98e8b1109fa237c35f871d0bae584a98ec8eb2652132c98e53298de20e4c93086bf116a13e498ed325162923ae34d8ac691571eb46428155259246bcb1f849d0eae057c66488eb15d622ac14c881b0f9e064426284cb162a48f49928cd52b7e2c4214cc15f0de20e4c302875729464cd416a829924160c8c66a812925fb13ec34f925891571d5c24e91af0f5a23acb1f92c902aa32146648233115646cc0888f59102a234c97e828d0bae170c9c784cb162a4c9499452fd893a0a0c7018ffb89ca108a7acc7572b2e528c99a82d504d20c8417e828d04461a5c34285c30a9923ae64286f102aa4b24b1f88d111d6209c411882504d21f0440a88bd051a528c2eb82d50e3a0c8c336812905fa04440a84cc9964e13349ba850d0bae21fc146881526c132168da8b06915705543a982930512175c2e1826904fe4be4701808f11560ce45838ac7266a2054469938f098a132ca7c48ab82aa3fec7ac8037282d05565628ac706c62c1a05ac74b13c632141ae91af1a1a2be40aa8375071a078c1998cc9118a139c05a931d19765724406c80d102a4f7414b9334816b46bc0aa8c85071a343457c81e306ba33242738765118a0dd424e82c318ca02d4455828ca37746ec99a48eb858223448da92fd15810556642835d071a44841ba8d0d259246bcb1f8af9093a332458c8ac7160e02d414691af2c7e0cccaf0859111d502d6097833304d2173413f9335003a2064aec87c1118e) (ReplayFast.packedGroup 6 0x4d6466e56378c9e112a6d1cda3041558d63c4863eac6713340f092b0ac6306f491c562f8d1619fc2a65629a50a191222bc57d07b105d60ba8456a72f4e5c38f562584ba16c2996d32d0751582eb05843aa7370ffc9cd561f82ee1c1c1ab46b38afa50ba22bc171005504f622b86b30279574620295d0ac3b1d2c30d86e10c45586e3ab843aa3db0ccc8f656138e961b82b07c6af27e9582e0e684a4a71310d421b875327114c4e0bb931289bf137c6dd56098e42580e2eb8420abdb1bfc381854cabd3186c8e455e58aba5292af0c6230b5215f421d55df8af61acc2a645c190be22fa1fec4fd09f2026c2e083fcabbb0a54a1c55c587ea571426743f789fa13e41fb55d981ea0c149eb55d789f213ec327844490b713e427d864f099e216c22244cf89f213dc26752b789f213ec32792b70791133e38984cea56f4adc22243f589fa13e42db83f4ab9f0944a5343f7812a0fdaae4c4f909f603dc22355c5907621caadfc1030055058e3c385188133475404c826f02c61e3a32cc65905b556ee3bf83ae87f716dc1fd55b9899a0d9493e55b7873a1ac43b053118bd64c42744c1e300f23a229bac61d26e956ce03495b2ab6b16842cd854ca36346c411855b38b120f72ad6c53d0a6a16baa02c55f28094e560af9395266956a61e78cf097d30f3c5f4487190e209343f187ff059d499e933857d1e1201a48f254f1a9e20b3aad2c57f045d197632f865d0ec156863c086e6a57b033c95e559986ca2fdaacac5630b51563635686ab0a99562e1d581b72b13209c3e093b89c3b17bc70e557d8f0a4a6231ac60b0c694b7e0f492dea57307a406487750c164ae2aadc69f0d9955260e6843aa3eb369c8fa83f8a5bf4b7c076554785962f62a9ec7870c8954860989520a773078c9dc55238ee64f9aa8dc73f0c6d48be19c922e8937126c03383de89471abc25154f9a9f2301c57082bf185d171e2e38406aa1f52642d45509a96a16c2a81c57f04bd53e6a7c82cb05822b4aa7ccc0105862b62a7bd383056a189c2c054dda7f600ac94b805d056953266188ae305963142a60c201056d2f460f48bd0a63707a41d44b798eda2de265bd31b1f79152e2a4854b196e00aaa5ac25f0afe16a2a59c60d112152be29f8f08a77b12249de8480a92b0c0417b866305d9021e043805900be10ea39ac60b0e6951fe1ec806387be018c8e454538ea61d1c31f544d8d2a50fe2778730a82f02b41474b2f8e8e1d44597540d8d12500e1c68730a7fb0074a2e4b858ee207b45c253f98ea61d1c32153cb82224a4a9d0c5a10b3649129cec59d0b4649129bac5a726e31e04322411d81ee502a08bc11d000a045a9b0c57d0b594d360fc823900a65252994c24b2c314c761b08ba89f27061c0c58f92a6373eac1f18fb0a6332eac619836318352fe61b08bf895872b0cb074cdb97c233942658cda97e733f468384cb17e54c5662784cb17654c1e2af94029d7f173475f52f98ede50fa964c1e325914b3e35995a4a59b1db4b0452c78efe4f2a962c6b52af90c561998314a5571c1c9b852a58c2a4c52932c6bb2a1103362c494c8819713f406640918122032a3cec4fd0f39202e0ff880a8f2f04bc3cb523d8c061d4c3a5838d0d2a1caa915c05f29b9489631d8cd0a4134c6490452218ede14328f8c1e72b1146de00b801f011141de2bc85670b5909061209076a173029c1a7810902f142de00c8021011118a62bc8628a16b071425f4875899e21d441950ad807a00fc7c150779fd6433c11d903e973b0cdc5ce4c1d82c2057c60e50498b0608aa7e9c27123893d663b992c70c693b9616f92889d971dcca59850c9d7f160ca574bd197a24b82756c5970b2a2e82710c1e51c412f469678bd09ccb026ca26425b80ae4992129c25304b63afc75682451d61096e12d8251046e3b2a12dce651de9094e129825b0486093c7e9425384a63f34123900084a7094c11c90489ccb08ec7624e39a456157c2b090b69bd73b941288eae9a93229466ec64f0cf5327e8578c9f1dbd33660f0954899a315e4664c5630b5926c64d88cc914ba0af44ef4cc9858e0ae44fb49b19392268416089b0998f35642574cc39dbe433c1f490ae8d271a4c7728edd07c63b6a349d0b507ce0fa485646838ea61d2c39586930d064a1265fd1031de20fa488d4b77865a2dda650c20519411e8e3d18206994b00ec7504c9f87ca42e25e9d0af21720f8c8674ac5958a2f4a64ec7751c724b8a63ec333193d2d0eaad84ae94132d0c5044bd3abfe57925a1c33916852dee196833916f52de62c8863692af50344ab833916f124de5e9893697ef0584264942497cf0f0477e4bd98eea0eaa5eac69f2bb92f4eb0f83392b6d2f463ba86349723546c9628632970b4d349174b818ee64b325a5c1ed0eee144491892dc965f1a2436f4b238d121b82590c7750c622c4e96792e0961f565c7324b09ab2e04fca84957d1bd52b16aff81e503be2d2a561cac306c20d945ea4ac399860d7c5fb4a63821a121252fc27102d60dec1ac4a2384e20df41454a0d8dde058426584b494132f441958b4e93fb09c41ba828a92b7488c8f8933492af50346584949970a0cac64e4937944625b2475c8eb06c20d945ec48eb97f60d7c66348d3926e0c02455c37505d9203659583cf1645139e00f8178893b1d7c3ae85cd04fe4be405281d6816b))))) (q (q (q (ReplayFast.packedGroup 6 0x131c4c741a98a161d4c76581a91306248c30e84df0c0a1d2c1f9878b14b10fce1e283c3097629540b081dd14ba5ab452680c90ee61324286948f11021f24b5280ad16ea01541f99411194e29a21f9ca5d0ee613240ee96ad149a03245ba81610a1a22043e4818f005e21fc42692f107e623e414a83b50dde4db4b388a2f01ee09c400887e70fee28b44678fde83530f141e1850b0ea63b2c25d8a550c3a297449196ad149a18143ab80c9077e030452f881d084a28bc53485d707261bd40b48767091a29640f581a8891b3b2c285861d14ba248c3a596ad149a42849f541a989fa0f041e293ed098e59149ea887f06ba21b444881a9096a12343fd4ecb9d96456e27889829d973b2c2778a689d97248c262850b0c3a29742728a59254e220445e87c90ee607ac1df83c31d964e3c26e8a552c064eda765c41b2d71226e357957e8ffb0f041e286a10d3e283c6ac8a508a173b2c31589232d5a293414a83bf07864d9452c81eb267617ec21280ad0182260c2858a692d5e133444087c92d6d142e1e183c50e160b3c26496ba859f07ac064850b110a470c9b380e900fa456c16785e30ffa226a8adc3bf078245cc1f2915aad7f049424356afa4464fb4b57533b9d9617ec99d536385be0be299dd33b077e0f0c0608420a67713144918ecb26ca29640f589830dce4d8c3b18a690a1a22043e496b89e5f0efc1e185fb08393b2e4918f2f1d951e2eb568a4d14ba248c1df83c5214211fc01183bf00360f043479487010a1e2a850c4ad094e29944ae883f14a13cbe1df83c32c863cbc52e85d70c0629a43b396bf015a106c0608285050e260c8ef81c7037e12f428f8a552676132c8508a2ead7f0efc1e184e5083d3b2e52e89232d5a293430580c9077e0f0c52c81eb0ee63c8c4c196bf14d21334911964511021f24b5c85d71d965b049c7841f09ba4f5452a56c183d602b41f38b74ad7313341df83c32d721082b5fc3bf0786180cb5ec4ef08395aee6dd8a54ad7302b4b5bd67113fa28ba9c7c35d06c628bc13882889e4703041df83c309e2107a42ac6af095655fa26fd6ad149a2974305892301920b2426f8a690ece3cbc9ae47b386c64e3a26fc7b309be29523d9d6b9124601f452e82c92d5a293406496b714b23c8c97888550f6603b4797c1e312b93c8e1198a5d0a7215041e284eb0b5a165479784b31e455ae61199276ad6f0b24b5ac1eb01da5ace8e188852a45137e1e183c509bd5ab631396acad6328bc377931314a95abe52a96a71305219e1e7886723cd5ab61e083c301b210f24d0c9a1058a0ae448b49a192260afc4d056ab87820f0c30d843cad53186c21a56a782da12f2399c0d90e655a961df83c3083d204e0f38c8510260c52b51c37f2cad5a863f793a2a9d353a4180569f8a5e1782b4ed43522055a6e2fd95a0ad331b5c3c65649859630b2662c56919894a3e16f96488c8b190c322857d251d5a5e60282bf18595a46b488c4aad2b1dcc2c883ecad2713340f092f6ad232b7c1618c048b87170c2e28760ad1f04bc19993d2ad1b54dc55f568b935a243c15f899ead132d4c1618aa6ad075a0c16482c7155d5a1e30085f10a99597e4178ade99d32cec1628ce8abd709c4b2f4ce1858a3382662d1410a9a17248ef41ab871606aa5c7cb8f16bd2fe63a3866a97af57ac5fc8bd706ca33125fcc35f17f15a1656682bf17911fce90987f3119d2e3e55c82c5171d5a0e5538b5905962d7ab3fc1392cfd58063579600ad0306fc8ef54d7a9ae4532a64d4c92d020b241638b1aad032ce41628ce6a70330241618ae2a4bf497c01c9380acff1abc250567b8a8a59ea46ac8d52cfe0aec15c8b18acff2bcc1628c7685bb194416e567d8c3a009a9d6c29301420a2a732ce65239a233a1f0c0cd0fde4afc90583e0a5a3032496893ad2a4522a64548630aaa31aecaa8567b84ea4552b3cc5a12b1959de29f85370b5159d611791d900c2477a044c05d04ba0222b39c64f280959c60af8363032521162658844acdf186c1eb843aa6db0784264850f26da12d297dc01500824beab36d66d15ca0b2c619566d858e0b2458e4e6f812a39ba98fd1d50fbe362a31ac82b10a6182c064931f019220ac41487b1115a03ac31a80ad0bae108a9abc50326ad59ae2d7929eacd314fc29b85aeaccf0304b0a55c3889a570ab32c66505d9598e3c396618bf6190ab2fc3750511504e32780f728250d361a682eca4df097493782b4a9270dd4a494ba1a82a2e82adfc0432b7d546e3b688271052231c456951b0d9959761ca812f0fad344e0048d13047e3642338c6710bb61c6aa24c1c506ad363e3b581610996363a961c1e9059603249619448a78f0d7c971815f278d596e3c289e2acb31e141d742438486091c36656578f120eba351c6fd0d4559560f78385075938ee161860d0ee638eca91465981fa1962291c0fd0a4619627a7c2b91e9d594e2d38640aca3167c2d2854cac9f1d441ab54e3866e538ab26cba1066a339a2d5c5430a7616aaa60c2032981592e1cf87870c3a1d82b24c6b1064547ae3b8813123d6556ab23c4ad0dc5590607180b2ac7f00d40c280b6aad7156c6969618817302e43f352d58db24b5281dc1e503d22ada7c9c6152ad53d3e194821320753ce67c98f3903123d3a6e5cdcb0231096e0fd825aac7b140c2828456ac77097496953598abe) (ReplayFast.packedGroup 6 0x38fca47888523860f9c076441f859e29a40d4c5f703510b3e16789830182107c2eb9616883f107c52c8769059e260c3c5842d2d4e295426385090e3613b446d4509885a0b3c4c183bf078a19b4b5f44ed910e1422216c2cf22b5107e1678983077e0f0c27683838182107a167c3830d0e0b3c53287650f1610b401489df072e1ff42a38a590ff6237c0af85488ff713e427e8a55264a2932343c3830f160f141e18a2f262629540b082cf14ca1d943fe802913be0e5c21684f911be15262a487d70ff61a1c52847fb87820f146ac8a0f025e25723c5c3c3078a1bc4b584547885a0b3c53287650ffa00a44ef839707860f1427b81e1099a143443f8887112a4ffcb58442d8052277c1e083c30c0a185421a8a4c859f15242168a590ed2151c52a82cf14a200a44ef83972b8e1a1e098895c8a9300a44ef80c71245151e1678a51085a296426687690052277c1cb83c107860f1498984dd145e12ec25e815f0ea6071c21e8a4d019e48644ae442d895a1394343438987820f0cb54438383b625720f9c3f30f1626720d4c3bf07865af2014c1a90052151c0f996a3258e10b4b5683832caa261c4ce89970ece0e24462897287130ecc4c9927922e50e0eb2a894083e7151c0d48029085a13142a487fb0efe0e0c1c488af2d5a5a8c0f983b08ff70f041e287d31ab222bcb5187fb132e2724541957d07024a6403c8131153a49743b1833b26422a523fdd6ad1252257c4c38a6b136a55f43fd8a7692bf24a4462965512e523160f188c492531d8c3b392991339231616480c90c164d720f9c1e303de07cc4c389731326265c06480790ee6231428647d3acaa25ea2a4c547128259540d44389871225ea2a3c1a9005210b426289290a8e152498296ad07820f141d9895f14f629245138a9b01920e4c0af8d592d462a1455087730fa5257e1bf96ad12be0d8c4d48a13115e5a8c93b89b514ea01e41648ed89353257c0af839307660dfc0ee84fd019226a450e8927115e5a8c3cd89c1152a1eac03c91f893530d8c37881dd2d26488c4ad85d7110209a43e4828f12c302b4b38495f87664c140ee96ad1466281c51f80c9115e5a8c4d48a432722488a462c2c9255d15262a39305085a077426296ad07860f141ca812f06fe0ecc2a488c5146628fc27e80c9244621fc3cd815902c228ec261874713c52316097839503ba1314b56815f06c62314538876923c6491c06f90a4918b057c097839503ba13f4064879b03721f1c40d9671266a02b413482888a930dfc0ee8a7b14922a6c27e80c902be597444592a72cae2a822a3c42d2d5a151c064895e8a8f5ab42a49305085a0774262854712de25444aa86f106c6057c1bf83b32d460ebc4b3896b0e9223149534547ad5a1524982854702be25522a4c4fd12bd151e2a3888b12de0ecc91189668a8f0e540ee87d7025204d42a485390a8e15041e083c512c212943a489e292534b1c0d4492787820f140978131143a247e6ac8a80885b10b41d98930885b10b449a8789240110b6216965b127110b63b984c52caa24340f096ad124e1434443860b09fa0f041e29305123e0e4c21687f7912a1a8434f848d92363564494442d87860f1437486f10dea24f4496877f070e568c2614029835200a46538789253224342468939194e1fdc48488af12260cec1e083c51ab224a409883b312621dbcb56892707864f340dd84bd125a13240b0910d2226386421691e28fef123449c8ca7076624c448d87f7127a4f340ec81bf03de4794486890904224f8c64247f7891a24e465383890fee24344968383076624c43b79353037e24248f2821127c6258a653c48d1137521c01183bf00360f040428efc891b5ab449383c107860f141678929079e55f448687af22ca457c8b08931096613344968dbb127900a60d4965500510b3e254889a805306a4b528ca707663b2c01480ad077e0f0c24682cf0f162076301841c8f17207454d42cf83525a940568ecb00520ecc653848d059e14e41df8541078249dc2d68efc8d0f0efc1e2868f08fd0b3e31585fb0f160b3c1c386870e610b3eb56829515360b3c53d448dad5a4c141cf85490a8e0efc1e2870b0e120fcc734848d0c3a1e242fd929f0f1647cc2f3847e994f329c1408e888f1714e42a087890bf659aa246c1dd091a59c44d48a3f1466290c16493c2891b07743e687c92386220491189c114e22a5406482c901d500a61d988af03ba4c1405696ad214200a45198a07019212349638a48891b13dc911888111161f24246835d194e255451d81612cb912369f2942b0f1500a624680290992184e963837f194e2a42014c15f260a00a42a488af05da4cec1ae8613239e044417b533b82be0774a0887c911021434309c76313c512360af83b5091a0d8c911895b25b607f430950a1915e077498280ad2d5a29c451f8a1d09fa03241c9815f258e2a6c24696710f8e1e6c09789669d973b2c1d988af12f6264c8509173acb62662850d27912813b2eb5689872d4a0efc1e189731d9610727efc97b1ab2262a765c0ad0bae17ec3d7899713260b249294e8987860f1425e84bb038e1d4c8ef4ca787860f1425e84bb14bf06ec3a383b0903b132454847fb8b263a223fbc3c3078a36ea3c5ca3b02b212f2285c6f12d25137e3099222891b0f0c1e289e30e8e12ec1f9c3f30996133454443f39326)) (q (ReplayFast.packedGroup 6 0x4f740a886c903fe03d42a882470aea014c088802f2406121c3da84c50fd6200c446850d28ca085c43f860f27fd05961df83c512f603ce09284f1090d01c6329866f0d91014640781e7077e0f041e2805102a204bc4bd81251f5a0f947d9405183ce1da427b83b5077e0f14088802f090e1314286887f11160144079811b0f6a200c0b283a702d2059c10b88f700e21e3a10bc6a1062a0b743644165876a0f0c1e2931309c225fc477897b02ca3a049ee405190da131401783c3078a4ad41d3931309c225fc6a5897b27fe1b3418a965d27ba0a842b880f500a2091c10b811b0f721fc21d3c3bf07820f1450c951307ce0fa489f4383870613bc1e183c5074e05840af8a91262629221d3c96f03ce2a8c3b78383098a143444188c7101e1f0406583bf07820f141f9811102264a0420f848b1ab2289c19983152d1e544c2c783a70ca20f9c1f4867b227e4f4445b441f8a0e12ba1f9c1e70ede131428688810f92220c3e081f3029e5094036835d0a9211c4180438392de07cc55181e70196141c1df83c1078a11fc2438111299e220c3e081510666331c51341f387820f14098812f083d032e1df83c3019613c41c140cb81962a8c4b7866d133a0fcc3b781e709ee0f041e281f300520b3c50183970d96232c1d38333144e356454281310c2621fc38d95c7018e24f238dc397152212f40ac893d018e1e6a309c76f12c6184a365c76f03ce0f041e183c5110e258c54884bd09764e240ac81c50ea229eca2084a502622a121d3c76f07820f141d341f38ede079c1e083c5067207cc1d3c6c9279e1a8420f41f391962334443882d12c60e9cae0835f1491032e336876916460fcc065802903e61b2c4a08d4b06721b24465888727ce2432365c3c3078a0d94a9b84cd14ea0ce437486ef097625920f9c3c3078a26641b284cd14ea1ba437784bb1519032e0658b2307e61da4336850707860f1438d84bb03e61b2c16795ff1f32220c440888b118e22f4416872313322a341b289b48e471c8c4a08d4b06721b22391c36528b226d419c89648d970f141e184bb0ed219b427b872306ba278c3a487890d9625b44b28941129e25ac377896306c60e5c306887f11221a7c35089e712a11b2e3c4835d078a0f0c25d876909ee079c286887f130e0d8c0c2817d0d9627fc54e93c112711b2e0f3850d1106231c3c48749131e4f3c36586c90d42279c2c88a2093cf0f041e28d590d2228da4ebc3c1078a274c6ac89e6931f1d241998145131e275c34889d2931f1d241cb91e30186033c8dc8a330d22284a4c3c99912ee263c4cb8d4b072e1bbca59471b8cda141c3748747130e12f40f98a750e3625041b28d5f93c60b3a38dc66d0dd229d41ae87470ed213dc0f3850d110621fc44088c7117a1c6c2eb8d5f06ca0ebc16749b987820f144dc8d591349357e3a986e9133225dc1cb8d4b0d92224436283390c1a162c1679635132d352e1e083c50d3e1a847ef49878ea61ba43a8876909ee0f041e183c502b207140e384a5087a352c2668941133225dc4c5898703ce0e5c098869f194d352e1e08751078a071425281bb0e8e1ba43368a751a920b3c7cc8365110625044cc898b118e0ce49e74d4986ba0ec252fc35314be0d52653c6151abd1c8e1df83c3078a29d437486f10dde1bac25d8a3b151a263c4b2836d0e46044c893912d22723a1c2254b23819613c40888a7681970fcc0658a7d824a29de06081aa8caf29f46ac8a1887e711bc46140cb8cda141c1e288c308ee032c1ae82f107e607cc7e18f9d01fa29d43778dbd0cad29d6b1992b103ce25021f9c76907820f0c1e284bd097607143a886e9094a0c8cb19898b12f625044cc81310d3e0ccc0f393b481971da428383c107860f1453a8fa31f4235c47d28fa9099a0fcc4a084bd0976079c0ac81c5038e1d443748753094a10f44c580cb130d29d653a850703e60efc7d794351f0929d61e183c5262612f425d81bb0e8e29dc1b08a7494ef25fc1b28a7587620b3a534c7830a39299637886ef147529761c88397005227ba52cc3cf254929563ba82c10c6d2946305860d149b29c4b5689ee94870b2c1618029129d13a62748986947f214c9784a2f85960b0c51744ef89e213bc4ce4a2f8052279a507d3692635277e35886e0939308e411a8ed49383077c0b08190936b1bbc3b5871e93534f14a5149838ac254024b9c6b10641257e1828659100a212c0a9495d8bf616b2494c0ad2c2d248e6a4889e91f305ac1a948c583f200dc04a934291871524011801b010920760fc855b0b6e42fc10747fd84661fee2b08d208f1748d409946f38062156c696820a8d0f1da49234549877e0f04afc454793720f3c4da450985be0c8418f8751289113ce3a887470dc1138e3bc8b2282a715dc0a9442d8ea21caa20fca271ab22a12167c2cf14d20efc1e1881d085a02b420f8a5d124600a44ef84c509c64f0452c442d859e29a42168a5909d65884167860314d1138e16784eb14d110b620f8a5d124600a44ef8509098a4f041678a69085a138c52a442d924600a420f91b314ba07ac4ef860d098a3d6421692a7059e38fc2a78d4b10fe492c471857524b616e44368a6911f20ed4279921d13061bcc4614509924607ac01489df083e297430691b32c4213b62eb8b80885b248c0f5841f14ba1dcc01489df0c1a46cc06384c5254e) (ReplayFast.packedGroup 6 0xbe2309c20505f9183e102820306da297a2c7c4e5095a120a2b9c1e1099a222c99e457186ea0be21e2c17707891526102820306f24a222a3c7510e920db4ad1835688670f3c426886308661cfca5f454180320084042453987160c02277c6a1025e1f0440788c702a20c54274c6c909c30444980448d8afe097493a447f892a4e0a221d55b26d65482220cf391ea90f1610282030e0e0d6a1e1c1df03ba24821e0c4cd0e410efe46a94f8859f04fc35d94eb275100a6b418b8e8047006c33f868b1451006e011801b010a00a2079c68f060100a607980291de103ce0798029077e0f94881424787ca348a079c02907824422028c5fb051500a6461802900a21af41df83c1078a2f4c36c90d31fd6432407990ae805311fc167824700520b144a342478052091c1678a4312d50b3e0148908848f0f0c014894f00520afc4844165a6de479a079c64f01db00fca02402981da03cc01482cf066a01ec48940298046006c042854900a200a436d89e280530144014965b059d00a601480ed0046006c04283bf0782268434940f3805203b4011801b010a14e41df8541078203cc2d6844313621a4a079c0510f02357c0768029252a008c00d808500a20f041e2832b066a26844d28edd1ab20ed42a381cd2d5500a60768023003602141e096ad00520e84195833524d626e448983cf00f63c1a076c023003602142468029065603b425e824681db00a4b568023003602141e083c5088203cc27081651ab2032407644e180525ab40288a1514d61ac49938a83145e4ae42c59580888300a4b56805109c2284c48d83cf25861102270c0230036021425ec21b04bd096e2bb80f704b51236011801b010a014424684bd2cb646ca25ec3bf0782327a246c0510b4e099a23fc2cf0887596c02840ed80a25ab450980ed08834dd451040ed923607943ba82cb088228749f388852386091c07644419236014442a8a15048e0f3c96143f38d62567a1f4c39102c236521e1d37500a10ed63588324874f1e6c3e3818c87131e14ab74383872e329a1b8d23d0c850cc68c0871522550b763b6859123d90a86097833327264d7a135c6030be9091e03d891a8353165c198920c80a3226c0d48050842f079c95141f390ae22dc66e418fa5424882074c37111f1032e1ba82df05ed01c6164935c80a3014406580711e46264a065c0230036021403880cb290e0efc5f340dd8f5603a2065c0cb255a2432065c0cb255a2502065c3890046006c04280cb09d23cba065c3c100f6032c1e78f068197152425392ad131501c60288071153625bc0ed8aa312de13947978aa1127a07cc3d782cf06725624aa3407180a201c44b38a971262249c06580dd14a22a541c48a710c2a27bc0148365067201eca734167867253ba06ec76503b6249c52e83c107860f1406e8a8909ba12f425d8159038a1d4437484a525fa2a0206ec76503b6249c52e83c1078a13e437781610372534c44a8a1d0d3e247a065c0c9018e2932038c4e51e5e226a028c0710706014406580dd02ce00a416784cd0ed20784286887f102a05ec27b83b5031e2a3447f89eb072e085c0888115048e299451d836329464cd40af8a750ca209ac3cb879b018e24b2123c36d048e286440982d505f5091e1b69540842f13343b481e10a1a22043e488830f820f041e281911476085c0a88e91025e195a10bc36d06664d8c50c419186c64a420c7c4cd0ed2078428688810f920efc1e183c509ba121c25e84bb022205640dd87471a9206420b3c4cd0ed2078428688810f920efc1e183c52a6e0ce4546931309ba29149e5848681bb03741ae84cd0ed207842868881117a1bbc39085d702c224a492340ddaa8603720b2c3c1078a284c6ac8a6a81e70f041e2848c81bb13343b481e10a1a22043e483b52b322fdc01482cf06ba0d8c06e890113fe291449c878b2d462a7206ec4cd0ed2078428688810f922fdc1b1835d2b320b3c01486ef11061f0407980dd02ca04bc199815082cb078428683b511ee274c503878b2cae288206ec769099a05840f0850d11021f24acc802917ee1bbc167835d01e6063c058887f10da492404a8363096a22f444188650f820ed41e083c506063564b518165026254842208443029e01bc07180dd23c60e5c3a188f313ee38fc7ac80110ce215cc2db87da82cb0ed447e8a3715061e2c4eb40f381e6595c49a40f38ed2143444384f707820f1448b83970c1a1fda038c38300a213343b481e10a1a22043e480cb01e62594038890881e70efc1e183c5262613744aa848706c6057c088819080e313343b481e10a1a22043e486ef00e203ccacc8bf700520b3c4a7816506c625520b2c8ed076a0dd43c5965712d503ce05684cd0ed207842868881117a0efc1e181852c1101c6266876925b20d9401482cf129e278c9e0878912d5014606583bf078a0144079894080a3032c1df83c500a203cc4cc405180a21f0444194ce80a30e0c06583bf07820f140288d5900e203cc283898b02624f4c03684af0a9101c61c18339067600a41679655121a25dc6a5837f11de1da427b83b52cae265c3069523026621fc9ff897e80a3014419987d3126d01460f38769077e0f140388487098a143444188c700a25a3c278897a80e304440928151025e25ea028c1e70ed213dc1da83bf078a203c028807102ca04bc35083152a26))) (q (q (ReplayFast.packedGroup 6 0x5a2c487903d1bd241ac84a80c703d20b5c14f83411056208c0dc93ff02520c4434c8327134503a60488a5b14a618340744263939e0d844d340e98ece03a20b5c16b139e098c512809100a2299c1008f4e82d70814101835302d6098c028809104020a4418b8355074a3d3c4c043a581220144102820306a605ac148831704c60d5410983c506ca294c26583b10512024410083a50836410c15d8920874b0cf410082031faa40dc834841120b646f48ea87df082e362c82b435594160d944bc4317935a0d944b8429180a202441aa831704260a421aac20504060d4c0b583550dd2098c1e280911416285c4d189790572077c26583a4862f014418b8291840a080c1a9816b078a26b44dd89710ed6077c14843a59b1e183c998431780a20cf41e2820504060d541a9816b040240d40dd81590e8e02442d58981131a0ae43b58329074a209c4158823101e20849258317257a262431a88e525d918d626284c72a5226422d5c2011f9e080c81a833d0762414c2d59051081e1054826904b263e46f22d5c20504060d4c0dd83550e8e0f1426284cd0996147c54343b18406350a187c205040225ca131c2050402080c1aa83530ea2549a028c34300a1069e0de83b081d322a49db4051a16e03a40288201061e16ac12940e980a2497413180910406243c4e289cf058607ac30680e9134e18d44b881ef034e4f043078f58834f131426389bb02da069a31ac6f104060d8c266815f25664b6c307c5d7282d03a64788091040a07dc10180e90266488c4b8426380a20c3c4df80210032020c2d582628a83008410080191fca40f404182391db10146101805086b704a418f414d815a0532187c2050d1e0be2131c20104a5059e45691c30402182c91b954d0c6d02460b3809104c60814100820327f647f415787570c0a1d2c3a989330186071c0df93bb06b648e43b9892103da247448c84f70a820c3c1c6893b0ae60e2c48545738de207b41ca84f702be488c266887f105e20543cd8307068d0c3e1ca82050402080c8729079061e413a2a0c35d0d961a2a131c2630d260244100820327f60abc3a581bf068648e44d643438402150412f426382ce07ac27b809104c6080410187770ae6183c165871d25164b7431a93fb055e1d5c30280c327760d0c508471d8122059c2b9860f059608141019097067e41ba307c2030e3a1c841ae83610c1e2a7a390d3fb0eae4eec50f9013065625a22b9c09102ce15cc102820104064fec8fe82af0ea6574c52045738eee07ac1318205059615cc94592dd0c6a28c41e28a6d0992131c4c2958514f118d626282cb0c6915ce131820306ba15cc51882a9051602b42eb925282cf059c048826314de1c74549860b09fa0814100820327f60abc49787570e961d4c06181c7037e4eec1ad8a1b147a0d0c91c8a5686870e54102820104060b2c3ba81e9212e41bc81f830f86820c361a1830d061e496238ec201040647f2349c0910402080c8fe86928e371a6419346938a76150c11982010b5a0902345c921123a0d7c4854647899a4a2a2b9c20504060d4c1aa81c70ea6530217fc4e5095a146216bc3612635098e06c86272981059e04893fb04024e8c10191fd055e030c0df875727761d2c3238605004214ec1008019095a129c311808504a6098c4db89b3109e268a048c2030122059c028429184060a2c14485d7015a21120b3c167071a28020b3c0910bf60d74366897506ea27540af829113da1334af180ad02ce5042148c37513aa02443c3829113b617ec8f495e32cc6278405689150192345414889db058a267c0c6d6532cf9059e3e88572829b175caf140918122059c102838d05f10246500829113b61a2c4ba836503be059c102869328b220ac3e7809105fe04440a689d5078a27a426589c0829b0a444ed836503be057c0c680ad05510246500868b12ea1a4c0b389f306ea275414889db03be516441188152946057c41587cf104e1f0441683650eea0e4447a820503ee080417e8573022227b4949818d099627a499289e1129613f430593ff0d320c844e882d7025e0c3c0a681b91f9a00c404846938522276c102820112960ce4195869313f51a2e0b382052a69059e14889db0ce228040b3836506c225d434589d482cf059c4ba86cd87161b2e102812505ed1a4e4b989d082cf27cc3388a010cda0a444ed8775040a077c0b389e902c2132c377869325fe4e5c46d88dd022200d40568821105a49249a0809505960bdcaf183750bae27548dd80b324c6233a0b3c29113b627cc3388a010cda1dd429d8543078a275437881670e3e23744169341058e267c6fe868f0b51059e1e289d50de20a444ed81df0eea0e4426689ed264a1a3c4f089fb09fa182c0b389d10d420cb4448882328b1059e14889db07220814100955113ca1a7c448882302ce252a349c4cb13691a2e102820306f623e2338c38d0ca519be05695e285230a445008657870e194e101860f8c060a2a148c6570ce225d41c281ef26a627cc3b386530c1e275437882910e3a23643e0894b122a1a2c337935f13a10a4610185d701820a42338c37f0ce11a2e33789d112960cccb2d89fa8ce3183c4ea86f10cae080c145925d122a175c4f692b30bf627ca337c20504020c8418f87492c61195e1ae860f13aa081417c82f70d2a28041b1812512e9194e336820506fe) (ReplayFast.packedGroup 6 0x2892188c05106ba4c945a58a9885af01441bf838d14cd0a7e03884cd053d0a9e378807100a20d741e087b3053f24bc2659325125505361a18051071625c41c689cf06fe0a7c4d693411056221c1e18071244626fc992814d13750a7e048829508a5098e34f8d4e83ef1e84a0740eb83d603aa0a6c4cb00a20d743e9814d1c0d06b6226849e82cf50b441d91d080e3243c0488167018e06b416180710c1a01441ae86cd03ee26020b3c0710d9a242a038c091035a18ac306826300e2249448e867112761d9c499831102be024406784fd00a20d741028201078624841d4882b1046510492593ff02520a9c34c8313064e2462038c051071a01441bf81dd0122031c0d6826302f6183414f8a6714960b5c3b3816700e226b20b3c76703ba256427e8091018e0b0c1cb835b141604bc0b387d886b713f404880c705860e5c10282012aa2293c0b381310fb10a7e02881ad06ba024416180c70c1a07de5e8814d261506b602881ad07021b340fb835b053e0dd451e429f80a20a7c1c7837f00a20dd4515438f80a20d7404882bf0eee4a2c96e930d098a1334264882b015a214c1c78a31148e28e49aa877b0bf21bec3cb83f1084a119c25d438f878a1524547429f80a20d74048897d071e0f141b7899b13020a7c15f928a86b707dc48e826386ea01420fbc1ad00a20d741ad81f7125e24cc5a5892083ef01441bf82630d9a0e0433881f70bf615ca0fbc1f7130223ec99f8a668ae70244028835d0eee19bc9864263835a0144131838d1531098e0d6835b14de1b344c8890f14ae057c048861509fa01441ae82390cae1dac411826327fd0d6e36681ad012201441ad82bf12de15cc1bf8a5692df01441bf89808ae701441bf809106b60afc0fb88fb0ce2137c533435b8d9a06b40288091124a24bc27e80cf12660d6c1c6893a86b72484485815f03c201441ae8091072e081410092230ae621fc48c835b0f3524ce1d0884e8caf01441ae8091040a080452b8a6f14361dacaa8931b14fe20ac4298a58870b1a3c17e4381835a014432b899507020e14188438180a224cc1c08a5a92672a4c028835d1695195e0d68a9300a20d74499896f153e195c5a58a5a92df01441ae84cd251625da499c96f00a106b602886cd035a29cc338893312df0dfc1884933953e2654028896f15160f1452086f102be24cc4bbc37f14b524ce499899503ba024430a84fd00a20d741cb820504021dac11c882b1046510444881290d32098c1938a1e92df24cc4ca81dd00a20d7437784cb121e296c3e9814d2661243e1bf8050835b01441c681ac88a725bcb4582b9124106b610081ad08a642dc487924312eb243c04882b9109d114e0c68452835b06b44ba818d8bf60634b314975835a114e11982030bf641bc7f5962d21a106b60d68051040242dc1ba896f2486024406389a7139e26b468a80ad08a525be048829505765a2a033c06728f925b60bb870706ea566a4b5c0d70055251e196961086f30de44a382791ae615324b4c0cd087256ca05cc0e3006202e4994444b81ee112a4b3c5430a7616ba42fc85f114125965df8bcf17b63e4c5ee40dd819204c403d843301b9255626b84a70a3a06f4954495183c601ec9288b78929f15fc10085650daa47cc32e85d10a99006e00d8cc49297006cb434947803638724a0c01b274924f600d96789273006cb3d4937803656fa49ac01b2ca124c600d962e925b006caf649298036577a0bac01b02e9249e00d9628923f006ca6e491b80364e7248bc01b2741245600d958c9227006c98b490d803656d2484c01b2621240600d8ca08d07006c34148ff80362c3a47ec01b16111a7600d869c91f3006cafe461f8036187a47bc01b291123d600d945691e7006c65a48f1803628a2477c01b27c123b600d914091cf006c9bb48e5803646a246ec01b2509236e00d915491b3006c92a48cd8036491209bc01b026d230e00d91c08057006c015454d80361532454c591096d226e38985e290cb0ab414648278a5e239a129c201104e094a1c7c0510a920e3c4be42298452351c33948558ca25012427c05106fe2482405c0f50ca2202a413c233216d1a1e0f086868a831dbc2a047f78c1a29520d4c6a103511f6e1be916c8fa70d946c747d1846a48fa09ec53f02791e5e37d94da85ff1e0c17f474389525802391c77719ad1c8668c8d128e3b035cb37434d82120d32374c5552b9d1b2e0f6903a8d2707a4aa3468b89fe592a329c3791dc918de00d829501224a5a31ac32f2a9d183e0f0928c8b5707ac5ba4541866655da20dc1ff0f2d0ec61d08a08874b076c642435586664d7a1a0c6ab2b0d0cfe3b8957a862f15642ee431181220c4415f82c314b50c46b0380908107020c12942d79456057c4c040518ca60142154c981099a295a14fc2a9099a0a7a154c98d098e264214fc4cb150d0a4637486ef0de25362131c823249620ac1cb80c703d2238c18981b884731dac98d9341121505ae018934c80a30d0c02880910042080c00c816b04c626b4515829112420aec14f82a9067e3f5c11c80831da10aa6102802100323f8404189c8853f0814100820320660cfc81c429180a226b41008291209e02441018297046a3f62148c0510a8226b2131c26302d6024415c80510552150406094a084c705ac0288091072e0a5410282010406273c4d382630ed6)) (q (ReplayFast.packedGroup 6 0x91c0f982d704520c9c6c1422983a2193c73184ff0a06022425786bd1a5e395c1148d16864f052c70942479c3e1a746c6420d9b12052c70d41d59cc603b4239874d0eaa131439481d503e7091c3898e7483ab03b426281cb1cc611d40e184ff0a022e5c0d2840d03a20f0c5cc41d19cc603b422e8e5a8113398c076845d011236cc04481d503e60b5c10640899cc603b41e5808908ba11d4239963d03a238347258d791c92372401d81d5046e4d620e8c0ed079602241a1838303a2075419381f283a300ec3ac81d1064a398c076845d08e638547418dcf1cfe157c11b871304160c4c3ef87e70fca1f8c71287eb0f72229444e81530cf619f41ad8d3f0c920ccc7008ddf26a20d2c07882ec8707398c076845d0bae07cc72d43439cc603b41e5808908ba11d42398d8507060d0a193c2d71cc603b4239874d0eaa13142eb8729064e39546f0840d0b724bac6ae432781ee13fc282864f260e23a445b88572c6e1124264832685af398c07684730e9a1d5426285d70e5211d4b1e85030a0214142598cf119ea0f3c7258d790c9e34942e088e8841b398c07684730e9a1d5426281f30bae1ca40ea8e6301da11d4b1e84c50386072c6d28da9081a069416b845283e708340ea81f31b5d0e0e0ea81f301da398c23a8d6083e703b473184751b06398c0768419081611cc0f98187260e39ea0f9cd5d1aa2193c2af81f31a4908360ea8e6301da11d42398e8b1b12193c6df855f260e33740c388b71ab6215c2068d251ca507566d781d51cc603b423a8419081a091c32787131b12386c72980f700763494430820d1afd091e0768e6308e639ea0eace6301da11d423984ff0a0612bc35e8d571b0639ec01a967282ff20ec42b8dd881db03b471941458062093c9ac40ed9b5e158469080ed0466093c1248d1b1cc6051423b80431c6e0e3a076c1451cc611dc70f84611c2a193c27f8503095e1af40768d9a828b17b42628615090e171c1238e130cae00f40e887591ce20c8c24681451c0a374c182817f242a15846e1417f81ea140c28088310fd6200c0a982db046619248db8458828b07443ac8e710646123473185030a0215749028835114a19bc0a280f108b214fc32485370cf21af42d782331a42365a0a2d205106a229441c87bb0aba00f43ae81d509fe140c27a85010a0a10ac08d81450292061c0bf8189095e1af433c867d056a193432587110e261a1c4228c89070633ba337d2051062200c07a866e8caf07443ac8e71064612346b78d8d1ad635942ae83050cae54546b046578ca2140c2808831106a1fac40188a502a64f5c33c823301e21af4b348458848f171c2628615090e17b432b824707ca3442123c2471ce219c407a83e51a3d19c634c86710f6a20c408c92050d3b052c6a046999a3e38140a5842a8ce3200c338866f8ca219bca40467187ca3502337c55d240a10ac41a833328c1171e0e88759098a18542438e71064617b41dc85010a0a38246ba8e411bf607fc07a86510cde19c46938055029604643da87b90f1e22fc04788e91c7a171c7158095013635341428dd68ce303d470485ed091a371c2bb8057060a4f5c402884b043208f46f6466f9aea00ec6d046578cae00f40198d108caf35d40178d268c2b398c2fec6d9253517b6b1e8da52c7a389c2b08d211cc658f470684c503a2140c3ac8501046608dc1278dc91a56526c246805d064649a47214573860a19621c7cd931b8a08dc1c7454784961bca29dc57f0b59114e281850517d22faa1e2c18716910f0e2598e508783131c5d843a9806e50121c7ce391b2634846f6438187f60034b1b435b8abe472a1a1ce75077207e43a68755098a1ca428185010a0a156c731847508ba36346b28d850e2615dc32783432b5233d21a1cd85096635ec72b8d670b724872193c3cf19e50c4e10487e50fc6229444e867b0a5e225a188cad11592131c565430d8aa600f490a42d79a8a3582154c7131cd503760f180dc854f555446e89270c861674484429f9c162d141b08b46852323b44a041a78a8e1a441918747034d094e2f685fd122908e66ed8153052a05361998d0c81d31dec2fc869d0c85039e15f82c51809020e0a5941280e30bb41788e1680430534048829f0ce20144100802106fe0dd45238a2b0ed601c47a78a0480e301441ae82050402554451a8953026201e419a92ca80430534048829f0576031c338805106ba0dfc1c583110042266c4c0823910561ec403880e7015a578c2eb85fb132a1834590858b04a501c603c893e80430a7c028837f07160c440a680910576031c03882a705ae008405680832ce21f348e180e700f22562041c2a909964c945294021854e578c2eb805106fe0b5c148814d01220a7c15d823300e20d740108201003217ec52d92b314ae4c9452984cb01d2162c04142a7829a08cc29d8543054e578c4ae8252854f0a7c028837f07160c440a68091057619c4038835d015a0a1c153830d153e47a43b1930c854f02b40a68091053e0aec063805106ba08e441587b100fa039a14fc671029a08cc028835d12ea24ec427837507161dac11c891d121620ac41281df0f9e22f415385d72bc602b414f9670862307a40ee8980861b057c0f48091018e01441ae8397040a0804306877525c620ac411924b102a238c92d8311151e13e491686f503720c3444881290e36) (q (ReplayFast.packedGroup 6 0xaa47a2803b28090aa601a83a92042407433790190aae0aa22a1c0450ace58ec1e98021016e003c0889207010a007c14983750a860bf4176853f0a8a16a46d889410e96108c23688468a8702dc23c84228a33119ca0e82fc87a7212c02d80848473481c6d840b78bf6022c11c80b687a30f441e98da2816f08cc20a840b083258ec00794b90a32242420a841908e611742a180b70cde061c8ce885d2311150e7a28f7110ba3d9a28cc40b082a1064484847308ba150c35e85191e8a3dc47b3803b2ce5146620584150832146405bc0350f4a52ac05b87b7012a1f9410385bc8f4b1e943d387b70fce046c10380f72031150e2b385a90af6150a484cf69232245e480d8805806a061c04a8741a852081a2a1c04508ba12bc91580848a3300d43378113030e45ec83091650776025402b94968473022c11984150bf6102c20c80df2c76003c08894b90ace01141d982ff0a3216a42a1857b240e02144028913009e444453b8741121219bc08a8113040e1f7c3f5890b1ea23d947a58239235d242e0c380af22f60eeca4b4909876225923a0cd0d0e8123eea0a953917412316667832b1955212e1da83250af616a23a0d0cd21821d047a847b58e321c5c8d0470d95e20ae458b40df81be58ec3d84519894e146212dc4a9094a1d243a887570eb6190c22c40df801e037c12d840d0812102c146848f09623ff488c8f5b223a1b040c387130fce21e4269425b84b6037c0078ffd00761b043f387a7221e1c3420c91191eb602540c380b68e1b1b043f1889d223a157c2db85e50e264462360c55f294d096e06f963b001e52e420a8463082e411c8878f5b2212447412d9114853b080c24785d324f64fdc49892331c0616a40e391e481bf447c2399116801f003c7cf8475222d003e00780df030311f423a919681bf037c360800f08d211ec23a808b04661ed206fc8c50d82003c234847d08f611d4425808b04ba08cca5c8419232e458c7b4855f006e025410587df0fce20ec3d383f7111e02dc06f80e5230e157c01b820b0fbe215c3f5864f26b250143b2905f1cba46446ed815309660604386829d273e1112462c6c1118a003c234847b08ea022c119917908161ed68ca918723221c4c3da48c5801e11f4a5c916b0d82003c234847d08f6212c045825d046623148d0855b2302239e2068f7120ce00dc02b85771b460a5414b87612125231620591808d83003c35fc475203516f620590148b7718ac38d41c3a44e226a07dc71326b1003e7dc845d08da212c045825d046652e47d88f891f060ee402b8577001e3ed4206840b11cd003e22e8fb708e63f04327855f03f611b47dd8d7d1b020e047df84191e7a00dc462800f280a368c0e180fb01f216ec2de86c10d7e0a6c072925891cf3efc2ad84231e7a00dc6d18295052e1d847c641c3806e11cc236845d1f823eec7db855f26b245bc10584cb0fbe1f9c42b87a7038658da46cc8c3093d223e01b8da6909f16dcab5484b9f2a11d48654847926207520abc5b702ad2016010825d008a0214903801f00b2247c15787570af257bc2e684ad12624fd23ecc059010903b630b80ec8f9b48cc20347b58abe4d6466e8005006e22dc7b48857081a58dc25991788f633ff484e8235208d1e8615f8c028f2f194490e478f847a09247e847619c064fdc247475d806a375400145cf8b9e101a3acd065209e1c648304755a23243f438c911c8e9b408480e87192009059e2ab871302cd1d0604a8187006a39da394c92d09811c6e2ab87131246226a388c5b70776155c327921f242d1b3686d8f53218643647f790dd006e51da12dc3b904b51a7607b8187006a05fc3da811a8d33193c69245319fee3fa47fa8fcb1fe23fb40fd83818aae16dc1dd84b30c9e223c29888470f320e0233dc0351b96369a12dc64f0aae025401a85b704b519c61cc8789071d19be80e81871e8905ce0b9816f0055021e2b38665008a021a332c61b2b5d146e01696408a33146c28c81bd0e811976a679231245d195e49486ce834f0b7c1b681a68c9b49ec2e484208c971134ae8427d84fa05cc99b46158ac64d822fec637056d17b6032806103ad179e01a81872405171e905943880371a1400d45c3814e075a282c6b10dbd140e15695fa8a03156c10440898112253a27fc0890b8513d604485e6891b0224b3244598112543a229c0892bb510ae044865c878b02248d843c3811256da1c7c08929310e0e0448664820f0224083435b8112239a1a1c08924e10c9e044927285af022446c4247811247ca114c0890ec1075e04481d683e73fcca4f8dea83ab245437040678112019c1ee41c3801a001405940898112388c0f9408983aa398c28181f3011239a427f8d830bfa00f473d855d08b6396c32781c3095d07560ea8e62841b017412e92f483e7398c719808908da39a20eac08908e239a20e8d227242d072e29f85370b59070e35e91d2834b1944182948123c234ea076c5e90c850226076808909fe140c2578e6281db06940768e7105f906969268e62811302243a6875928be1b7a076c089098a1d3427f85030eb21b7c2578482811313140e181cb0a02398c076847503a2075420c840b034a07cc04483271ca2355c25983c48113022469a41f39cc603b423a8d8283ab022473180ed08ea07540f9820d1a7907ce0e88e6301da11cc23a808903aa) (ReplayFast.packedGroup 6 0x1443414a0386762c6a175c0a10502516c015816f82de0baa4cfc021133d28064f082928c9b151432649ff8842101c4fdc4dd084d27163fd9148869b0bf41a68300901335b440486588247339467187650245255e4e28956936326c4100831e82472b145c68cd318ea338c65c8ccb17c2339434f8131072e048a4fbc28d13d609fa4f9c2491dc127be778824b1ff927b619c8baa93d70a341a58292939318ec31e857f139127164e283350676338a4abcc2d189a0ce45ae424d849a446a489d59712251ca626184630e5124ae4ab892a8bf30e3446f43718bf20dc2175c05105d60d62084c10903ad27a66d3935b242d08de0048237047a364211ac23500110966880909b04b23bb24f3c9e913cd0cbe1978b9292ef25dc5b149e9a6320d941af8c2493cf2ee498e8baa93cb560c46e41238de2048a4f0c37513b7380c21042eb84f20bac1ab41078ebe041a4dcc8c30941267e46e899e922f245c4dc49d79e36052c7dd49d585c6237235bc6b7045127462068411090d142e1b1850a8fa31ec47f18eb1047e3f32397c77b0e5d1ec692087d10496092476242359bca08d46cc478f8f621e3c4e846198c32427a3e6c7cd0a991bee25784611ab11866779824b1ffd152e37d82288247057c653411f823e048c01543278c2e18642a5413780120c9a055c1c5015604da197cc33065e32a24e9cb5d185a0cac60941f383e63b5a4cec03d1e6d240609c899c820f2404015810711ed27467f5903f046e4272196c71306590b3e16784ae810700bc04149cf86760cd45f249c9873a15344ae8383045927165ce8b8c937f185c498432d983230cc1968c5493770a7c5a849b98ef61caa333c66705f126de19189b10e921d5c8df43718ef60dc24d9c1e3159526c64ae8322935b01ec55f49a788b6109a4d2c421084e136424749a38ede4a0c9f349a18876003a4cfc5d50a99265e4cb825e933b114424f499b983e1bc462749998ede1d9468347258aca1c9422c49978afe0f124cacd01099a131c5f64993855a097a4c8c7572c25263e35d88f88e031c043828934931b0484015498b9f3e44547ad910f0d3a44624c4c4cd17bd261ea0e8486930b482c9c14981880647224bfc95d045125f6030822e91270074449497b80f62b824bccaa706562b524bbc32b183125d6193822e9127004c44946b7a6ae1adc2a6497195fe0cb458b492b994624ac671496f83ce2aba28ac7050a9906860d0851503e92596778911b07ce44224aec6b90d6a15324acd1f12999254e49882fc929f3d947af83e31ed924fe2e4854c9277043c31b49338cce1c22497d20b095d24ae1998b8c9213242477c40db814a036a494d265095d249e2368422924b31841958b6e9247449489983e322512486841908e923f245436f491d875a0ebc0df934e92332b345858b330a162cea487cb0106562c62485cb2f11bd18fe028877b0d0618fa484c14b1f4d239e108800907060c7427f854c91bf1a24455c7790e55224e00f891e903b12a49c147d98ea21d1c36f47a580860c023acc685060119be1cf82ad0afe19ba175c2eb0a991d368948ef707ca4492337c5a905af245416b465b808a4d1a2f2d43d0d81152e498953a8a33017c991430b820200aa184c7130e3242aa154c1610dde4e5a14dc0592a8908568cd862d219905f646e864282eb47dc51640df82ea12fa05bc0bd084602a4146404f925a12ea007c0b701be58ec00781112972159c02282a9082e103405e866f10960854233804f02fa0a0417b417da03605f43ef87e70fd6215c8bc829b04920c248b0905d2c0a4222184c3bb007603dc28c809b21150a6e86690c924da425a0bec03b145a083c124855b21a1013e20b840d008a159c05e884b042a0bc420b840d008a159c05e884b042a198c233866d05161a3c34a919505aa008406080bd081a105c2b3858b008a152c01582ed009e016402d839b0c7209e41a8834f03ae15341c781d90ade1d8c3a6803b0ab6083c3ef87e30fd620ec44e9179242e0eec1fa85b70c5620742f285b10dd61d641198da304320e5c30683090616224c46f91db0cb60a6c07b87d71b7205f4897474d8e9a407480a9019200a12cc0c48bf0842b04442418215233640748ce85bd0fb10856aa182810f4a0854334810d1155212e0108137064a0f4c3cbc7490eae190a10ad073042a3f4480890231fb63fe42bb83b90aae1c4c3cb421580761f648699067212643ec124829701ea0c1410a466f8552103420b80b701be58ec00794b908e6117433787a502ce00ec2ad820f0fbe1fac3ec90d320ce45ac84982492c091f6601d855b041e1f8c44e87d9211a51dc84247d98ab634fc389917b20c2495c8664167a03a405480c8fdd204612cc0b347a5a0ca43448d0917f2042495c848466f801e0aa423981110b7b0a04180454b803e4c8a2a1c0350f721e9ca55451983f200440278084855302dcb1d800f0ace0114154851909ca1374236808b05260dfc1ba96152bc60a34088859d0a86481c04281f5003e016c72f817903ad146628c80b70845150e0e381cd00b202942a580db1272153228cc2a9016e0a4c1ba828d2c76011470187d923c90aa62a1800f022202dc1498375008a159cb1d83d30a32008414694b90812380c04580850466007c02c894111e257bc32486850d7a0aa481190d3234245ac2ad88e68553)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a64698419f92f22b62074d0ab21521c4c853406b93ce01fc14f40678bf601dc2d087810042190c8f495a111ba019c2108a4f051e380c1738a3280cf01dc2d080210f02190c46e86170b4e186436c95a123d219142cd858b0ae2516c074806706ba0e2c56287b1249e1f441948a2b13a61da45ad806b1dfe3adc7648ed307da00fc14b83d080d7008403b85a70b36191430c93f90f02190c8f486d90b422374ad086170ae203a4033838b033e0d743d887d116b6274c56283290ed2144443f884d14560e2c302862b017a02fc03580c31e1210c47959169020f16dc2a3406b8c320084083806b2b6223da035c7690a2221fc426835d015a0b54a0e82ef1376274420e84c3098a05640e28cd900d60f3454e49bb87822a8a3e8cef10fa201ec4dd40678db215c4a2d80c100cd199e03d8b5880cf02b436c81f50cce0ca45ad8b7513ce274c3a69079226e44d482780670e260a5c0ac8cd917492dd612a823d1d9a3b1c38a8ece96b7327c25485808ccf43f44f3829f00fe3bc22b8c2e70ae11916b2d80768c7b199c4df463b8b722a5203bc5fb00ee18ec13296a311ae499425786188c77097cb51807711ae499425786190c7618f432295f896a301ec5cb4b499e06038c7b04317862e0f224f2c02113c901de2fd8076968b2b7c55f8ae50a162b5a03bc0770c811f4656c901315bd1d5656c8adf2d1a2b9203bc75506ba5a8c03b8075084e13143e8825f168901de88b84af24ca1d541ae858b2d4618ac14080c10fa2097c8fe909d158a447483a85b916922a4c88180771b0d2d2656c8ae3120a2b525a2d65f15b11d56149862b223a440c7788033079237fc419910f113a10443aa85e2965f2b6455f836515c901de01f80771d610ec61d88bcf168e0ccc5f24b2d8072361a591c5b91b0d2c8621389ff08b6582a587c02111ae17a419040ab839a02aa586cbb706662e9a584c1dd156d2b2e0f581e115490c5e90783169593132c67f4aa3a67a21fc40a8aa1176248b45d44aa1983a1a1a54fc47108de0c021e0c4cd0781186630c8640953b2eb49528ba495372a4c55347a18f4230a254cc07b1525186630c8a978f0e54c254ac55b1a5a083a501ca95066a280a54acaaf066e2aea475c8eb06760a7a546c279238926fe17c94630601255e8858ef307ca441230cc61900421e044df4619ad46445c46b89572b5a008430c8a85151a159c943895d064a07348f29473015a2a548654a8d951a445a54aca9115260ce403d8c01018e53f2546d6a30c322a1446b87972bf22a34a394a9396b20afc5a94a9198620afc6044a8f8492095475b4a8d817e02f44778069122529fe05f804c94b7187447849bb96b22a9c5a982bf2139070e2ad81c30415115e2db86f280c7018c22b4977a832082a14fc29f13762e4c1af8b8691d723ac52d432f803e29fa194c32f065225da4dfc6430b3626fc4c84a8b8ba21c22539c12506010f66ad983d893e74e0c28445cd840617324cfc7510d56267a30cc61913e6186412a8a7281af10ec06b92f495133fac76f824f21391ec692187d10f62537a03ac07521390f6693283d9290a16141924a878c4e036415b4a85954e2b8c19c8ad8950715fcb3a45cf8146173a540c485091213747144a7f803a05e42f6432192ba0c822e6c5cd126129ee2b3853a91bf08b48ec45cd8b9a174412344e391be1d44271467d838e0ada33bc67d0a4e19da53cc4dd273529d60f28bd8931b049c4c64a739dc2093c7f74a7189962cb24f9c9f31d7529be3068b8094db159c9b04a6b8c3e10d252dca5b197a0d8c6754a67a1d6439c1f190f694cb4564a1a902c94c713942134a5f830e150a52ec27512b929661c68a5894b723ac5f24a598c065132526c657277904260158105820a042236fc75b0e9e1b7a508ca1114991dfeb448b5e8a971dfc2a54a57ad3a3ff252ac2570492407a4bac3c312e909361268ffc94a70404531449d886e10d49e481bf039a1272528c39d0d6213fa527c375161928de01f8a369423165c5088ce6949b2844617497f873a25fa194c33506522dfa525cd8b146e081a524d6a1279125de4bb832e869f0d3ca3882ec941309d45044a47871a242a522c6b111dd193629e85350c99290e20490d8948352c4a71964c947b14f429a85ac947724c44c84a3986fe0a4a513c2c9144d267601c899c946f00dc01d8f3a8dbb1d443a386dc946728cc7014a358eae1d4c335861e9467587c2474a3186ea276c1464a2f89ca1222500ca01051928ae5ad8c0f0656309a514d01b286a4522513c2c7162d289619e827e9437287450d4a2185862ff248ccacd12320d8c5854a1f943e0af41648af6943f2cec15d8c96943b287415e82c915e9287664a82bb1671286e9c08c50943323b415a4a1780ae368a50ac4612455284e9df88f2942316542c88c3092731dc449c4a0f91ae445a505d2c512952826113854c933325744894995919e4734a1649418a0e265249cc3392ad1008e010802283fb077c0fe48fd8ab634fa038c66300e122a63b688a891e34fec4a048db8a6a24e23a1c33923d51aee35d88fc8e07008447842378042236a11ac2370469192e3b6899884fb1c0c3254087810e003a068c0d104f904e609c8742826f084409b43e983ba283a0fec4f907d102660fe8098940f1d5cb0e47f38ab21fca502c363272923beacb88ee8d07) (ReplayFast.packedGroup 6 0x52c2214ccb8b624a1c0334cc78abe00c4127820a940f003c50393470fc300840218b8116e91e96142896a8b330974045452bac3255ac3f0852b0b311b2e3d280848b8701443bc859f0b4a170a1d5c6cb075510b63a4842c998b180c0608db6997f4a1c4bbc08b00cd1cce2ad8976856f0adc3994cb984c2022a1ecc3d91ab132d601b9433295132ae04581f29953010ca82808a994f4e8c933477185961dc2651c25d27452fc61658bf10d252e4638b8b9099431ac49c34c89858e0cd41d5495182624ee23d5c0c70c1a0b0c4a8477183c601ec3b883392b164b7a0c7c0c9246e10cc3d5415183ce063c0a84c858aea0e02589c399073a235a4d4c9912b25267651b899c8fef313c60f8bb313524d02160c2c116261fda562c55f1589285e88f909d2212411c7fe8f5b0abe0b042bb8a1698fb157c10487e5114a19e4a00864f21e13106238842698770a044df49a5801e26925d7cbaf1766313c61d844d17d92ebe5d784cd099231042268c48975f2ebc5dc844d0781255626b844d12aa14743a8953e8fa350e43e8823086ab0d549d98314821f071c0874bf98e2619dc6a391dc91571d245fc46dd87ca4592129c051288e1b7412988aa924f249c2104c2587ce3d9260ec62d05a10c2638b830921c5303e86f871521c10ca61c18329045108662ba82188efb156c97496188e571bf43be872a948f180c5234997932e099a601c20100d200aa5fdd579298a187a5fbc6d90b612fd635684a4852f3f747e882971fd52a1ea3382e505ed0ade9c182b7150e16025f8c5912a3513566028c3b18263e4c61a434f830e1352082c1d7020a0d3a4b7c6cb12dd2e363658b8d03c62c5a5f7c6a12c71043e0e6810f01a52fb626584cd18852ea65d4954b16b92c260ed8b0897d730845ff82c315ad2fa613c828a971b1b2c4b78b8c97cf1da42884b15962a2c5c2638b1c9313262466f4bdf9596486a5eec03b15291146012845113712dde10d93a292df07ac4b74b49a58225f41584b0da8962d1a547cb7717112a2627b84fb09fa33b252aca8913df2a3c4f7424d961a29541264b0da19e3fac128909c951b0aec63c4a6b9e423dc407190d282df00940b7827e94332d2485845efa1b23ca40718f7481b70aac06d42d78bde0b5a49fc6631295243e4878ab8918b2c3446243138e2a0c4a1a7c0a7069d239e0108a18909b141c42640778f0601da382c7051519152e1cc854a91b7008446d478b806200b47a2430b840a0c2a394c203127d0a762b2829c8e4f1dcc3c542eb84060baa277c33309dd19be100866e8e4b24b439446098e4e1c92154c4cb0551152610288e68037008400d43138aae0c4a1bcc54906f1181e303860911190ba6535843705d2034a515ca2b17ea2fec2638bee961b0ce463e4925924a31e24aecb0d167d02ae4ae80aa8e8300dc3a04a2b945613342648d02815702ac1914acb83ce2b2a5edc21b24c908b629f86b50459244e9df82250eae244a5e8c2c3160d1ab63a486ac97632d4c6048339180123fe4ae88fe9753552c565410d8cd204345d44bada60e4322435c2cb10d52ea6069861f23912e865d0803500763d125d0cf83006e3cf25ced66d19d2314a519c21d14652e6610e88f2972756cc21c8978971f23cc1184b87a40a32da5c0c01729fd2dfe89387fb200d285e01b8a1683470ac415a828503452dd6069843a96b73fc43fd90b2969f113c2424b0f84e60aba564d1250ff640124e2c9c52035260601580d313012b16a13820895473bac87483e521d902060188080953b25aca1c4a8b943e302c62982c315c92a1605a912092d74afc4b543dba9ee035406c83da94c708dc98482ae92d725acad9853329d929460de84a4893b380c24e46379e0a038c7b142af8c6e0aba519c2ad11e528ae5648d0893a30b244e84a2183c21442501cc55189a13345db49d5944230524e9d0cd1ed6038c78d49d197920aec5da46c98ede1b224ddc2c90576323a4cfc033007a3a7a4bfcc4f1866315432e8b6282130844004820305560874139810892f34e0c8ff943882ab2f5c4f3966d059205524b5d2bf2b6608dca5782ae92770abc0e381cd1275068e0e381bf0345246e31b91de921b12bc23083d7094923363068894909b192c3b487731a15034e069896a8fa3018421d46b78d6e2afa396c5751b451c8602885ff119a1cb2384c1851ef11ade572836315ad1abe01c8f448d5b1d443ab875b0d6d1a0e9e487ef150d19168038f7f030e3d0230cc337169d17ce15f8ba48bd316dc54a45cb8ede52dc3b786c48b872334395459b8ef61a0c3214431a97a178a193c0a50b8509962f192270a0101de357950680cf019c218807700420c9ca9e40778862099403b43258666326a03bc59b0b96019c01085f300ee235c58789d50649172e2188cbe862f1c4c18b459b88621902192c8d7073a1e1c01085f70bd22c3c4bf895d07060b7c384832509b2569a218c5fb00ce10c42d384ad0c31130e5018a8488ab246c914443184be019c3c3966909ca147c0de81bb14c610740518a970f2e190c9fc91e9064a15e42e592d5097e118422a88d280ef0ecc033c07700ce0084193937087db01ec0f592af29990f465728ad906c22b5a194c351151505f6356899e80cf01dc0338781004225cc171890d14a216840be406780ee019c390839f0732169c707819f1bde)) (q (ReplayFast.packedGroup 6 0x1c4c1fb8e31172a1c4c27b834f10ee227c43c88bf104e23a21fece79047a39cc6d683fd1c6200e42ab920924290ff61fc84631cb10fe61fe8e3107f2393c42d84091ccd0fe627e83f910921e64aeb43fd80724ada1eac4fd09f60f521fbc4f909ee21d4af2423d87fa39e411e8d550816393c27c84f7082a0fdc73388490f3221dcaeb84d11cb2061c5cac4691b0108f66f88e311c222e647368563172a17ec119823d0a7637325ccce311c2237c412b8b958ff636b21b5c3a306d52e362af824929512c4e255960e87fb0a1420984191bba393c71883fd107620c4232c4651b59039e0738c2d057631d2587c24b04152c36032822102092a3e0ee82a894e759f4b304a6386fe0c02530c05f16e928ee41588870e4513ae34a84eb0c06500a4d0c0e316f9265e7558b8d1d350e9e0af83468567224c0424147828e052c1d3400980120aca193c009064d0ca6004832892eb00244cb41058012041216bc00905ad0cbe004832e8b9b00242e648cd801225d2304c0090c1117b600485ec89ff002427f44f5801213d2246c00909191166004845888a70024229442b801210aa1e2c00907890e3e004838e870700241c1435b80120d6a1a1c0090685091e00482468453002411441d78012075a273c2cb16951136954844d2169022600482ad0111129600488cd094a075c27383dc919b073453048c580120c9c13f45f98dfa17e2310c6211475076e0ed951c90170054012858c8ddb0054376472d8aaa1cb21bdc37b04b11e5699182888ddb0094587458d973223c20a8d2231106231c306888710fe133427b876d0666204c350812f2a4a544c9ff91c7073205442ba858d0dda202a3afc37517d10a860f182a08a2b0dd428a475b88de11e434785fb0b621d3e11989c481af186c9e480d68e571c4c69f46df8d1e29ca28ac0510d6214249b1869104461a3434085148cf709c4531439f8c36018cb54439d85964d021cdc4cb0dde05840ef882b0f9e20844e0819325da12d407b867a86fb0df43954399872e233212cc27106a6071c12c4235843a0aba0e9c6c31f8107263f288a51c8d07061dd80950f2906964628a8f1729050e67992c9161900260d28009042209840d280090422097c0a1875f03a6196c4d041a5834a0e7c1cc8ce5077d06966f281a51bea07040e48df702861d6c3a786e108ea35a435e80091b2208d42af86c10fbe1f9440188a51c8e37cca0f95d91bc5072634781a51bea07060a18567001208443af81d30e9e2c4c12f800f2cc257820d2c143001208441cd81c103920e642c58245034a378c1ce86df05e209846f3942113ce1a2458946df8b1606946f1839d1ad2507c6f98df70aa21b0c72388c10fd21ba46c8439d80120844179826117f106960a181a508fa002418282450b1608441ce8df70dbe1b0c1308c16834b00246b48c89034a37da644c14308e6397a364c6a10d91301e03383be8287339c6038e2f073e0e640a185fb11aa338a0a1c143015a0e6c1cf828d1c064dec0a14c079c5e50d46c84bf98dbe2c4a5f2c0c12acd237e2bf88de979f2f3c798443781a610da5f0c6ad13712f3e86f80e31ef52e360c38f30851f09a41474b8781c63dba584c0550aee08fc71a470989165112221c443089117ce2f98189030e3d722f9c7092275150e2a188a08a831c542f18d470ced0ae62ab8bf88217042c15c82bd15e2150457342b996021504599410b93760aec164810a835306a42f98ac105722afa0d4cbe117562b1c5f281a9179d17ce16285f2909b2134286424399de3e0c0178eb68217301c62f94cf1106231c3b795250d42090c0854a898d123402187c30f19fd055e2ad81568ab3156490b445183ca322215bc0d9056d005e00b845094131ad4b1546a38f0e47a21b9c3730d4525562538954933b0f1c4ce49c9971a25be283896e9233078458440db80c2036a091ca890245127e3858918840308044e4425b84b6127a393c1eb0e4d0ba61e38b86840b081417449d184662742086c20502191c86390873080c715f4031420384062822681c1770e0e471262dcc5b04cd29a62568a689a030e342e14cff8d6223e267ac4cd12c3488c285895b1102175c13487c912c20a32679c1db03ba077c557408d811a0c52678d4b504cd16163d7846d0a411286250849f0b0a0f72227c461089e234a677c03100763a922a9ccef203e154c8044cef8aaa15848a64cd39ffa1fec8814c2585fa53a4a0e477d8466022a0abc0952c32055c2db8cb509961df2251c4ab0945303e7498c251ed92fce42e91468daf1394257465fa15e1fec7f546278e7e172a2e3c56900d216241ef849707ba50ec10086d709fe153432f866326ae189c2e3497d839a0c8c4be4a7191862fd24a0c94117e50ace96082b319a608c218fc4cd14e10c2651a843c81d303a41848c0e827704ec18f49ed93da2eda676c9d515a933ae3c086e099d32f8c4358ac699cf36aca3d82350ff638ba672c75f0e9e5982671c7fb1b55337ea2a827e99b74c8c66cc05d1971277e1ed93c8901312cc40448d9803a23624c4c98919b508b6171822c91c31e144ef4807944e2cca12cc80711c1095612c825704aa3bea48bd52f0c464e1a485c0510d12245a2e1c5c31215335eab694ad2be9068e14181a299a716741334ccf8afa1ede2b2946e8887193c07b87b7114a337408c86790eca) (ReplayFast.packedGroup 6 0x17ec01084c5000611cc22a845d08ea168c2d3859d0f0e037c20680bb009e02cc0ccc3f90e26434a06fc3cb08e6117426284750bf6108c06f80ff880603fa06fc7870e961d1c3a485fb0042131422a85a30b4e16740cc819b01be02cc188948304b5066e00e801f051a163405c419980b656cc12f400388ba11d402d800308e613142d185a70bf61674119802108aa066405d819a83333e6c86b802f0331066e7a48f3f1efa46b40ab8f7281771314010840d14e6013c3c380b301820c42059c31f1662132459b400388ea168c2fd859d046600b40018473016603dc0c3875c816708cc0cc80ad0c563f047c3855f22ae52a47c887e70fc61e9c3ff80b305a2023c14a80ba83333e6c87181571fe9000e23a90271f8a061c3d18002832f3fb40718f46831b1b043f1889d02ae0634071889b21ad063636087e5114a3dcc38988e90a5e1cca0abc6c10fce1ee43ef885726b247ec265920282531b043f288a50fce1ee43ef88570abe03dc32793590892480cae68e46824703dc327950b089103fe22e85fb00b6168c2ce847301fe4afc30d93f9004211b421184010a9a28243e8825e81ff17ec8f487890d464fe43cb85a30b3a03fc06c93c925ce10e424c927b0cd6599c08fd0b903ea075a07fc5fb0b46167405dd3f90f2e249c05cd27b0ba627dc335405b8bf61e5c0b7825d0b46169c9038b8101720104425805b095e113c3ea405b81724c8c02d85a30bf6481c3cb816f0b4e167401083b30f0e1a8c32182a7001e185c07f80bb06020bf41c5841d06ea19a436b81a109b2129205dc021082202ec99940ffa40e00842389333083a02ee0dd87cc817317ec2d39207051a1e5c05c84af017603fc4d384210e9617ec146879702de09742d1859d24f6174c45589f7194e2c8207fc45d2456522a05dc5fb23d2190c007861713fd02e62fd86a3134902964f5848c813f1e1c539409d801211d412e85fb013a1a8cad9818d193d027600485a70b4617ec2ce802108e212bc23084772d46027402380c103ea029409080a705f223dc1ba809f171e00741978a71080a013a053c121008e0bbc9d6828b131a28cc0308b0c814b011c110813f2416114c185409d88c212bc238802105260a340cc81f5298e049c0908375146608c4701804f065d0026b5185fb0b4609742d380090b3a02ec9c1911701fe086c110828d052608cc010862b024a17d417782f506ea263470180a5014e09ec47f8129023e11a405c8309013902e6010847b0e4a2a5c366812302ae460c7ba9029017246920abcb9714560ce458a41239d2e3c4475d8f2d02ae3ca204ec1110042027423d8725152e17bc5cb8a2b00f64be419c8959024503fe004825d0b4e51cc88840bb852608cc01094c72d4602ec48091172222049c177809d13ca11a446c8b8e817700849c195b30c36531c04fc0692872202c4c6409da01a1fec50c40098b4609742fd859d0176002404f8a97270608cc010862b2d4607d404e80ff023f06bc8068d370ff616dc8a240ff80c2087420b847d08d2013c197837505162c3417c409f804202f44c6409d881a57e2004c5a304ba17ec04e81bd037e027c07f80a10012482c17793ac81ff011c010802b020612844dc85c52bd1027e02385fb0042007403487970d9d027605d80470b4609742fd859d004202740e280ff013e300c01581ad0cae1d7c197409d808e00842f6811f013a0284229813f0011047e2f688c3061600ac0eb920b02060f1406c84a08177066c0cb85ed004202ec08f41998332067413e85ed064e09cc118813f095d09f60cc819d0bda047a12dd37904b612ba0b7c7990bf609f414980410516167422f846f293611cc010856527f210742e9829d2746186c175816f14c109f63cd92070aca1b643cc838b0b3a0084342837506fe23742a696632646007c0fa84af068609f40bc47d5a4564c8a3cdc46f08e617ec21287990bf60a342ce85650d0a49ea3ccc4730db2159465f45238a4614023c8c55d24291a6e435869a8e8b2a441628a8c8d5b483c47e45c58d5a10042504527863a161c117801f091908f601088dc81230a5404888ec828f08f40a34399847a0e62150c23d054113f611e965c89f708f49ff44f9847a4e3227bc23d0fa906e611e81b889a308f43cd44cf847a1f5a232c23d0e89118e11e88b4889b08f444a4447847a2242222c05b27610ff62f6822e87f33fac7ca8bad21a50f8e4be91df11bd0f562b2842b0a9908f611e83f91cc236b41f183d50afa08f43fe92d4823b052c08e43e39c223984736823d1b5a0ff46c086e90fbe215cae483e287fb11dc11e43f99cc211cc71843f5930a2a721eace4507aa39821f2c8f50aca56541fa854c87ab08f41ea83e388be39621eace6107aa11cc11e43d59c620ff4418879110ae0f941ea83e32b920fe21fec4f909f60ff42238445000a149c90a43f987f20f8c1ea823d089a39b4a4d84771ac511361f28d3287fb216441e83d507ca0f8c1fc8d3307c6216441e83d5047a3734a4d8e6c87f334e46e885991d090fde4aa87490e8e11321fac5c5048d08f61fc83f71aaa08f420b8e30847b0fe473c823d1ce6155c1fb8d551b5a00fc90a883110760fd42088e4e87f339e411e8e731cce0fe471884cf10ee20d423243f987ee3554733823d1ce639e420695c51c9d0fde73c823d1ce60fe472c83fd1cce))) (q (q (ReplayFast.packedGroup 6 0x47241cf801701a503fe001901a81bf520c96789df2bcd02ee001874e81731ffc6da82d0813b02740018f970bf6436c31582331fde00ec05c8f532ad616dc86180bb21ba070c52140bb8bf6000c86d8233013a02e47f78f532c321f9c7cb847914be436205cd0db1fde156c7cb862b081a0664861409d800642c43fe8fee80b7016c004c0030012097a02dc05b000600242d185fb0b3a08cc0108043285e436c820909f2176027429785b50b6e16e42a690c320e2481c05c801f14b6380c19e82e721320c140a987ed05b102e6021830b126e42644af90d4813b18ac86d8d371fdd016e00180090b4617ec11980210c56436c7f78d370b6a16dc2dc90c320e202a412f802f8086195c5f0805f126d000e2fd80bb20420274017805b0176267c00185a30b3a008431580df1b0d000e2fd80bb204218ac2fd8003005e02ec05c924f01fe00cc90a8833113a226c81140ff81fe169c31585fb00b6000c01780bb0172493c761889b1132228442b8837242a48140028e9f08c212bc75c848b288503fe31585fb00b600bc05d80b901fe169c04f40ff9d5e3fd47fb80331136483c3c840b9817602e480e40bb8ffa00be00185fb005e453a04ec00300b60272017c00300b600bc04ec09d00cd00be07f85a30b3a000c2fd80b9083a49ec01785a70176027caea848681ff17ec001802f249e02e402d82330c56041c45187e901fe4022083d2130bc64204389907e805f02e400185fb084e117c23b80030c5608cc02d80b9005e0a04804855b01fe1f7c3f18857113a484c2f185e120fe41f47c5852f01ee112c2658db8805f02e4001805b0b46167411980210c56117c23b802f0ab603fc3f1889d0bc2037e2da80de81ff082ca5380311d4100be8078eb31f02400c805802f0e32062407b85e3289e228206fc6850a9902ee05c800300b608cc31590b31fce3b6c2ad803101761bcc10585b90fc641b444e85e30e320a0485140bb800602e42fd84268173000c05c9009017211c4001805b017600c465240bb8172169c05d8a730f0e17ec001846f249e116c23882330c56082c3ef87e310ae227406f915d1f82454c07b84af09165a7c22440df8b4e016c001847108b611bc05d8a730f0e02e411985fb249e082c3ef885701fe037c1e68fab0466082c3ef88570fca162c8a3864f01ee110a07fcea11e02048c78240b984661fec2ce80bb0bf6000c9fc879708de493c22d847100b6168c119862b048640846ff9015164603fc2088fdd052a02a405c40ffa42a104441c94d110020b4206fc0bb0bf6000c237924f08b611c402d82330c563cac3fd915104863bfc7d59147041621743f1807b01fd02ee00182330cbd000e23680df009202ec010840d2bd2034c078839f0916117423985fb000611d402d8233020e3f248d391a3205e193c2f28448820f18ac78d81570232405c81290310b6e193c224855710be178206fc0bb0bf6037a07fc1290ffe0b4a05dc46d0176000c02d80ff081a08cc3158f1b02ae4074083917a82af18ac7f8845721890466018855b0a8e082c2db85b90fc64614843889d24220a0489840ff800611b42fd85a727f24334b3e8423016e0a3424785d31b62117425f83cb02e2163205dc00300b617ec05d811908ba03fa08cc46d179d03fe00185a70bf603fc3c48a73023103fe00185fb01fe046623690de81ff000c2d385fb013e12bc236912307b2444205dc0030bf6105c8cd40038b4e17ec08c80030f0e29cc86840038bf6000c05d80ff031a117401084c50cda115406084c5081a17ec9fc84bb16a1046607f81570e26155c22e82330c5604642da85dd1146227c3f488a50d82337480c41198b3a168c0c680ff02ae008400180bb00f61174206802f0c56153432485570e2623a445f88bb0f72227408c85dd01ee16dc8bb418d88ba03fc2fd80030176065c315871b0319065e5c390d0831b18ac11985fb0176055c01780ff000606340cb415788ba17ec07f84750c563edc38d8fbe81ff016c001847302ae03fc8114157881a29aa07fc4730bf6468423980bb046618ac07f8457218d03fe2a385b7230102ee23a805b0bf608cc31584730176103422e80ff02ae3f047618f170ab606660e894a682af18ac2dd8f0f1d4e3ae42db8bdc823700ec0ab40ff84663aac79a8f151e4a193c69288610fd21b0476040bb8006016c2fd80bb29763b9a05dc47308ea016c31580bb01fe11747938ea7030e150c44d40ff88ea3a9407b8035030e046c3dc88bf1b823c8205dce9d08ba1c6c74a400388e617ec2d3805b08ea117400180ff098a168c2ce8021033202ec18f819b081a013a05dc59d0b4e168c22e85fb0042131422a805b08ea000c0ce8ee71e4a3aac05d80f70eba3a6a0cec5fb0332016c22e8003098a11d401084550b46169c2ce87131dd23f0479380bb01ee1d7474e419b898a265c3898e9d030e3f020ccc5fb0042131422a85a700b6000c07f8b37078e162c0cc8a730f122c7499587228333016c0018ede81ff1e1c35184eb14e659847738473094e3ba42c08713101a3b72076c0b30621037e07f84228007117426284750b46169c2fd859d0042000c239845501be06642fd84c508e611742d180212cc21b9c07688f7016e27da0ccc473098a008420680bb009e06648698713167a2b440598585094e2c7455e8e21165506660bd819881bf) (ReplayFast.packedGroup 6 0x66414d40a7821a3b7c05382a91fd5029e864864f0fbe1f9442b82b908ea11b47ca90cd01ee349422490c1091610342058f51014e434215cc7e7106e043476f90af00661e42154ccc7213909f60868a550cbd0436154827d08e60ae4043823308da117408690cc857309f423990d31fd6157c1548f95213a433c37486c30fca2294723845d21910aa623a827c8537327c13ec77d0cbd09ee2b1809e84f30a6ca4540a9815236c202dc05b0a75063e0c7959484cb15fc04f42258122477a10ac4d707ed083e29e8535013d08163bb80ee83af1fd41c741a9a4ca50720c7d5030b61060e25693f482af50e40448a9c82771d1c28f411d842a0434a6a94c30c5a468408d918c821b43248698feb02363e5207fc1cd1685029e38988a510ee19cc1a786bd083d027e2d780030b51027602482930bf616c400185670b5215fc041c25f008b00840228b8103ad018e0ab813a80a3157c2ab902e809f4f2424e4049809e0144206800304f210e40248567004209f43a9861f053a19a45048205022e50e412f4051881a01242b386650306472403192bb004209ea027c04f01fe003c20c856700a21d1c321950880a3013c007856700a2000ca5a4051809e16c42b385af071e1e1c3b18417083248a4338856f250e259cad692bb00a20d74107810d081a012405680c1017a0a041ba899923fa020c22e84bb14e2063c26a81a925b22a846244083a32a445c1969190809f03fc028800f041e0434206804f0106027427a8281013e29ec15883bf219502763a88747014d020e1bf8050809f03fc028800f041e043420c8567081a105c2cf809d010611d402784f30f0a0a042ea884681071af402482fd010611749cc84f30baa02841878c24809f105c04e859f0ace0bfc028800f081a11a4092804f017a0dd44c681f5065e097a04ec00f041e106420b861308ea11a404e40ff801e083c08685670eae1d2c2bc80ff0b5e029e35e8419082e029a07fc419082e1d2c3ab800f041e04342b380030c461af4053c6e101fe1174041c243014e155c07488c10fd255c475b8ffd1f06020c80c40e98aae19dc33c87130c9e4622053cf1f23ae44747df918d0abe0472028c20f021a159c05387570e96014400180e90c4501462bc8051001e159c20c840d082e41dc2d7862b11ba1af432482b90a820b4c8eb40e981fe0c02053c0a7082e1064398800f041e04342b3840d057203a453d85ad0b6215bc35e965b044903a620c88c901d1089615c8225055103a620c820f082e18ac32187630f021e1c16c80e921a209947f542d98ace4a1c20b84190e62083c02483c70b16030459789e70cf65a5caff85111106210454c83ee857344d415c9004811b2a146868af90eca0232053c5670182000c20c8051001e540c2d482ff05f2596c18081f5014d0b4ea0280311e3d029e053825e85730c4c77b9131225600c4a3b42a9a3ae434489a8f1f233641942af805300621c5c6d182951509063e29890cd218243440c790c8854f44d4389913084fb09f421a429d9322117451a427da392018c13dc13901a509e62b395ef25e616a212dc70109e9093eb2d85b0844b150438a966d219a0ae4860420f8466021c52a409f813e33aa0c1c6650869045e2068116821b10642068417230246848ce9023021a11a48c781171e4200c42ad820f286e1f7c38c8857226e49b417790fa822f0124007829b0109043681184192342156c20691810b6e105c8ce8567009202b47e0822500760d741078a95286e447c17e87df0fce1d9c41d87b9022e3c840078429021a39f48c741178ab6093c0a5940b022e00340c182a907f5089620c91a120463f0401d9137082e10348ce94792301075e2b38087001e000c06995e083a3010414941af83a202fc30e81d12922000c90087890e925a6c0d7911683a3000c04592010f125a6ca3984c3222d06be46b93bf11dd06b60af81b910360d220cec39507220e4c64d419b86ca191a0ccc57d02f9063e0fc8380831b4e644d8417d8f6e000c96a4039807200cc01f8e8e82e317ec004415796e60ce4192413b929232f2094c2611a1e099a091d19b0e2a467208cc57f0ac61522083c125018213c40d540ff88ea11f437040fb844204ea076c9251aa6508a073c13103c601ec0c740dfa6e613da05dc0e70e1a2b7a05cc249145902ce4328026813f16842fd80210d5624f4358817d04f230ea02dc0030115005e1128a4480131904001c01700b6169cb3e8017000608cc00493b100be27143f0800e8013002400b409da32a406c8c88f19230e465c01880fa802f027405d83cb0b4e29cc3bd809f2cfa168c2ce80030bf6008411980ff020e02cc00b946d1702196c5ba401781fe03b42ad85fb00060274119859d0b46169cb3e809f14e61dec05d81070f2e0f2c05980170812100c200862b01be3f1ca5380b90fc5037e07f85a30b3a008404e82330bf6000c2d3967d013e29cc3bd80bb020e02cc3cb83cb002e10042a6840308124fe453c80de81db17ec001919481bf037c07640b3801e46b48ca800f28da0084315855b04161f8c44e92170bc216d42a691790c56156c10587e30ffe0b4414a889d24261f9c3d384092322070c08c8b7d22de3e3c05995bd1c0504667bb8f4d08ce1d82083c3cb0f2e18ac2068017001e46542ad9179242e16dc45186f30fd2529c75440178042)) (q (ReplayFast.packedGroup 6 0x37c61b9325188a132c53e8bb481eb314c06e84c5042a129c622948d09962ed206fc0dd098a2d7c3d782ff1482039cac78ae081bb03d45da80dd01bd03d62728a7c81bb296406e40df81be0ecc1df40df81160fe42728ee281bb0ecc6178c5306ca1dac1c88ae103ba270c06e8c4502c21bbc07a8a8f108a064c3e3886d25de28341f88439186e032421b80f901bd03d62728ae1015a03d206ec4e515c208549928c3d186e03741ed83cf217a038c0458f0a81bb4c9461b8215187a2b8406e8b5e81eb022c4e940e5887a4d02069cb81240e008404288f901a6017cb0d40b98bee18fa050c6ab0cd5018e03180b927920282031c063017305c422b406380c6028205ac48f19d1028625084572a5a08cc77e8bd304c201749d88a4b0fce1e9c3ef91d5062232dc25c80b901420a34144892108b2175c301835d0126503c07280b5030e074407a8b2683a34bdc28585bf04dd03d63fd84e52295028625084572a5a08cc77e8bd304c201749d88a4b0fca207c3f387a7196e54ac32682390506248c1d181852c7e0d9c0478a2480c71284ab68efd014201749d883112a5a115c11982070fca22943f3883700c6086c10f8021010a09c40e8828305d2109c23782fc817312844a740a184c2115a031c29508ae12840108efd17a62e0405093b1051a0984144952b0be2180410f854d0c924e1425d80630f06247cabc842a80c732dca9680b90fca22943f388370fbe200c8ea84b92222069447d89210c1603241c58375119e0ec40a18063033a0ba40af8a670f3a03d418382da8977115c2508efd170202849c2952b2a5a4ec465b8295046612e449084590aa6529c3ef91d5119e12ec0d288fb125613563058773275d12ee77e8457170202842a98233276232dca9694a70fca22943f3883709420a3401085f104c2087c144938506ea0ba44a944b9acb60eccab684af1dfa128425c89e30e920dfc1d681bd27be298a25cc043188112960b8808a8943336c77e449d96222ac41958afa85d33bf45c0952b05e20bb4a34864905d234ec8a641d183a20c0449f82f6891f1a6cb424479a36a31a415f8b0a88b354b42a9892122ae253a22bc08b1df911569c38a5d2709035e00180cd01ad114648490fe889f15f413d444b8af609ea0dbc1b7255d076e19981da888b24543724443873a10f643792ee854b238c9bf82a4886f193c2ab8711242e184444c844710ae1096352844888471ac4ace427785e2261a087c2d5021d05ce1ba82df019609dc07d804702e6593c47742a7854e44da20fc3bf04f91016361902288031d2429340138026244a06bc00301ad08d62ad92128143004c11a4015802a0282188c99d06210d0e0188b0e85cf1dd42284215894e085216bc78f142d0ae69938916804b009454342018402476211dc23b0e590a4630e8b4882f317fc16b40a780420a42021c10505de0bd4021808b00da1184090812505060dfc1c68375276208d40a1805d01f632e42c5800302f2029c147d1af1a1a2a1457c87652a1905e60459207004212b4369859f03ea252c1a1866b0dfe05e2082c47700864ec402e808b1972000c2b183d308e2481c222828f0b92008423a85d705f20414b2c86db126a167c12d82e70e421814001858b046604942568ac915862f5ca99829e820b158c045800300b21724937809f04fe04142bd835108b2145c50a84ae851f0084021808b08c20a3c6878289276211145c08cb90826017c157847714b2162c2b183d30be20ae417c8bf50c520b5412d8379895e0ecc13e808da35e343457c83330119096e12d863d09e90a3e687808b00060982128cf8304a23ef2099c8eb13cd039e0998c4d0766100461880e70267041c5db8a5918aa141c5018133184610141bc8c5115c61bc40af836325b64acc05685d712b60dfc1474379820e2edc0998c2314b231544e689cb06f1101652c8c550266308c0838bb7139a272c20083798c56137a099c1070a0e29645018c55176e0de40998c3115c61d1420f413386de272c4e681070a0e2964501837918122b8c099965718a10de652c8c55020e141c5018bb7260a30c41b284052515077e6fc86530d721ad41bc40e7989a0e845718a97094e2d8407393650e89039e61f92ad176e2b8c0738c39264a311c0ef84eb18a9107e1b2928a880b532430e87db08022b8c3a2936508022b8c3a2862b18aa30c45db8365139a272c6268a03105e4cfc46b8c2304b30b7c1ba825883bf4d04415882106ca077c2658e0725de1f4c2eb83f1015a3fea200d4c904f90fee5af859116c10fe64bd8b5e87ef0e2c3e540a1804a02842fe43d98abe156c8d0439fa0ca4244997917e872b41540a9913c826704cc953438f930a25ca00cc013003200544c6438195ae306c1658c20869f1e0c282432daaa60dd44f94327897210920abc157162500e601c803f006e3d7a01cc6af201100b601c8d1d1d6600b47a14325880210f218fccd929150c4651b8f43006a3e02169ceb1286a3bba0f4c1e905960b4a184c7ef14260332175cfd304e219f216cc6890b850b4e3b5932d13690ae621a8437020228d2154c9410b2228aa122c55b0a5507260e486c082df05bc5fb400b90061fac182824527ae002c10c429b8aca027a02dc25d00b509f605390ca821b159c0258a06814f029c22e827c814f043405390d308e6330c05390d308e6) (q (ReplayFast.packedGroup 6 0x440c124808104f2018c2d8862b035e00548a88b8d0fc61ffc16880e301163bfa13cc0812012440c01c8f5f227a018c13e8249052a078410587df0fc61fac3ff8ddb20aa097410d8eff01c60b341d091108103402413e9103049200e47af8295227a018c13c81e104161f7c3f387e30fd6200c3cf87ff1bb6415412e8eff2bf201540718081059a052c19583a3224a0bbc87384610cb2451a13cd3c904fa402488182491ebe44f40458eff2bf2038c56d83cf09522b720f0c55b0abe0782137c343198e156c0f0d15100e2453a0d8c1e112c105f623c8c6517a211e465d416982d2102c18f816f84f2003a0b4c415081610640b48475235a05bc0be855f04161f9c0d891ad0abe082c3f387a7196a223c4e981871d4906c67898a5f1d4505f620a840b1e663f044028f1682df11d40b4841508163ad474f8ebd0d3a117475c416988ea106420a8e9908ba09ba0b2c28f1f7904ee13e95f31a19043e34f85ca81472d4c71d8aa6811b000c00a8067035e237a00ac45f08e605bc0018ccf00e21b642b2817d041e59dc311846f0afe028c04693c9084e107400a84070e06071c0df813b097d023636c816f0006059404691af04f902360b2816f000609f419680c1016a02fc15081b119aa1b640be857b08be00842b2858b11f22be41b3816908ee023408795e086cf05bc00182a101461b6410780710c124fbca2e4169950a34343b295cd066655cc0b4432d82de0a8436c820f00e236c2150c0bd054106c625380a282d32c446378ccd0f562e22051c6d902de000c13e8169014605948d7416982fa117c0b78003199e1b642bf80210aca188c10781688147028c13e816f0006333c336858b02ca06c466a93d912de2be435085ca83630594051876f0b1605bc001847704fa11bc33684b71196221c34a8a77150a488c05a416582fa15ec22f816f0006333c36c81dc8147028c2b286d902de000c311820f08be333c0108165163e12bcaa48bf482cb05f42bf816f000600842b286d90c46083c22f8ccf02ca05a619682b482cb162c36c816f0006333c0b28c8f018e12bc5cd816927b247b4657416582de000c13e858b0db2333c3b682c3095e2dac9ec91ed18b9028e36c816f0006333c0be8071004211bc22f84730852107410784270146101caae83f10afe59dc2b2866d0b1605940d8837306ce0db21b9c0c30192033c4738af086db162c336816f000601c4010846f08be11cc214841d07e21b64667820f084e028c203955d0aca05940d8837306da05a436288cb10d2214c8f392f119ed0dce6578aff195a1db496b94cb096d0db61b38bd483631dbc0d889a30e7e4eba0d8c36d0b9606c40f08be515990db60108bef06cf02fc53841b18ede1b142e588cb036228fa0b2c02106ce0db459c8b030ee62f9405f8acf14e228840b28b2886db135465980bf10ce29c467d43678042341459a8cb10e6a02fc5388cf8854305bc038846f08e6109a0b4c17d0af605bc0018ccf0db211bc2b2862300e21ce432592cd0eda1dbc1b9854b1666330467e8169095e2e6c9ec82a1195d0cb60e68bf5095d0c468a185e9201105be0b785650db211cc66543078f2e0f8a0a5ceff02963eaa174c6b123b1027e2bf837105d2159c53d8a89013d0ba61b882e9060e0cb410d8a2312d609d4337853706210cb618382e9071a50e42e182930516083c196945a860f0ba41838367071a170c149828b041e077ca2d4367860e0ba412e857f046201941c695f90b8610b439882930516083ca2d837d29d50c1e1b882e90436288c183967706230e344df430795120ba604582e912d20e34398841105250ba61b895f90b6250341c68a9e836f07aca6681b712b10b6630182d8855313e4411429b92d6018a147d01f233e462c08d919884df3a3474a8e9d02363a3a0ffc51904cd07e60fc81ff1ff1096608d8f6684732afc56f84cd15c908b648c8acb1365081e37c86f7126a1f620edc3d50daa0a6a0e8d28723b21e04116823d078505c67d88fbd07ce3a92041c0830bf6596c04585b102e207cc2d880dd032716448c9417183e6039a041c5f10c0205c4010808282e30dfc0b88233032601144e24193875e1d1c1d681bb2caa180c2fd85210e9e102c20a84c123260aa48c8417182e217eca8b8cf082e3545cad585f1010705c4038808282e31e1422240838f0a0752038c003004205c42cf857f0106000c301802102e2167c3ad807107ee15fc2be857b0af214fc29e85650b161d3c23b845f03a201b49038b8103ba076c19082f1032507761d9837f095e29441d641db8286076c1418237051e09f20edc14305ee0bb4af5828f213a11041d841d180060084a81817080e308cc20c807108ee2712038c0030c0600840b885650b3e54245c0857f017e0f4c29f8285046e02f414384190eb615f429e858b05ee0b540388a4d08be29c41bc419388aa032ca33417184f61a041f240f98d66589a07acb470c322cfa06fd1a11ee2408c427918081bb2d7c06e8c4b14b2314c07a92231106231c3e080f901be039c3b489c71386137c61081a706da30543508813066613a40ed40f981ea037c52c8c5301ba312c6178a412a6d037e06f965b185d037e06f80f5820e2ed206fc3a114b2314c06e8c4b138e270c26683652a6e4a2c1df80df09be308206fc3a104b2538206ec4eb01ba131462980f5187a) (ReplayFast.packedGroup 6 0x2e4c1ee84031805002e8cb91172322461c78c901b0e2e0512000c01b0102000423e8475232e11ec2349191230e193c00580310832465433988c10fd2465c8ca85570412406a018d197230e193c7b483a92035002e35e927f000f159c132400180360604177801b0102000423480fd03f2106420b840d000e002c88d906321ee462c8be83051011002e018800b208a43c487c8c8521dd00c68239115223a3214887400b8aa21b0c005905d253a4162005c6c30aa2002c01888b70e26391c8c6400783f2418488c919921ea01448c4919b22f615d432883bd0ae616dc3ee40018036020435f80fd020a000401b8f5b1e963d5c7b68305000e1fb410c4105820a11d487941058abe082c3ef80fd08ea464c82f800b222d03f623a82f505de0124086905f222e3c648cb90f320361e2c182852901fa11a48c340f181c609f204fd5f3005102263688681011225f4112409784a23e7a040c2330116295202ad3450451014e049937d293900c6328800b0ce9006e8a4805300aa25ac13983db0102006c0cc8495228e025c52483d7060640248a8827d0102022c77f80310496157c10587df1006027c88180db1f56052c42e40db80320c2a04fd1510c9e439c07e82da812f015402983db092a451c4b5827104e609f4040808b1dfe006c2be95b324ce0f7482a86150396007c009823f229e0bb4881900921ce0c142914081a206015400d80f900a6025c95f827300aa006c02b8eff04fa020480481e106861f7c42b848b013e300c06d81010206439ca03914681b702040298097257e09cc02a809f180603c400d900900ae08cc7d5814b02e9027e02a801b00a6015c00c8a7e812f0154ad9808180aa006c029825f00af328ca5c405380aa006c13e910300a6015c00180810d6608349328af9012e05348d7409784fa440c029801b00aa015c00180810d660834932905515f20c14873806d0b160f341f58843110a017c99193b11a1a09ac7d580db150a05241788be716262c9a040c05304fa006c02a80570006343402a910304fa014c02b825f2872006c2be80210296452400c849901f24b14905898f05de252c9d640578116033460340538766006c02a96a306fe596c0299149089e16c418082f9095e118424b8a39275a006408087d51806097a029c09f00371a9c8a6805504fa014c14a80811ebe015ca6b910312d6095c14191252012154c1d182090fc61ffc16680e31dfe022c02f82610556087c141801b0d95015e0298055229a02047af896b07b6015c119829504fa440c5ed900910e20e8c8928283229e2dec122408180aa14640408281224a40240298271229a09f402a87a529ae015c119914f0a9e0a5477f8031068653c43f187ff183a01ec5c1835f06c22d346628ba2810301544b5805280af020413e405380ae025c149805303fe015204bc0571462015c8a7828120f616e4804827d29ae014c1198d3680af0154029826128724e0c09f82230042282a029d14d00aa09f404580cd077e3bfc82a824100a6037431692c72caa0ecc804803104760b0c2c88b450712039a02ac27d00ae025c02a914d0d4e535c040c0dd04ae440a02ac27d00aa015c0408057011657e4033805700aa4bd400e80970f2e237c77f91030c56453c00a9151020a14d480489f70062331c3f1889d04f1041604b806700ae01543cb88df23b24fe4171823d09ea332a04bc05700aa018c2b180970bd608044bb409780c6015c02a827d0103093c1df405780c64024040823300aa44f413e820d03c24154104857700ae1f7c3f58e3520f6025c06d837505060a044ed40db8602027e00a9148812f020402a820d20aa440c119900903c208243ef87eb072a0c1487382ef05e6454404b81052291025e892900904660c4c8a740818102015404b80ad1401025e1198081229e40242ad827d1dfe00c410587df0fd6018c89e80551ebe025c140907b161241548819149002a454404f8713229611c422d8fab02962fca04fc27d0006027c1bf8a84812f08cc040914f20123bfc03191250516440c2ad827d0062082c3f1889d0fca207c02a83a3229200548a8871506d20cf4a2d85b5112d020603180031dfe008413e951700e2440c8a8900904be542413781e10afe1af43f288a522921b6c36984ff1a52153202ac055046602048048295227a025c66d81e104ba514482a4097a206402414a827d1dfe099c13787df23aa452404b914f050a104c83d88cf2285025e881900904ce00548a8827d1dfe09bc3f1889d0ffe1f9440f87df23aa097c10e81e104660a5401085d7013e025c892828b275a0e8c38a8271059a0dac03d817b053e26345314097850241ec4679143050241ec208872b22950156804808b1dfe00c413e9103049202049e48295227a0a848a7855b06861f7c3f58ddb07ce41548a4914d002a27f402a8281055a036c17c830105a2040400c81cb14260bb202ac08b1dfe440c804808104fa0924150914f227a156c1a183e7229a00c48a4801522a20a543ef87eb1bb641542bf91d500aa02b41dc8e2d051641ec1ae838d06fe0e2c2dc8099028609b404b814700522d8cad093f90f2e0a44389868b059e452a0a3c14713590c463338ad885430a8403142d184fa092414a862b258253c414083a322490a8691282850ac60ac42fd853a84f3226ca7d831081033d7c804829504fa))))) (q (q (q (ReplayFast.packedGroup 6 0x844a9418b80422fd20c2c021064105e60108178830300844c0417f804226320bac021136d05c6010894a82db008449a4167804224c20b1c0211259052e01089148293008447c412b8042187a091c02106b5043e01088c28057008401540ff8042153207ec3ff188503c60918c490782310a077c4ad0b61038e1c9814a819b4f6c26040bb8d664e0c130403f80be4ec2004c03f0e260022044c0bb0afe022205dc2e911bd02a635380dc811f07c40b684db173d023620e85cf084d00f692e85fb01ba175c39b873f0e7a18346028c0b007a48ec073810d13462e44899403d83de2e945a992b301de061404a40398bf613b406e40379aee4062019c2610b1224c2006c1011805002635683c88003129452a8033006e1a9c2fd8009010e003400084732cae0232019c01b0ff600ca01bc00d00020c02019c5fb204200cc3538015001a17ec004827d0002595c0d7808b01f900ce00d800d0bf60024315902300721c54218803d006600da01cc0012009003600085fb0526023c09586a70072005400d800d0152228c3f4898308e24072054c0010bf618ac2ac85e300a21044198408f8bf600e40068471233500e62fd91950256006c01c84110c5645e42ac88a30fd2260c80d4039a322003601c800b0d4e17ec00480390036021c04080012cae0034239808d84fa06bc07e400d801a00e400d80490d4d00e601c800d098a00042fd808d0002595c0478039078e003426286a70bf600240b8866d002a159413e93f902c606bc39780bb018257fc11c84810cc22ebc11e8247021e1d12047c039078e003426280010d4e17ecb2b808f002a09f49fc828b083a058c0d7872f1c0603042358ac919a64fdc1d18988811f003401c84c5000217ec046c731018217ec00480012cae0f1c3158ac90ff6334c4f3902120464d8c5aa85408073129452a403781163a92006c5fb0526000635385fb0c5600dc01c8169094a02340069021203a3adc811878b113622843d388370f2200044d0827c801b1a9c01c808d02d217eca1a83d9010252a43f3800d14be0002006c03902d202042fd86a7011a0f64a5487e3113a00dc315919b242e45ec01c800d0bf6293a01cc0a9007209f42fd8009011e03340458f1e819b092c3fd408f807202a401f827d050200dc353862b094a023c0668ed30496070c84580152125033601f862b1645023e78d808f211902a601c8281006e17ec0049021203a3f742dc808b0bf64084353862b1d6e00cc18b8149203500e601c86a70bf6002400d808704fa0a04315919520363c64845808f8b72151a01cc08100360a0401b86a70bf60054206845d000200e40b39020807317ec31583d9294e1f7c3f18857113a00e48bf91a123361a648c640018d4e17ec004801b010e00041218081006e18ac7dd8f831f7e070c7e04037806e023c01b827d05020334252856101520d0c3ef87e323aa22742088561078e17ec004862b007245a44b4839e8153033401f8037050212942fd862b0151023e20b801a806f033404786a70bf618ac0b4808d286a00dc1ec801b010200041058fbf0fc6227490b84091f69033604785fb1f0600041e380cd001a278440840cd811e3e0c00085fb2042129414084111fba0f1c2fd80090c56033480a408f894a17ec004862b011e0a0420b84110036037c81090151fba03363f98295052e033479540dfa86a006a054cf1f0c763b4a047c6a70bf605a4046808f1e3e40848d094351112006c3f384090f4e45fc0cb888e811f46ac353808d001a05a42fd862b0152006c040840901be038cab596190b6a16dc3f38f0d0f4e09f428d808f1b61038e2ab91ab02d218ac75b901501e227a2054c00d02d217ec31583c7286a10845968b230b6a02a47ee405180a20a9a01cd217046a4212006c5fb2b421a9c2fd84a50dce06bc3cb8787001a000c95d800701fe4792006c01b011a05d413e816901c617ec92780390c5650d490a8f2b203640844188ca708fe4e0c596925f10ae4064245852f001a11220bac01b286a3ada07ed5f3153503d607a89cf13d902362fd829302ea0bc413e89ef000600540d785fb0f2e023446f80fd2be62a9cb518a9282eb17ec0018293051a00540d7808713c105c62c586a682d33d14a1a8f691ebe11cc7a28f7100163cf40408f5f08da117412c8f6a8273459c0058170825b022c119806d0259007e00f813907bd02ae17e85fb05ee02ac038868f0b6102ae14184730106102c2338021083215ac1e585f1015605a4a8283cb25a624ec20f41698816119c20a841902d2262c34788d682d301c4133414d8abe0722096c47302d104ae1e3800a802304ac096801081a34ce41bd80d101aa036c9d5414b82be06e20a4c015204505160a28b70828f391c2e09636828b0cac631412389624c541e084c9177104362c8859501cd025603d81b68017000400d808108ea025423d800b225e1c5c8c8409588f6002c23e9137233a014420c8f710816062c8c080950e82408a005c47b08fa002c20c84690816043489b919d1ee2463c8c0818b0966134c439887b02fe1ea40028e6e821b002c2058469083244bc8c88f69230e45e40c584b309a621cc43c883b117e073c2928cdc801744bc23e919708fa4654091810d08d2002a091c55708fa49fc80d8501158a1f8c297941a820b09f431685de80a31ed4091403180d2) (ReplayFast.packedGroup 6 0x21c03c80a101aa24443538ad901ba49741d79655075a5a443a48747157e1dfc0de83a502a221fc67688150d220c8c5f586b705aa4fc206ac0b90eca01e405082bd01aa4974b2b965516662b34565808b15720e9412a888306c618d458581a71601035635388d48173021c050809701aa235405c8b1c81ab595cadd8a1e812f2b949638ad8810f0e8435383be80f3000404380a1077e497403c89bb15e101e605083bf24ba005c50d8087012e0b245b6810b010e0efc06a80a10116025c04382c916da01e477b83bf034e5954634836313a1025e1df9655010e0efc04b80d5a58e287a04bcac11552079c00b8a1b010e0cec57985930ede0efc1d284cd110621fc5ef8635102a1cec34f8ae715da069c9058ae905aa057c1b18346810f025c6028ad30142005c07380872cae1dfca67887f102a030c4ea92c7034e0ebcb2a83ad15162fac3a48ba5037a1bc40af836327160d1a061d4cf1106231c407876f066604bc18a86c909c2085a043c0d5174a030c04683bf0bf6025c6028017010e514c60080e715a62d4c5d8807b2ac655945fe836106ee2ffa043c0c3011a300404b8c05002e039c56993e91106231c3e0858b067e2ff45a98bb12aca25441b080872aa62ffa06ac0c3011a300404b8c05002e2ec4a9b40c3877e17ec050859a812f028492e809681430dfc04bc001077d024600080dc811b30cc60582bf15c9021e3d08adc802f000400b965b077d019661482cb15b9005e347808d0002596c014808b002e291c5ce953b049a037404382f906020b54088801902020c24509891b11e609a413a827100ca0e044df941d091a067429b818b0f0630444e486df0de2279c0358ef7035a56440708238810f000400b824d01ba0234b2d8a47173a54ec3ec837507160e0403581430122477c134895b2c8e021a048c00101ba0354466878319ea021a046c0012cb600a400b8a47173a1b8ca9d87d90dda090415882b505d6037413480c3039a03541c083b507261bc4016835d071601ac0a181ad12b604bc60884ab182500b617c80db0601005e0008017005a006408082ef011a246c668828a811b005c01682ef05e60004139827101b6004c0e589be805b00b4046828101e5023600b808d0aca1b5434082f1012208dc145811915050236016808b009225ac044c0df1e55021eb248ade805b0004b2d802d06020e345ce835d0a7257ac00b82d5028600a4044857f19920a3443282690802021c0468097058a32ec5f1965b030633d40ea409796162c643788345066a3672046c00105920b1c5638b0712b6060c0ea4087acb6050c00080dd010e01aa044c02d0a72596c0a1808b00020c041c68b9d06ba57ac00b87b101ba01ac0438269051a48941584087acb600041c086f105aa0d1440a882312b6021c56c8adf11a203bc211819e810f596c00080dd059630b40778423283a163a016d5eb002e596c0008565002a1a0434482f101220a4c144853b0116068c0aa84510051005e1c28019002e159434080890242029a00bc01705f20a0404580490242006435e891b055e26441f0846114aa2bf463e8f2a802f0064000802d051a0a4c00b827505ea159c23a89a909e60484478857f08d2028407f402d8032158c912853b024223c200bc08b05260bd400c8017024223c46208990802f0a4c17a828d04e65854af580192cb6005c016406b957e0b2c5d5402d8fde219401680010d7a01ac0fa80ef201a2a8c4ab88550492067c3fd863680d71fbcad2857f07fa0cbcafc84f508e20c9a022c5b106223bd201dc08b006e08cc0078015138900de007801b011608cc3fd804501160974119803b001e006c85690231f063f442ae9205106220e441a87eb0f762294035901102a6376c1818297184a406401b83331c8d01ae007801b240a20c442b852d0d661c2480c40599fa20a549d18ddb29724042022c00f145100ee0078a56800b00140b28045010e0162002c005007640748119019203e154472380f7117e22e445d81470f721e4c44e84b30bce40540b4841320421c4c3be81048077001401d824d051d00ee3be8555000a01ac01d887d0fca22943f388370aaa0534074918d011a05a4a52801b025a461a046c419061a006a002cf9f1f823eec7de8fb71f06025c2a88e47116e230442b87e910fa4d2c0028ba1003658dc20684b31f690116022901e810f05942aa806b0d86445408d911880d7463c8ce9561030e336c0b4405983a63e7a022c4051ff9003e043825d001e4e8c2b3865b2916045c022920700b2167c03585450cfe05bc205843b13ee0662035c0ff02560c92023c397018e133a001c003011611d4033857f008e1b6c2d086e708e2035c0e881630119011e23a8471084e000c045847500ce0304023857f2cd2083c00a81212d46239403584af03ea04fc0878175026504fe00e8453027e08ba099c2f9095e048402384710616300c20e871d0df6101cae189be80d7000c045847500ce15fc023812111ca5a8c060837108e2083c00a8787094e4ccc3739383037a08ac0ba93630e9a01ac09982d282eb15fc00182ef050205d49609049060d07863058b7883b70aac38141d5900e289c67041cf894e1222010c0210c4100ce0108032839300840ed41c38042081a0dcc02104b505ce0108172836f00845fd41af804207520ccc021053900be010802e832f)) (q (ReplayFast.packedGroup 6 0x1a62fd8025006616c404581f301ba01843f7916708ae259409c810d0016106420a85f303562572012c061006600bc2fd86010c0633c409680432c4a01a40b885870b06162410f808306020bdc54f845f0942009414482ed27ee0ca40ee9698810701a40b8821f0c060dd41c5837f04fa17ec2eb80b502fa2c9c2858a8480d300cc2fd860119e20174b12802f008604b4030853f04621d64141829a80c300cc017806100d2088c0b882e3125d01a60308033005e24bc1718171044e016a030c033125200ba02dc00304f9015e120826101e22d6a019c0e104fa596c02b802f0da61b6c27f816d0c0617ec03885d70ae227240198b27150a05f4030850b05061b7c05a403380ae01c401786d30db613fc0b6857100b61924301858b0d7a175c05c825f043a0234302809f0a720c04143816900d200cca888082813f11d400594351e5502361c1880b02fe0bf2041c5fb0bae127c59d406994d60ea4a6840618bf62c9c54285fb0bae15c40be850b018202d202dc057005e12a407c405784c200bc40e8063025a099a017c05701c200bc12f8061005e015c070859f00e2158c2f8805b2b66025cafc841501564e64241405b810600bc02b806101c201c44c885fb00b604ec06b843880b7006400583c72bf24e0c0348181020659fa017c0610ac6015c07080710bf617c40d787630106481c02d806d04fa264401d8111003200bc1e982b319aa2be45938d0d026a2562030c05701c2099c030952f00ae0c7c371808d2ad9018602b831f04c21b8c03195b32872036401140578c02020c04f805704c2084403085fb0bae445c49588fb22221dcc67887f900ba4ec4076821f01422a7414187590e5102869e480a119ad015e04189c904f615fc2c580610bf6175c88b8057125623ec71d951101da182c9d181a4813f01840418a0e80c31804030809f0196022cafb40cb813e0184130822100c60286a4595f6813f018404f82612a5e088c4bc849b0be2063204fc5fb011657d41e3800b04fa020c04f408d84c2088c4bc866102e101862fd85630b62112c2279475019600eca8440578ac6162c01985fb0bae023402b8abb167216c422580832a66444430682b915e9015e2b185fb01aa015c29d808b01061ec40cf405781aa015c05080711322167c2c580db04be08c4030843b01d1036e06a8057014201c44c8858b1702481c074843b038e06fc09180da8143167c038943904be003c359805f02e24ec45a7405780e2264440580f312d6015c14180a081e703542c593c901d317ec01985d701062724487849d0c16544206ac0e100e203544c88ca081c3005c13e40d58d62158c2cf947501c20e3c06a83de81c301c447086b128ea17ec065827d1a1a00ecaf940db932210d406bc40f08161222065d3b1012f002c1e395f880431894010408d810617ec35e85b100e209ec2bf820f0896158c888825f0d7651d40c2800f27622a02019c08d222e00cc59a8097162e0ce455b4097810602360198b3501ae023413e809701b6038457f8267008603a413380cb06fe316c903946681d32cd4a978aff01c30ccc55b40db8bf62c9ca97897081af025c04685fb166600cc59a85910c0208cc2fd8cf1200204b43fd9106812f00cc13d85fb04fa00542b19677089e15fc04b80d7011a33c40218a6281af17ec5998b17164e08dc14282d6812f00cc22585fb0ac6005413e808d166a33c40218a63164e0ae44b8408d806617ec2d8808c806717ec59985d7012e00cc56f80170b2a020c31985fb16662c5c459882d05ce2ada019c0970066035c06d807113220384afc803b11264ec2070c3c7001e002caf98ab681b71b8c130821f0be2059a06bc097010617ec593827c81830304b114033812e00cc1c780d70dc60984331858902e1035e1c786b128ea158c2cf940901ab47fc2f89398806700cc04b8aff28720984038859f132205e459b85fb16661d9c2c58af10c1a175c0418b17164e18c4459882d156e0cac1d54033812e25ac2e480d500661b8a06ac96b04e60a0c03880570143097c04ec21d0059025e13e8017012e028400a809d01f225ac02b8bdb0506264c0dc409d84fa005c04b80a10172097c04e821b15fd027605080b9156e035423a809d29e9035613e801701421b6c36984ff0ac6167c07f8649002a2adc35e965b06022c5c14381690656447c1d48ffc8173010c01d40a184fa005c050826108e6171c03140a184fa025ca9d80a12cb21e1491c82832d01028613e8017012e54bc57f8ab7162e0cac2548b2507b64f245828b1e812f17ec04b409d8656596c58b4097acb62c9a046ccab15bd021e086913280f3005c2d8406795be2d741aa8c12800701e400182c3057603742fd8641002e01e400182bb01ce0afc05082c301ba595c03385fb17d2021c6068371011a1d942c591ed1525021e3d693630a1215fc0e44067814201e400182bb058603742fd828b275a005c107827e800701e405080170006039c488806707424974b2b83af2b76595404b9691047203743a48747157e1dfc0a88ced0d2206c45f54067802e021c05083bf01720054045809d041e17ec03391d925ea4d8c9fe40b9877e0dc400180a1020e2cbc89740038172005c04380a10986445c46a85fb002a000c18040b9810e028400b96570b61021e0508017010e02e40738a1d2cae2c6a05cc0b90e16) (ReplayFast.packedGroup 6 0x2aa04dc0ab14b22af43b38119155218342588107154a240c48380cd156e0ecc557814301960d949a09303058220ac41185db0bb2214c9258815264a2ac40678e4d26aa09a404d8d0326922ab437584fb0caa0e9a066c11914b22af408e80ab020e2a945658123155a488c4438767155218344b68aab2cb62aec3508399019a1c3ca8c40cd8232296455e811d020e2a94911887f249602ac5658123155a0dbc383817706b209a44b68aab024a01840568233019a0c040888194819b041c55284cd019a103426e8b7e824b02ac554860d154e000c10982a28247488c44088bd0f9221fc40a84cd0de20d8ca51819124c20b54088866d06fe0bea08ec107154a2abc065819a8233046408dca59157904660558119156e4c94558860b020e2a9408e812307662abc1b28c9d0b16165455380770235048e08c8ab7264a2ac40838aa501562aec0f088b3105a4d041d98aae823b02ac08c8ab7264a2ac43058767023a2aec0918ab3024a04ae34f83930de21194226885110d2124a091c119042a2ada08ec119156e4c9426c8783002e046c255851d027a06f40df8703094614cc2d295b32abd046e08c8ab707662abc1c880ab264a2ac430584d90ece0a5455983db079e047408d858b2a5e2aac3548123089a1bc4092d4931559048e43491e6823702ac08c8ab7264a2ac43058767023618ba08ec0ab0c1612c40838aa51162229c4298815085e0fc44ca8639266a2ab208dc119156e4c9455883cf09b2046c3898a69037606fc91980230e0616948ba411b82322adc9928ab1079e13648b885a514d206ec0df92330e0504660838acb154a524c08accf5155903de37e8b8a808f011c089860e808f4a9c44087c903d6011c08a819080cf0e1c033406b8b2e03ba02cc4cb0dea0e4caba85b30c9e19e445b91d510ae181c44688cf266a281440b80f7084a118a018c03106fe4eb2018c03113c500fe08c803f078e1464022c063002a406a01fc045203600fc2309018807f01ac811864f001611c480e803f202215741e383b720421c4c08d901f0116166413e82331ffa3f4452c895f03f615dc4748ff9243a22dc17785b50fd6016403f80e8823751ac0054045808a046600d8005203501161e3803b0a32018a01cd4e50071001608c8417083211cc1e3800b010211740028165008a00e208cc015009104360db80d880d7010c035810c822f0aa4970410d84ce00e413e8017021a045c88d80250766130a08bc1f304ce09f401c8017021a00941d982cb06223c72018c7490291000625380f90001007e00f803081df04340484001800203ba087c001031d042e000817c820b00046784069800201a2081c00107010406000950881ff000453640f38002213205ac001016903b6000967681d7000450840e980022a1206ec0010a75036e000962480af000402b4029800200a206cc0011d7d035e0008af881ab000466a40cb80023432060c001164d02e600095f0816f00048d740af80021e32055c001157102a60008c76814f00045b640a38002320a050c0011929027e0008af2813b000463440998002323a049c001179102360008c5e810f00044fa4083800227c2028c001192d003600085b0801309f403584751882005423a806b00f2014414084710012006405b825f001a0fd2004cf2b15fa53cc00d916900121b7478d405188e20004035828b00f211d400a80512cb259dc107807f04e222bc4df407facb24eb4145801928b6497423093f7095e043c1d683af083a06ec3a48747080e2434185835680a3014403cc00100f10146000801500d61cc403f8051150901fe035825f002a4eb404e406b800201ac0c7407595b201fc55740738afa083c0e4406fa8fe018a029c00f063d001604080048073099c0f980a880231834063839703d6547cb5a8a6f1c7600e443f888b00de01cc925925b11c616e404980110132014c0fb401189fa13446cf80110fe1014e063815f02b60a92023c4cd254e220445e87c910fe2054445876907261ecca51815f2ce21bc44ad80af0e3e194420d804709a203140294071871a019e16c8689287e019c035c4ad0049019e344877900e2019c51e806b09c501c6344825280d7158c0d740699d5a0fea033c5fb121501860178a38803b000420f4013803a004a02bc0172991009e0138002808b162c08e403d86ca0e6a01cd6b301d500ce0518b5c805f0ecc012c603005e0094034806b006617ec2d8824101ce037403085d700e20be416a80452caa24745d48067000600e4537803d15a5011602b802f004a01a403580330bf616c412080e701ba022c030810d16aa04943aa8bf1008901c602b8477005d015e017802500d201ac01985fb0b62090407380dd00c20c0417b866d05aa180c02b9655123a2ea4033800300720434313405780d20c0417b86630ad200bc012806b0bf600cc2d8808b08be2a7c239807127ee0b9453f8a7700ae029c001407180d200bc0198a9f0bf6009403585b10482037453b89e7010d01ae12f8261008601c41804069804a0184019802f0bf60e341ba837f0f1a01a412f8261025a010c13d807103ae0bf426e827680d30dfc1c58375071a0a1c0128061006617ec2eb85b1011609040738b4516aa01d2012c061006617ec01285b101161fbc0f980dd04fa01a4143838b06fe115c09c810d181e01ac20a81872331))) (q (q (ReplayFast.packedGroup 6 0x1442fc805300ae007cadc8c8d25ca570c02392d1190d015e57b84cd1581014e0278507004a014402d805300ae2bbc0bb83750e0a0a4c955816d18b5015e02781ed003e143c445882d00a2016c349851500ae2eec1958b4080af014402d8515003e013c28380250bf256e40a24053809e07b400f850f11021f240288507004a17e41ba804f003e1dd434783010222014c165809516e256e45a0405395ee56645604051809e2964021404f803e013c165827c809f2bc401e84ad07e62b9c195911680972bb410a8aee808f007c5e095b91901007e023801f020e024a00fc0a7003e0234195804f2a6e026200fc01f01320d94053809f00f60fcc05083391272012a00fc17b0e16027c02d80430a2a007a027c2ff0142029cae683390097028c2539116808f296402840438062010c074827c808701240178043013e020c043804a808700c4024804f008627644ee8bbf06c6011c5b4404f806257fc0248cf51581010e1b084e680630124018804e807300e4021404f94b22dc4029804f2b95014e05383b3247655f45b581d902462d02018c03100a64b1c1d98c9280a7596c027c02b14b2010a018d655076608b40188bc72cb6009a018d65b004e0ecc024804f19220d8c0af87670de2016c012837f00c20a2c05f826900620d2462e84ef1031013e04f8083010e0264b2a804ba67e024a024cb6715d202740258c6500921dc4635404b809231ac52c80390766319a024c07118da012c0248b668097596c085404995d2027417f8c6700922ef4adc965b18c9012617f809d18ce2ba4abe8c65040a139c056835d0531010e0138c98807300ac0138c7b01d219745b8402b804e4b1c5b8805b004e4b1c283802524f2318c015805a804f009c57a803915d600f419c9537005e2b0201cc03d0ed200bc560805b001e141c01283a51106278c1bf806109de4eb43a480bf02922b9a017c507004a599a013c107003f1da400f8bcb0126009c2c893e71106231c01c802f168100e63b48507004a016c3368a631682049ca898031177500be44188c70ed2141c012805b0d8e2eec015c061017e00c2013c093177e21ac32e8b40803f09f400f81eb00b602dc2668507004a25840858375052605cc06b80c30195007e02d837f075a06ec4f187490a0e00949d68061017e05240568747099a07ac3b4870b01e62584441880f003e2dbc053894d16ce2d941ab86a105aa16442e5866d060204440048195239e1c540da81b302b6057481594fd02d60c6200fc05b06fe0eb40df89e30e92141c01293ad00c202fc0a480ad004e07ac00f84ef011a01ecb4a94fd079a032421d8c58803f016c1bf83ad037e06ec4f187490a0e00949d68061017e0524056874718d631841ab812f05ca00ac03d89590b5604449d38a630d2e10ec02f8104803308cc02d400f83d6079c01e4007852a380a002c0050ace003c080825f01c100160028007103a007a002c56701ba001c00c801f002a0bf4180802f000a0a3417f8024805f00542bf834b009e03dc06c84f4803f007c3478006803f003c00c827d2be600f4024946c8033007c00c800f04be03fa00fc469009611d42bf8007003e006623a800f012d002600483b32cb601841bf80052caa118400c802f258e0ebc1d680810e8e06ec23884bf01e203bc532402f82520066004802f06fe0184002965b0032026c238820f075e04843a5858d00fd002602180390012099a021c03904fa044403680432762481c6549667028600fc1ae82ef06ea03ec02980cb016a042c02b80d702be0a3409780ad0f7e053a029d3b100ba014c5c0920700860064157827527460a044ff403f80a60a4c06f803e80af09fc9a295fb09ea083a01cc27d00ae0094075801100fa005c04584c3007103ae03c827c80af09f403c808b293e004413e805700d60444014874300fa129c56e407d858a0b2c0484075802219745c28b4b11ae0cdc07a836506be25fc0ef8b568027001417782d506ea02fc05e807505c200ac009827d14b2042c05a80cb016e03a40e784872946035421f9557103101d61778276803b00944fd4011803a004403e8074803b038404580eb001a3c72008c0110d7a03ac006831101163c72008c10701222b644d789ab16b2004460d801d18662eac4f38047185a0bfc073404782be1d9c2668046803b01c40734011803a524c61580e7002230b452c93f3095a30cc5d584cb09ca0c440458f28802302440088c2715b203245ac80570ee60fb2008c0e700220bfc616401180220454614401181222b645ac8057135626bc2459523002221fc600886d04e22964619810717564bbc1f882b6822b2b64073805701221dcc5ac808b012a044425495f280d71af403540f7838617440b18932819f4c9463f40cd869a0f12055cc5d05ba026204dd659001900f60668aaf019e041c5528a59157a0d9401e8ab7251600f455b802514b22af4066810702862a9406589fd022900f617f80cd02362aec0558aaf0eea041c0a1809b156a2a941b2803d2682251c065802915562ddc5ed938515622acc138860b02562ab2067c09b156a041c55284cb02350336066836f01ee2af4067925d156d033e066809b156a1bbc08380ab0ee64c14554860d072e0dbc552896310fe111cb2c8abb0d421a7c5559553156503360838aa507662adc48c8aad020e2a9452c8abd0246) (ReplayFast.packedGroup 6 0x224015c15701f100a600785a504ba014c0a5959e803b0e2c00281f5003a097c0368029153a0222014c25f00820a04019817f006a097c2cf8005009a015c0cb401d8b3e09740298167008e002401b400785fe0e2c1ba807106ba003c00281f5003a097c00380ad0502008c54e805f193e056402580590d0e019a003c025000e0a32011c0bd017e0c3a00ec02506ea003c002825d00c20a04003c0070841003e00e800f04ce2e04903805d19b61b2c9d8879505261a3434082f70056009439483510f0604da00ec00f06ea0e2c1338b81063e017466d93b1010a00a4012828d021a011401a803900f2008c01e8197003a1b8a022c025051a0434133837500a2001c29e9431095201ba014c267001e01749d8831f170201dc01480bb001500be17e95f3009e1214017941c80070934001401980ea0b84032400f84c2003a00bc295002d00460088018804f0a54013400b8016011203dc295019901e6650801880eb076c00c406d897a0062010c0210031008e011801880d7202c00c4069852a2312033c2950169019614a8cde80c3002c14b405f852a25d202dc96b0031016614a80e880af042400c4055aa5e0062029c8db0031014614a92fa809f0a54065404b852a0302024c295016d011e005901a80874afc00c4041843a006201ec21f003100e61558018806b09d400c403384e60062018c00b1fdd00be10d8018801700bc06f8005001607cc001402f81be0014017401580120054180402f8016099a00bc0e9016a042c0d896430181002e3be80170ff6002a00bc01700760c7a015d4672a5e5252014c02905f9005e3be8016805354ec3c1834f0919009e06080e9016a042c26681b0803f0a34281856d05fa02941c18203063a015200ec01d0952050408f401b950206a424240178ff6006a008c0410b7a0aba007c241000700441d980170116004452c800f0122552c13e8003260a007c03d89ad15ca2b7c0918ad6803f01e4012960d0121005eb2a801181c22964073801f00b600340358017002209f200bc38b01a20f44899401181ce296400f8ae5001e0044035800d00b60ce400b81e501222cbc55f88d12266098c482882306ea019456a88150206129c9d4933504d225aa00fc0e7001e00443b88090802f003c0088a590122041c00b802715be007c3b880e6803f005c52c800f020e009c627801117664d04411924b10561f3c1b289bd15be07940488029182604bc015801f1a062fb462187d3088627040fe8e070162044c06280c9038100ae627934110562b7c048899b183e4f1c0718269018e032400c8683186900a60138c4f00222ecc9a0882324960d9456f81e501221ac401487f71336307c16a815f278e482c08b8269018e032400c8e65186a0adc22180fc80530dd400f802e804f00440f2809100520ce419580e700562cbc013923125c100ae00881e501221dd4015850d24fa21fc1ae89e72496007c0178c192b722e9a017c2df251e07141a9402b8122009400887750d1e025427381890f6a2ee2014c01103ca024451d8bd8804f1c8c0084017820e004452c801700fa130c3aa401f84d209c492d8018801f009c048803d003e2d740078945128600a40338b6300562cfc911812316ae4c141b78727003100ae013957d0053009c03480292caa2cfa014c0270122007c019930516ae2d740078123258e2d8a013c01f16ba00a401380e7020e01d2013c011003e2d7401e809100e22d8cadc8107167d007e1d9802904f9006601383b3003e009c00c8c71042a31cc52c8c7b020e2efc26584a709ca464200cc01f01522bac01384e50056006402d8b6900f604c401887bd0f861f14431802f1086232c63782ff18f2164445482dd09220fbc3368c57087e0f1c3fd8487024e034c75b403183c601ecaac402f819210ca015c01f005631e4575811116d2078c054802714b231ec3b3802f094e31c42c8807b107e47bc63784e5264a041c6398bbf0996466401d89d6805f00bc00f802b18f2064c054402f800a00ac088805b005e1a5c01d8104805f28bc013402b8222009c25683f30d1e50c41a082fd000a294c4694027805e009c52c83750085009e017802b004e596400f802f00561c2c021802700b6145462b8aeb0ed22da4097868f0602044403d89588057007c0158a5918f500aeb2c802f0056011a017c01f18ea00c41b79659008e2dac57881a70155007e00f83a1019609f200fc02f003e00d452c8af70ee2326201ac02f0072007c02781e5003e1dd401a82cb00961bbc028839d06ca132c0b084430fa620ac0f4933107d20eec2db80ad1042155c3b884cb0dde058425a811106ca00bc00f8775003227e40a6805909ca19141ba804880a3007c01a802f0ee2041c5e5404b803e00d4025801f006a00bc02887711915014601a801f073a0b2c0f2802f0eea1dc498780ce80971dc40178bcb011e322a01ac02f15ea0ce400f805114ea20ac41288290f9e22f44568107158200d4ae6804a806b041c5608365005e2bd400f8775099603943e989c1276e00d40f091f480a300bc57a8107158201440178af50672445a028c3a1094e573406a404f808e1dc45784047992200e652c8038805f013c017804f0a0e009402885f900a6011c26384c91799011e0278507004a01442fc805300ae007c02f8bc525ca570c02392d11785017e0278507004a)) (q (ReplayFast.packedGroup 3 0x1c007820f01da015c03d831b00d1003e1338047001e11cc00580bb0032336c00a4019894e009200ac46f084d003e18f800f04fa55b4531800704c249fcad98049008601546128484801f0c7c66d800f004a018c25380ba801f0c041c6826100ba298c0039207001e02bc2898426801f0a34130827d000e02cc2b6830106ea0bf400f83830031001e070965b000e003c0028015003a008403c80230052097c01595f8804700740078007002a0084035859f004a0a2c01185cd04be0104016401d85fe003c0038015000a0074011825f2bba57e2011c025007d007601280230525001e0078005000e0074014825f00da) (q (ReplayFast.packedGroup 2 0x6406d801a80030054531800f000a0c042de853906ea0e3413e80110112016c000802680230c041c68375050e14e417e8005000e036c00880270026104400b40119702004200bc4c5002d0056531800f000a001c18083750076043c026825f051a15fc00a81a1084d0066007800504be00bc018401585fa) (ReplayFast.packedGroup 1 0x2001c00680028003000400480468003001c0078005000202e4039800a8003298c00780050002001c17e830106ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31214 : (runProg 6 (evenMask 217) (s31214,get4 s31214 0) p31214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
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
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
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
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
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
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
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
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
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
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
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
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h44 h72 h76 h82 h86 h88 h90 h92 h100 h102 h104 h106
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31214 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3551,(R (R Z7235 u82 82) u92 92),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4366,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1900 102),Z5211,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6428,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨Z162,Z3759,Z7452,Z162⟩,⟨(R u86 Z1110 86),Z4680,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u106 Z2184 106),Z5487,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u90 Z2995 90),Z6670,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z440 65),Z3966,(R Z7640 u92 92),(R u65 Z440 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z4835 u72 72),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5867,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3163 127),Z6842,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z680,Z4146,(R (R Z7802 u40 40) u104 104),Z680⟩,⟨(R u90 Z1538 90),(R Z4991 u76 76),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2632 113),(R (R Z6143 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3295 127),(R Z7043 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3613,(R (R (R Z7276 u40 40) u82 82) u104 104),(R u65 Z26 65)⟩,⟨Z951,Z4460,Z951,Z951⟩,⟨(R (R u102 Z1973 102) u104 104),Z5255,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2847 127),Z6494,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3816,(R (R Z7509 u88 88) u92 92),(R u65 Z226 65)⟩,⟨Z1148,Z4728,Z1148,Z1148⟩,⟨Z2238,Z5602,Z2238,Z2238⟩,⟨(R u63 Z3025 63),Z6738,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R Z4006 u72 72),(R (R Z7680 u44 44) u92 92),(R u106 (R u90 Z495 90) 106)⟩,⟨(R Z1389 u92 92),(R Z4881 u72 72),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2505 u104 104),(R Z5982 u92 92),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3201,(R (R Z6868 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨Z713,Z4196,(R (R Z7832 u40 40) u104 104),Z713⟩,⟨Z1606,(R Z5054 u76 76),Z1606,Z1606⟩,⟨Z2684,(R Z6196 u82 82),Z2684,Z2684⟩,⟨Z3372,Z7119,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3654,(R (R Z7315 u44 44) u88 88),(R u65 Z62 65)⟩,⟨Z977,Z4502,Z977,Z977⟩,⟨Z2095,Z5302,Z2095,Z2095⟩,⟨(R (R Z2908 u88 88) u104 104),Z6568,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3849,(R (R (R Z7539 u40 40) u88 88) u104 104),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1191,(R Z4753 u72 72),Z1191,Z1191⟩,⟨Z2345,Z5702,Z2345,Z2345⟩,⟨Z3084,(R Z6762 u82 82),Z3084,Z3084⟩⟩,⟨⟨(R Z562 u76 76),(R Z4052 u76 76),(R Z7736 u44 44),(R Z562 u76 76)⟩,⟨Z1464,(R Z4906 u76 76),Z1464,Z1464⟩,⟨(R u113 Z2532 113),Z6028,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3243 63),(R Z6906 u82 82),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4240,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5094,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6230 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3434,(R (R Z7157 u40 40) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3706,(R (R Z7379 u40 40) u104 104),(R u65 Z126 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4546,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2166 106),Z5441,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u113 Z2946 113),(R (R (R Z6635 u40 40) u44 44) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z359,Z3881,(R Z7563 u88 88),Z359⟩,⟨(R u90 Z1264 90),(R Z4781 u72 72),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u106 Z2381 106),Z5747,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3120 u92 92),(R (R Z6801 u44 44) u88 88),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4098 u76 76),(R (R Z7776 u40 40) u104 104),(R u15 Z622 15)⟩,⟨Z1504,(R Z4935 u76 76),Z1504,Z1504⟩,⟨(R u49 Z2551 49),(R Z6104 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3263 127),(R Z6996 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4338,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1817,Z5144,Z1817,Z1817⟩,⟨(R (R Z2776 u22 22) u38 38),Z6348,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3489,(R (R Z7202 u82 82) u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3560,(R (R (R Z7250 u40 40) u82 82) u104 104),(R u1 Z7 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4425,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u102 Z1955 102),Z5220,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2811 63),(R Z6456 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3763,(R (R Z7468 u40 40) u104 104),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4696,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u106 Z2188 106),Z5499,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u90 Z3004 90),Z6710,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z3976 u72 72) u76 76),(R (R (R Z7653 u40 40) u92 92) u104 104),(R u65 Z449 65)⟩,⟨Z1349,(R Z4845 u72 72),Z1349,Z1349⟩,⟨(R (R Z2475 u40 40) u44 44),Z5871,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3175,(R Z6851 u44 44),Z3175,Z3175⟩⟩,⟨⟨Z690,Z4166,(R (R Z7819 u40 40) u104 104),Z690⟩,⟨Z1542,(R Z5004 u76 76),Z1542,Z1542⟩,⟨(R u113 Z2636 113),Z6164,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3299 127),(R (R Z7061 u40 40) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,(R (R Z7283 u44 44) u82 82),(R u65 Z32 65)⟩,⟨Z964,Z4469,Z964,Z964⟩,⟨Z1977,Z5262,Z1977,Z1977⟩,⟨Z2855,Z6538,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z239 65),Z3827,(R Z7520 u88 88),(R u65 Z239 65)⟩,⟨Z1155,(R (R Z4736 u72 72) u76 76),Z1155,Z1155⟩,⟨(R u106 Z2271 106),Z5607,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u63 Z3037 63),(R Z6743 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z512,(R Z4028 u72 72),(R (R Z7698 u40 40) u104 104),Z512⟩,⟨Z1399,(R Z4892 u72 72),Z1399,Z1399⟩,⟨(R u49 Z2512 49),Z5994,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3224,(R Z6874 u44 44),Z3224,Z3224⟩⟩,⟨⟨Z721,Z4208,Z721,Z721⟩,⟨Z1630,Z5061,Z1630,Z1630⟩,⟨(R Z2694 u100 100),(R Z6204 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3380,Z7124,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,(R Z7340 u92 92),(R u65 Z68 65)⟩,⟨Z981,Z4512,Z981,Z981⟩,⟨(R Z2107 u42 42),Z5306,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2912,Z6580,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),Z3861,(R (R (R Z7546 u40 40) u88 88) u104 104),(R u15 Z309 15)⟩,⟨Z1201,(R Z4763 u72 72),Z1201,Z1201⟩,⟨Z2352,Z5726,Z2352,Z2352⟩,⟨(R Z3094 u44 44),(R (R Z6772 u40 40) u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z577,(R Z4061 u76 76),(R (R (R Z7749 u40 40) u44 44) u104 104),Z577⟩,⟨Z1471,(R Z4916 u76 76),Z1471,Z1471⟩,⟨(R u113 Z2537 113),(R Z6055 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3249 127),(R Z6915 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4244,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5099,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2733 113),Z6260,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3452,Z7168,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,Z7393,(R u65 Z130 65)⟩,⟨Z1023,Z4552,Z1023,Z1023⟩,⟨(R u106 Z2171 106),Z5451,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2958 113),(R (R Z6640 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3885,(R Z7592 u44 44),(R Z375 u40 40)⟩,⟨(R u90 Z1271 90),(R Z4801 u72 72),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u106 Z2387 106),Z5751,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3124,(R Z6805 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z634 15),(R Z4110 u76 76),(R (R Z7780 u40 40) u104 104),(R u15 Z634 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z4955 u76 76),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2572 113),(R Z6114 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3267 63),(R (R (R Z7017 u40 40) u44 44) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4350,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1834 36),Z5171,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u102 Z2782 102),(R Z6359 u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3496,(R (R Z7207 u82 82) u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,(R (R (R Z7258 u40 40) u82 82) u104 104),(R u1 Z18 1)⟩,⟨Z917,Z4438,Z917,Z917⟩,⟨(R u102 Z1959 102),Z5241,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2823 63),(R (R (R Z6467 u40 40) u92 92) u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u1 Z195 1),Z3771,(R (R Z7472 u40 40) u104 104),(R u1 Z195 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4708,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z2212 u44 44),Z5504,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u106 Z3008 106),Z6721,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z459,(R Z3983 u72 72),(R (R Z7662 u44 44) u92 92),Z459⟩,⟨Z1357,(R Z4851 u72 72),Z1357,Z1357⟩,⟨(R (R Z2479 u40 40) u44 44),Z5960,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3189,(R Z6858 u44 44),Z3189,Z3189⟩⟩,⟨⟨Z694,Z4174,(R (R (R Z7823 u40 40) u44 44) u104 104),Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5010 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u36 Z2664 36),(R (R Z6178 u82 82) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3318,Z7080,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R Z7289 u82 82),(R u1 Z38 1)⟩,⟨Z969,Z4482,Z969,Z969⟩,⟨(R Z2001 u40 40),Z5266,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2881,(R (R Z6543 u40 40) u104 104),Z2881,Z2881⟩⟩,⟨⟨Z258,Z3831,(R (R Z7526 u44 44) u88 88),Z258⟩,⟨(R Z1177 u88 88),(R (R Z4743 u72 72) u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2295,Z5648,Z2295,Z2295⟩,⟨(R u127 Z3051 127),(R (R Z6752 u82 82) u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4036 u72 72),(R (R Z7714 u40 40) u104 104),(R u15 Z519 15)⟩,⟨Z1403,(R Z4897 u72 72),Z1403,Z1403⟩,⟨(R u49 Z2524 49),(R (R Z6002 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3228,Z6879,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z728 15),Z4212,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1656 u88 88),Z5068,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2698 u100 100),(R Z6210 u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3397,(R (R Z7138 u40 40) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,Z7349,(R u1 Z89 1)⟩,⟨Z985,Z4532,Z985,Z985⟩,⟨(R u106 Z2113 106),Z5310,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u49 Z2921 49),(R (R Z6604 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3868,(R (R (R Z7550 u40 40) u88 88) u104 104),(R u79 Z340 79)⟩,⟨(R Z1205 u22 22),(R Z4767 u72 72),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2370 u38 38) u42 42),Z5731,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3099,(R Z6779 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R Z588 u44 44),(R Z4072 u76 76),(R (R Z7753 u40 40) u104 104),(R Z588 u44 44)⟩,⟨Z1491,(R Z4920 u76 76),Z1491,Z1491⟩,⟨(R u49 Z2543 49),Z6072,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3253 127),(R (R (R Z6952 u40 40) u88 88) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4318,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1771 36),Z5125,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2744 113),(R Z6275 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3458,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3739,(R (R Z7406 u44 44) u88 88),(R u36 Z150 36)⟩,⟨(R u86 Z1051 86),Z4636,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u106 Z2175 106),Z5458,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2976,(R (R Z6646 u40 40) u104 104),Z2976,Z2976⟩⟩,⟨⟨Z406,Z3907,(R (R Z7612 u40 40) u104 104),Z406⟩,⟨(R u90 Z1321 90),(R Z4809 u72 72),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z5831,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3128 63),(R (R (R Z6822 u40 40) u92 92) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4122,Z7791,(R u79 Z657 79)⟩,⟨Z1529,(R Z4965 u76 76),Z1529,Z1529⟩,⟨(R u49 Z2595 49),Z6125,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3271 63),(R (R Z7021 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4357,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,Z5186,Z1871,Z1871⟩,⟨(R u102 (R u86 Z2789 86) 102),(R (R (R Z6375 u40 40) u88 88) u104 104),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3505,(R (R Z7211 u82 82) u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u65 Z22 65)⟩,⟨Z941,Z4452,Z941,Z941⟩,⟨(R u102 Z1969 102),Z5246,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2837 127),(R Z6477 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3810,(R (R Z7496 u44 44) u88 88),(R u1 Z211 1)⟩,⟨Z1132,Z4718,Z1132,Z1132⟩,⟨Z2224,Z5508,Z2224,Z2224⟩,⟨Z3018,Z6727,Z3018,Z3018⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z3998 u72 72),(R (R (R Z7669 u40 40) u92 92) u104 104),(R (R Z483 u26 26) u42 42)⟩,⟨Z1367,(R Z4856 u72 72),Z1367,Z1367⟩,⟨(R Z2501 u104 104),(R Z5974 u88 88),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3197,(R (R (R Z6864 u40 40) u44 44) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z703,Z4184,(R (R Z7827 u40 40) u104 104),Z703⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5050 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2669,(R (R Z6186 u82 82) u92 92),Z2669,Z2669⟩,⟨Z3324,(R Z7091 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R Z7307 u88 88),(R u1 Z42 1)⟩,⟨Z973,Z4494,Z973,Z973⟩,⟨(R Z2027 u104 104),Z5290,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2885 u40 40),Z6554,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3843,(R (R (R Z7532 u40 40) u88 88) u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨Z1187,(R (R Z4748 u72 72) u76 76),Z1187,Z1187⟩,⟨Z2341,Z5659,Z2341,Z2341⟩,⟨(R u127 Z3062 127),(R Z6758 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4044 u72 72),Z7719,(R u79 Z551 79)⟩,⟨Z1413,(R Z4901 u72 72),Z1413,Z1413⟩,⟨(R u113 Z2528 113),(R Z6011 u44 44),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3236 63),(R Z6887 u88 88),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4232,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5072,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),(R Z6220 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3418,(R (R (R Z7153 u40 40) u44 44) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3699,(R (R Z7370 u40 40) u104 104),(R u65 Z115 65)⟩,⟨Z989,Z4540,Z989,Z989⟩,⟨Z2135,Z5435,Z2135,Z2135⟩,⟨(R u49 Z2932 49),(R (R Z6631 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3876,(R (R Z7557 u44 44) u88 88),(R u79 Z346 79)⟩,⟨(R Z1257 u26 26),(R Z4773 u72 72),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u102 Z2376 102),Z5742,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3111,(R Z6795 u88 88),Z3111,Z3111⟩⟩,⟨⟨Z618,(R Z4078 u76 76),Z7763,Z618⟩,⟨Z1497,(R Z4926 u76 76),Z1497,Z1497⟩,⟨(R u49 Z2547 49),Z6094,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3258 127),(R Z6971 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z758,Z4325,Z758,Z758⟩,⟨(R Z1812 u100 100),Z5136,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2755,Z6314,Z2755,Z2755⟩,⟨Z3464,(R Z7191 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z158,Z3747,(R (R Z7437 u40 40) u104 104),Z158⟩,⟨(R u86 Z1058 86),Z4646,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u106 Z2179 106),Z5462,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z6651 u40 40) u104 104),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z421 1),Z3930,(R (R Z7616 u40 40) u104 104),(R u1 Z421 1)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z4827 u72 72),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5858,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3152 127),(R Z6834 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z669,Z4138,(R (R (R Z7798 u40 40) u44 44) u104 104),Z669⟩,⟨(R u90 Z1533 90),(R Z4987 u76 76),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2621 113),Z6136,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3291 127),Z7031,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4361,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1894 u38 38),Z5191,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u86 Z2794 86),Z6410,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3536,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3553,(R Z7238 u82 82),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4368,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1901 102),Z5216,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6430 u44 44),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3760,(R (R Z7454 u40 40) u104 104),(R (R Z188 u72 72) u76 76)⟩,⟨(R u86 Z1111 86),Z4684,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u106 Z2185 106),Z5496,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u90 Z2998 90),Z6672,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3973 u72 72) u76 76),(R (R (R Z7645 u40 40) u92 92) u104 104),(R u65 Z441 65)⟩,⟨Z1341,(R Z4836 u72 72),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5868,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3164 127),(R Z6843 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z684,Z4148,(R Z7808 u44 44),Z684⟩,⟨(R u90 Z1539 90),(R Z4999 u76 76),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2633 113),(R (R Z6144 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3296 127),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3614,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u65 Z27 65)⟩,⟨Z952,Z4464,Z952,Z952⟩,⟨(R (R u102 Z1974 102) u104 104),Z5256,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z6506 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3817,(R Z7512 u88 88),(R u65 Z227 65)⟩,⟨Z1151,Z4732,Z1151,Z1151⟩,⟨Z2240,Z5604,Z2240,Z2240⟩,⟨(R u63 Z3031 63),Z6740,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4008 u72 72),(R Z7683 u92 92),(R u90 Z502 90)⟩,⟨(R Z1390 u92 92),(R Z4882 u72 72),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2509 49),(R Z5984 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3203,Z6871,Z3203,Z3203⟩⟩,⟨⟨Z718,Z4202,Z7838,Z718⟩,⟨Z1617,(R Z5055 u76 76),Z1617,Z1617⟩,⟨Z2686,(R Z6198 u82 82),Z2686,Z2686⟩,⟨Z3375,Z7120,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,(R Z7316 u88 88),(R u65 Z63 65)⟩,⟨Z978,Z4504,Z978,Z978⟩,⟨Z2096,Z5303,Z2096,Z2096⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6574 u40 40) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z300,Z3854,(R (R Z7541 u44 44) u88 88),Z300⟩,⟨Z1192,(R Z4755 u72 72),Z1192,Z1192⟩,⟨Z2347,Z5704,Z2347,Z2347⟩,⟨Z3086,(R Z6763 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z567,(R Z4053 u76 76),(R (R Z7741 u40 40) u104 104),Z567⟩,⟨Z1465,(R Z4908 u76 76),Z1465,Z1465⟩,⟨(R u113 Z2533 113),(R Z6034 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3245 63),(R Z6907 u82 82),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4241,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5096,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2727 113),(R Z6232 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3436,Z7159,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R (R Z7380 u40 40) u104 104),(R u65 Z127 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4547,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u106 Z2167 106),Z5442,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u113 Z2947 113),(R (R (R Z6636 u40 40) u44 44) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z365,Z3882,(R Z7566 u88 88),Z365⟩,⟨(R u90 Z1265 90),(R Z4782 u72 72),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u102 Z2382 102),Z5748,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3121 u92 92),(R Z6802 u88 88),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4100 u76 76),(R (R (R Z7777 u40 40) u44 44) u104 104),(R u15 Z630 15)⟩,⟨Z1510,(R Z4936 u76 76),Z1510,Z1510⟩,⟨(R u113 Z2568 113),Z6107,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3264,Z7000,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z763 15),Z4340,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1821 36),Z5145,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6350 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3491,(R (R (R Z7203 u82 82) u88 88) u92 92),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3561,(R Z7251 u82 82),(R u1 Z9 1)⟩,⟨(R Z887 u22 22),Z4426,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u102 Z1956 102),Z5221,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2814 63),(R Z6458 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3764,(R (R (R Z7469 u40 40) u44 44) u104 104),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z4698,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2189,Z5501,Z2189,Z2189⟩,⟨(R u106 Z3005 106),Z6712,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3978 u72 72),(R (R Z7655 u44 44) u92 92),(R u65 Z450 65)⟩,⟨Z1350,(R Z4846 u72 72),Z1350,Z1350⟩,⟨(R (R Z2476 u40 40) u44 44),Z5872,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3177,Z6852,Z3177,Z3177⟩⟩,⟨⟨Z691,Z4168,(R (R Z7820 u40 40) u104 104),Z691⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5006 u76 76),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2647,Z6166,Z2647,Z2647⟩,⟨(R u127 Z3300 127),Z7072,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R (R Z7285 u44 44) u82 82),(R u65 Z34 65)⟩,⟨Z965,Z4470,Z965,Z965⟩,⟨Z1989,Z5263,Z1989,Z1989⟩,⟨Z2859,Z6540,Z2859,Z2859⟩⟩,⟨⟨Z244,Z3828,(R Z7521 u88 88),Z244⟩,⟨Z1167,(R (R Z4738 u72 72) u76 76),Z1167,Z1167⟩,⟨Z2274,Z5630,Z2274,Z2274⟩,⟨(R u127 Z3045 127),Z6746,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4030 u72 72),(R (R Z7705 u40 40) u104 104),(R u15 Z513 15)⟩,⟨Z1400,(R Z4893 u72 72),Z1400,Z1400⟩,⟨(R u49 Z2514 49),Z5996,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3225,(R Z6875 u44 44),Z3225,Z3225⟩⟩,⟨⟨Z722,Z4209,Z722,Z722⟩,⟨Z1631,Z5062,Z1631,Z1631⟩,⟨Z2695,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2695,Z2695⟩,⟨Z3392,(R (R Z7130 u40 40) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,Z7343,(R u65 Z70 65)⟩,⟨Z982,Z4522,Z982,Z982⟩,⟨(R Z2108 u42 42),Z5307,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2914 49),Z6600,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3863,(R (R (R (R Z7547 u40 40) u44 44) u88 88) u104 104),(R u15 Z315 15)⟩,⟨Z1202,(R Z4764 u72 72),Z1202,Z1202⟩,⟨Z2358,Z5728,Z2358,Z2358⟩,⟨(R Z3095 u44 44),Z6776,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z579,(R Z4062 u76 76),(R (R Z7750 u40 40) u104 104),Z579⟩,⟨Z1478,(R Z4917 u76 76),Z1478,Z1478⟩,⟨(R u113 Z2538 113),Z6062,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3250 127),(R (R Z6925 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4245,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5100,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2738 113),(R (R Z6266 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3454,(R (R Z7174 u82 82) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z139,Z3724,(R Z7400 u88 88),Z139⟩,⟨Z1037,Z4628,Z1037,Z1037⟩,⟨(R u106 Z2172 106),Z5452,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2961,(R (R Z6642 u40 40) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R Z377 u40 40),Z3886,(R (R Z7598 u40 40) u104 104),(R Z377 u40 40)⟩,⟨Z1280,(R Z4802 u72 72),Z1280,Z1280⟩,⟨(R u102 Z2388 102),Z5752,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3125 63),(R Z6813 u44 44),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4112 u76 76),(R (R Z7781 u40 40) u104 104),(R u79 Z647 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z4962 u76 76),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2573 113),Z6120,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3268 63),(R (R Z7018 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4352,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u36 Z1841 36) u40 40),Z5182,(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨(R u86 Z2783 86),(R Z6362 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3498,(R (R (R (R Z7208 u40 40) u82 82) u88 88) u104 104),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R (R Z7260 u44 44) u82 82),(R u65 Z19 65)⟩,⟨Z922,Z4440,Z922,Z922⟩,⟨(R u102 Z1960 102),Z5243,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2824 63),(R (R (R Z6468 u40 40) u92 92) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3773,(R (R Z7473 u40 40) u104 104),(R u1 Z200 1)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z4710,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R Z2214 u44 44),Z5505,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u90 Z3009 90),(R (R Z6724 u40 40) u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z460,(R Z3984 u72 72),(R Z7663 u92 92),Z460⟩,⟨Z1361,(R Z4853 u72 72),Z1361,Z1361⟩,⟨Z2492,(R Z5962 u82 82),Z2492,Z2492⟩,⟨Z3194,Z6859,Z3194,Z3194⟩⟩,⟨⟨Z695,Z4176,(R (R (R Z7824 u40 40) u44 44) u104 104),Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5011 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2665,(R (R Z6180 u82 82) u88 88),Z2665,Z2665⟩,⟨Z3320,(R Z7084 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R Z7293 u88 88),(R u1 Z39 1)⟩,⟨Z970,Z4484,Z970,Z970⟩,⟨(R Z2002 u40 40),Z5267,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2882 u40 40),(R (R Z6544 u40 40) u104 104),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3832,(R Z7527 u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),(R (R Z4745 u72 72) u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2300,Z5650,Z2300,Z2300⟩,⟨(R u127 Z3056 127),(R Z6754 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4038 u72 72),(R (R Z7715 u40 40) u104 104),(R u15 Z524 15)⟩,⟨Z1404,(R Z4898 u72 72),Z1404,Z1404⟩,⟨(R u113 Z2525 113),(R (R Z6003 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3229,Z6880,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z731 15),Z4222,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5069,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R Z2699 u100 100),(R Z6212 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3399,Z7139,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,Z7351,(R u1 Z91 1)⟩,⟨Z986,Z4534,Z986,Z986⟩,⟨(R u106 Z2115 106),Z5311,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2926 49),Z6624,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3873,(R (R (R Z7551 u40 40) u88 88) u104 104),(R u79 Z341 79)⟩,⟨(R Z1208 u22 22),(R Z4769 u72 72),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R (R Z2373 u38 38) u42 42),Z5739,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3105,(R (R Z6786 u40 40) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R Z589 u44 44),(R Z4074 u76 76),Z7758,(R Z589 u44 44)⟩,⟨Z1494,(R Z4922 u76 76),Z1494,Z1494⟩,⟨(R u49 Z2544 49),(R (R Z6074 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3254 127),(R (R Z6954 u44 44) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4320,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1772 36),Z5127,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2745 113),Z6292,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3460,(R Z7185 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z152,Z3742,(R (R Z7416 u40 40) u104 104),Z152⟩,⟨(R u86 Z1052 86),Z4638,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u106 Z2176 106),Z5459,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2986 u42 42),(R (R Z6647 u40 40) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z411 1),Z3914,(R (R (R Z7613 u40 40) u44 44) u104 104),(R u1 Z411 1)⟩,⟨(R u90 Z1324 90),(R Z4810 u72 72),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u102 Z2394 102),Z5834,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3136 63),(R (R Z6824 u44 44) u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4124,Z7792,(R u79 Z658 79)⟩,⟨Z1530,(R Z4979 u76 76),Z1530,Z1530⟩,⟨(R u49 Z2597 49),Z6130,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3272 63),Z7025,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4358,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1886,Z5187,Z1886,Z1886⟩,⟨(R u102 Z2791 102),(R Z6378 u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3517,(R (R Z7212 u82 82) u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R (R (R (R Z7273 u40 40) u44 44) u82 82) u104 104),(R u65 Z23 65)⟩,⟨Z948,Z4454,Z948,Z948⟩,⟨(R u102 Z1970 102),Z5247,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2840 127),(R Z6488 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3811,(R (R Z7501 u88 88) u92 92),(R u1 Z213 1)⟩,⟨Z1135,Z4720,Z1135,Z1135⟩,⟨Z2230,Z5587,Z2230,Z2230⟩,⟨(R u63 Z3019 63),Z6729,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4000 u72 72),(R (R (R Z7670 u40 40) u92 92) u104 104),(R (R Z484 u26 26) u42 42)⟩,⟨Z1381,(R Z4857 u72 72),Z1381,Z1381⟩,⟨(R Z2502 u104 104),(R Z5976 u88 88),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3198,(R (R Z6865 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z708,Z4186,(R (R Z7828 u40 40) u104 104),Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5051 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2678,(R (R Z6188 u82 82) u92 92),Z2678,Z2678⟩,⟨Z3325,(R Z7093 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R (R Z7308 u88 88) u92 92),(R u1 Z43 1)⟩,⟨Z974,Z4496,Z974,Z974⟩,⟨(R Z2028 u104 104),Z5299,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2886,Z6562,Z2886,Z2886⟩⟩,⟨⟨(R u102 Z282 102),Z3845,(R (R Z7534 u44 44) u88 88),(R u102 Z282 102)⟩,⟨Z1188,(R (R Z4749 u72 72) u76 76),Z1188,Z1188⟩,⟨Z2342,Z5660,Z2342,Z2342⟩,⟨(R u127 Z3063 127),(R (R Z6759 u44 44) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4046 u72 72),Z7727,(R u79 Z555 79)⟩,⟨Z1414,(R Z4902 u72 72),Z1414,Z1414⟩,⟨(R u113 Z2529 113),Z6022,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3237 63),Z6891,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4234,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5089,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2712 49),(R Z6222 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3420,(R (R Z7154 u40 40) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3701,Z7375,(R u65 Z116 65)⟩,⟨Z990,Z4542,Z990,Z990⟩,⟨(R u106 Z2163 106),Z5437,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2935,(R (R Z6632 u40 40) u104 104),Z2935,Z2935⟩⟩,⟨⟨(R Z349 u72 72),Z3878,(R (R Z7559 u44 44) u88 88),(R Z349 u72 72)⟩,⟨(R Z1259 u26 26),(R Z4776 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2378,Z5743,Z2378,Z2378⟩,⟨Z3114,(R Z6796 u88 88),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z619 15),(R Z4079 u76 76),Z7764,(R u15 Z619 15)⟩,⟨Z1499,(R Z4929 u76 76),Z1499,Z1499⟩,⟨(R u49 Z2548 49),Z6096,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3259 127),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4326,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1813 u100 100),Z5140,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2764,(R (R Z6322 u40 40) u104 104),Z2764,Z2764⟩,⟨Z3465,(R Z7194 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3749,(R (R Z7446 u40 40) u104 104),(R u36 Z159 36)⟩,⟨(R u86 Z1059 86),Z4648,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u106 Z2180 106),Z5463,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z6652 u40 40) u104 104),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z424 1),Z3931,(R (R Z7617 u40 40) u104 104),(R u1 Z424 1)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z4830 u72 72),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5860,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3153 127),Z6836,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z671,Z4140,(R (R Z7799 u40 40) u104 104),Z671⟩,⟨(R u86 Z1534 86),(R Z4988 u76 76),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2622 113),Z6140,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3292 127),Z7032,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4362,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1896 u38 38),Z5192,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6412,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3545,(R (R Z7227 u82 82) u92 92),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3555,(R (R (R Z7241 u40 40) u82 82) u104 104),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4422,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1905 102),Z5218,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2806,Z6448,Z2806,Z2806⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3761,(R (R Z7461 u40 40) u104 104),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u86 Z1112 86),Z4692,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u106 Z2186 106),Z5497,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z6679 u44 44),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3974 u72 72) u76 76),(R (R Z7647 u44 44) u92 92),(R u65 Z446 65)⟩,⟨Z1343,(R Z4837 u72 72),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5869,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3165 127),Z6847,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z688,Z4158,Z7814,Z688⟩,⟨(R u86 Z1540 86),(R Z5000 u76 76),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2634 113),Z6148,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3297 127),(R Z7049 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,(R Z7279 u82 82),(R u65 Z28 65)⟩,⟨Z960,Z4466,Z960,Z960⟩,⟨(R u102 Z1975 102),Z5257,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2850 127),Z6512,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R (R (R Z7515 u40 40) u88 88) u104 104),(R u65 Z232 65)⟩,⟨Z1153,(R (R Z4733 u72 72) u76 76),Z1153,Z1153⟩,⟨Z2241,Z5605,Z2241,Z2241⟩,⟨(R u63 Z3035 63),(R (R Z6741 u40 40) u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z4018 u72 72),(R (R Z7690 u40 40) u104 104),(R u106 (R u90 Z504 90) 106)⟩,⟨(R Z1392 u92 92),(R Z4890 u72 72),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2510 49),Z5990,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3210,Z6872,Z3210,Z3210⟩⟩,⟨⟨Z719,Z4204,(R Z7844 u44 44),Z719⟩,⟨Z1628,Z5058,Z1628,Z1628⟩,⟨Z2688,(R Z6200 u82 82),Z2688,Z2688⟩,⟨Z3376,Z7122,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R (R Z7325 u40 40) u104 104),(R u65 Z65 65)⟩,⟨Z979,Z4508,Z979,Z979⟩,⟨(R Z2104 u42 42),Z5304,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6575 u40 40) u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z305 15),Z3858,(R Z7542 u88 88),(R u15 Z305 15)⟩,⟨Z1199,(R Z4756 u72 72),Z1199,Z1199⟩,⟨Z2348,Z5706,Z2348,Z2348⟩,⟨(R Z3092 u44 44),(R Z6767 u92 92),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z568,(R Z4055 u76 76),(R Z7743 u44 44),Z568⟩,⟨Z1469,(R Z4909 u76 76),Z1469,Z1469⟩,⟨(R u113 Z2534 113),(R Z6036 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3247 63),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4242,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5097,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2731 113),(R Z6240 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3437,Z7161,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R (R Z7381 u40 40) u104 104),(R u65 Z128 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4548,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u106 Z2168 106),Z5443,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2953 113),(R (R Z6638 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z367,Z3883,(R (R Z7581 u40 40) u104 104),Z367⟩,⟨(R u90 Z1267 90),(R Z4783 u72 72),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5749,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R Z3122 u92 92),(R Z6803 u88 88),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4104 u76 76),(R (R Z7778 u40 40) u104 104),(R u15 Z632 15)⟩,⟨Z1516,(R Z4953 u76 76),Z1516,Z1516⟩,⟨(R u113 Z2569 113),Z6108,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3265 63),(R (R Z7002 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4346,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1822 36),Z5146,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6354 u88 88) u92 92),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3493,(R (R Z7204 u82 82) u88 88),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R (R Z7252 u44 44) u82 82),(R u1 Z12 1)⟩,⟨(R Z888 u26 26),Z4427,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1957 102),Z5236,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2815 63),(R Z6460 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3765,(R (R Z7470 u40 40) u104 104),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z4704,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2203,Z5502,Z2203,Z2203⟩,⟨(R u90 Z3006 90),Z6713,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3980 u72 72),(R Z7656 u92 92),(R u65 Z452 65)⟩,⟨Z1355,(R Z4847 u72 72),Z1355,Z1355⟩,⟨(R Z2477 u44 44),Z5954,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3183,(R (R Z6856 u40 40) u104 104),Z3183,Z3183⟩⟩,⟨⟨Z692,Z4170,(R (R Z7821 u40 40) u104 104),Z692⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5008 u76 76),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2658,Z6168,Z2658,Z2658⟩,⟨Z3316,(R (R Z7075 u40 40) u104 104),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R Z7287 u82 82),(R u1 Z36 1)⟩,⟨Z966,Z4471,Z966,Z966⟩,⟨Z1990,Z5264,Z1990,Z1990⟩,⟨Z2872,(R (R Z6541 u40 40) u104 104),Z2872,Z2872⟩⟩,⟨⟨Z247,Z3829,(R Z7522 u88 88),Z247⟩,⟨Z1168,(R (R Z4739 u72 72) u76 76),Z1168,Z1168⟩,⟨(R u106 Z2280 106),Z5639,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u127 Z3049 127),(R Z6748 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4032 u72 72),Z7708,(R u15 Z517 15)⟩,⟨Z1401,(R Z4894 u72 72),Z1401,Z1401⟩,⟨(R u49 Z2515 49),Z5998,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3226,(R Z6876 u44 44),Z3226,Z3226⟩⟩,⟨⟨Z723,Z4210,Z723,Z723⟩,⟨(R (R Z1653 u88 88) u92 92),Z5065,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R Z2696 u100 100),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3394,Z7131,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3680,Z7345,(R Z87 u82 82)⟩,⟨Z983,Z4524,Z983,Z983⟩,⟨(R u106 Z2110 106),Z5308,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2917 49),(R (R Z6602 u40 40) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3864,(R (R (R Z7548 u40 40) u88 88) u104 104),(R u15 Z318 15)⟩,⟨(R Z1203 u22 22),(R Z4765 u72 72),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2364,Z5729,Z2364,Z2364⟩,⟨(R Z3096 u44 44),Z6777,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z586,(R Z4063 u76 76),(R (R Z7751 u40 40) u104 104),Z586⟩,⟨Z1479,(R Z4918 u76 76),Z1479,Z1479⟩,⟨(R u113 Z2540 113),Z6064,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3251 127),(R Z6941 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4247,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,Z5101,Z1765,Z1765⟩,⟨(R u113 Z2739 113),(R (R Z6267 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3455,(R (R Z7176 u82 82) u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3733,(R Z7401 u88 88),Z141⟩,⟨(R Z1046 u22 22),Z4630,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2173 106),Z5453,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2965,(R (R Z6643 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z378 u40 40),(R Z3898 u76 76),(R Z7600 u44 44),(R Z378 u40 40)⟩,⟨Z1287,(R Z4807 u72 72),Z1287,Z1287⟩,⟨(R u102 Z2389 102),Z5824,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3126 63),(R Z6818 u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4116 u76 76),(R Z7788 u44 44),(R u79 Z648 79)⟩,⟨(R u90 Z1527 90),(R Z4963 u76 76),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2593 u82 82),(R Z6122 u92 92),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3269 63),(R (R Z7019 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4354,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z5184,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u102 Z2787 102),(R Z6364 u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3500,(R (R Z7209 u82 82) u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u65 Z20 65)⟩,⟨Z939,Z4448,Z939,Z939⟩,⟨(R u102 Z1967 102),Z5244,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2826 63),(R Z6472 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3774,(R Z7490 u88 88),(R u1 Z201 1)⟩,⟨Z1129,Z4712,Z1129,Z1129⟩,⟨Z2217,Z5506,Z2217,Z2217⟩,⟨(R u106 (R u90 Z3010 90) 106),Z6725,(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨Z470,(R Z3990 u72 72),(R (R (R Z7667 u40 40) u92 92) u104 104),Z470⟩,⟨Z1364,(R Z4854 u72 72),Z1364,Z1364⟩,⟨Z2493,Z5970,Z2493,Z2493⟩,⟨Z3195,Z6861,Z3195,Z3195⟩⟩,⟨⟨Z697,Z4178,(R (R (R Z7825 u40 40) u44 44) u104 104),Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5034 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u36 Z2666 36),(R Z6182 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3321,(R (R (R Z7088 u40 40) u88 88) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,Z7296,(R u1 Z40 1)⟩,⟨Z971,Z4490,Z971,Z971⟩,⟨(R Z2024 u104 104),Z5288,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2883 u40 40),Z6546,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3837,(R Z7528 u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),(R (R Z4746 u72 72) u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2318,Z5655,Z2318,Z2318⟩,⟨(R u127 Z3057 127),(R Z6756 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4040 u72 72),(R (R Z7716 u40 40) u104 104),(R u15 Z531 15)⟩,⟨Z1411,(R Z4899 u72 72),Z1411,Z1411⟩,⟨(R u113 Z2526 113),(R (R Z6004 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3233 63),Z6883,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4224,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1659,Z5070,Z1659,Z1659⟩,⟨Z2700,(R (R Z6214 u44 44) u82 82),Z2700,Z2700⟩,⟨Z3412,(R (R Z7145 u40 40) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3688,(R (R Z7355 u40 40) u104 104),(R u1 Z92 1)⟩,⟨Z987,Z4536,Z987,Z987⟩,⟨(R u106 Z2116 106),Z5312,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u49 Z2927 49),Z6628,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3874,(R (R Z7552 u44 44) u88 88),(R u79 Z343 79)⟩,⟨Z1235,(R Z4771 u72 72),Z1235,Z1235⟩,⟨(R (R Z2374 u38 38) u42 42),Z5740,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3108,(R Z6793 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R Z590 u44 44),(R Z4076 u76 76),(R Z7760 u44 44),(R Z590 u44 44)⟩,⟨Z1495,(R Z4924 u76 76),Z1495,Z1495⟩,⟨(R u49 Z2545 49),(R (R Z6075 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3255 127),(R Z6955 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4322,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1791,Z5134,Z1791,Z1791⟩,⟨Z2750,Z6310,Z2750,Z2750⟩,⟨Z3462,(R Z7186 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3745,(R (R (R Z7427 u40 40) u92 92) u104 104),(R u36 Z154 36)⟩,⟨(R u86 Z1053 86),Z4640,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u106 Z2177 106),Z5460,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2987 u26 26),(R (R Z6648 u40 40) u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),Z3915,(R (R Z7614 u40 40) u104 104),(R u1 Z414 1)⟩,⟨(R u90 Z1333 90),(R Z4811 u72 72),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2401,Z5856,Z2401,Z2401⟩,⟨(R u63 Z3140 63),(R Z6826 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4130,Z7795,(R u79 Z659 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z4980 u76 76),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2598 49),Z6132,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3273 63),(R Z7027 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z4359,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R Z1892 u38 38),Z5188,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u86 Z2792 86),(R Z6390 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3521,(R (R Z7213 u82 82) u88 88),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R (R (R Z7274 u40 40) u82 82) u104 104),(R u65 Z24 65)⟩,⟨Z949,Z4456,Z949,Z949⟩,⟨(R (R u102 Z1971 102) u104 104),Z5253,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2841 127),(R Z6490 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R (R (R (R Z7505 u40 40) u88 88) u92 92) u104 104),(R u65 Z221 65)⟩,⟨Z1136,Z4724,Z1136,Z1136⟩,⟨Z2236,Z5596,Z2236,Z2236⟩,⟨(R u63 Z3023 63),Z6730,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4002 u72 72),(R (R (R Z7671 u40 40) u92 92) u104 104),(R (R Z485 u26 26) u42 42)⟩,⟨Z1382,(R Z4858 u72 72),Z1382,Z1382⟩,⟨Z2503,Z5978,Z2503,Z2503⟩,⟨Z3199,(R (R Z6866 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨Z709,Z4188,(R (R Z7829 u40 40) u104 104),Z709⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5052 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2680,(R Z6190 u82 82),Z2680,Z2680⟩,⟨Z3326,Z7103,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R Z7309 u88 88),(R u1 Z44 1)⟩,⟨Z975,Z4498,Z975,Z975⟩,⟨Z2029,Z5300,Z2029,Z2029⟩,⟨Z2896,Z6564,Z2896,Z2896⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3847,(R Z7535 u88 88),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1189,(R (R Z4750 u72 72) u76 76),Z1189,Z1189⟩,⟨Z2343,Z5661,Z2343,Z2343⟩,⟨Z3071,(R Z6760 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z556 79),(R Z4048 u72 72),(R (R Z7734 u40 40) u104 104),(R u79 Z556 79)⟩,⟨Z1447,(R Z4903 u72 72),Z1447,Z1447⟩,⟨(R u113 Z2530 113),Z6024,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3238 63),(R (R Z6894 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4237,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5090,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2717 49),(R Z6226 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3432,(R (R Z7155 u40 40) u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3703,(R (R Z7377 u40 40) u104 104),(R u65 Z117 65)⟩,⟨Z1006,Z4544,Z1006,Z1006⟩,⟨(R u106 Z2164 106),Z5439,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u113 Z2940 113),(R (R (R Z6633 u40 40) u44 44) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z354,Z3879,(R (R Z7560 u44 44) u88 88),Z354⟩,⟨(R Z1260 u26 26),(R Z4778 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5744,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3118,(R Z6797 u88 88),Z3118,Z3118⟩⟩,⟨⟨(R u15 Z620 15),(R Z4080 u76 76),Z7768,(R u15 Z620 15)⟩,⟨Z1500,(R Z4933 u76 76),Z1500,Z1500⟩,⟨(R u49 Z2549 49),Z6100,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3260 127),Z6989,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4327,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1814 u100 100),Z5142,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2774 u38 38),(R (R Z6323 u40 40) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3467,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3756,Z7447,(R u36 Z160 36)⟩,⟨Z1063,Z4676,Z1063,Z1063⟩,⟨(R u106 Z2182 106),Z5484,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6666,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z426 1),Z3950,(R (R (R Z7636 u40 40) u92 92) u104 104),(R u1 Z426 1)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z4832 u72 72),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5863,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3154 127),Z6839,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z677,Z4142,(R (R Z7800 u40 40) u104 104),Z677⟩,⟨(R u86 Z1535 86),(R Z4989 u76 76),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2623 113),(R (R Z6141 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3293 127),Z7036,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4363,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,Z5209,Z1897,Z1897⟩,⟨(R u102 Z2796 102),(R (R Z6422 u40 40) u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3546,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3559,(R Z7244 u82 82),(R u1 Z6 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z4424,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1923,Z5219,Z1923,Z1923⟩,⟨(R u63 Z2808 63),(R Z6454 u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3762,Z7464,(R (R Z190 u72 72) u100 100)⟩,⟨(R u86 Z1122 86),Z4694,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u106 Z2187 106),Z5498,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z3003 106),(R Z6686 u44 44),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3975 u72 72) u76 76),(R Z7649 u92 92),(R u65 Z447 65)⟩,⟨Z1344,(R Z4838 u72 72),Z1344,Z1344⟩,⟨Z2454,Z5870,Z2454,Z2454⟩,⟨(R u127 Z3166 127),(R (R Z6849 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z689,Z4160,(R (R (R Z7818 u40 40) u44 44) u104 104),Z689⟩,⟨(R u86 Z1541 86),(R Z5001 u76 76),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2635 113),Z6162,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3298 127),(R Z7051 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,(R Z7281 u82 82),(R u65 Z30 65)⟩,⟨Z961,Z4468,Z961,Z961⟩,⟨(R (R u102 Z1976 102) u104 104),Z5260,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2852 127),Z6536,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3826,(R Z7518 u88 88),(R u65 Z237 65)⟩,⟨Z1154,(R (R Z4734 u72 72) u76 76),Z1154,Z1154⟩,⟨(R u106 Z2269 106),Z5606,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u63 Z3036 63),Z6742,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R Z4020 u72 72),Z7693,(R u106 (R u90 Z505 90) 106)⟩,⟨Z1393,(R Z4891 u72 72),Z1393,Z1393⟩,⟨(R u49 Z2511 49),Z5992,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3216,Z6873,Z3216,Z3216⟩⟩,⟨⟨Z720,Z4206,Z7851,Z720⟩,⟨Z1629,Z5060,Z1629,Z1629⟩,⟨Z2691,(R Z6202 u82 82),Z2691,Z2691⟩,⟨Z3378,(R Z7123 u44 44),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,(R (R (R Z7336 u40 40) u92 92) u104 104),(R u65 Z66 65)⟩,⟨Z980,Z4510,Z980,Z980⟩,⟨(R Z2105 u42 42),Z5305,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z6576 u40 40) u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z308 15),Z3860,(R Z7545 u88 88),(R u15 Z308 15)⟩,⟨Z1200,(R Z4757 u72 72),Z1200,Z1200⟩,⟨Z2351,Z5707,Z2351,Z2351⟩,⟨Z3093,Z6768,Z3093,Z3093⟩⟩,⟨⟨Z573,(R Z4056 u76 76),(R (R Z7748 u40 40) u104 104),Z573⟩,⟨Z1470,(R Z4910 u76 76),Z1470,Z1470⟩,⟨(R u113 Z2535 113),Z6042,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3248 127),(R Z6911 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4243,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1712,Z5098,Z1712,Z1712⟩,⟨(R u113 Z2732 113),Z6256,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3451,(R Z7163 u44 44),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3721,(R (R Z7382 u40 40) u104 104),(R u65 Z129 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4550,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2170 106),Z5450,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2956 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z374,Z3884,(R (R Z7590 u40 40) u104 104),Z374⟩,⟨(R u90 Z1268 90),(R Z4800 u72 72),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u106 Z2386 106),Z5750,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3123 u92 92),(R Z6804 u88 88),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4108 u76 76),(R (R Z7779 u40 40) u104 104),(R u15 Z633 15)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z4954 u76 76),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2570 113),Z6112,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3266 63),(R (R Z7016 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4348,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z1828 36),Z5147,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6358 u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3495,(R (R Z7205 u82 82) u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R Z7253 u82 82),(R u1 Z15 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4428,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u102 Z1958 102),Z5239,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2821 63),(R (R (R Z6466 u40 40) u92 92) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z194,Z3769,(R (R Z7471 u40 40) u104 104),Z194⟩,⟨(R (R u86 Z1126 86) u88 88),Z4706,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2204,Z5503,Z2204,Z2204⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z6714 u82 82),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨Z455,(R Z3982 u72 72),(R (R (R Z7660 u40 40) u92 92) u104 104),Z455⟩,⟨Z1356,(R Z4848 u72 72),Z1356,Z1356⟩,⟨(R Z2478 u40 40),Z5958,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3186,Z6857,Z3186,Z3186⟩⟩,⟨⟨Z693,Z4172,(R (R Z7822 u40 40) u104 104),Z693⟩,⟨(R u86 Z1546 86),(R Z5009 u76 76),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u36 Z2661 36),(R Z6174 u82 82),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3317,(R Z7077 u44 44),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R Z7288 u82 82),(R u1 Z37 1)⟩,⟨Z967,Z4472,Z967,Z967⟩,⟨(R Z1998 u40 40),Z5265,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2880 u40 40),(R (R Z6542 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z249,Z3830,(R (R (R Z7524 u40 40) u88 88) u104 104),Z249⟩,⟨(R Z1176 u88 88),(R (R Z4740 u72 72) u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5647,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u127 Z3050 127),(R (R Z6750 u82 82) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4034 u72 72),(R (R (R Z7713 u40 40) u44 44) u104 104),(R u15 Z518 15)⟩,⟨Z1402,(R Z4896 u72 72),Z1402,Z1402⟩,⟨(R u49 Z2518 49),Z6000,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3227,Z6878,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z727 15),Z4211,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5067,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R Z2697 u100 100),(R (R (R Z6208 u40 40) u82 82) u104 104),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3395,Z7133,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3683,(R (R Z7346 u40 40) u104 104),Z88⟩,⟨Z984,Z4530,Z984,Z984⟩,⟨(R u106 Z2112 106),Z5309,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u49 Z2920 49),(R (R Z6603 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3866,(R (R (R Z7549 u40 40) u88 88) u104 104),(R u15 Z320 15)⟩,⟨(R Z1204 u22 22),(R Z4766 u72 72),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R (R Z2369 u38 38) u42 42),Z5730,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R Z3097 u44 44),Z6778,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4064 u76 76),(R (R Z7752 u40 40) u104 104),(R Z587 u44 44)⟩,⟨Z1490,(R Z4919 u76 76),Z1490,Z1490⟩,⟨(R u49 Z2542 49),Z6070,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3252 127),(R Z6948 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4250,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1770 36),Z5116,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2743 113),Z6272,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3456,(R Z7177 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z146,Z3735,(R (R (R Z7404 u40 40) u88 88) u104 104),Z146⟩,⟨(R Z1048 u22 22),Z4634,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2174 106),Z5456,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2966,(R (R Z6644 u40 40) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R Z379 u40 40),Z3902,(R (R Z7605 u40 40) u104 104),(R Z379 u40 40)⟩,⟨(R u90 Z1320 90),(R Z4808 u72 72),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z5828,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3127 63),(R Z6819 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4120 u76 76),(R Z7789 u44 44),(R u79 Z656 79)⟩,⟨(R u86 Z1528 86),(R Z4964 u76 76),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2594,(R Z6124 u92 92),Z2594,Z2594⟩,⟨(R u63 Z3270 63),(R (R Z7020 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4356,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z5185,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u86 Z2788 86),(R (R (R Z6374 u40 40) u88 88) u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3501,(R (R (R Z7210 u44 44) u82 82) u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R Z7268 u82 82),(R u65 Z21 65)⟩,⟨Z940,Z4450,Z940,Z940⟩,⟨(R u102 Z1968 102),Z5245,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2834 127),(R (R Z6474 u44 44) u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3794,(R (R (R Z7494 u40 40) u88 88) u104 104),(R u1 Z206 1)⟩,⟨Z1130,Z4716,Z1130,Z1130⟩,⟨Z2223,Z5507,Z2223,Z2223⟩,⟨(R u106 (R u90 Z3011 90) 106),(R Z6726 u44 44),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z3992 u72 72),(R (R (R (R Z7668 u40 40) u44 44) u92 92) u104 104),(R (R Z482 u26 26) u42 42)⟩,⟨Z1366,(R Z4855 u72 72),Z1366,Z1366⟩,⟨Z2499,Z5972,Z2499,Z2499⟩,⟨Z3196,Z6862,Z3196,Z3196⟩⟩,⟨⟨Z702,Z4180,(R (R (R Z7826 u40 40) u44 44) u104 104),Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5047 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u36 Z2667 36),(R Z6184 u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3323,(R (R Z7090 u44 44) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,Z7305,(R u1 Z41 1)⟩,⟨Z972,Z4492,Z972,Z972⟩,⟨(R Z2025 u104 104),Z5289,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2884 u40 40),(R Z6550 u44 44),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3842,(R Z7530 u88 88),(R (R Z272 u22 22) u38 38)⟩,⟨Z1181,(R (R Z4747 u72 72) u76 76),Z1181,Z1181⟩,⟨Z2319,Z5658,Z2319,Z2319⟩,⟨(R u127 Z3061 127),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4042 u72 72),(R (R Z7717 u40 40) u104 104),(R u79 Z550 79)⟩,⟨Z1412,(R Z4900 u72 72),Z1412,Z1412⟩,⟨(R u113 Z2527 113),(R Z6010 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3234 63),(R Z6884 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4230,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5071,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6218 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3417,(R (R Z7152 u40 40) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3697,Z7360,(R u1 Z104 1)⟩,⟨Z988,Z4538,Z988,Z988⟩,⟨Z2121,Z5432,Z2121,Z2121⟩,⟨(R u49 Z2930 49),(R (R Z6630 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3875,(R Z7555 u88 88),(R u79 Z344 79)⟩,⟨Z1247,(R Z4772 u72 72),Z1247,Z1247⟩,⟨(R u106 Z2375 106),Z5741,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3109,(R (R Z6794 u88 88) u92 92),Z3109,Z3109⟩⟩,⟨⟨(R Z591 u44 44),(R Z4077 u76 76),(R Z7761 u44 44),(R Z591 u44 44)⟩,⟨Z1496,(R Z4925 u76 76),Z1496,Z1496⟩,⟨(R u49 Z2546 49),(R (R Z6076 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3257 127),(R (R Z6964 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4324,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1809,Z5135,Z1809,Z1809⟩,⟨Z2753,Z6312,Z2753,Z2753⟩,⟨Z3463,(R (R Z7188 u82 82) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3746,(R (R Z7429 u44 44) u92 92),(R u36 Z156 36)⟩,⟨(R u86 Z1057 86),Z4644,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2178 106),Z5461,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z6650 u40 40) u104 104),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z415 1),Z3922,(R (R Z7615 u40 40) u104 104),(R u1 Z415 1)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z4812 u72 72),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5857,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3151 127),(R (R Z6832 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4132,(R (R Z7797 u40 40) u104 104),(R u79 Z660 79)⟩,⟨(R u90 Z1532 90),(R Z4983 u76 76),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2610 49),Z6134,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3274 63),(R Z7030 u44 44),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z811,Z4360,Z811,Z811⟩,⟨(R Z1893 u38 38),Z5189,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2793 102),(R Z6398 u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3524,(R (R Z7214 u82 82) u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3602,(R (R (R Z7275 u40 40) u82 82) u104 104),(R u65 Z25 65)⟩,⟨Z950,Z4458,Z950,Z950⟩,⟨(R (R u102 Z1972 102) u104 104),Z5254,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2846 127),(R Z6492 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3814,(R (R (R Z7507 u44 44) u88 88) u92 92),(R u65 Z225 65)⟩,⟨Z1142,Z4726,Z1142,Z1142⟩,⟨Z2237,Z5600,Z2237,Z2237⟩,⟨(R u63 Z3024 63),(R Z6731 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4004 u72 72),(R (R (R Z7672 u40 40) u92 92) u104 104),(R u90 Z491 90)⟩,⟨(R Z1388 u92 92),(R Z4879 u72 72),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2504 u104 104),Z5980,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3200,(R (R Z6867 u40 40) u104 104),Z3200,Z3200⟩⟩,⟨⟨Z711,Z4194,(R (R Z7831 u40 40) u104 104),Z711⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5053 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2682,(R Z6194 u82 82),Z2682,Z2682⟩,⟨Z3357,(R (R (R Z7111 u40 40) u92 92) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,(R (R (R Z7313 u40 40) u88 88) u104 104),(R u1 Z45 1)⟩,⟨Z976,Z4500,Z976,Z976⟩,⟨Z2083,Z5301,Z2083,Z2083⟩,⟨(R Z2907 u88 88),Z6566,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3848,(R Z7536 u88 88),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1190,(R Z4751 u72 72),Z1190,Z1190⟩,⟨Z2344,Z5662,Z2344,Z2344⟩,⟨Z3075,(R Z6761 u82 82),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z557 79),(R Z4050 u76 76),Z7735,(R u79 Z557 79)⟩,⟨Z1452,(R Z4904 u76 76),Z1452,Z1452⟩,⟨(R u113 Z2531 113),Z6026,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3241 63),Z6899,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4238,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5091,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2718 49),(R Z6228 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3433,(R (R Z7156 u40 40) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3704,(R (R (R Z7378 u40 40) u44 44) u104 104),(R u65 Z118 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4545,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2165 106),Z5440,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u113 Z2943 113),(R (R (R Z6634 u40 40) u44 44) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z356,Z3880,(R Z7562 u88 88),Z356⟩,⟨(R u90 Z1262 90),(R Z4780 u72 72),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u106 Z2380 106),Z5746,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3119 u92 92),(R (R (R Z6799 u40 40) u88 88) u104 104),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4092 u76 76),(R (R Z7769 u40 40) u104 104),(R u15 Z621 15)⟩,⟨Z1503,(R Z4934 u76 76),Z1503,Z1503⟩,⟨(R u49 Z2550 49),(R Z6102 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3261 127),(R (R Z6994 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4328,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1815 u100 100),Z5143,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2775 u22 22),Z6328,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3488,(R Z7198 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3758,Z7449,(R u36 Z161 36)⟩,⟨Z1075,Z4678,Z1075,Z1075⟩,⟨(R u106 Z2183 106),Z5486,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u106 Z2994 106),Z6668,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z437 65),Z3954,(R (R Z7638 u44 44) u92 92),(R u65 Z437 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z4834 u72 72),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5864,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3162 127),(R (R Z6841 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z678,Z4144,(R (R Z7801 u40 40) u104 104),Z678⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z4990 u76 76),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2624 113),(R (R Z6142 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3294 127),(R Z7042 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4364,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1899 102),Z5210,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u86 Z2797 86),Z6426,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3547,(R (R (R Z7233 u44 44) u82 82) u92 92),Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31214 ok31214)
