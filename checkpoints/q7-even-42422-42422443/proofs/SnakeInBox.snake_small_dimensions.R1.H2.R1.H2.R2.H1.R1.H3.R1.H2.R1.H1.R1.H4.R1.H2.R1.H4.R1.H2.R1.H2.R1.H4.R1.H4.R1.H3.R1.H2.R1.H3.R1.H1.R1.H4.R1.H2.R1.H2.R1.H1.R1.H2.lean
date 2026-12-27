import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s30755 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375413) (lf 91266713174036) (lf 90117)) (node (lf 10773132748219717271556) (lf 1080981571400237142) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1035945575865442498) (lf 7084387493895012302902) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911047) (lf 1044957720505810986) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 3252619) (lf 882806686598234148) (lf 11476770955)) (node (lf 131403384938639) (lf 8855301925681393827856) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793849541) (lf 1080976068271931468) (lf 121509793849541) (lf 121509793849541)) (node (lf 1990867) (lf 122608700719172) (lf 1990867) (lf 1990867))) (node (node (lf 14161436819) (lf 837759151358033948) (lf 8560235097389424853030) (lf 14161436819)) (node (lf 135802102669479) (lf 837755299040804892) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995510293) (lf 909832137216704520) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599027) (lf 972852292208590856) (lf 16980599027) (lf 16980599027))) (node (node (lf 85835946946058649289785356) (lf 918834390481076278) (lf 8560172059089269456956) (lf 85835946946058649289785356)) (node (lf 68723570810909) (lf 1116998268757737512) (lf 68723570810909) (lf 68723570810909)) (node (lf 51132995575837) (lf 127556167467028) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249050865) (lf 747674506507878412) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597579) (lf 3326269) (lf 972878680487821332) (lf 1597579)) (node (lf 819750800901554310) (lf 6641530507245635469328) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 860229) (lf 963870382258569270) (lf 860229) (lf 860229)) (node (lf 131957033582820) (lf 1044940128856637490) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9731940491) (lf 3359103) (lf 107759387836452) (lf 9731940491)) (node (lf 63225878470707) (lf 9298086833846011674640) (lf 63225878470707) (lf 63225878470707)) (node (lf 1071978770998051014) (lf 1117010363385823316) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 138555110080692) (lf 111057922941002) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 5838921751) (lf 95668450738216) (lf 7748461271151486107698) (lf 5838921751)) (node (lf 66524279119913) (lf 7896134290838605381660) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777753) (lf 105012755988492) (lf 1777753) (lf 1777753)) (node (lf 14020102025499227422780) (lf 8560054936911655288840) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270363) (lf 102265520816186) (lf 8117513256112264724548) (lf 270363)) (node (lf 139101174472885) (lf 119853210615848) (lf 139101174472885) (lf 139101174472885)) (node (lf 778327) (lf 122608700391460) (lf 778327) (lf 778327)) (node (lf 3178765) (lf 801717706734059532) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3162451) (lf 1044942872669356052) (lf 13221601413)) (node (lf 10920940896786378424328) (lf 981863889644093456) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 99740291233317385788735498) (lf 963872581281824826) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429734148749317144652) (lf 882810542942093372) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 3154239495) (lf 734172510832263184) (lf 6936741474914936373286) (lf 3154239495)) (node (lf 33538930286643) (lf 837755296490520604) (lf 33538930286643) (lf 33538930286643)) (node (lf 925773) (lf 1135039055815114848) (lf 925773) (lf 925773)) (node (lf 16577781975) (lf 118754504335448) (lf 16577781975) (lf 16577781975))) (node (node (lf 14564139145) (lf 138549404860456) (lf 8560235103986494619698) (lf 14564139145)) (node (lf 33539064487979) (lf 864786790262095912) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439179) (lf 972882532268441612) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007727) (lf 828737105475076104) (lf 1007727) (lf 1007727))) (node (node (lf 1269911) (lf 1080969474624847936) (lf 972892975481421906) (lf 1269911)) (node (lf 1564855) (lf 864786791604420654) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 860285396503117862) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 7969876222341210996748) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3514795) (lf 909818389160312868) (lf 1122313)) (node (lf 12617859212) (lf 8043600150440423374864) (lf 12617859212) (lf 12617859212)) (node (lf 7315497035) (lf 9298140903429819285568) (lf 7315497035) (lf 7315497035)) (node (lf 16040911023) (lf 909834883244310596) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956877) (lf 927848735286345744) (lf 7231952430489609371686) (lf 9731956877)) (node (lf 12685090997) (lf 6862999529118679597084) (lf 12685090997) (lf 12685090997)) (node (lf 120410953375891) (lf 1004379691844468744) (lf 120410953375891) (lf 120410953375891)) (node (lf 17249018089) (lf 747672307484491784) (lf 17249018089) (lf 17249018089))) (node (node (lf 12550643867) (lf 819754099167117364) (lf 7969903268128231079992) (lf 12550643867)) (node (lf 138001260044443) (lf 1116992771199516712) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555817037) (lf 122607894986772) (lf 53332555817037) (lf 53332555817037)) (node (lf 2023647) (lf 8560181037701221892104) (lf 2023647) (lf 2023647))) (node (node (lf 1319069) (lf 113262784577614) (lf 1319069) (lf 1319069)) (node (lf 614467) (lf 7527136372163099492404) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 1044940128051331110) (lf 7047258149) (lf 7047258149)) (node (lf 3424553) (lf 101158828146708) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 846774590507466772) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 1080983770423492698) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486466157489704943750) (lf 9150422830154240180278) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 860290894866645042) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3449251) (lf 1044936275599491108) (lf 11476885643)) (node (lf 1974447) (lf 918813494458548240) (lf 1974447) (lf 1974447)) (node (lf 120960038027460) (lf 981897974504915022) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846315731) (lf 1004421477447696454) (lf 16846315731) (lf 16846315731))) (node (node (lf 46732801187861) (lf 918841536836894748) (lf 1044926380263669798) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 864776895999770652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 972882532000006152) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315739) (lf 6272640657369000624136) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230797) (lf 100066497560630) (lf 8560199080687033729084) (lf 121506572230797)) (node (lf 11658900736126696718364) (lf 1080976068271767592) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 121510733389981) (lf 7248535572) (lf 121510733389981) (lf 121510733389981)) (node (lf 17248952513) (lf 882782497342259212) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1089541) (lf 3440961) (lf 882808885621522452) (lf 1089541)) (node (lf 8486322024707295297670) (lf 702640712344371216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7046995977) (lf 9150666024534118629430) (lf 7046995977) (lf 7046995977)) (node (lf 1925227) (lf 860290895269298232) (lf 1925227) (lf 1925227))) (node (node (lf 9731940485) (lf 3473791) (lf 1044943972181000228) (lf 9731940485)) (node (lf 102816619602099) (lf 963849491537641488) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092016033906830) (lf 131948912312404) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 1004423677276291154) (lf 2023543) (lf 2023543))) (node (node (lf 1761431) (lf 107214866432040) (lf 828760195219259442) (lf 1761431)) (node (lf 11511308769138242388008) (lf 85768350105628) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 8120901719) (lf 860280996711710732) (lf 8120901719) (lf 8120901719)) (node (lf 16980599005) (lf 7305712368694143107080) (lf 16980599005) (lf 16980599005))) (node (node (lf 221207) (lf 1080966176089964602) (lf 8560262135479863541828) (lf 221207)) (node (lf 12685058205) (lf 1117024657037197352) (lf 12685058205) (lf 12685058205)) (node (lf 1827023) (lf 122609103093796) (lf 1827023) (lf 1827023)) (node (lf 3293453) (lf 7969822179145682452492) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617434119) (lf 3424599) (lf 990907372917112852) (lf 2617434119)) (node (lf 10994520702000933650442) (lf 1134986279256391696) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 129207314784459) (lf 918839883542921280) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 972882535489667132) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 107212047712272) (lf 8117333095634495160358) (lf 13892722831)) (node (lf 33538661834773) (lf 981870486713860124) (lf 33538661834773) (lf 33538661834773)) (node (lf 7583932433) (lf 12818571300) (lf 7583932433) (lf 7583932433)) (node (lf 2039929) (lf 120953527591004) (lf 2039929) (lf 2039929))) (node (node (lf 118759605059720) (lf 837765199141748782) (lf 8560136028093227171896) (lf 118759605059720)) (node (lf 32439015923739) (lf 918833285130780712) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733373595) (lf 1044940126306500620) (lf 121510733373595) (lf 121510733373595)) (node (lf 909407) (lf 7748479262460251439112) (lf 909407) (lf 909407))) (node (node (lf 1237135) (lf 927853686511222860) (lf 1044953868054364248) (lf 1237135)) (node (lf 11806492703664705601592) (lf 963865984212058158) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990887) (lf 1004403883113906214) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 8560181039900245147660) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740061023700435124228) (lf 3309923) (lf 1044926379994693668) (lf 9740061023700435124228)) (node (lf 61026049810447) (lf 7084387473004291375120) (lf 61026049810447) (lf 61026049810447)) (node (lf 59929625469003) (lf 9150666030031676768320) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129856946281) (lf 1004418178778546244) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10805715085) (lf 981891930814890000) (lf 8560118003799113007142) (lf 10805715085)) (node (lf 31339772796951) (lf 8855247889082935050268) (lf 31339772796951) (lf 31339772796951)) (node (lf 1089988771729391762) (lf 122604673597448) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712016057) (lf 882780298318872584) (lf 16712016057) (lf 16712016057))) (node (node (lf 12550627467) (lf 864790095440904244) (lf 8560235107285029503032) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 102260219002920) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605909) (lf 107764957872148) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105473) (lf 8117540244724680163336) (lf 2105473) (lf 2105473))) (node (node (lf 1581217) (lf 113262784675918) (lf 1581217) (lf 1581217)) (node (lf 1663171) (lf 9298023803242437673012) (lf 1663171) (lf 1663171)) (node (lf 1908965) (lf 860288695306485802) (lf 1908965) (lf 1908965)) (node (lf 3260715) (lf 118753161674772) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 972875381952888852) (lf 1335429)) (node (lf 30239724199943) (lf 136350381572192) (lf 30239724199943) (lf 30239724199943)) (node (lf 4765294601) (lf 8855301946572114755638) (lf 4765294601) (lf 4765294601)) (node (lf 66528037642281) (lf 882803389875388466) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1155085) (lf 3187075) (lf 990895278289027108) (lf 1155085)) (node (lf 1974417) (lf 9150503874056812068880) (lf 1974417) (lf 1974417)) (node (lf 990904631520952460) (lf 8855401038958056620110) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712097973) (lf 1044957722384859206) (lf 16712097973) (lf 16712097973))) (node (node (lf 10182981059645553156114) (lf 107212853379100) (lf 8117396148228301717546) (lf 10182981059645553156114)) (node (lf 35737953558581) (lf 9298023790048298139676) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441649815) (lf 1044940126038065160) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846119099) (lf 7231871349203642138632) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719763613) (lf 1080963977066709046) (lf 8117540273311982485564) (lf 121508719763613)) (node (lf 12685107381) (lf 1080977167783411752) (lf 12685107381) (lf 12685107381)) (node (lf 121510666272924) (lf 105015306240036) (lf 121510666272924) (lf 121510666272924)) (node (lf 3227907) (lf 6789149493632830849036) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 972880879511109652) (lf 1409392645)) (node (lf 31338833174537) (lf 9150287701274697891856) (lf 31338833174537) (lf 31338833174537)) (node (lf 7047159817) (lf 864793389479493690) (lf 7047159817) (lf 7047159817)) (node (lf 16040943819) (lf 1004411580903374904) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246853) (lf 89620667195420) (lf 990907372917112868) (lf 10537246853)) (node (lf 133603213615283) (lf 9298140877041540218896) (lf 133603213615283) (lf 133603213615283)) (node (lf 5302231057) (lf 981902372954128470) (lf 5302231057) (lf 5302231057)) (node (lf 7986798647) (lf 115461539594322) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642887) (lf 113262784528424) (lf 846774593728774194) (lf 14429642887)) (node (lf 136902151184567) (lf 8855401011470265925660) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120967257) (lf 882810539720867852) (lf 8120967257) (lf 8120967257)) (node (lf 17249050813) (lf 6936804508817045258248) (lf 17249050813) (lf 17249050813))) (node (node (lf 778263) (lf 918839888039215168) (lf 1044942872938086468) (lf 778263)) (node (lf 9298023808194401697948) (lf 7084360467899201519662) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 942181) (lf 122610042732580) (lf 942181) (lf 942181)) (node (lf 3457297) (lf 7231970430594467725324) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3440987) (lf 1044953867785797652) (lf 11208302727)) (node (lf 12550791339) (lf 7084360451406527102992) (lf 12550791339) (lf 12550791339)) (node (lf 8634058124478226456770) (lf 927847082797678656) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449731119) (lf 1044940129527726140) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706439) (lf 819744752043212816) (lf 6936777503711955402790) (lf 13892706439)) (node (lf 31339638464533) (lf 1134992876326158364) (lf 31339638464533) (lf 31339638464533)) (node (lf 7584096273) (lf 105015709261880) (lf 7584096273) (lf 7584096273)) (node (lf 13872496543862660726840) (lf 630578715964833800) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1946378259) (lf 95668451049518) (lf 7969876246530466807864) (lf 1946378259)) (node (lf 94905178124558541550600218) (lf 1135006070465789992) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407790235) (lf 122604942622732) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105583) (lf 846751503984590856) (lf 2105583) (lf 2105583))) (node (node (lf 1826959) (lf 981896879892283468) (lf 1826959) (lf 1826959)) (node (lf 12953559225) (lf 7084369478396991160372) (lf 12953559225) (lf 12953559225)) (node (lf 1925315) (lf 891817740720455718) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 8117540246923703418892) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1138699) (lf 3178861) (lf 1044928579017981988) (lf 1138699)) (node (lf 11142328850567594819598) (lf 837748701971038224) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5167947789) (lf 112156629172300) (lf 5167947789) (lf 5167947789)) (node (lf 17248952553) (lf 990899682979577924) (lf 17248952553) (lf 17248952553))) (node (node (lf 5570207763) (lf 1116982327450206224) (lf 8117414160427787976742) (lf 5570207763)) (node (lf 93694038668630720082395158) (lf 7527091322972686172188) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48933972369477) (lf 860290892048072712) (lf 48933972369477) (lf 48933972369477)) (node (lf 136904835801273) (lf 747672307484622856) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1286173) (lf 927848737702264884) (lf 8560280143281303289912) (lf 1286173)) (node (lf 35738222026781) (lf 1116994970222805032) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605853) (lf 111063492804628) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067521) (lf 76968230027276) (lf 8658067521) (lf 8658067521))) (node (node (lf 319523) (lf 117660831105108) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 98962489638964) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 1004410480452206634) (lf 7449944167) (lf 7449944167)) (node (lf 3440943) (lf 765703198936973332) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 882806686598234132) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 1117024662070427760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047159879) (lf 9150503894947532996662) (lf 7047159879) (lf 7047159879)) (node (lf 136905372803303) (lf 945860937054306354) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887797112474236461066) (lf 3416479) (lf 909834881834975268) (lf 9887797112474236461066)) (node (lf 32439284441139) (lf 8043708236831480463376) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532717255) (lf 1135020364117311566) (lf 131405532717255) (lf 131405532717255)) (node (lf 16711983285) (lf 1004423676739420234) (lf 16711983285) (lf 16711983285))) (node (node (lf 1237015) (lf 107212853477404) (lf 7453367404769078444074) (lf 1237015)) (node (lf 66524816023607) (lf 918820092333621276) (lf 66524816023607) (lf 66524816023607)) (node (lf 8191327264458147414166) (lf 74774039224328) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926889492541) (lf 8560036922513145774088) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 990895282853224602) (lf 864793393975787578) (lf 7969885260326791331908) (lf 990895282853224602)) (node (lf 16980091067) (lf 136347495596072) (lf 16980091067) (lf 16980091067)) (node (lf 138553297830044) (lf 105015977410596) (lf 138553297830044) (lf 138553297830044)) (node (lf 3350935) (lf 6789203536828359393292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 891820483057057812) (lf 4630683653)) (node (lf 57728185999397) (lf 837748699420753936) (lf 57728185999397) (lf 57728185999397)) (node (lf 50033081278475) (lf 8855355991966666555450) (lf 50033081278475) (lf 50033081278475)) (node (lf 15772246187) (lf 1004421476508172344) (lf 15772246187) (lf 15772246187))) (node (node (lf 7526974222789667537028) (lf 105564055560256) (lf 1044956066809085988) (lf 7526974222789667537028)) (node (lf 8929043885775664726162) (lf 9150666003643397701648) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7584096335) (lf 1080983764853325914) (lf 7584096335) (lf 7584096335)) (node (lf 16712130775) (lf 1044953873624399960) (lf 16712130775) (lf 16712130775))) (node (node (lf 14564139159) (lf 13087014952) (lf 8117459203021131530290) (lf 14564139159)) (node (lf 16711622837) (lf 1080949679992864796) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357961290) (lf 1004411577950584844) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056891) (lf 7748461248061741924360) (lf 1056891) (lf 1056891))) (node (node (lf 1319063) (lf 963875884313002048) (lf 1044943972449714246) (lf 1319063)) (node (lf 516151) (lf 7084387489496965791790) (lf 516151) (lf 516151)) (node (lf 942147) (lf 127558314950692) (lf 942147) (lf 942147)) (node (lf 3227925) (lf 8117414146134136815628) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 801731996492808228) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 8855247882485865283600) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478159274122) (lf 1116998268757901376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194287) (lf 891820491177246788) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140957193) (lf 864780748316999696) (lf 8117369124431514189862) (lf 1140957193)) (node (lf 11363464596172608667668) (lf 7527055294175667142684) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 50033618214931) (lf 120959097626716) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130777) (lf 6936606350433440595976) (lf 16712130777) (lf 16712130777))) (node (node (lf 3959644179) (lf 1080959579020197934) (lf 7748524324844804292664) (lf 3959644179)) (node (lf 138001394393243) (lf 927841584031383592) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029609626) (lf 105014769303572) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056431) (lf 8560172030501967134728) (lf 2056431) (lf 2056431))) (node (node (lf 6509830173) (lf 1080976071694614604) (lf 6509830173) (lf 6509830173)) (node (lf 17248559289) (lf 837768492375031860) (lf 17248559289) (lf 17248559289)) (node (lf 8929278100447367282850) (lf 1004418176765280294) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 990868891083964428) (lf 3326245) (lf 3326245)))) (node (node (node (lf 5033517067) (lf 3285391) (lf 972875381952888868) (lf 5033517067)) (node (lf 11745419407) (lf 7600923328666862616592) (lf 11745419407) (lf 11745419407)) (node (lf 59929625468997) (lf 9150548943038434689100) (lf 59929625468997) (lf 59929625468997)) (node (lf 8255332403) (lf 1044942872669577284) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013723795) (lf 107212853018652) (lf 7969876236634862157862) (lf 12013723795)) (node (lf 101717107957927) (lf 7084387479601361141788) (lf 101717107957927) (lf 101717107957927)) (node (lf 46734814781461) (lf 1004410478170505224) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615707) (lf 846751500763168776) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537050976269) (lf 1080962877555081268) (lf 7453367414664683094076) (lf 33537050976269)) (node (lf 68723570860061) (lf 105558753935400) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057741) (lf 122610042732564) (lf 68725987057741) (lf 68725987057741)) (node (lf 8657969249) (lf 882782497342128140) (lf 8657969249) (lf 8657969249))) (node (node (lf 1400995) (lf 131954482479188) (lf 1400995) (lf 1400995)) (node (lf 1026932878448541828) (lf 1080962874132398132) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040927463) (lf 972882534281707562) (lf 16040927463) (lf 16040927463)) (node (lf 3162419) (lf 882796790993436692) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 828755793682972692) (lf 155653)) (node (lf 10773348927599102173218) (lf 1117010366271782998) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 963883583311200390) (lf 7527109351664846848054) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911015) (lf 105014769844266) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3375481) (lf 945857082320945188) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 9150449830861283524624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 1117004865827766348) (lf 112713566560397) (lf 112713566560397)) (node (lf 1990835) (lf 909835989198389318) (lf 1990835) (lf 1990835))) (node (node (lf 945853788618670227) (lf 864780749122306076) (lf 8560262118987189125158) (lf 945853788618670227)) (node (lf 135801968418983) (lf 8855274910680699322396) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 1004413776705437704) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 990866690986508296) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280084) (lf 918841538581725238) (lf 882808888305942588) (lf 85837127663781805736280084)) (node (lf 11658630518499585720348) (lf 1135012667535654952) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 68725718556701) (lf 127550328922132) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050817) (lf 801717702841630732) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1335443) (lf 3350935) (lf 990893079265738772) (lf 1335443)) (node (lf 1035927981531652258) (lf 6862891436130552741904) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 565257) (lf 981884780768084022) (lf 565257) (lf 565257)) (node (lf 136355080093924) (lf 1044932977064927282) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10537246859) (lf 3383707) (lf 945864778902454308) (lf 10537246859)) (node (lf 92484965266054652776169490) (lf 981863889644453904) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 999912930287337614) (lf 119853210615892) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136355684057268) (lf 122609103372362) (lf 136355684057268) (lf 136355684057268))) (node (node (lf 1237139) (lf 98966985670696) (lf 7969822200036403380274) (lf 1237139)) (node (lf 66524816023593) (lf 8855364982673246896156) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973401685) (lf 122604942032908) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672121417788) (lf 6789203534629336137736) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270359) (lf 981886984287633466) (lf 8560235113882099269700) (lf 270359)) (node (lf 12953559197) (lf 131948912312360) (lf 12953559197) (lf 12953559197)) (node (lf 778319) (lf 108864469516324) (lf 778319) (lf 778319)) (node (lf 3195149) (lf 6936804511016068513804) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3227987) (lf 107759387836436) (lf 1105927)) (node (lf 1400875) (lf 79171279978512) (lf 1400875) (lf 1400875)) (node (lf 120410416455883) (lf 981886979791339578) (lf 120410416455883) (lf 120410416455883)) (node (lf 13429788193594314408012) (lf 1004411581171810364) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 5301985295) (lf 702640711203520528) (lf 7231889380094826070054) (lf 5301985295)) (node (lf 31339638579237) (lf 864776894657396764) (lf 31339638579237) (lf 31339638579237)) (node (lf 630801) (lf 1135043453861691488) (lf 630801) (lf 630801)) (node (lf 16577781943) (lf 1044956066809110620) (lf 16577781943) (lf 16577781943))) (node (node (lf 101165808402568) (lf 810743601377476654) (lf 8117540267814424346674) (lf 101165808402568)) (node (lf 67624059232307) (lf 819754091852234792) (lf 67624059232307) (lf 67624059232307)) (node (lf 138003542139091) (lf 990896930777956364) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007711) (lf 7231970428395444469768) (lf 1007711) (lf 1007711))) (node (node (lf 1269903) (lf 1080971125838446656) (lf 8560280157574954451026) (lf 1269903)) (node (lf 1564847) (lf 864786792409727022) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 801731999512805414) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 8117450174931155845132) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541129293831) (lf 3539297) (lf 945847186716147748) (lf 22541129293831)) (node (lf 1433647) (lf 819734303461523472) (lf 1433647) (lf 1433647)) (node (lf 5167996941) (lf 1080969471202164800) (lf 5167996941) (lf 5167996941)) (node (lf 16040714415) (lf 1004413780731969604) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956873) (lf 107212048072720) (lf 7305739406784581795878) (lf 9731956873)) (node (lf 103366442524850) (lf 7084360458003596869660) (lf 103366442524850) (lf 103366442524850)) (node (lf 133605361344659) (lf 105012487421960) (lf 133605361344659) (lf 133605361344659)) (node (lf 17249018073) (lf 801715503818244104) (lf 17249018073) (lf 17249018073))) (node (node (lf 14698127515) (lf 878301994975412276) (lf 909828287046959160) (lf 14698127515)) (node (lf 7010609527555859234970) (lf 1135007169977434152) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057755) (lf 105015977410580) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958111) (lf 891787500258377736) (lf 1958111) (lf 1958111))) (node (node (lf 10805813393) (lf 963883583041880142) (lf 10805813393) (lf 10805813393)) (node (lf 680003) (lf 864790090139303988) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 1044957720237375526) (lf 7315693637) (lf 7315693637)) (node (lf 3506473) (lf 103358119837716) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1106053) (lf 3473719) (lf 882803388063301652) (lf 1106053)) (node (lf 1368103) (lf 1135026963804553306) (lf 1368103) (lf 1368103)) (node (lf 581701) (lf 7527136373262611120182) (lf 581701) (lf 581701)) (node (lf 9076870068535266164902) (lf 846774592856358962) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624369291) (lf 3473785) (lf 101162317971492) (lf 13624369291)) (node (lf 16174669969) (lf 8043699229632225706000) (lf 16174669969) (lf 16174669969)) (node (lf 990904631520952460) (lf 113256140800078) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846315699) (lf 1004423676470984774) (lf 16846315699) (lf 16846315699))) (node (node (lf 46732801122309) (lf 927831143905607708) (lf 6789203553321033809962) (lf 46732801122309)) (node (lf 9076653869361651826838) (lf 864776896805077020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 972852292678778888) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315707) (lf 6567788562548890320904) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719730843) (lf 981884785264377910) (lf 909830486070214716) (lf 121508719730843)) (node (lf 106115557187765) (lf 1117004865827602472) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103053766813) (lf 105014500835364) (lf 139103053766813) (lf 139103053766813)) (node (lf 1157563659344281792) (lf 972854491231846412) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 872488965) (lf 3473729) (lf 891816085010481172) (lf 872488965)) (node (lf 31338833174565) (lf 8043483056850111528976) (lf 31338833174565) (lf 31338833174565)) (node (lf 860249) (lf 7527136375461634375738) (lf 860249) (lf 860249)) (node (lf 7315742795) (lf 1004406083345154104) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537279629) (lf 3506559) (lf 972888576092618788) (lf 10537279629)) (node (lf 100617462112403) (lf 981863890047156240) (lf 100617462112403) (lf 100617462112403)) (node (lf 647245) (lf 136347495694420) (lf 647245) (lf 647245)) (node (lf 8121147479) (lf 1044950575089516626) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159251) (lf 105564055535656) (lf 7231970451485188653106) (lf 12282159251)) (node (lf 106115288719541) (lf 1080949679992766492) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288981) (lf 860285394758287372) (lf 6510288981) (lf 6510288981)) (node (lf 16980598973) (lf 7748434226463977652232) (lf 16980598973) (lf 16980598973))) (node (node (lf 221199) (lf 1080971125435793466) (lf 972885278900027460) (lf 221199)) (node (lf 16980091061) (lf 1135043453861691432) (lf 16980091061) (lf 16980091061)) (node (lf 6510321753) (lf 115461539381284) (lf 6510321753) (lf 6510321753)) (node (lf 3326221) (lf 8117396131735627300876) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 1044950569250865172) (lf 4765048839)) (node (lf 10994736881380318601250) (lf 783705505637187600) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 120410282221707) (lf 8855355995265201438784) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584211023) (lf 1004421476776607804) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222795) (lf 783715955024183312) (lf 8560054953404329705510) (lf 11745222795)) (node (lf 29140480991253) (lf 85768349745180) (lf 29140480991253) (lf 29140480991253)) (node (lf 925793) (lf 105014501302310) (lf 925793) (lf 925793)) (node (lf 13872528070710259417176) (lf 122610311331932) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 972878685320429704) (lf 864786796906020910) (lf 7305793459875714990136) (lf 972878685320429704)) (node (lf 67623924949035) (lf 98961684070440) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003542139035) (lf 1044957718492545036) (lf 138003542139035) (lf 138003542139035)) (node (lf 115457138689183988937637950) (lf 7969840191345168711688) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564823) (lf 112161125466188) (lf 1564823) (lf 1564823)) (node (lf 96718788228421268288241696) (lf 981880382721572910) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892547) (lf 860290894061338662) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 8560199054298754662412) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9731907719) (lf 3342691) (lf 91266713174052) (lf 9731907719)) (node (lf 11142112669538808283150) (lf 7527109330774125920272) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928551710733) (lf 927853679867445324) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194665) (lf 972885284470063172) (lf 7584194665) (lf 7584194665))) (node (node (lf 720655664502898824) (lf 89619862126608) (lf 828753598149492774) (lf 720655664502898824)) (node (lf 30239992635415) (lf 9297969746852769595420) (lf 30239992635415) (lf 30239992635415)) (node (lf 1089990970752647314) (lf 860278797419986952) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16711884985) (lf 891787497707831304) (lf 16711884985) (lf 16711884985))) (node (node (lf 14698111115) (lf 918833290969448500) (lf 8117540271112959230008) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 981886979388424232) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398294557) (lf 107758515421204) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067577) (lf 8560262102494514708488) (lf 8658067577) (lf 8658067577))) (node (node (lf 12953329809) (lf 1080977173353726030) (lf 12953329809) (lf 12953329809)) (node (lf 1728707) (lf 918833286473154612) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 860290894329774122) (lf 15638241477) (lf 15638241477)) (node (lf 3309867) (lf 120952453365780) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3326265) (lf 1044932977064558612) (lf 1597573)) (node (lf 56628540203047) (lf 136352529055840) (lf 56628540203047) (lf 56628540203047)) (node (lf 729159) (lf 9150449851752004452406) (lf 729159) (lf 729159)) (node (lf 7584161833) (lf 1004410480989077554) (lf 7584161833) (lf 7584161833))) (node (node (lf 42332338626565) (lf 3219847) (lf 1044938474622779428) (lf 42332338626565)) (node (lf 16174817425) (lf 9298077826646756917264) (lf 16174817425) (lf 16174817425)) (node (lf 120960037978252) (lf 981897974907617358) (lf 120960037978252) (lf 120960037978252)) (node (lf 16980533429) (lf 108864469827654) (lf 16980533429) (lf 16980533429))) (node (node (lf 10182981059645083369476) (lf 963859940924637212) (lf 8560118005998136262698) (lf 10182981059645083369476)) (node (lf 31339772813353) (lf 7600977378459460927516) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116164807) (lf 1044909887320743944) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298289549712696230074) (lf 7305658325498614562824) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719730829) (lf 1080971125167358006) (lf 8560262131081817030716) (lf 121508719730829)) (node (lf 103916399665309) (lf 119852807913512) (lf 103916399665309) (lf 103916399665309)) (node (lf 138553297944732) (lf 122607492284452) (lf 138553297944732) (lf 138553297944732)) (node (lf 3285391) (lf 6936723446222775697420) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 990895278289027092) (lf 2483134469)) (node (lf 57728185999399) (lf 9297861653864642740240) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 8855301948771138011194) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 909832140437930040) (lf 16040943787) (lf 16040943787))) (node (node (lf 112710479093893) (lf 10939293736) (lf 1044950569250865188) (lf 112710479093893)) (node (lf 133603213598867) (lf 1080943082923098128) (lf 133603213598867) (lf 133603213598867)) (node (lf 794703) (lf 1080981565830070358) (lf 794703) (lf 794703)) (node (lf 7986667575) (lf 115455969452114) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 10939433000) (lf 7305793456577180106802) (lf 14429905047)) (node (lf 16711622839) (lf 981870487116922908) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 882782499154460684) (lf 16711885015) (lf 16711885015)) (node (lf 141304224522429) (lf 7231952413996934955016) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 778255) (lf 927847087293972544) (lf 8117540278809540624454) (lf 778255)) (node (lf 1564735) (lf 810743596075876398) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 120959097602084) (lf 876647) (lf 876647)) (node (lf 3490065) (lf 7453331359479384997900) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 118754504278036) (lf 13355786375)) (node (lf 15772016811) (lf 7600869285471334072336) (lf 15772016811) (lf 15772016811)) (node (lf 8043708269824413548682) (lf 8855365002464456196160) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194347) (lf 1044938474623066172) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892968591) (lf 878301992559493136) (lf 7231925408891845099558) (lf 13892968591)) (node (lf 33538661720085) (lf 6641611578635998052380) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 105015977697340) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445145505848) (lf 630578717038575624) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1946378251) (lf 981880387217866798) (lf 8117450199120411656248) (lf 1946378251)) (node (lf 103916399648939) (lf 837769590141796392) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675210) (lf 12818087956) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105567) (lf 7305793433487435923464) (lf 2105567) (lf 2105567))) (node (node (lf 8191210140627507527822) (lf 981896882039767116) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12953559201) (lf 819754093865517108) (lf 12953559201) (lf 12953559201)) (node (lf 1925283) (lf 1004411579695415334) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 8560262104693537964044) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2885787659) (lf 3244397) (lf 828760191729549348) (lf 2885787659)) (node (lf 11745452199) (lf 9150422809263519252496) (lf 11745452199) (lf 11745452199)) (node (lf 7315628109) (lf 1080976068271833164) (lf 7315628109) (lf 7315628109)) (node (lf 140753663541480) (lf 990899676537126980) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3422740499) (lf 1116999919636250640) (lf 8560136018197622521894) (lf 3422740499)) (node (lf 93696104730989123407855654) (lf 819740899725983772) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972369429) (lf 1004406080123928584) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445854497302006923448) (lf 765686706262540296) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 33537051025429) (lf 98966985932852) (lf 990893080339775544) (lf 33537051025429)) (node (lf 68723839311931) (lf 1135009369000722472) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555767885) (lf 115461539381268) (lf 53332555767885) (lf 53332555767885)) (node (lf 8658034801) (lf 747674506507747340) (lf 8658034801) (lf 8658034801))) (node (node (lf 352291) (lf 119857706909780) (lf 352291) (lf 352291)) (node (lf 125358017388738) (lf 1080962874132299828) (lf 125358017388738) (lf 125358017388738)) (node (lf 7986815079) (lf 1004411579963850794) (lf 7986815079) (lf 7986815079)) (node (lf 3457327) (lf 801731996492808212) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 891813885987192852) (lf 1597575)) (node (lf 100617059360903) (lf 1135039058432458864) (lf 100617059360903) (lf 100617059360903)) (node (lf 5973270537) (lf 100062001266742) (lf 5973270537) (lf 5973270537)) (node (lf 136905372803301) (lf 972882534818578482) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9887797112474035109892) (lf 3441021) (lf 945863679390810148) (lf 9887797112474035109892)) (node (lf 32439150206995) (lf 927820694518611984) (lf 32439150206995) (lf 32439150206995)) (node (lf 113813078204559) (lf 9150666037728258162766) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980418741) (lf 1044946171204460618) (lf 16980418741) (lf 16980418741))) (node (node (lf 3691175955) (lf 1080953531236483100) (lf 8560172049193664806954) (lf 3691175955)) (node (lf 66524279136297) (lf 8855355975473992138780) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002144061571222) (lf 122604674187272) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68726792364093) (lf 747672312182259720) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414157133615939724) (lf 918836589504331834) (lf 8560181070686570725444) (lf 8117414157133615939724)) (node (lf 139100906021021) (lf 138546787287080) (lf 139100906021021) (lf 139100906021021)) (node (lf 1826911) (lf 122608163455012) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 7231925394598193938444) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 909834881834975252) (lf 4630814725)) (node (lf 57727112224777) (lf 864770297587630096) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233317385855918146) (lf 9150503897146556252218) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1126030764498567338) (lf 1044940129259290680) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1171471) (lf 112161125400643) (lf 127550597431332) (lf 1171471)) (node (lf 8929061900174174208146) (lf 9298239956233342550032) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510206993) (lf 1117012562409160794) (lf 6510206993) (lf 6510206993)) (node (lf 16712130743) (lf 1044953867785855064) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416458889) (lf 131952334995496) (lf 8560181060790966075442) (lf 12416458889)) (node (lf 16711688377) (lf 1134992876326617116) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357961242) (lf 909832137485139980) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056887) (lf 7969822176946659196936) (lf 1056887) (lf 1056887))) (node (node (lf 1319055) (lf 981890282822516800) (lf 945866979670638666) (lf 1319055)) (node (lf 516143) (lf 837765193840148526) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 12818677796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 8560136003903971360780) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 828753594659684388) (lf 13355901063)) (node (lf 1548459) (lf 9150395787665754980368) (lf 1548459) (lf 1548459)) (node (lf 1679437) (lf 963875879816708160) (lf 1679437) (lf 1679437)) (node (lf 16040943823) (lf 891820484734795844) (lf 16040943823) (lf 16040943823))) (node (node (lf 2214731789) (lf 878307490117713936) (lf 8560090982201348735014) (lf 2214731789)) (node (lf 103916265447603) (lf 783712102706954268) (lf 103916265447603) (lf 103916265447603)) (node (lf 63227757748243) (lf 127556167467103) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130745) (lf 8117197971152999383048) (lf 16712130745) (lf 16712130745))) (node (node (lf 6107389979) (lf 1080971124630487086) (lf 7969885253729721565240) (lf 6107389979)) (node (lf 102816351084699) (lf 100061195714600) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 105015306240020) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056415) (lf 882780301003620360) (lf 2056415) (lf 2056415))) (node (node (lf 4362346513) (lf 1080976073842098252) (lf 4362346513) (lf 4362346513)) (node (lf 9445602264933595545760) (lf 837768493180338228) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876069) (lf 972882534013272102) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 1044912086612508684) (lf 3162407) (lf 3162407)))) (node (node (node (lf 80396297311661228071944203) (lf 3457393) (lf 1044932977064558628) (lf 80396297311661228071944203)) (node (lf 16040452263) (lf 864770298930003984) (lf 16040452263) (lf 16040452263)) (node (lf 51132458639373) (lf 981896875395989580) (lf 51132458639373) (lf 51132458639373)) (node (lf 7718199347) (lf 1044957722250641476) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161207443) (lf 783715955829489692) (lf 8560172046994641551398) (lf 14161207443)) (node (lf 101717107957911) (lf 7527109337371195686940) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133264076869) (lf 891817738707189768) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389615675) (lf 882780298319003656) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237020685) (lf 1135006073083625524) (lf 7748515319844572790844) (lf 51129237020685)) (node (lf 35738221977629) (lf 981890277923356712) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555702301) (lf 120959097602068) (lf 53332555702301) (lf 53332555702301)) (node (lf 8657969217) (lf 909804095509004300) (lf 8657969217) (lf 8657969217))) (node (node (lf 1466531) (lf 138549404860500) (lf 1466531) (lf 1466531)) (node (lf 127008023109831) (lf 1116991671688233012) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798375) (lf 990896932791222314) (lf 16577798375) (lf 16577798375)) (node (lf 3277107) (lf 972868784883023892) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 846770192460890132) (lf 548869)) (node (lf 10773348921001831055364) (lf 119857706958938) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1035941177349128326) (lf 837769591886659638) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 860288695843356722) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 3408249) (lf 972878680487821348) (lf 11476787339)) (node (lf 1581231) (lf 9298023783451228373008) (lf 1581231) (lf 1581231)) (node (lf 121509793849485) (lf 1135019264605683788) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577880275) (lf 1004418178912763974) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801122323) (lf 864776894858919964) (lf 8560280133385698639910) (lf 46732801122323)) (node (lf 7010591510958326464662) (lf 9297996768450533867548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106587207) (lf 945860934235734024) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599003) (lf 1044909887320260616) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280076) (lf 927841589735833654) (lf 8560181066288524214332) (lf 85837127663781805736280076)) (node (lf 11658900736126696767540) (lf 112155823800360) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 68725718491165) (lf 127558314950676) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249018097) (lf 828739301008506892) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597587) (lf 3375425) (lf 1044936275599491092) (lf 1597587)) (node (lf 1035923583015338118) (lf 7084252365015470014480) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047159877) (lf 1080963973644025910) (lf 7047159877) (lf 7047159877)) (node (lf 136355549880550) (lf 105015306715186) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 112710479093899) (lf 3408255) (lf 972886377069330468) (lf 112710479093899)) (node (lf 92487031301390908245950482) (lf 79171280338960) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071978770998050958) (lf 1080983764853276756) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 138554707312820) (lf 972892981051457618) (lf 138554707312820) (lf 138554707312820))) (node (node (lf 1237127) (lf 100066497314856) (lf 8117396152626348228658) (lf 1237127)) (node (lf 94300641436780481776877608) (lf 963856087936303132) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 6510288983) (lf 860278797688422412) (lf 6510288983) (lf 6510288983)) (node (lf 14020088513050138345532) (lf 6936777487219280986120) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 270351) (lf 102265520914490) (lf 945863681135755332) (lf 270351)) (node (lf 16980123837) (lf 136347495694376) (lf 16980123837) (lf 16980123837)) (node (lf 1827035) (lf 122608834625572) (lf 1827035) (lf 1827035)) (node (lf 3244301) (lf 7231952416195958210572) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3277139) (lf 1044943972181000212) (lf 2617319431)) (node (lf 32438747488267) (lf 1080943082922639376) (lf 32438747488267) (lf 32438747488267)) (node (lf 129206509478091) (lf 1080966172667281466) (lf 129206509478091) (lf 129206509478091)) (node (lf 13429788191944845590604) (lf 909832140706365500) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9731956875) (lf 878287698908119056) (lf 7453250308979743342630) (lf 9731956875)) (node (lf 31339638579221) (lf 918820090991149084) (lf 31339638579221) (lf 31339638579221)) (node (lf 7584096333) (lf 105012756471820) (lf 7584096333) (lf 7584096333)) (node (lf 16577650871) (lf 1044957723861254236) (lf 16577650871) (lf 16577650871))) (node (node (lf 118757994446984) (lf 878300895061114926) (lf 7231970454783723536440) (lf 118757994446984)) (node (lf 33539064422427) (lf 837768490630152232) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510733439131) (lf 990868890211549196) (lf 121510733439131) (lf 121510733439131)) (node (lf 974959) (lf 7305757404690416893960) (lf 974959) (lf 974959))) (node (node (lf 1564827) (lf 1116998271643877440) (lf 8560280160873489334360) (lf 1564827)) (node (lf 1581121) (lf 918829987938271278) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 1004400584578973734) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 8560172032700990390284) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541129293829) (lf 3162467) (lf 972868784883023908) (lf 22541129293829)) (node (lf 25841409253391) (lf 8855256889685120040976) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551710789) (lf 1116998268757999680) (lf 59928551710789) (lf 59928551710789)) (node (lf 8855513644349823500462) (lf 945863686705791044) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 88520417976457) (lf 963877532305375248) (lf 7969822193439333613606) (lf 88520417976457)) (node (lf 1499191) (lf 7527082315773431414812) (lf 1499191) (lf 1499191)) (node (lf 1089990970954113218) (lf 122604673466376) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 17249018041) (lf 828737101985120264) (lf 17249018041) (lf 17249018041))) (node (node (lf 12550627475) (lf 837768497676632116) (lf 7969939296925250109496) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 864793387331960872) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555816989) (lf 103360468844564) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958079) (lf 8117513223126915891208) (lf 1958079) (lf 1958079))) (node (node (lf 12953329821) (lf 981897981551394894) (lf 12953329821) (lf 12953329821)) (node (lf 1614019) (lf 864790090944610356) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 105014501408806) (lf 7315693605) (lf 7315693605)) (node (lf 3522857) (lf 107756703219732) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 909824986230177812) (lf 1138821)) (node (lf 30239724216359) (lf 131952334995552) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973270597) (lf 864791189650931766) (lf 5973270597) (lf 5973270597)) (node (lf 1908841) (lf 1004406082942500914) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 3506553) (lf 882808885621522468) (lf 13624500363)) (node (lf 1581201) (lf 918813495263854608) (lf 1581201) (lf 1581201)) (node (lf 112713499443340) (lf 1080977167783460942) (lf 112713499443340) (lf 112713499443340)) (node (lf 16309182643) (lf 1044943978019749958) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182836931262867980292) (lf 927848736091652124) (lf 6936777505910978658346) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 8855301932278463594524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415315) (lf 1004421473286946824) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846250203) (lf 6789149491433807593480) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638221) (lf 100066497658934) (lf 8117513251714218213436) (lf 103914654638221)) (node (lf 12953559227) (lf 1135019264605519912) (lf 12953559227) (lf 12953559227)) (node (lf 139103053652125) (lf 105014769303588) (lf 139103053652125) (lf 139103053652125)) (node (lf 3162371) (lf 1044912086343516172) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 909830483788398612) (lf 1409359877)) (node (lf 22542605918217) (lf 702640713149677584) (lf 22542605918217) (lf 22542605918217)) (node (lf 729097) (lf 864793388674187322) (lf 729097) (lf 729097)) (node (lf 7315742763) (lf 882810542673657912) (lf 7315742763) (lf 7315742763))) (node (node (lf 112710479126669) (lf 3539327) (lf 111057922768932) (lf 112710479126669)) (node (lf 133602945179827) (lf 8855419019271705673744) (lf 133602945179827) (lf 133602945179827)) (node (lf 6510207053) (lf 138546787385428) (lf 6510207053) (lf 6510207053)) (node (lf 8121147447) (lf 1044950569250971730) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 107215269134376) (lf 7969840214434912895026) (lf 14429642899)) (node (lf 12416639157) (lf 1134992876326518812) (lf 12416639157) (lf 12416639157)) (node (lf 66526963769429) (lf 860288693293219852) (lf 66526963769429) (lf 66526963769429)) (node (lf 139105067049149) (lf 8117369107938839773192) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 778267) (lf 1116994973108994106) (lf 8560280149878373056580) (lf 778267)) (node (lf 139100905971869) (lf 6715425586424339398702) (lf 139100905971869) (lf 139100905971869)) (node (lf 106390194929471084095537184) (lf 122609640030244) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3375377) (lf 8560117989505461846028) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 115455969345556) (lf 9597689991)) (node (lf 10994736874783047434250) (lf 8043564121643404345360) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 129207314800843) (lf 9150503900445091135552) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 990896933999181884) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706443) (lf 878297594512916496) (lf 765703203366191142) (lf 13892706443)) (node (lf 33538930286629) (lf 1080949679992406044) (lf 33538930286629) (lf 33538930286629)) (node (lf 794641) (lf 105014769737770) (lf 794641) (lf 794641)) (node (lf 13872528070710259417144) (lf 127550597431391) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 118759605141640) (lf 918829992434565166) (lf 7453367412465659838520) (lf 118759605141640)) (node (lf 67623924883483) (lf 963869282075574312) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003407855819) (lf 105012756578316) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105595) (lf 8117414143935113560072) (lf 2105595) (lf 2105595))) (node (node (lf 1826967) (lf 112163272949836) (lf 1826967) (lf 1826967)) (node (lf 11806492703664705601568) (lf 1080959575597514798) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892515) (lf 882810541465698342) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 909804097791148044) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9731907717) (lf 3539303) (lf 828755793682972708) (lf 9731907717)) (node (lf 11142328850567594852390) (lf 837748701165731856) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6241755205) (lf 8855365009061525962828) (lf 6241755205) (lf 6241755205)) (node (lf 13577380161132323242088) (lf 972885278027612228) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1204243) (lf 107212048171024) (lf 7231970444888118886438) (lf 1204243)) (node (lf 65424633258023) (lf 6863008536317934354460) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929206034056095482002) (lf 1004393985495842824) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956185305) (lf 990866690986377224) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14698373275) (lf 918841538447507508) (lf 8560262128882793775160) (lf 14698373275)) (node (lf 1548349) (lf 102261024309288) (lf 1548349) (lf 1548349)) (node (lf 68725718605901) (lf 122608700391444) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067569) (lf 8560280116893024223240) (lf 8658067569) (lf 8658067569))) (node (node (lf 1335331) (lf 1117005970372755534) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 9298077846437966217268) (lf 1613893) (lf 1613893)) (node (lf 1876165) (lf 882810541734133802) (lf 1876165) (lf 1876165)) (node (lf 3359023) (lf 127550328438804) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 97863783038996) (lf 1138823)) (node (lf 56628003266567) (lf 138549404860512) (lf 56628003266567) (lf 56628003266567)) (node (lf 860231) (lf 9298023804341949300790) (lf 860231) (lf 860231)) (node (lf 8121032745) (lf 1004411580500721714) (lf 8121032745) (lf 8121032745))) (node (node (lf 42333143965709) (lf 3375485) (lf 103361341259812) (lf 42333143965709)) (node (lf 131954281660560) (lf 927820693713305616) (lf 131954281660560) (lf 131954281660560)) (node (lf 1695823) (lf 1080977167783559246) (lf 1695823) (lf 1695823)) (node (lf 16980582629) (lf 122608834936902) (lf 16980582629) (lf 16980582629))) (node (node (lf 83418980840616371454885892) (lf 981874339434151964) (lf 8560136020396645777450) (lf 83418980840616371454885892)) (node (lf 66524279136309) (lf 918820091528314908) (lf 66524279136309) (lf 66524279136309)) (node (lf 118211661586583) (lf 1044957718224109576) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 7969741112153366380552) (lf 2072701) (lf 2072701))) (node (node (lf 846764701413228684) (lf 1116992774085738550) (lf 8560280145480326545468) (lf 846764701413228684)) (node (lf 139100906021045) (lf 6443139112) (lf 139100906021045) (lf 139100906021045)) (node (lf 1135028616763637916) (lf 105015708942372) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3293443) (lf 8560036924712169029644) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 1044938474622779412) (lf 4630618117)) (node (lf 57727112241161) (lf 810727101253877776) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033081294923) (lf 9298023806540972556346) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 945860937456959544) (lf 16846250187) (lf 16846250187))) (node (node (lf 13758472325) (lf 100066497421366) (lf 990910671452045348) (lf 13758472325)) (node (lf 6863008549520194945170) (lf 1116971880478933008) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 925775) (lf 1117010363385905238) (lf 925775) (lf 925775)) (node (lf 16712130803) (lf 990910678095855704) (lf 16712130803) (lf 16712130803))) (node (node (lf 12416376969) (lf 119857706909736) (lf 8560172053591711318066) (lf 12416376969)) (node (lf 12953526453) (lf 8855419025868775440412) (lf 12953526453) (lf 12953526453)) (node (lf 16644776150) (lf 1004410478438940684) (lf 16644776150) (lf 16644776150)) (node (lf 16980353213) (lf 7305739390291907379208) (lf 16980353213) (lf 16980353213))) (node (node (lf 86441664369572614215221262) (lf 927848738507571264) (lf 8560262136579375169606) (lf 86441664369572614215221262)) (node (lf 532543) (lf 6863008546213539004462) (lf 532543) (lf 532543)) (node (lf 942183) (lf 122610311200804) (lf 942183) (lf 942183)) (node (lf 3424531) (lf 7748479264659274694668) (lf 3424531) (lf 3424531)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 1044956066809085972) (lf 11208351879)) (node (lf 12550758539) (lf 8043591143241168617488) (lf 12550758539) (lf 12550758539)) (node (lf 8634004080183119200394) (lf 963875879145603136) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194343) (lf 1044957721713770556) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600842263877932630150) (lf 837759150552727568) (lf 7453286337776762372134) (lf 7600842263877932630150)) (node (lf 11363464596172608782372) (lf 6862972507520915324956) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 50033618231379) (lf 107764958093380) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070709319761976) (lf 6124949611188743929864) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 3959660571) (lf 95668451147822) (lf 8560172056890246201400) (lf 3959660571)) (node (lf 103916399648923) (lf 864791188308672552) (lf 103916399648923) (lf 103916399648923)) (node (lf 8191345281055680184474) (lf 14965571604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105535) (lf 7453367386077380771848) (lf 2105535) (lf 2105535))) (node (node (lf 2214830097) (lf 112161125564492) (lf 2214830097) (lf 2214830097)) (node (lf 17248559293) (lf 7084387492795500675124) (lf 17248559293) (lf 17248559293)) (node (lf 1990851) (lf 909832139229970470) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 972854492574449676) (lf 3260709) (lf 3260709)))) (node (node (node (lf 5033271307) (lf 3309933) (lf 846774590507466788) (lf 5033271307)) (node (lf 11745452175) (lf 9297996761853464100880) (lf 11745452175) (lf 11745452175)) (node (lf 6241755149) (lf 1135019264605585484) (lf 6241755149) (lf 6241755149)) (node (lf 1990771) (lf 1004423676336767044) (lf 1990771) (lf 1990771))) (node (node (lf 5570453523) (lf 1134996725959720976) (lf 846767996659007526) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 819740900531290140) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995625029) (lf 882810539452432392) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056315) (lf 801715503818375176) (lf 2056315) (lf 2056315))) (node (node (lf 18143888187405) (lf 963877534721294388) (lf 1044936275868319800) (lf 18143888187405)) (node (lf 33539064504349) (lf 918839882200645672) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057749) (lf 122609640030228) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034785) (lf 828739301008375820) (lf 8658034785) (lf 8658034785))) (node (node (lf 417827) (lf 10939531348) (lf 417827) (lf 417827)) (node (lf 1026932878448541828) (lf 963869282746941492) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274535) (lf 909832139498405930) (lf 7047274535) (lf 7047274535)) (node (lf 3506479) (lf 828753594659684372) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204363) (lf 3244349) (lf 909828284765110292) (lf 1204363)) (node (lf 127005875364007) (lf 1135039060579942512) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047012361) (lf 1116992771199762486) (lf 7047012361) (lf 7047012361)) (node (lf 1117024664621465828) (lf 1004421476105519154) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9887797112474236461060) (lf 3506557) (lf 972885277557686308) (lf 9887797112474236461060)) (node (lf 63225878454323) (lf 8855364976076177129488) (lf 63225878454323) (lf 63225878454323)) (node (lf 131405532717199) (lf 981902372551442516) (lf 131405532717199) (lf 131405532717199)) (node (lf 138555110080740) (lf 1044957722653294666) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 5838659603) (lf 1116982328255512604) (lf 6936804531906789441586) (lf 5838659603)) (node (lf 35737953542185) (lf 9150503880653881835548) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061472918) (lf 105012755857420) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020102025499227553884) (lf 6789167505832317108232) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 990895282651873420) (lf 918841538850160698) (lf 8560199085085080240196) (lf 990895282651873420)) (node (lf 12953559221) (lf 117654187327528) (lf 12953559221) (lf 12953559221)) (node (lf 794719) (lf 107764957872164) (lf 794719) (lf 794719)) (node (lf 3293449) (lf 7453286323483111211020) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3244363) (lf 945863679390810132) (lf 9463472261)) (node (lf 57728185999369) (lf 918813493921382416) (lf 57728185999369) (lf 57728185999369)) (node (lf 99740291179273090748661770) (lf 9298077849736501100602) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930637) (lf 1044957721445335096) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3154255887) (lf 10939531331) (lf 6567806593440074252326) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 810733698323644444) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7583948817) (lf 1135026961187078234) (lf 7583948817) (lf 7583948817)) (node (lf 16577880279) (lf 1044957723592818776) (lf 16577880279) (lf 16577880279))) (node (node (lf 14563942537) (lf 131954482479144) (lf 7969939293626715226162) (lf 14563942537)) (node (lf 1116998273120780468) (lf 9150666010240467468316) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 104576584825608357357895706) (lf 945860934504169484) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056879) (lf 8117396129536604045320) (lf 1056879) (lf 1056879))) (node (node (lf 1564833) (lf 105564055797824) (lf 8117540285406610391122) (lf 1564833)) (node (lf 1581247) (lf 837765194645454894) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 14966161444) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 846753703007846412) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 846767993437601828) (lf 13356032135)) (node (lf 1400973) (lf 9297969740255699828752) (lf 1400973) (lf 1400973)) (node (lf 5167996997) (lf 9150548936441364922432) (lf 5167996997) (lf 5167996997)) (node (lf 16040943791) (lf 1004411581708681284) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035172900632860393480) (lf 918823943845543952) (lf 801732000385220646) (lf 10035172900632860393480)) (node (lf 12416622771) (lf 783712103512260636) (lf 12416622771) (lf 12416622771)) (node (lf 102158438002440724053245970) (lf 12818677855) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905775456473) (lf 8559919828922833928200) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10537361555) (lf 1116988376039227438) (lf 8117459206319666413624) (lf 10537361555)) (node (lf 138001260109995) (lf 100062001020968) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 122607492284436) (lf 1810525) (lf 1810525)) (node (lf 2056383) (lf 7969885227341442498568) (lf 2056383) (lf 2056383))) (node (node (lf 6509830161) (lf 1117004870861127756) (lf 6509830161) (lf 6509830161)) (node (lf 565315) (lf 8855274923874838855732) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 990896932522786854) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 91262015537172) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597722763) (lf 3482023) (lf 97863783039012) (lf 9597722763)) (node (lf 16040452239) (lf 8043645186436697161744) (lf 16040452239) (lf 16040452239)) (node (lf 59928551661581) (lf 8855419052257054507084) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023667) (lf 107764958199876) (lf 2023667) (lf 2023667))) (node (node (lf 12013756563) (lf 810737553593761820) (lf 8560181054193896308774) (lf 12013756563)) (node (lf 135802102669491) (lf 837755298235498524) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133264076821) (lf 891787499385962504) (lf 51133264076821) (lf 51133264076821)) (node (lf 8255332411) (lf 891787497707962376) (lf 8255332411) (lf 8255332411))) (node (node (lf 51131384569877) (lf 837769597188259894) (lf 7969876248729490063420) (lf 51131384569877)) (node (lf 68723839311925) (lf 105559559241768) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725987057693) (lf 120952655151124) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657838145) (lf 972854491231715340) (lf 8657838145) (lf 8657838145))) (node (node (lf 29139809902597) (lf 117658683703382) (lf 29139809902597) (lf 29139809902597)) (node (lf 118211393151111) (lf 1135006070466150452) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257863) (lf 1004423674591936554) (lf 15638257863) (lf 15638257863)) (node (lf 3309875) (lf 990883183660941332) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 155659) (lf 3408183) (lf 828760191729549332) (lf 155659)) (node (lf 88255274414891845003001860) (lf 119859854442586) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575395639430) (lf 837769592691966006) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 1004403883919212594) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3424633) (lf 990893079265738788) (lf 13624270987)) (node (lf 1433745) (lf 7600977371862391160848) (lf 1433745) (lf 1433745)) (node (lf 121509793800333) (lf 9150666036628746534988) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880243) (lf 972886377539240006) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004465157) (lf 918823944650850332) (lf 990883184735125542) (lf 29139004465157)) (node (lf 9076653869361651925158) (lf 7527136358968959959068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 1004418174752014344) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980598971) (lf 74774038741000) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386186381) (lf 927848737836482614) (lf 8117477222917199183932) (lf 103914386186381)) (node (lf 11658900734477227950108) (lf 112156629106728) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 139103053766861) (lf 12818677780) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249018049) (lf 846753699786424332) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 101162317971476) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 7526974222785304559632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973254153) (lf 1116992771199860790) (lf 5973254153) (lf 5973254153)) (node (lf 136355549880548) (lf 97863783407666) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 13758472331) (lf 3441023) (lf 990900775847247908) (lf 13758472331)) (node (lf 92487031319405306755432466) (lf 1080943082922999824) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1071978770998018190) (lf 1135026961187029076) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 138555109966004) (lf 990907373118521426) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 1499287) (lf 102265520603176) (lf 8560118010396182773810) (lf 1499287)) (node (lf 11511308765289750364200) (lf 981870486714220572) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 66526963769431) (lf 1004393985764278284) (lf 66526963769431) (lf 66526963769431)) (node (lf 14020102025498287898684) (lf 7231925392399170682888) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 778273) (lf 107214866743354) (lf 8117540277710028996676) (lf 778273)) (node (lf 139101174472861) (lf 138546787385384) (lf 139101174472861) (lf 139101174472861)) (node (lf 1827031) (lf 111063492804644) (lf 1827031) (lf 1827031)) (node (lf 3260685) (lf 7453313345080875483148) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4764803079) (lf 3408215) (lf 111057922768916) (lf 4764803079)) (node (lf 58827831894059) (lf 1116971880478474256) (lf 58827831894059) (lf 58827831894059)) (node (lf 113813212455051) (lf 1135009369001033786) (lf 113813212455051) (lf 113813212455051)) (node (lf 13429788193594314358860) (lf 945860937725395004) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 9731956871) (lf 89619861667856) (lf 7748398214159633039398) (lf 9731956871)) (node (lf 33538661834789) (lf 85767544438812) (lf 33538661834789) (lf 33538661834789)) (node (lf 6510190609) (lf 12818571284) (lf 6510190609) (lf 6510190609)) (node (lf 9150697582724241866934) (lf 120959097733212) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118759605141654) (lf 819750800632234030) (lf 8117414170323392626744) (lf 118759605141654)) (node (lf 67624059232299) (lf 864790088797028392) (lf 67624059232299) (lf 67624059232299)) (node (lf 138003542139083) (lf 1004423672578670604) (lf 138003542139083) (lf 138003542139083)) (node (lf 974943) (lf 7453331357280361742344) (lf 974943) (lf 974943))) (node (node (lf 1826971) (lf 1135012670153392192) (lf 990910672525819992) (lf 1826971)) (node (lf 11806208975238779568160) (lf 95663954755630) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925351) (lf 860288695038050342) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 882782500026875916) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2751602697) (lf 3260771) (lf 990883183660941348) (lf 2751602697)) (node (lf 61026049810471) (lf 9150404794865009737744) (lf 61026049810471) (lf 61026049810471)) (node (lf 42336231399437) (lf 1135012667535917120) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 945863680263340100) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 981874338628845584) (lf 8117396146029278461990) (lf 9731940489)) (node (lf 31339772796967) (lf 810733701276532764) (lf 31339772796967) (lf 31339772796967)) (node (lf 981902380672499858) (lf 105012487553032) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712016089) (lf 846751500763037704) (lf 16712016089) (lf 16712016089))) (node (node (lf 14698111123) (lf 878304193998700596) (lf 8117513249515194957880) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 918836583665713192) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398294605) (lf 122608163454996) (lf 51133398294605) (lf 51133398294605)) (node (lf 9445859000902036996286) (lf 8560235080896750436360) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319057) (lf 113260637192270) (lf 1319057) (lf 1319057)) (node (lf 1630403) (lf 8855301945472603127860) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 860285396771553322) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 115454224138260) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 945853783786012692) (lf 1204357)) (node (lf 25841275035655) (lf 131954482479200) (lf 25841275035655) (lf 25841275035655)) (node (lf 7047012421) (lf 864791190456238134) (lf 7047012421) (lf 7047012421)) (node (lf 8121098345) (lf 882810542271004722) (lf 8121098345) (lf 8121098345))) (node (node (lf 7453250302387237781643) (lf 3539321) (lf 972880879511109668) (lf 7453250302387237781643)) (node (lf 1974465) (lf 8855355968876922372112) (lf 1974465) (lf 1974465)) (node (lf 120960038027404) (lf 963883576398102606) (lf 120960038027404) (lf 120960038027404)) (node (lf 16980582643) (lf 1044943972181205062) (lf 16980582643) (lf 16980582643))) (node (node (lf 10182981046450943836164) (lf 89620667334684) (lf 7969822195638356869162) (lf 10182981046450943836164)) (node (lf 1515577) (lf 9150449837458353291292) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 1004423672310235144) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250171) (lf 6936723444023752441864) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682637) (lf 107214598307894) (lf 8560235109484052758588) (lf 121506840682637)) (node (lf 139101174472891) (lf 113256140750888) (lf 139101174472891) (lf 139101174472891)) (node (lf 138553297944780) (lf 122606955348004) (lf 138553297944780) (lf 138553297944780)) (node (lf 3219847) (lf 6567788564747913576460) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 945859281344233492) (lf 2483101701)) (node (lf 57727112241189) (lf 8855139796094808195088) (lf 57727112241189) (lf 57727112241189)) (node (lf 860169) (lf 8043645209526441345082) (lf 860169) (lf 860169)) (node (lf 7181262891) (lf 1004410481391730744) (lf 7181262891) (lf 7181262891))) (node (node (lf 13758505101) (lf 89619861889040) (lf 972892974139195428) (lf 13758505101)) (node (lf 102816485367955) (lf 9150566924451595370512) (lf 102816485367955) (lf 102816485367955)) (node (lf 7583948877) (lf 1117024657037197396) (lf 7583948877) (lf 7583948877)) (node (lf 7986896951) (lf 1044957723190165586) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282159239) (lf 112161125400616) (lf 8560136024794692288562) (lf 12282159239)) (node (lf 12953526455) (lf 963856088607408156) (lf 12953526455) (lf 12953526455)) (node (lf 8120901717) (lf 860290892316508172) (lf 8120901717) (lf 8120901717)) (node (lf 17249050845) (lf 8560090965708674318344) (lf 17249050845) (lf 17249050845))) (node (node (lf 188431) (lf 1135009371618508858) (lf 990899677409542212) (lf 188431)) (node (lf 16980091037) (lf 6862999539014284247086) (lf 16980091037) (lf 16980091037)) (node (lf 876645) (lf 118760074313764) (lf 876645) (lf 876645)) (node (lf 3408145) (lf 828739304498331660) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 990910671452045332) (lf 10134560903)) (node (lf 10994736881380117200906) (lf 783705506442493968) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120410416439435) (lf 9298077853035035983936) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449927727) (lf 990895278490615868) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745222791) (lf 810737552788455440) (lf 6789203551122010554406) (lf 11745222791)) (node (lf 33538930286613) (lf 1116978477548240924) (lf 33538930286613) (lf 33538930286613)) (node (lf 925713) (lf 105015306608690) (lf 925713) (lf 925713)) (node (lf 13872528070710259286072) (lf 127558314983528) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1269787) (lf 927848737299611694) (lf 7748515317645549535288) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 98962489376808) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120410684874907) (lf 76973062479884) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105591) (lf 8560136001704948105224) (lf 2105591) (lf 2105591))) (node (node (lf 1564815) (lf 963882483530252364) (lf 1564815) (lf 1564815)) (node (lf 11806492703664705568800) (lf 6863008549512073887796) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990891) (lf 882796792805621798) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 945832894810177548) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79174032212100) (lf 3211625) (lf 846770192460890148) (lf 79174032212100)) (node (lf 11142328850567594852366) (lf 8043618164838932889616) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7315497029) (lf 981896874993287244) (lf 7315497029) (lf 7315497029)) (node (lf 16175194345) (lf 1004421477313478724) (lf 16175194345) (lf 16175194345))) (node (node (lf 3422724115) (lf 1080971122617221136) (lf 7453331373773036159014) (lf 3422724115)) (node (lf 65424633258007) (lf 7084369465202851627036) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133264076883) (lf 860288693024784392) (lf 51133264076883) (lf 51133264076883)) (node (lf 141303956185273) (lf 1044909887320129544) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8043618171440365453450) (lf 927840490224205876) (lf 972878681830260792) (lf 8043618171440365453450)) (node (lf 35738222026805) (lf 1080966172666970152) (lf 35738222026805) (lf 35738222026805)) (node (lf 51133398229021) (lf 122608834625556) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067553) (lf 1044909887589253128) (lf 8658067553) (lf 8658067553))) (node (node (lf 303139) (lf 1135020366734786638) (lf 303139) (lf 303139)) (node (lf 5704884293) (lf 927840485727911988) (lf 5704884293) (lf 5704884293)) (node (lf 1892455) (lf 882798991828877354) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 7248052244) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 846777889042399252) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 1117024659922944112) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 581641) (lf 918834385984782390) (lf 581641) (lf 581641)) (node (lf 108807751488355205487820840) (lf 909832140035276850) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9887797105876965343236) (lf 3391869) (lf 891820483057057828) (lf 9887797105876965343236)) (node (lf 1466419) (lf 7896134284241535614992) (lf 1466419) (lf 1466419)) (node (lf 5302214727) (lf 1117005965339394126) (lf 5302214727) (lf 5302214727)) (node (lf 16980582581) (lf 972888583004946506) (lf 16980582581) (lf 16980582581))) (node (node (lf 10182981059645553156100) (lf 89620667432988) (lf 846770195682263082) (lf 10182981059645553156100)) (node (lf 35737953558569) (lf 8043699236229295472668) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002144061571270) (lf 105012488142856) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732019261) (lf 8117315064743311228936) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 990879889489084556) (lf 1135007172595253302) (lf 1044938474891575356) (lf 990879889489084556)) (node (lf 12685107357) (lf 131948912214056) (lf 12685107357) (lf 12685107357)) (node (lf 1135028616763637916) (lf 122607894986788) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3318163) (lf 6936741460621285212172) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 103361341259796) (lf 2483200005)) (node (lf 31338833158153) (lf 819734300642836496) (lf 31338833158153) (lf 31338833158153)) (node (lf 58829040082955) (lf 918836585008037946) (lf 58829040082955) (lf 58829040082955)) (node (lf 16846250155) (lf 972882535221231672) (lf 16846250155) (lf 16846250155))) (node (node (lf 13758603405) (lf 102265520676922) (lf 1044953867785797668) (lf 13758603405)) (node (lf 8929061901273753084066) (lf 1134986279256850448) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 647185) (lf 1135024762163822678) (lf 647185) (lf 647185)) (node (lf 16712130791) (lf 1004423677678944344) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563860617) (lf 10939531304) (lf 882803390747803698) (lf 14563860617)) (node (lf 136902151184565) (lf 9298140883638609985564) (lf 136902151184565) (lf 136902151184565)) (node (lf 1794139) (lf 891817738975625228) (lf 1794139) (lf 1794139)) (node (lf 1153060609606779068) (lf 7453313342881852227592) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319067) (lf 105564055699520) (lf 8560280150977884684358) (lf 1319067)) (node (lf 516155) (lf 819750795330633774) (lf 516155) (lf 516155)) (node (lf 942187) (lf 127556167467044) (lf 942187) (lf 942187)) (node (lf 3178773) (lf 7969840193544191967244) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 765703198936973348) (lf 13355835527)) (node (lf 15772115115) (lf 810727104206766096) (lf 15772115115) (lf 15772115115)) (node (lf 8634058123378647646346) (lf 105559559405632) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194319) (lf 105015977803836) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 878304191582781456) (lf 7969795171841569341478) (lf 1187857)) (node (lf 11363464596172608782356) (lf 7084333436405832597532) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 63228026216531) (lf 115461539487826) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130793) (lf 6789032397843495747592) (lf 16712130793) (lf 16712130793))) (node (node (lf 6107144219) (lf 107214061436974) (lf 882806689282687032) (lf 6107144219)) (node (lf 138001394393267) (lf 918834384642424872) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675162) (lf 105014500835348) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056439) (lf 7969876220142187741192) (lf 2056439) (lf 2056439))) (node (node (lf 4362346525) (lf 112163273048140) (lf 4362346525) (lf 4362346525)) (node (lf 12953526433) (lf 7527109350565335220276) (lf 12953526433) (lf 12953526433)) (node (lf 1990819) (lf 945860936248999974) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 8560280119092047478796) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2885902347) (lf 3342701) (lf 945853783786012708) (lf 2885902347)) (node (lf 16040452267) (lf 7527136352371890192400) (lf 16040452267) (lf 16040452267)) (node (lf 7315496973) (lf 963882476886474828) (lf 7315496973) (lf 7315496973)) (node (lf 7986896947) (lf 1044942878508122180) (lf 7986896947) (lf 7986896947))) (node (node (lf 82814444134824463330082835) (lf 89620666974236) (lf 7305793449980110340134) (lf 82814444134824463330082835)) (node (lf 93696104730989123407757334) (lf 9150404801462079504412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51132995624981) (lf 882780300131205128) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615723) (lf 828737101985251336) (lf 8389615723) (lf 8389615723))) (node (node (lf 33537319477269) (lf 98966986031156) (lf 7305793462074738245692) (lf 33537319477269)) (node (lf 68723570860085) (lf 927847081589604392) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555767837) (lf 118760074313748) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034753) (lf 846753699786293260) (lf 8658034753) (lf 8658034753))) (node (node (lf 1368227) (lf 13087014996) (lf 1368227) (lf 1368227)) (node (lf 125357547602052) (lf 981883681256456244) (lf 125357547602052) (lf 125357547602052)) (node (lf 108203214782563847118569510) (lf 945860936517435434) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3522863) (lf 846767993437601812) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335435) (lf 3277117) (lf 945857082320945172) (lf 1335435)) (node (lf 127005338427527) (lf 702640709391581200) (lf 127005338427527) (lf 127005338427527)) (node (lf 729157) (lf 1135007169977679926) (lf 729157) (lf 729157)) (node (lf 1117024664621465828) (lf 1004423675128807474) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 86321394720907) (lf 3539325) (lf 1044942872669356068) (lf 86321394720907)) (node (lf 32439284424723) (lf 9150512881256066826256) (lf 32439284424723) (lf 32439284424723)) (node (lf 131405532684431) (lf 117654187327572) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135043461781422260) (lf 111063493083210) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 3691175943) (lf 1134996726765027356) (lf 7305739413381651562546) (lf 3691175943)) (node (lf 66524816023605) (lf 9298077833243826683932) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798001593970114710) (lf 76972189450252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227553852) (lf 6936741458422261956616) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 990895282853224588) (lf 927843788759089210) (lf 909834884116725828) (lf 990895282853224588)) (node (lf 106115557138589) (lf 1117010363385823272) (lf 106115557138589) (lf 106115557138589)) (node (lf 778331) (lf 107758515421220) (lf 778331) (lf 778331)) (node (lf 3457291) (lf 8560090967907697573900) (lf 3457291) (lf 3457291)))) (node (node (node (lf 13221568645) (lf 3293515) (lf 990899676335603732) (lf 13221568645)) (node (lf 10920940896786378440712) (lf 927820693310341136) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 99740291233316286277107722) (lf 102261024522298) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429788193594314408036) (lf 105015709368376) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3154239499) (lf 136350381572163) (lf 6789167522324991524902) (lf 3154239499)) (node (lf 1482805) (lf 819740897712603164) (lf 1482805) (lf 1482805)) (node (lf 794701) (lf 1117024657037197408) (lf 794701) (lf 794701)) (node (lf 16577880247) (lf 118760074477656) (lf 16577880247) (lf 16577880247))) (node (node (lf 14564139169) (lf 136350381572136) (lf 8117513246216660074546) (lf 14564139169)) (node (lf 1531963) (lf 9298239962830412316700) (lf 1531963) (lf 1531963)) (node (lf 104576584825607806998102042) (lf 1004418175020449804) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1056863) (lf 8560117987306438590472) (lf 1056863) (lf 1056863))) (node (node (lf 1826977) (lf 107215269396544) (lf 8560262143176444936274) (lf 1826977)) (node (lf 1564859) (lf 9150422825756193669166) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 860280998456541222) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 7453367388276404027404) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 882796790993436708) (lf 7305658333200028598407)) (node (lf 1548429) (lf 7084369458605781860368) (lf 1548429) (lf 1548429)) (node (lf 6241755211) (lf 981890278326222912) (lf 6241755211) (lf 6241755211)) (node (lf 16040911055) (lf 909834889686761540) (lf 16040911055) (lf 16040911055))) (node (node (lf 79724190736521) (lf 918841536031588368) (lf 6936804525309719674918) (lf 79724190736521)) (node (lf 12685058227) (lf 6715425576528734748700) (lf 12685058227) (lf 12685058227)) (node (lf 102158438020456222074355730) (lf 860264503768612872) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905775456441) (lf 74769206771720) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361547) (lf 1135002774548742190) (lf 8560181064089500958776) (lf 10537361547)) (node (lf 138001260109979) (lf 1080963973643681832) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555817045) (lf 105015708942356) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023663) (lf 8117459179931387346952) (lf 2023663) (lf 2023663))) (node (node (lf 6510092321) (lf 1135019267223158860) (lf 6510092321) (lf 6510092321)) (node (lf 581699) (lf 9297996781644673400884) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 1004423674323501094) (lf 7047258181) (lf 7047258181)) (node (lf 3375401) (lf 97859890610196) (lf 3375401) (lf 3375401)))) (node (node (node (lf 10403029131) (lf 3539313) (lf 846777889042399268) (lf 10403029131)) (node (lf 96218744414351) (lf 864770299735310352) (lf 96218744414351) (lf 96218744414351)) (node (lf 59929625468941) (lf 9298140910026889052236) (lf 59929625468941) (lf 59929625468941)) (node (lf 2056435) (lf 107759388057668) (lf 2056435) (lf 2056435))) (node (node (lf 14161240211) (lf 819744752848519196) (lf 909818391442309158) (lf 14161240211)) (node (lf 101717107859607) (lf 8043618171436002656284) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972254741) (lf 1004411577682149384) (lf 48933972254741) (lf 48933972254741)) (node (lf 8255135803) (lf 945830694041714696) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569869) (lf 864791194952532022) (lf 8117450201319434911804) (lf 51131384569869)) (node (lf 68723839311901) (lf 1080969471201902632) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718556749) (lf 122610311200788) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249050873) (lf 76973061865484) (lf 17249050873) (lf 17249050873))) (node (node (lf 55528894308389) (lf 117660831187030) (lf 55528894308389) (lf 55528894308389)) (node (lf 127007486173319) (lf 9150666023434607001652) (lf 127007486173319) (lf 127007486173319)) (node (lf 15638257831) (lf 1044940128319766570) (lf 15638257831) (lf 15638257831)) (node (lf 3326259) (lf 1044926379994693652) (lf 3326259) (lf 3326259)))))))
set_option maxRecDepth 524288 in
private def p30755 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ec15d425983f20962204c3e7081110161f3840488030f9c200440387ce100a22ac3e908a9115e1f4845689d70fac27545178b4e145a28cc5a70a310f6e1de83daa5e3195c8f0455b8b4a156a2abc5a50aad15562d285548ab316942ac516387d2458a975c3e725d54b9619992e4a5670fac95952038b4e480a918c1fb246148461e092108c8f07dc32352ef8bd21a7a112c6090449212e2e4869e8fc322243f0480d901a2184425480991122022976c16103291ef642b87bd022d0a063b3828103a54bae02e860908114ba60fd87070e020af2065c0cf0196009a973c5cb00364932972c3c10d76049c18452e38b3a1df42d65257898a495a970c37125bd13a61f584e8a5bf15dc96152dd82d603140e952db8eea168496b84d5109a213c451889910b2211c93781a30a0d4b663ba852d0aee24a40ec886303061f1e41887c6a587077c96152d782b61bfc26a853aa5ab079c0a152d38e0e0d921fbc03f07ed4b462d38534a59f17fc31152cda352414428091c4a597195432985d8a58f0f0409383049db72174443c889110d24a62ce81d90aee16b247cc8f9125a24e476d89289ddb3d3c76e81791ddd3b6e1b892c29da34b1c76d817d02fe3b4276dceed02f23b6a964c5ff0c3d4b1e7738ed902f63d32274c68d09d14b160af80a3032913a608084e89f6b3ed47bb84f91f614b0e2ce877d0b5a49041e652c187d218e42ec5205808248121b3c3bf06cd4afe0db81c102850fe624083f8a57b06fc0e68142a5774ab495cc1e10382066295bd2b1256b014411352b38b4a169c27252b18c0e180c3b352af84a20d92152c1f505494ab60f081429fd71c1c1b34c3b98763f9c27a8fea9877140427c90b0963b313458e8371187548d63c09234a5571e0c1ed52a987d613a23cec8570f394a9e093830aa54b07dc2ff8222a5470ef40f483a107b54a8605e827086d30efc1b4529f877e1c1c1b4529d82c2066a94dd291252d4a66330865d0bb14a5e0f98073049d4a5694a91a9083a466294ac429082246d2949c62d03e601cc934824f252344643d0528f8eae1d34379528d8eda1c82945c1290a3547b61f0862f23da4a12944c03525054a1e0db81c102894a160f98079049d4a0e2f183f0a50311f42f1862d07ba07cc0398035049e1f9c1f8483790ae20da93fc1b70382052a93ed201022549ee42b87bca4f319c43378766a4ef07ec09280f9044e172415c52758e6a1a82939c8390f7f208c3df52718b8e172438951e38c12478a3aec1090305087e3ae8759043e0a0a937c52d0b5949b63c18736a4d71dc41e5526980e6488a933c5e50c5a07cc0398209049a44643e75265a49e1dfc3b3526387ce16a42d384088ddf1b7c3778766a4c301e412647f991221fe292fc1e7029b03240754149829206e40a6525d820213b217ac3b905e948f61da923c844b07dc02e827b0449496e17c91e2a4b3020c229525789a212e45435255904a1fb645187eca4a706f40e780eaa4a3216c3e1c8990f8548ee356923aa49f1c0c38085d8a49b07dc11251e383ee478a925c5e90dd2187a924c7050b161cda923c1570a794916326820d04e112962d480d30949490e0418456a48320b442fc86110bd48fe1dc8317247b077c1e7523b877208343268271035e0bda91cc6ff02b60d3a91bc3bf0e1e48d63298766a46716941df87110ecd48c634681010571067e33e85d90d6e1a8a0cec19d036e067a90fc5bb243e1912917c5e1040d48b604485cd0b96171c12c8165004d224e3e8879b91261e6a909d2130bd245b2915c4610c8948a63838766a44f21cc3e9522584760812911c02b08ee488606c8096a43f21c44488864840707bc101420983de00cc104521d8c56190290dc62d0c8148660f08146a42f20d4439c88110e548562079150a413014c20a915a8fcf48243f352138bda10848a852118d8a04cc184520f884245b2906c40b22b5482e0f78208a41322444195207802a00340375205890e0fe2901c6c50266146a900c7d50f7721e43dd483b907622443d051ff8dae1b843b343f580820fd28fec17b08fe0272376c7050aad1b7636e86ed0ecd47e61f491f88c8f17fc17f8059044d190e32385af0c8547ee31584690c8947e631c808d08a947de3878364a3eb1764332867f0ecd129633184a48fbb16a425247998f321f728f9c891107547c61f283f8907f0f9441f511991221f9a437c12903a5204e3cc8812908b18b431591188f271e4c422478f8f1e21ba3fdc7930ff547be1f283f6a3db10f43cbc7970fd547ae41d889110e120fe2f683f88f2f1e5c41f47db91221f6a3d8c87d0f6147a6097812b004d479e0928123004d479638281630aad478e02e8226a3c3169422184a4879b0ed41e646a7810a09d412c46a18d4e17043504c1398260c7c188831d16c1304e8f08c1306262e028f0c31506422d528efd1df09de13ec8a751dfa2a213d48b2516382be058c22b514da3be458c23e914ca3bf11ac2339156a3bb11f48bc51db8376070c0cd51d9881e10a42128f5ca3af10ac8c0420583de08128eac4d5139d474e3aa874d02c20d9a8e8c4cb096a31aa8e6c4bf098612ac54d50498082473276fc4f109f64122016c02d1dbe00ac0178f709dbf00b476f80331da100b60168031006e3b4a8e7d1cf1faa11ec8e351cf88fa11e47e851cd89060fe28e5c1df0795) (ReplayFast.packedGroup 6 0x4eae0aa86fb069d4ea61cc929ea74f1b0c18653a58d66048417b53a38afa06129d0c80910314e7e2be8b9aa73b47a401382ab06114e6e1578366a73315c42b58cac9937132c64d5397a32a3eec0bd90349efb05f40bf8f7ca72b04cc28f539382ba065207dc0ff01f6074a9c8c5790af6158459b51cfa39e469a9c7c5790af615cc596538d866a050a9c5c161072606529c4c3bf02c2074a9c3c16106d1326e2598c9aa70b198c06984a6a6db04849b65383902e209a9a1c39b26854b5e0ef92d6a7031bfc98b4a9f953e2ad425b8c96953f13342598a9ea6ff05847f5462782ae15ac3ae46258c4a16f4313534782c24d1a9bec04504314dee18286bf05754de605b8194a6ef0a6491c5375826614729b9c1290a3949862d692610e414dc61f583e90aa94dbe0b08198a6db1acc17a536b88864d9a9b4c16703a54d9e3a6875126cb15649b1c1c30fb94d863e38184a6bf055c29d535d838615629adc7ab10714cde1df9336a1233d34878822d21214d6601f883ea5ff1c1497f5357a1ea08b484a5355824e051a9a9c5bf0b9e1a8a9a8c5e90d454d3e1e681850f8a20b29a6c25104c14d2e3338294a69304a428f534784a24a7a995c15526554d160ae815f004d4cae1bc932aa687058494f53418bda1a8a99fc74f0eae1cda99ec645253b1eac43b419b816e4a740cd873702be1c0c99dc25904c14ce635e8766a66f1c2c1b386878d0e1d9a99ac65104dd4cce01a809aa66318dc12c532f8e1e0da2996c15506e20612985c37f26154cae37d8350a65317b48f7486f8b4e21ba993c86d104d4c960b192fea647010441f532183861bb298fc7d910714c760e48142886b1bfc21a853c8c77094c31d531ba3d20c2a98cc7110ab52ffe05480a1004d2fee09383088f8f1f1c44f4a5b97f62ffc2668a5aa62f056c29e5315837607240a253138bfe4c46028924ca61f19643394bff85222ffa986c5ff24994c2e3b883cca613058c2ac53078c12101a982c1c301d54c0e0ab857126031be429e4bff97fe132c5fd52ff8886156297ec5e525ea489c32252fb8886129297cc44325ef05b43888558a5bb075c96dc77b07994b5e3be83cca56f0524957c12706794a9e12f8492a54317a43115289815e124a43fc82f10fd4a0e027806ea4ef1944138526f8bfa188a935c38d0575217637c853a909321744248506a4c321b442d5247892612342218592a47f1f3442c404f809a013c0e947b580121ed291dc1b510cd48d632b84a6a45f195c33948618df221828fec1010d1a0aea140c3c3050147b635592daa3970f0495348ad83ee4ada455c31b247522a63ba926e914f00c48fe48a58b4a4b72451c59f25ad228623e928891331c0c91a489780f247b21fcc3e907f122461dd92a091130f0c9574881824e49da1dac3b524d521f61ee928290f718bc93048618b3e491a42bc1ef245d214e3be923e854707d4151420183de08021e7c3b5079d09be1dd826e849707cc125424f83e6093a126c1f3049911061f0844085ef0ee417b421983e2086210bc1f1042d09c61dd827084d70eec135443d87c210f2179c3b905e50bc61dc82f084db0eec136420783de081a124c1f304910a9e0fa82a690630ed48e543cb876a0f2a1e4c3b507910f1e1da83c687e30f741f844dd87c6137226fc3e309bd14f62cf853c8a73167c29c482f906220ba40dc8311035203e418880e8fef20c43fb47e590621f920dac86103691f1643087c49047218442947b390c21eca410c82310411f6641187d88f57208c3d547ff90461ffa004c85700111ea642b87a880f721f403d487990fa21ea3f9c87d0fe503de44480f690072224401484991122122436c899112d213e44c884e902f226440b47cd91461f323cac8a30f292136451884c902b228c40a48059146201240fc879103d204643c8810907b220441e481d910220723d2c8810f491f2e44887ca8f1b22443c64841912221023a5c8a90e9521ae456874a90d322943a5486791561d2a432c8a70e951f36450874a8bef21b42fb45bb90ce16ea3e5c8650b751f2643585ba8f6b21a42dd41b58f9a06d23cfc7cb03691e563e481b481ef1ed407b407b8f3e01ea004c79500111e463c880088f1b1e3400452e38926115a1a7c3b7069d0d461db83508a7f167c29f453b8b3e14ea283c5a10a0d14262d08508a3a313048e8443f87c210fa21dc3e1087516b62ce85ac9dbf13fc76f52d383be4b8a960c3bf25a50fde1f283f68ddb169437652ab877a4aaa95ac1f7256948161f29204a517169c94552a383f24b027f5c3bf1fd54a1619a92a2a4b7182492d523d8efa48f210fc62f2509033e067821ea4b30fa492c525d8d1a4972921c3e924854bd62f28208a4730edc91c43f587ca0fd2979c5eb23dd47de1df91f6a3cb162c8f2428387860a0a254c5a9095141261f490488aa716942a943f387ca0fca22cc3e908b1114e1f4845288a30fa422844a38b52128a250c5a90941129e2d484a6860f0f04183430b87820c2a186c3c1061913961f584e486d70efc1b54365877e0d921b1c3bf06c5089e0fb8226844707dc111422983ee08a2353c1f90d4d0ad60fd82b4857307ec15c44ed87d613b2273c3eb09cd08860fb8220880f0f9c203451f8b4e147a28ec5a70a39146e2d3851a860b0f04182430987820c2215ec1fb05790ade0fd82b68577)) (q (ReplayFast.packedGroup 6 0xefc1e093eb8d060af29f0c0ef01e236449f48daaa7b701cc03a8ded1bb6397a6c5cd8b0bc2177c6ce4d8b9cee179c6db4cfb8652362c67d534b8f1e185a911c317183948061e083bd06793a362e7869e9cb30efc1e083c30442005c15e85c90445379615b82b50b92005c1144d57877e0f049e28e0e99f7355c67d8e771d1a4f0c2088d109bc3020412c4ddd80e6025a67dcddd19f64f0c67a4cfb9aae103c9e18cfa9bbb355c20e84291cb1376e1df83c31baf18e404682589b170ca41e083c31b1616f41114dd599d60ca26e8c00b23e1373693d81149b9718bc21e4dc78f1a1f3c1034d8b9b160ca2449c8930409370607782cb2401362e1e083c323e2002c1104d5787820f0c304805d045133ae1e083c325490ca61948d56920b1794905922723f51c6600a80b88be70fc45a688388a131f3c3eb87d323e61ea4439843d012e12f432043438a82490a194c5f327e2362c01b8509057e072c0de83291bba14046e685ed07ee0d0c3eb927b021a05f46e582e102850ca62f993f11b1600dc1948509057e0d0c3e787d70ff249ec086890519d61c6417082dd0dd6372c6e0837106fe0a9c2d8867527fa1a72675c9050be616f42f485ed1bc2373427c8dd7085233ac2078dd11b7f142c692c053080d1c6648283430f9e47cc2f98509077e0f0c38c8dcd09f2375c34093e905c61cd49fd8de1081e374428584e5255214dc2a0801d002e375420385c704b236fc1f78ccb80f218bc21f471986861f5c3d494010e3124161a187d70f5217cc6ed84ff1b9a50042f687199a4a0fdc67583f3090237546f28075244517ce9f88d8b006e142415f927d0687362c01b934b1b16142415f920a86530ca41a193f28653379469283291bc21d943aa83bd0be619cc3358477189517ce9ed8d8b065237842f08509057e355c01b920b0fa621cc22d85f18cd619021a1cdc71b820ef46ab81bd038a0db49f58195077e34940bc8af906820d0c1e08aef0542362c1948de10bc2142415f803724161f5440f8389120a0f0c56b87cf03de332c1d98de527b61c643e585f10be64f829f5cdc71b824fac1a09402a7d7355c284836d1b8e0b8c6c583291bc2178415f803724161f5440f83bf077a0e0c0be8ddd280230b46e684ff1bb605049fa8b649b8f4fa46eb93eb1b8d500e12e8dbe9b8f362c1948de10a120b746e3823906da355c0de81c5077a34940ca817915854fae6c583291bc2178428482bf1aae00dc90587d724f64fc49f5811509f213dc6e694011bb94fae6c583291bc2178428482bf1aae00dc90587d702fa37749f584f91b9a50062f69204a7eb08ec67543299b164d2c6c58d57006e142415f920b0fae1f5440f85e927ea4fac19493fd07120eac6e553fd9b16142415f803724161f4c43993fd1b9605e40be8d251bba48146f28dcd27b64ffe2378644a7fb1cd46f28ddd27b6160432253eba4f64faa9fac71527ea0ca62f48d8b0a120afc6ab803724161f5440887d724f64fc49fd8dcd27fa376c27e8ddd021a481419453fd9aae4fec6e685e91b16142415f803724161f5440887d70f520efc1e186e70d3a0fcc8f785cf08b6003402082591a4a0ca49ee8dbea7f717a427f84f91bb6375c37393f98d021a72194cd250bd2355c6c58509057e05e46e582e11b8e4fe46ed84f309fe375c6e686810d3a1b24194823727a233aa9fcc5e90dce1a749fbc5c90c454fd66c58509057e355c01b920b0fae49ec9f88112a7e7097c6e553eba7d64fc607880ef1bae4fa46e053ef806e044a9f6c5eb07e54fae6c580370a120afc08953e9877e0f049f3c1010d1a0af29f2c03f23e14f6e31693db1b7d4f8e5718096a7c309b43fb886a97bf0dc45ef53dfa53a026a9eec07301354f6e1df83c30c5218ac12c808d1ba94f6638a86a4a79f0d04575c62d252d2b8e3d287d295c32b8c570837315d54806089920110ad4f360899201040d4f2e28593c78bfa101a5d6c67b01ea1372284c3bf078214249e28dc08a13362c9e583c10a120f0c5d683bf179e362c9e393cd1b96097c12d8d251bca36fc01992f5048e09143eb87d30f5221cc23b83bf077a191404d871502e20ec29e6c3c1077a2f441df8bcf037a07141b6834106e236fc56f825d03294f1e6c5934b8bca3792424c521028914269e78d8b109214246ed934b1aae4f649e685e1278d4f6627f8dcd27ab17b41fb53cd9aae4f546c58037279a4f5e08987bb0faa482a9eac3bf078203b407782b51b814d2e28481cb037a05125a6c7d92415203606b934a8a1321241878d8b279e4f3429086f1028214cc6f08ceb047610745a686b302424e944068508a7a72d2c18b8be2a7a317ac1fb4849a79a0ef46e38d8b279e072c0de8d570286051c29086e70a66378411c8b47169a2d2c5a786b302424f4442493291b99212628084f910924b4a9e8c03f084237329e7d3cd07820ef452d833d1b8e0c6418d8b46a7974f249e58dc0a79b4f246e08d8b27970b2c6ab53c9877e0f049e253c78dd237829e2c683056d4f0e1e083c32783014411053bf86fa0ed29bcc1bb03864de254bd3bf099a12cc54b53bf955212dc64746878d161a1a9dec6ad05320c5417947238df61c8a9ddc03704014ee60e0855aa76f04a40a253b5810e01f424653b382da1c442ab52618ede49829d8c0c5018e009a9d7c15f02ba4eb6036806b004d) (ReplayFast.packedGroup 6 0xb1c5ec834118011ef62f3803b077e0ef41698bd917c60dc490587bd0fad185e1e083bd176a356c27f8e1b0c2e38143c7c6eb0679185e6ad84f909fe386c16985e700760ca411582070fa61f44439878f1772185c5e7c7151c4a18b49ff461786521a8436486e71c4238942fa866b0c2d2ee670c86811bce376c6f08e251c2e18a42df846517712ed62f3803b06520efc1e083bd058e2ed460080ef09f2140427f8d0505ce08ac5e78bd1040e0dc4688c7d724f60432682c5e700763644688920b0fa621cc6824d119c7e3ac475f8e030d021bac6888de09a0b18ac2328d049b2336446ed8de11d2e38cc2df85cf1b331bac3514d919bee37a46fd8df91bea1a041a186eb1a2316fc3514d058c8a1c5412e8de91bf2300e37586a09803179c01d8d591bb637846b88d870c5216fc2e7846524161f4c4398bb9a7b219125dac2c706520efc1e083c30ffd2ebe417888e8ffb1e746c88d9d1a424f246ca93cd0ffa354c5d784f909fe36ac6d786810dd61a8c0a085e917712ebe6cc82c91b3a0ca41df83c107862ed46c687ff86822ebc3ff8bce976b366416480ef1a092d161e18baf0fff08345a247fd9aa60afc6cc8d951b2206f40e280ef00722ed40b88199067204343dc87fd10e6207438a8dbb180636341a083868ffb3aac6dd85e3007203bc1ee832903e20d0431687fd0d3a16f42df85e91b6e17d43ff867b1b560d0c6d3846500f2087c44b87eb092a0024021804b080a368a1a1c48506851ffe15387ff0f911ff601c80ef0cea1a041538dab0ffa13e46e64bb59b32365468884ff1b5e1bac5da8d8d1bc2171c2df81410c462ee667384291b6d2ed619483bf07820f0c1a08bb515aa2bb6576820d15812ed61a08329077e0f041e183bd02ee05cc6008bb517722efc1768cc98eee1b3c604c88f105e0f3a600cdaf1b2a332419483bf07820ef4132940b180230243bb8141079e2d4c6738829046a221c36a540b86520ecc175820d036a20b41df83bd16ca2dc49f8c777079d344607782bf27e216dc2d88dbb1a2236629f8cd99057e03bc6828d8d068200e415387ff27e134166ed8de11b4e36ec31484650bc634129f8c8391b764f5e237887ca79b097c69053c99a423644187825f1b320b8c160832905ce0efc1e08bcf068209746c64eab9b1a378467ac5bf0b9e1a72601c5e31bb637846d3862908ca191256fc3bf07820ef45e78bd106e22b7a578c3bf07820ef45788c0b06e2300a3ced3e90f3a33d46ce8d211b564f2415f82df1aa64fc427c8d531b3209746c68dbb0c5a34462378d0580720efc1de83f1107220d43df8873022a19141bf8379185933d63ce8d9d0bc636ea3cec79d0bce21162f28e7c8f3b4fa4194884519ea00ec3ce8d051a7a347407884f9244e4f346964d059a0a34449f48eab09f203c401d8329244e38ec9e6d41104564f32688c03b27d20ca49eb93f1281a5044a0a822b045a3444a05920aa82b4fa4a0693f100764f32a06c4ff09f21b9c75253d780764fa419493d709f217a434192270d3a38d4a0887150456081c75887d310e6503432286290c5a37846fb540d88de3ac29ebd3d7281a00ec1df83c127e2504410387d724f620dc08a83f102e2116ca0993f70579504e007801d017150461df83c1057e4f12a05c03d00de010ca05540d80760ca41e183bd04560a5471f825d0cce37a4237862d242f0fc490b8640a7af00ec1e083bd27e20cf415f93d6a8170f7419481f1077e0f043e787d70f1a49ec41b80710226043c1f882bf02e2116c15a800f017136061bf8b649a0b0efc1e08d811a0a357ca0582bd001e005ca068141282550360e581bd00de0512a05cd051abe4fdc378841f1aed4fde2e093f69a0b097c194822b1ac60b349f48d730d0600ec1038d8704ba3564316846f0bd21f4c43987d7106e0fc432284f10e2a505c6bb479d99ea1e74a0a8d1c8f3b0ca4a05822b01ae33d401d93e905a2081c3eb879d281a5044a0c84f901ce3412a0cd3f1065200ec11582d127994fc607693f0a8230ca401d822b05a2081c3eb927b27d234f407884f90225502e67a884528165044a0a803b27d20efc1e092271c6a13e434182b7057e081c3eb883707e211bc71f54178dce1a72a0ac0e72827108c671540ba81650466969227877e0f04913540b865208b40738d10a44f1a0c16e82b69a230f041de8cef1a221ba416e833c99eb0a5c6988d69244e502c06b8297244e00dc1948d5705ba38b411582070fae1e74a0680e719e950360228068a81739f4a05825f1c81502e01b93e91cca0efc1e0920b0f9e1f5c3e9911924f621cc34182bd001e0074a05817102fa02e4738845b090a397ca06940f84ba37b2a06c62d0c8a0de410f540b81e20432a04c2910c4137861df83c31bc121162108297108a489e15f8d56908b0ca411782031a620f0c1de87d70fa649ec439842f19ea211433380e70529211673e93e91cca0efc1e086831ad20af401b801d01e200f40738113021a13dc0b88e710172121422d825d108a19026eac3c3077a0a52675d2270c810ca667583290eca1d546ea867307860ef4a03c0af052950166948ddb1a750ca61948dd527861d943aa83c3077a494c3398294a807088c2de822127fb002c8f753fb87860ef4929829499f71a0495449058e362412675c32919d633ea9fac5cf04b14fce373861ca7e3))) (q (q (ReplayFast.packedGroup 6 0x169468e4d5b8d061a926a4c5051d21350e0619334821f49cc0874d3d9a7a2a5e2d485a7152d34f61488c909a77108c73d4d3989f234be6938eae992334bc2d485a7192212cc6594d2f8996169c2d48c8f096a32ca695c77b079134a699387209a4f1a049594d1d87d64972682cd3925d6349a662c0530805307e5968c058ac62c9a600c71102da0da25ecc5e3242d2f3e02e9306978316742ba88a91db61b3a1cac3951fd52efe3c286f297771e049144bb9836e4c125dbc817069d142603a862b0a112ed62fe84049767025c2678640976349ec0874b698bda0fca5b0c75f0ce52d16382855295ff18e422b45f188ee17c256bc47701b2027240fc07508d6025a3ffc13f0272074a3fdc58f02c616623f4c58f0b321f6e0b1855a8f3f01d4315879e8f930be411347bd8bea4df23cfc46b087919e617c82b88c2f105c7e445b5882e42a22d8c417208914fe93e92f4892b04a428c44418d8a4e5221bc25502d20d8a10cc0f5058e0a9c10c920a842f00dc1a080ef049e1fa488c87fb0f9e0a9c2d8920a80f7179c01d920a80e301c403d821684331fe43e7421784be34c203dc0710ffa1e7419481cb037a00ec2f3825f1a56347416580ef00f634a410b8d2d05ce08ac10387cf0fb61fe415285b50cea19ec10c8d3d0086012c69b8147077e0f0c28584072552171c00e8258842f085c28084ff1a860a8c6a043838dd6092e17086a0842f1e74695807b1a5203bc16585e700760f7419483bf07820f0c1708bd317b22ecc150820d040e1f3c3ec824a80f703bc1658cc50bce00ec1ee821700f60e0c1708d2c87070ca40f883bf07660f041e183bd05ce08ac6028bb7181a081c1a48265048a0ea41d587d700122bcc60f804903ae4c2c3ca882480f70ca41df83c107862f4c5ec807b1765085e07782cb0bce00ec27c850109fe34f46a18d410d02085c69682a385c21bac93a421786520b9c11582070f9e1f6c3fc91f3054a0a8c2db85b5042e08641228043009634dc285840309ca125429b8541088234ea1a1c1d7269d05de374833c80f709142f3803b07ba07c410682111b8d01de39a83b080e31ff43ce80711c1239046b18d2f0076179c165920b0fae20dc72b93d700ee09746f540779ac613e4723868109fe392472b803b0bce3824165920b0fa621cc3e791190fb20f7419481f1078218b49ff871500f60b8c375869d0b7e17a403b8e511c8a08bc2fa821f08ca1f2432082a10c1e2d8203dc4f91c8e1a0427f8e490076179c165920b0faa204419486a50d4217a436486eb1ca238a4117817680ef13e42808e4706863932038c7fd0f3a06f40e2807b1a6234ac68e81950076179c163920b0f9e1f5c3ea87d30fb249ec41b887307060b8c21b8d4d0ff203bc15386750b6e0a8c88c83dd198a0ca40f883bf078601dc694940508ca0e141f886410e2a13fc6a086eb0d3a16fc2f482591a9201c4307878d04222efa21bc0ef07ba0f041e183bd068234a4a02853f1a9a0e141b98ad7086e2bba29fc341280a0de41c28d4c886f0a84125438588ca18ac322424b865207c41df83c304950e0e07783dd15be05cc1c28341070634a21c2c329077e2d121c1c32903e20efc1e183bd05420dc45d8824b842608443e4878d0c5201c412c417381de043203dc7fd0f3a01ec0b9879d1c1e0b1c19483bf07820f0c12e87ff1bd905de173832682e735a401b8e0f058e335473e85e524161f3c3eb87d50fa644643fc927b10e6503c03bc81f01de0ca41a0862d00ee0a8c125820d0f7901de077832907660d04316824b049e0a9c1c28387054618fc133826500ee19dc33c877b02ee0bac91d407b8076179c30b82bf05c6482c3eb87d3106e21cc03d8d5b02e60e0c27c84ff1c32386c34086eb086e2f3c34e44378bd21084710438387e211bc71241738076179c15f920b0fae20dc6f381731bb60fc470b84651c4901ee01d85e7057e482c3e988730faa207c3e787f922321f6403d8437070609746ac438386820e0c12582490b6e001c153438386820f746c3862d0706093c00382a287070ca410982ed05d609941338341198e07c41d9862d049e1f2403b8679070618fc1c283870ef6075c91d4383865208341a0879f07061dc4194821305da0bac13282670682087c6b88cc703e20efc1d9862d0e361c5c12787c91af6219c03b867b104606d46b9853f03b6150457f80ab14dd1e7e1df83bd1b0110de01d85e7057e482c3e988730faa207c3eb927b0f9e1fe488c8329077e03bc27c850109fe05cc1a082a3043e0a9c2db86750496093c106826500ee10dc3cf8b730f7b0afc1df83bd1b0204323cfc71527fd10de3cf84370dd63afa21bc4370d391e7e2df8ec71d3e0d0c7584437861e0afc38a838702ee3374a0541738076179c15f920b0fa621cc12e84ff0a0213e42f38df71bf637e434086eb02e61a7438a8e0327fe18a431583431be905ce2f484211bfd01ee15f85e700761ef45da920b01de0afc1ee832903e20ecc1e083c3077a1f3c3eb927b106e04541f8817702e62da41b88c0d17820bac150821304221f2c3c68629086e02fc6f0807b199a1e7a5b4c329077e0f041e18b68976b0ca41df83c107862ed23dec2bf06520efc1e083c30f7a35645dac34116d330145dd820d16d11ef62f3803b1bb635c46c3920b08ca1f5c41b83f08c2f0efc30b87bd1ab6) (ReplayFast.packedGroup 6 0x503e1e5940d975e1b4a5e0c6ad178147667b591d91ead490602d8511080d48fe1aa82ba90631dac36747e7849a1f9c450409da5a6490441840998dfe48fa000c09d00020262a05c05317693ece0b083668b5716ac3694fb19f6611947d84fbd88ce3ef2a02c0f905714ffe0f18194a7cb014c20253d9800e026a449c02f1125086633d82188a7f00cc29f42178592085a284c4610a114b8e31892e2a42f076c90b4bc18ed62f0256bc02b15ad17c62ee85f09b8300dc6e053a383b24e8a9ebc32d26a947b629391ec915b4f0c4564fc988463f22757c1d91d5d17ce2f385f29c9b15947264e038bc2380a9e9c0330409383601b8e0c97770efc5dd43858bc60e129ccc56527314e360f4938c886b056c21a48a98b3a22a2922c3bb248932962c08ca48f7b08d43de53ab86f24eaa9a3c399268d4c2e0eb930aa5ff161c97f53258b124c92450c3dd114121ee0f9887a90631df441853cd819248d2942c783250947962d291e49bc710e46f1496f92de12cc4bb53c9a7924f344d78371123d4f361b9837f12014f264cc89c706f2240a9cac4150842425a126c0730c5a09329bec54108ad38062ef803b1c014dd63629374a6d317a437392cea6b717e42fd8766a69f1a0c16e86a2a66b17ac9f24bc18a5a2f02996c6ad05e94c9e0b1855695332a6426684b719252a6655584b315314c1e2e585c30c394c1630a860f12754bae02d84029ebb3d74211841723313d767ae840b1ead4ace0e081b9032d49f693e92b3096e133c64a52b3a4fa2a6c25a8ab2a50318c422c527d899a132c2598a9ca4e7180420252638eca1d7c2d381310a3a473602b81d2950f47345438a8d096e31aa543c4cd09662a1a92ed25d099a132c25f8a8ea4bb497455984c11519497626784c3190148a625b8c50a44b489480882c71fd1489616982c920f1485e1e392551121461e8c392171f9210547ac5217a42e461e2119186a42f3f247a95187885e105c8cd4fc98842102c7b04ecf8852104487e4ec7865208bc1158e3a912708b444980689d8b1a1c15d4ebd8b5203240e94eb183ee0f9c304924e9d5f15942d6446988d211e4232918688d345fc23491789d5716742d08cb49d3b0dbc1b88ae685af0a6416b4e958c7202342c6858b08ad3a4632d85d89d0b1d643ee4e7b8d061a7272bc08b0a92115a2f9c03b0be522960f388a5275a16949b44e5583ca0f6a728d1e70285388619c8146966313cc27f8e2096432c8425c8b309c9b055c723c1d9030939160eb932c9c7b11dc7654bad8a0a2eb2719c2dd057138a61658db0954715945514e25865e051a710cd271cd13866341869e983f307c5944e0d85a2081a6f9cdf31b260b4c7064df385960b246cd4c8d991a32a425d8aa697a74f4c5e94dd98b82003c8f74dd387a20cf26e4c251275110e620a84389b8b036424b866b153933b69fe8402887310e46764d3d805e34f2682c2f9067921260df81cd109110e66e28d051a9210e412f8e429b8b35246e984391c8636942f080510c1a34bc74a825b1be601cc31685f110e221dc88c87d9049a21f413182cb05a208846e282f91b9110e66a48e191a0a369421c85c90c1a17846ec4e199a92374c70bc0511c0937666978dd905a600dc0bc8e159a22482a6ecc5a70b4a03b407884ed1bb110e621c93d508423972704cba309662e42702c03d01ce01ba3e4c2f90572005c3e44dc58b4e16a46e24e038476081a6e2ce1525d637126ecc5a70b5237649758e849c0308e41034ced885e33b26ffc5a70b521002676c5a70b5233fc9758cec9b93169c2d48e3125d63722682c5a70b5234126f5c04123dd379e20c840f1cdd37862b88d858afa328a6b7c33f2501358e6a48da49a9705c46b14d3d8bc2489269dc1df0efa0f3c92092d29a7310540894d2f822610546b78d49085e339268acddf25d63a2a652c5a50ad615dc63d4c898122122a43ec5e1041120ce9ee935b10f916ae443886489cf14142d58c9e89af121492c443d8f2220f43cf443980a6498a089cd2f1cf61d8c3a985a70b4a19cc69c8c890872044c75784e72566005c2e4926308163a42089cecf1a5e39ec0898e9d08ca34f426b8ca51a2a10f4419887d0072361221ececf1a5e39ec2f181131d3a119431583e10b4e16a48f9843d092e3a4497580531bc6498c0f885ef0f9532966978d3a887334e40898e9d0b5210e46528c8a9a7334bc73d8d391b0932962658c8c991316a42d28c8919461d8c3a98673194934be69785ed1a963af41fb8db9a57a35ce37592d09a9734f40e681bf0a42141474881451a93169c2d48cc4994b12e465248358b920ae2089c5a70b4a044c75785a9106a116400e84e6906b044c75785cf2565044e6d58e011a7a16942d48d731a9649640418ecf08b6121424184590c5a3b1473d85c70b7e173c2f184f51a923614078803907e220e441a87bf10e6044c15f8db905a238f432286eb1b9b1c5434f4d498b4e16a475e84011a912cb62d28b2d194e15946564dc7865e0f6a6b9cd731b0936ae2d285a91b23023431c84589af71a0c15d4d739d9e35cc0878d7b1cf5360624084529af702440e881bf038e4f542298d1509023b140cb80eb09ee0364514410f806203c41f184f9021e22826b9c5a502e205ec0bc8ec51caa35c639a85929ac71c542c944538b4a16a42298451001a16fc8f84d1d8b4e)) (q (ReplayFast.packedGroup 6 0x24b64969109217608b47b7492d925a3c1c1178f1a925b08ec49654739e7610bc8b6487fa8ea51ca336c87f0cd953b6632831b181d53ae5be8b5d06322e92a74c1df03b22b0a657c6150c2632ba6e5c0791b953c5e78b8f03045e3db2564cf8d045a3e521d0c55f159107ae0f583a12555539e76a822f1db953967c682351f01538e85c823520cd53868f392d4925b41ac11a90ba91f323e449c81df1259537ea6f94d71e0a3bc41198ef6a9af535c11c822b1e31535ea6b8f3ea9bf537c11e8231046e41a2097c12f0445537ea6e905b046a4222a6ec23b045a43a22efc5e30bbe42eaa6dc5e10bca179c8d854d98c064932a6bc22f1e19535628a855a9e433c841178f08a9a7534c7a78ef9045e3c3aa69d4d3212608d482e54d3845a08ec87954bb8d2e188a5b7cb6f06e22b32449c04511250fd605783f4a4c73cec842822d21c92c8e9a4853487eb0a443ac8751051a0eac34d82870e6e0fd45f386930d2e51444ec94c1164538261b894ba964702ac07491870c02498c2908c5323a22c8c64d8e0903ae1854191944ca9a32d7c5d454cf96fa2b2c1b88b6c93b3533c25f84cb13b1533e4ea84c114192e7e5cf85290a622e72936c37124d9531e32d92431619508ea1184bf09962e22a11cba309822e1a931c40124e6508ca63854524c5321e30a8613190d533682084231ddd532ea6582350476415aa65d071045a432aa64d4c91e9e10847a154c9885e108c8c054c7a4e6508c00b84eaa90f1a34a4354c58e6a0b8a99ec62d00e64cf404b54c386e2269aa60c69b0d263a42a5ad4b50982132c6244b239646130425a8b1296472c6c2558b22a97f159463754bd83ce52c40a154bb82aa0d0aa5cc143029204a429a549f884210548a5544d8eee527c1e754238ebe1804a26946ca29b1d943b1942298a7314c265914ca96f1dec1e754b5989612fc631466d8ef619b2a59c77b0cda21fc96d54b18372072407554af8c1e19b2a56d4ad06e60dfc58054ad988e0dc459d54ab815e123264dcc9b197e12d464b54a9875e4922a53ca2315092ede5db932ca94b1d943b1863304b251fc04281d2a9470edc3568315053221ac407881b29434cb40d4c1a9069d294e2598a52a93f2ebc368549d950a0e045284817902e4eaaa4dd1fd088152661d787590ea2163439b4a23944628941bc8a68976f2edc4034b1186ea0ddc588549785323102a41c777290552563f9880aa92700f405c48698ace21a2511c37306fe288aa48c4b11929523e1c88368985f1be4617511da02e4474165907ea91b0584a45c39706cd5226349869b2595521e08084eaa8cb0aa4a328366a4db1ab418c940e94bb0e949364a2194ba0df41bf8a2094bb28cc1bd8a5ca3eb18cc8fa405f87fa017a550c4b3154148a69148a7ea90b004400f80b88e33002c38c4bdd97ba12cc25f89c88f8f1d643af87c6a9071dac6335215a2b648548b65481a2ea3eb423e9154a8ff0224a3846658b9a174c33243cb8eee0f2a5f3c3e717cd51f65858c3106f2319aa3dc37315f551e63008408a087119c8214c338d060ae25f3c3e90ba22c3606484a295d32ba45f38c3306ea2c32a3bc7750eee318aa07c777281d51d6a3a842508623d0aa3ad181084e3d3aa39d19322fa10a47a554718c660962a28c5e928a151b63008400a36716f4a364f69a366471420e8f68960b0dbc1bd837d1609317662a852918b951be1b38258a8db16fc3324bdd93ae12ac4f44b038b0a15c463d4ae996062ba41b88bdc96070dec1b78b028ba3172c2e842298eca1d643b1875104511156318845480ff01fc03e81d2a8d7002c00680d4947f290c2598a3ea8d30a649b64b9f974a14945cf4c5d8a46316262acc5d0a5e3152114d2b10451519e2eb84eaa8cb070418440998b3a026475754638df2310a928c57d24a24e8a5e0c1dd17813ece1c982b11f6551860fd830ca8bf17e4310545d80321012a2dc20d1e310ab619682aca8b3075c1bf83b5175e20c2a2bc5c90b9e1992434c5a3086a1bfc434412f86120c1c097924c8307160c0c145d18ba219923aec15506ea1d72a2ac16107260aa41b3545383ee07ec1834edb9db61b42434c84f10d151462fc861c9d23197c748544f8266513c2204fbda3163ef48c1504da09a13c4821544f8d1a0c32a26c51b0a2e04c4202544b87d60f9c28b544983f60fac34685d8a88f1d7c09485330d02146a156c2ad17f5511637f815b0a75510e8548411213d1b5634086a28da31b5439d86d0a88314bc62b543f83b22892a1ec47f1f8104b628e812d0a2d1f1e2ad81c10a3d060e39087c7030550ee76790faa613162c9845439803a005c06a450782660c32090c1210a0d494692885aca86f102c84f54358ede15d42d654338afa0dfc04e412d825a13aa94ac1c1061915662ac855302ce4aa28ecd29523b150c6214841d212d50be01d83f0a29b12d46284fa7a29a3ebc7d284651f4d39462e285c31ca150b6099830aa85700ec10354298a5e1b5291fc0fd247d509e0eb837f076947268e48fd308fa46a2a12c84f104d508e07d84eaa83f00cca0f8ddca84300cc000941f95c60812a0ec6f10c49506e01b8204a5b3042496c4c11863630425afcb7f06322d7aa0cd1fd0619505ea0b842d083e3beaa0bcf0108464272a0ac16d06d5504602e924c98a7314c2598c62953b2a7455984ad151d) (ReplayFast.packedGroup 6 0x3af42a2848b81ce122a35ed54f0ece1f7435e844d0bb155a6230846f1cc1559e2e485cd07f65482743c33b0529342e0b3802699fb396c1fb8d0b082610b467e4d0b9d0e105c68555219d221284253844d039254842ec4e5b9cb639b42058e869cb7104c20f8e5aaacb1e143b394fb2a9d558e32b945e99ef33dc73684231a1533de216841f19ed3a160e081c91d0a156a9dcc75909324ee428d55618386126c2ad45198c4619ca28bc5190a2e07243af84a6aa2354442ec555f888a1762aaec4a109461d7c9b1c1c90a3d4d76382855a8aab1284251875926b9154e2a985550eb24d8aaadc50925e94c660b693188957168c2ce8c6b13d2279c2cd83f309560fbc3c092cb19aa1d9aaacc323171d555e1fb848caaab16842ce8c9eaaa73a6c22e8e78aaa312843ee850b07f6070caa7855a8f8f1f1c250554f8e121c342ec554d8cae1f72aa5c63d1d915526064925caa8f39cc2378ec8aa8b03242534e8f9d1e102c73c5543898232caaa0c75f0932147aa9fc5110936074aa9ec59f0b3a328a689c4231a2554ee2fd86bd0bb154e62cf85a10b3a32c2a9bc273184d351622d847308ee47c40208d44aa6b12041f95533882a396aa98c42f19ed353e23a8d4e9a67039c699552f89064c8aa96c5a30b4216746478eab0cae54ae3c28672aa53195c9de53d9807e2aba8fdc87123f549ee0bc927a81030204013443b8b46167c315843a9c1b08e4706527ba4f61ea49ec810caa1714cca8555279bae1f72a92c68f0d2a3a42a91c3c10d761d9a57fc08d15fd182602e8608a887186c30c85d8a863548ca1894428c13182420255239e0a3bec2078efcaa431b0428e551f8b8e16fc311551d8d0e0ada342c6890d0a1d9aa8dc67f0cfa1d9aa8cc2e10dd249d2a8bd2430e1e18e41b4471d8df215a438e5277996e0dcc6204e39818649da71bce391c6e074a35ac6b70d6a17621cfc77f03d20cec1d283da866f1e1c19b839eaa2b0ce4312483b8666472a3cfc81f10761e7a1cfc39f1ca9544e2f2933caa23007c22b550f812201c2696cd2d08e238b2a86c3291b5e08bc75c550b8d721472a84c37f0685138e271855a906711f4419550780824bcaa82c40128da540e3028766aa034d6c30e54ffa50e065aa7ec1f7050553ee008801900dd100e02b8402a9df076c1e654bb87520672a56c1270285081e01b8d11040d520e0ed944ca8bb46b427b91a2976f2edc25054198d021392a06c60f0da54ffe2e6945ca77b01bc0268053094d2ede20380570fb92abe029806e94fb2e643078b9694df50341e74a6181564ffa52ac63508a10bd61cf83351ca906860d181a1176d06a64148825101220540d482f490171c14a418a7d0e9a0e944058a4d83d20f6a405c705290629f4405833b155d29063ac874d0ce5202e405870529060a3c53e480b8e0a520c53e880b1559219609993752406309ca0c480b8ee61c14526864d0e0e29bc1db86f5250a2954a4f832f1482298410686ad277a202c40487f310ca06cc922549f83d20e949555483a9060f1414a54838e0a239c47487590e9a19cc3068a4128fa2abc1919483289a077c55554838a622aaaa3ec61b0c32493a9cdc1270619045e21c81128223045c0018110a29b0cec19a86a29f7f17f43104c0b8bf24fca560c37315812f9e1f38fbe96b302346eb939b004d22b65618b8306f22d92332d4ad28f917462bb855f16690e865d08ba70ae22b2a1cac577074107ae3ac87630ea21d7c2e8839503d6079c035869b183a1a5c1fb866526aa22b4143829117ce53bc939937328ee302c60e8b588ccb0a443af839500d6079c0718287026e1a4c34b876517ce53bc9398665114a45345915477a93e4554205915ea3db157c8f645df8bce177aa27c775290550b63b99476a8231b14a274e03805e380a9bfc5e527a50ab635f82ac9f671c2c7d953098e0a4c2262ec6c52859309e304941087370e6c9bf419b8b1a066a60ec5f918a5302e5cf8c5d184e0c5c191852b18392d5e5ab8c191816313260cc31706463062605c31b1815314e34d94ba96b353dca688c53193612d418c8b58a9f3527c20f9154a1cb45b4842822f21c953dea7b823904664192a7bd0b70456440a7dfc6010bb1118e7df8462a2af455c23784771f49455e8ab84711f5d53d63ba85aca45b08cc11c9066a1cf439c8b8822f210d174614885d0a3eb022c94045d1872a0eac34d813529ea1d44035806d03ce1d943b1875f01ce038c143826103a61744332922d23e953d63318be729df0e541d594c101ce467e0fc8260989708fc3f0c7e110512d9e5b38ac49873312c61c837116352d9e5b3837116e93f365008a0909aa27e2231cfcd08c611c48cf4fcd9f8e11747e651d1a9de474425584b318d953ce8c9842122f953c60299272a9df47442558c80a9db102c21091848957474425f84ab1929538e02894d8a97b15bc2bd8ca295e7022c2a7816e95b72bcc1068adaa96f43b4846822f23013fe67f28ff9045e4102a52c31916b52dae0ab815516d5523ea768c27862e0c8c613547586e230da78bcf1729c608ec1169104980f180c1114af584a2523a336c66d296d0fd657a8371180d0e561fa94bd07560fd4130828705ba0fd4a588bb9072a079ca524b6f96de2dfa5abcb8b16ea0c645ab52919ed63c541178f009f7f118423b846f1f7d3c1e93492910499)))) (q (q (q (ReplayFast.packedGroup 6 0x227c41783cc99b704b42d0859d0b36167c65889ff13fa3aac0f08def196e058c5fa8cdb1b06382c3528d1306fa316c19d8e549c1716842ce86830cfe4b941b38c2118820ddc14c8e0a9b0704b42ce85a10b36167c65889ff13fa3aac0f08def19b60db468986a50cfe16742d0812d1d56166c2cf8cb113fe27f40f08def19b60db468986a50d064b946108bf5264a1f6c63b844d033e130465986572a3648cca4b8cce9a2716842ce85ed0bd2360ca968cb31a263acc27c8e7e99b7167c2ce85a11962058c755868109d21a9497285e92a5a32cc66d8711291537be0b187052a4a1a5434b93090b1611340cf81970ece4124a874d838b4216742f685e92a5a32cc6c48d138b3e16742d08cb11d7a19ac63b8e530b124a9a66dc5a10b3a31045fa8c21056e0a64711866b1c4d2f2e390855d0afe31dc22184891bd6123a21dc5a10b3a27f44ff859f19620db493b8c0104ae1ad491941b38bfa3492096c12d0392073c064843b0366167c2cd859d155632ec2678cb90cae546c5e586e70ce52f2e35c851b09d6003c9948657277a33da0d9c59f0b3a10ec09680c9155614bc2678cb90cae06cc365c5e90ce506ce0e7859b0b3e16740648aab099e32e432b951b01a62f2c36487490e8e069c0d9873f0d3a1a8c339860d0d96220c44787ed105e4a141388c5f04160f3c187831918ba308a66bd5311a2639e25d7c3cf175e1b3224cc3e91d82548221dc499025a10ec2dd8c53094211341f486c1039e166ca8d80c90b3a2da428e8e110bb1314e3ab85132ac116ee06481cf0392166c3b385bb07ce0fec2ce851d2a9e17a4339925c8b77147c2a684a08a3b275426188ea887704b40e7859b0932546c06980cd0392070c22d844325fe12841f383fb087614cc35c87670a361c342a1849f9cce122221dc69d0bb616fc2f685e92ad6142c98c82592772127c7308e791bde10ec33591f310e2486a24fc42118a5126609681c90ebe127c28e85330ebe04b40e4849f0a3e138434083eb093a034406681c309324bfc74d869d004e17b405a848c893304b4064865724b904b676685bb025a16746c1850b0a1e12643ee844316d2335c3738cdb1cf219cc73f866b1901336e2cd84211d5a336c27a87670a8e3b0a66bc59d16d21484641926d1afa058c0f08cd710dd35f62ce8c85163216642c18ea71ce613e46be526d8b3a48cc61b859b034e1c148f2876716320ef41e08cd51892305c210926c893304b42dd8ecd1b060ff4288850b07ce16743ac87650cae12643ed8553263254cca28953513aa2da458c8599186e497439a88a503d653241ba8beaaa6b195ca2887590932156c0b3816b036e4c642a987db0cc60f9c2ce85870d423a6c01395352a8e00f4246554782864e341518665299154d69ea940124be4e3414a55338a6604b2a98c4212a61360e25184a708862da46c186e71a653b3622d85bb16d204a476684a3094e55042a08d189d9b116c5b485bb025a142c2878ecd093255a47364ecd9d1e1f72760c5ed1a313a6e2e285d70d39346668c95469d1f166c68c8cdd0ece151caa34cd799ae335427c8cc699bb33542378cdc9cdb3acc73f84f91b11346623684731cfd1e4e2cd951b0d3a1d9c2f485471d86108473945bb8b761e4c3ee8d190945399e2f691ef0022176268cc6570cb6167c2ce8a0519722f9c26084cf0bda31eca558aaa8f270fa42dd8d9f025a1e4c68c84eb0a16008c2538e911c2317a46994dcf8bd21a726cfc65f07f6129a6c1c65709325144699ce8f084254ca68cc12d0b7614cc290859f034e167465d81292a82129c1fd87931a320ef41e08cd518be308c2108319289934662dd859d0b3e28140949541094e0fec096850f07d2166c3b386350bb217a43398cb90c1e39e4629cead108713e46c145bb8b76210c340859b02525504663951a90871a042e0859b02525504a8d8cd709f213dc66a953519b116ee09687dd0cae1704605859f0b3a16ec65c45178d021a0c2e086750a2e116c1f995528b771a0434186750982145c3358421085e39fc9ea8d188a2f167c2d08e9b1c463ab407a84df108620f421d8ecc825b145c2dd875f025a1a04945412d8ebe512c32d812d18a617b48f7801117cd314e62994d51d2116ee28b859b0fba129c35e83fb0f26314ca6a87930b760fa42ec84450b3e167463d8cf709860fbc23b8d331555314e2cf859d14091e4e1f485ed23de0fcc008955e8b7739fc20f8ec08a2f145c3ee84432ad60fcc2dd956c8d7b546c3408d9e8b77145cab586bd08de16ea35ec4a707f61f74226844307d2166c2ce879318a6176435e8d9f8cfa072c28d4c538b3a27523c9c3e90d0227542ec45bb8fba110c25383f307f60fa42cd8cd51cda546c35e92a303ee07b40fd8def1b9e367c708862d0bca16ec73385130a9a1d9a2ddc59b19aa546c2cf85a107c613bc33d80f51ce6137c2a387930ece16ec35c85f50d461a746298e78aadb39fc76084f109f63acc2a08ec88a2f55ac28b4ebd88de19ac73c45178a2e1a043af944b0cb6197c75e85d8aad717b4a6ac5e91d773aec736842b1cf13aee210841f1d754ee673f84211d993a862f695691d42117473f45178ebe4ee428b4ebd9d7a116c32b89d89d7b1d642ce8ebd0382275422194d509453af600886570eca1d7c2ce851d0a3612648f789d5141a133c67b88eb03ce) (ReplayFast.packedGroup 6 0x275c3aa849f08761134094849b16d20fec2ec85e919ae04f4452886f24ba058c28e41ad825a1b8c1e584990b36130439787fb0d3a3a842a085350ea21d3c0d6843a8983346409683cb19b64d9a1e5c59d0b3e13041e586cf18be0c8c5d043cb898204b42cf859d0b760f2c65e87830f02317c28b8cb88797130435e888f105e220c402812d0e9a167c0d381b10b3a1b3c62f855307951b3e096859f0b3a1e2465c84cf051a2aaa2ddc4c10d7a222c43c812d0e921d0c2cf81a703621cfc2ce85bb295e32e22ddc7810f1232f42dd8c5e8d7b1d1c39f86cf08561b322ddc74d11062214447880510da20bc38f8553a77e0db41bf837317ee2ccc62191d328aa0a5c9968c228a2f1d1c0d3873f0cd62eba260c12d2a7212643a8859f0b3a281c5028cbb0dc61e1465c956b0982133c63d8aab0192367caaf87dc89331264340812d0e9e167c2d0859d19624a2c2ce84990b3e04b42e08747034e1b8c28b8cb90aa6133c9ea8aab23de010492f45178dc61e043c4851718bd154e2cf859d19761a042e085c9197218743078e791d5a210c6514517997a32ec29086a1055a308c1f98319166620c47d9888f188620bc1b983ca8933145c096874d0ea21a0424f844309322da468c4517825a1d343a88681093e110c24c93270aae07040e187550e9e16842ce8c7718e2146c3718b690a2e14763c08d7c8a2f175c2ea85c10b92187492e88a519ad1266096872f0e9a1d44340849f08861d0c0d3873f0b42167424c8c770b32550c65b8c9f0b821e143c486a118b63ecc93b8bca893f1284ab087dc893304b434087510e9a1d3c2cd843b2ac21f742a48443251606b63978755035a166221dd363094d06b60f0953e825b1674096843b035a170433f86810cfa1264aae953d1d0a558428d87dd0cae32a460585170c262e5224cc12d0b3e167465181ad0d02126421d812d093e04a4aa0449f8cfa1a0c2cd859d2a361af491983c10652376c6668ccf187e306c1a082e719a60a8c66841ad887604b42ce849f0aa614744fa81ad1d22554422684430bb21b042dd8d9e835b16740968499093e17a49178ca9035a110c2608c70835b17b42ae8743035a069c2ce8ea118e216242c3848d165232b4048879306da0de461f870d84ba300228ed56b0876127c2a9812d0b3616744fa851c8aa70fac1f483e70f8d147674895672a42553c2ec844d0fba073c6298766893f04b4a9e4499825a167c2ce8ca3087604b42ce84990aa615541f586810a260fec28589f50a3a4d943ee870d093e16ea28ec65b17ce399ca6a4499887604b42cd859d088614740e181cf093a126ca8d85bb0eae155c28689f5093231c228ec443089a10ec096859d1b3e1f6c3ab87590cfe2f244ec82910a392f261f4859d0bb217b47478c708fb7166c21d87db1b3e110c22683e9025a16745e485d90bda34646384bc9825a16744fa47db8d02155c0e081c52a82546a21dc12d2aa90fce18c9458825b10ec364812d0b3e16842ce8cb117ea0fcc3ed8b2f17921a742f68d1918ee110c2444bc98cfe1a0499347db8b42167465b859b0b0633643ed86572a361b2c34e47db8b42167465b859f19621d0c0d681a719661f6caa58c768fb732dc22192f90aa6310434083790d3a1e4c2f68c8887e704b42d0859d17ea32dc2cf8cb10e8606b40d383f30bda17a49178cb30fb631dc750863d0a8239b23edc55d088616242468b2f01221e4c1b68379188205b498c84e91b051e4e9b0928c87e7157421d86c917ea1a8409685a10b3a32dc2cf8cb10e861a7433f868107e631dc22192fb0b12156c98c8bc9165e070c62092f106f232cc946889b112a0ab440487ed184222ac5ce43f397ea10ec364869d0aba116c2cc83f30b3e16742d0812d19621a0433f87db0cfa2fd465b843b0d9233743c98657196618f47364bf58b3e16742d0812d1962166c3828cc71a8a162c2c38c771a9e3a845fa87dd0942073c06495612a364aa4007941323e2118a5fac5a10b3a167c658858718ee162c59789fd13fe53045fa81091a3d353e2d0859d025a167c6588cc71a8a161c63b8d4f0bd248bcaa14d4f8b3e16742d0812d1962331c6a2858718ee347c2cf859d0b4204b4658844d198e35142c38c770b162cbc38289fd13fe04245fa8693298217645b4859f0b3a1684658859b19ba3a3c9ad86050ce6129c65980c909922aa268fcd8908ee11bc68f94011ad535162cf859d0b4232c4689c7050e6d331e2cf859d0b4232c43828735198e110c63b8d1919b717b48248d451a9e3b22663c5590d02154a21dc12d0e86167c2cd81ad034e1cfc2d0859d196227fc4fe8eab08762cbc66d8bf50212344c1b68183196e1c14a92868f0d2a1cd42ac844d198e067c3b34d138b4204b42ce843b165e336c5fa81091d56344c6b24def82da360e3888366949b0cec5264d1387020dec65b8c5b0d1e1a548a68a4c99b71684096859d08762cbc7558697067232dc2c18cdb1a260dfc5268c5a9a2704b4755859d0b4210ec5978697196e160c66d89ff0d2227f434c8e910672167c65887430e7e1c84727889f0b3220bc22187dd037603241ed8aa929de316a66dc5a10b3a1a5c65b87430e7e0db4390889f105e4c2c1ce8c5a8877167409685a11d5627f44ff859f19621d0c2cd81a70e7e07846f78cb719b61a6434883371d22316c21d8bcb9796)) (q (ReplayFast.packedGroup 6 0xe8c1ed415986ee056239fd49505e51af6191923c86630cc435d86f285cf1794173467da90e1102231c3e508c511d623a84731f8d19de2f082028cdb11c423b91b08cd31d7ca71830a8b73460420a9176887311bc21c45a381fe519c9a2459b990e2e2c3078b88876745448b284f920410c9623b846f1f810b9e019955a854b17342e2861e84930ea4130421183f253f2103c6bb061108062f5926e82eb4d140ca40498402390412d8ded1cfa18b412f8d3127b636742cd82bf25ea1f3c88c824f0fa621cc3ea88110ff20ca4933826504ce179401983ab03e233541d983c1077a0b7c1708e0f1ad238b41a4834b01de08ac17382a50b7219dc3c68049042205d41034211836a20b44338211182a4b6c31f42118ee21dac19242018b360afc6ce83bf078608046f68dd704ba397c73e8d3108d64bd49ed87d70f5213b46b442018b360afc6ce8329077e0f0410883411c1e4f9c3ce8e650066489c7168d69045605e40788d11040108462d18e0f244e0f041df85a31c1e4f9c73283e31b3a1e7401993db0b360afc19481f11c5a08ac10087cf0fae446412486690422002407693ea8cd336741948e2d04560efc1e08b528b47168c6ce8669006601c2334c59b057e3674422920a8bdf1ba431245a38f9e168c88c929700e1168e3e787f90b360afc2db82a701de35a22cdcd571b3a166c1658d688b37355c6ce83290782166c716822b05ce2d0a2cdcd571ad203bc0388d9d06520efc1de92010dd21bac73b8d8b1cd608bc6e0820709fa05c40bc8e7100ee39022a9c329077e0f0457644ed806205e404d44db8bca33ac9bf44d986f230aa21cc47108da3f6216bc6e725410b5616a9053235613e48e042d5a09a13fc27991a483e718b432241ef962a31d42be8c708087010c6da41b1a53a4f720d4c1f300e61e3208ec6e70a69010e0218113023a3a2c6a4842f1a1d04760218d3881ef169c2d481a68087010c16a95071ce9010e02182d51ce9010e16b8d0f087206c499a848f05ae343c6a38033087206c499a845b007e16a4a058e8b07be07bc2d284331b5637f476580730bca18b42a992f509b6199c90d887110ea44643d4824f012e026c06b8155152e01bc54c80430dfe1e3429e81a90536047426c80f710a1136e6d58dfd1d9618b42f28d4700e60b5c6878033087206c499a845b0bd616a4a058e8b07be07bc2d385a50c4249f42e385c90bde17fc06b84591bbe025c00e804b0f4213b4648878d0f96136c754455380e616a43eb87d30f5221cc04b921b01ae199c93e443985ae343c21c93d51ce910e616b8d0f1a8e00cc2f382050fae20dc21c87610b52349c75484f909e234bc75b940b0dce2c8a21cc8a11d950c561318f0685af0b5c2d385a9008a011c68a42d79a8e38f46a383151d3236ac6fe80731a4e3aa41f182d6862b351c1f0807505af0b5c0d48d7e85af00cc0f787910f4a488216ac5a90842102c21181131d16502c68741a981e203bc0d441b1822608bc21c41a99c3e347475441a18906010405c4159862a0a6435686fb0ed6154c4008883112a0b5c16a88310d9a1c8438f84fd0bba068440c93ab069e056430a8037040a2ec43eb41a18df61dac14c83150aa6225438f86ad11061b34306880110620b540d481a1076a2024179932d045e06c4a5186490cd214c45d18b7d0f1219ca0d0c315053206822a9c805102a528228acc2701a61822288c57d03b24982260c56b26bd12ae427884689330f0c3308766835b0b840a341a78bfa10020b5c16b1a1504b628a81a7093206b409686e724dd04b62d0859d0b4604b46478515034e1264288850b035a27a44f3859f1926335c9f285c909561d5426086e324fa474434e88a50b0e4c82255c12d0a2a069c2ce85a319ae4f942e494f11916168464784990a1e142c0d6859f1926166c2a9869d0e0a12ac2c38767038a1bb22a9c12d034e16742d184990b4214cc64741a7825a1454304859d0b4606b42d08c8f0b3e324c2cd91ef07ee002c020840524e62ed42e486c10aa6494c33e81a70ece1c1434e851786721a920d3c30f035a04b43a485a3034e167426086e507b2325464b8c510c1e145c336467da9be2e3a2a9c12d0a2a06b48f7800b080a17245da927324fa13043394515835a33f42ce812d0b4606b42d08c8f0a2a14cc64b869d0d464a146289559034e1cfc60486bc8a2b16742d185a1191e1a0433e9348893304b467b8ebb2816396a21dc1e102890f2e0b181e1032d06b62f485ed0b7a04b469993e519ad04b60d6956b035a04b43a7843b28960f2c24c87512ace14542a989d90bb21134367d5490fb9154e096849909811456096843b079612643a8874d26d6110c39784a10fba127c34e851503761b942a945bb9952133c5524553835a051a28ecb39099e28b221dc1ad079612640968751087614749b584430e5e1f7434e81bb03921b940a3451d887616842ce8499025a31dcaa184c18f0a1e0434e443baad606b61e58499025a1d443a687470b42167429086e3035a4dac22193250e5e1a8425087dd093e1a740dd81c9019a142c2de8b2f196a32dc9548dbf001e39449c6830f28b2316a0d6c12d0dc612643a885a10b3a06b463b843b0a16129c06484c10d3a1e0492e44c18b4216740d68c770876142c2f68e10887716740d6812d0e9e1d343a884990796168463b8c7113aa) (ReplayFast.packedGroup 6 0x28646c5c4d111e612e44e189ec9b130f941f494aa9b07325c4f68a1307ca0fa425d848d015e23ca6bfc4b3099627aa6bec9e9096a283a6bbc7751d5d258e1f383eb0d561ab44b14d6b9a524c2a6b4c3911acb0aa41714d57992e12c264ac3e707d61aac3568c9487270e4c9b749e387ce0fac4c3844113c5353e05b94ba9a8f0a4c4764d4589e646826a0c4ef207934e61f283e701ce461a699d4c3123134c60f08195190f07040a34c518856466a24ac49518a227da4f8c64b0c9a27a46438956892b1494290849513fe14ac4f84d1f923216344eb4d1d899223b268cc4f309fe45ea68ac4d1098e325c4ed4d118df2343e3b88720892b0f9c1f584949a174e0c9d54975838e1d9a4b1c963088225d2684c5e728550c1e35d830699fb05841b14cf7881610848da4cdda14a103c85b4cdb80de333266cd09d0816429266bc93919ab12cc4984845908a45425efc28f11b52c165ef8b0499a70a340374cd1805e17946758204999f1dbc9284ccd87ca0f9c7ae4cc7a20608b485b4cbb847608d48324cb9851232de9738552937f0e8c0f949b580de461a46dc9bf11b60f9c1f48b0d096626d2056c3e50b1a02b42494cb38b0e2d124e1c3e707d22c3246dc9c311b532c61f483eb26b9270e4df84d10976270c4da8c9787ce0fa461a4c89850e3222564d4e504762b2264ac98f088227fa231c3e908c5324e0db83da988315dc2af88c5188223a2648cc9114261de450c4c918ee61dd45074c8f925a3c5c38d94d2874f07941d392aa99130a146444b4587d20fac5a244b1898e12c44f44c89851232220c1c1090305322664389b5138612f446d4c878cc60f9c1f480d30951314e8e184f920a931461f5852b0a5e148c5098c43903227fa620c16326e130d632b84a08ddb07840cc46899af647f407e86ec89cb1a242724c2386664d52610c1e127112f7e1bf8214960b08545828bde982b160c58c4c0b98162e942978b94981714c42958b98981314c42958c5897ef51046324bf5825214cc71047a78e0a13aa1d0c00f001a062c0b74395872a0e822a6c7670a9a1e9a5f3d02522aa13e48b44bd1872e4bb25e5c30b179318143628d24964f0cbc96345738ac215ec2b98b269767161c22c4bb1811611625d7c6050d7234925acd433143d2ce634086a4965f13445154af98efe1bca576c5410b252b8657090a108ba42b2570c46f08c2426256fc5bf1d192b56283810124052b4e84e90af09f23fa254bcdd707222d62526c68109d528de3af87510de5177ea6d85df2142177484f49e78d1e1a542ec43318f0e0cc24ecc381186902060fc805307ce00f4040466d8cda27647ed489588de22524ecc66d08de3f1244ac4612339222e35c851a90f301d404b48519fda213e164907a908f39ec171484588de45ba421ca3b063228da41dcb7d06322d7241bc65728f1206609486b90a66146a406c2510505200618d8bd08a0f1b1428347db83d252b23e3c37705324ddc9d0936c8f4f1a14275461d8b92170430e479d8bda1a922dbc6810b5f150427545538d7620ea276c6ab0a5250321fcc37125b909360aa8379030907ce3c38a4c82ef526c90841158b7e173c352407783e639241268ebf07f237e40398daf00ee00cc08a87d70f5211dc04d41159b5e3afc08a83290396073c0de81c507820ef49bf822b2a1a05dc71b43f983e6096c724407783e6392403b824d84be350203bc0771d6a05ec6bb407782e204541de83bf03e601dc72441f383e601240de81c506da35dc14e824d02f205f46a094011d690a760cc94010329093608a824d15be0ca41e18ad3041a2af2126cd7705a636ba10acae1160a2c4457c41159aee36bc10a8e1b27d23a941268eb509ee0a74724817d01e20afc19481cb039e06f40e28037022a1eec3ea92271c6e08ac9dd424d842a386c15f81f300920efc1e094010bda1a0c6a082bd1b5e003c1fc8ebf05ce3a5a10acdaf053a39240f9804909da37e41268d77006e50046a08073042a16bc10b424d9d6a06f414e8e4909da37e41a083bf038a0f0c6bb819902fa0932276c4ed006609746a044ed87860efc6eb8e971d7e0a7472482bf0bca24149058eb50fae1ea40f980492802350403a846b09da35da14ec25f1a8236bc6bb8037057e0f0c1de8ebf25ea17943eb87d30f5221cc12d8df900e60a7422d921b101a025a14ecdaf057e097c6a092f50fa621cc3eb87a90c5a0a742f88eb8853b07cc024933524d23422126c55315a907ce0f98ebe842b0b1c90587cf0ff244640398341049e086410f85b71d4a3a5c15386810a8203b427541f387da0efc1e081f31c364fa43ce86831b5e3a9423e8d77056e13e415f85f283e707cc04883ed00e107ce3d38df90c5a178c1ee83291a8211f401a80731b5e07cc0b893dd0f421ea488c87d715d6093410a920a83e71e9c6fc8d411b5e1f1c7248073006a11f431685e307ba0ca40f9911915d6093410a92f50fae1f4c3d48873176508560f8829d05361f2c10a878c83e70efc1de87cf10e2482c0f982bf0e2a0ec23e3d3cf058e44643e792f48f4f1e9c01d8dae8f4f096c72483c3077e375c74b83ed1aee03bc164950f08ca350403a817901361e9c3dd810c8f27169c99c474984f2493239fc62b245515663b881570ae20d0a224c4490ab109b6326820d0e7e09b23a3c5bd0b921a923a1c78703ca))) (q (q (ReplayFast.packedGroup 6 0xfec40c87850b52073c32b86b90ece14cc06481bb0ce6186c9db954f277a003c27545d586fa2c7a1b5c25b06d5172e009870b0e1e510a2e1c92700ce23522d6c8c100ce23da26ad44329f6051224ac94100ce23d2245c42d08263d4a231c56b0b0615dc65e43eb86f22fa21f4c1d903ae075453f43e783f607e4388836a87cb075c0ea88d8876f195c068840709410e3e4d884c711b10a4e4ef84c711e90a2ea42919e81732e545638b7928662e6a012cbb9032900861ce81f28027004c26584cf017223b200dc41d2295004e23186b3071e170c00d802500260a4c32583e7279a0a2c01084d5131d00861db820d00410ede4ab84b3129d00861db802112ad0ede1db849507ca0fa469d8bdd0aba122c2d64021876e00841f589e91c721fc440493a518850a4e46d8c890036172c1138021092a0f9400983e70526234c03788cd199a175410686f11e263c642078f1088c71acc4778a0f07ce0fa423146b38b86004c00d80d70c9701bc2d6c495199a0edc01083e507ce461c37885ac871f24f41c783e7279a335a2e1c3e70b8624f449c838f279a33521c7c38f1191170e00d80250b96089c2e1864b0d6612540308ccd0dd60082359c3b7092a019c35988ed11c608344668c891a761574620464b80ce234a2e1c291003600942e582270b860f941f386211326192c106828712b51ace1db83e507ce438c20890e08c9750ec767841d21ed17561db83e507ce16b6799840b1e69167e79a840f1e7d12c6208842922bd12b616f86a4804b00842a984ad004a32e401044ad99124b9a012c02106660f9c1f58441076e12542e183e50b9600942568621242912b61db802107ca0f9c1f58fcd22b2453c373840f22d1009601092e50baa00941f483eb263226ac15d8a0f095a0dcc34b8a1c895b0edc24a83e707d202746bf855d0aa90ede25884ad004232dc1db44ad899612b2258c5c30962172c310801b07ca004c1f3859e895b12c4010801b0b860f942e5801307ce1884256855325ce167e14389b482431acc09043b789620edc49e8317132512c664b8021076e0a249738553095a12c418b84d58966261a258c02125ce154c66a84ad876e24e418b898e88c72c346bf44358aee1d721dbc8db0036004c66985c317be172c31083e507ce461a1c7c4b7192e24c205cc3e707d212d42658b0d13d102b63b785ac813307a41978783071e0f6a010c02101320f9c1f483eb015a0edc4ce89d70172242498c864b08690ede6c484ac815b12b41db80ad095a008404c899d03c602ac5e844358b22118c094851f0e9e02e40ab83b7004202644ce870713ae273421a873688c712541f5853508c646f2256c4950036004c256853519b512b6256930700360f9400983e7136912b61f383eb0252147c3af874f0b86172c28c4463804227348ea80b9804202641f483eb133a4c644e940218042325c22d8bdc80430084507802108b612b44f589c31a2a23ba010c46301320edc01093071a71008622d8021002602e412e9343134e134446b4435813223cc1b692d907320eac4b343b78baa170c34e40998baa170c34e88f3092a02645a2855d076e10d42588291051a236c0eb837106464b0c64a8a0f0c22503a258c3b701322d142ae83eb23ca0cfc24a828d11f110d604c8cb103860fac8f28cb3123224241f383e9095a128c48643b781320fac8f28cb3076e246448484c711890ede04c8cb3168a15744798495076e10d44eb877503b224a442d87c30eba25b49428a12886b026465881c307ce0fa425184b111da12b447043b7813232cc4fb89cd098e238a04cc4d501320a4450388e9192e12ec4f24099876e135404c8bdf0c9612549698859109a219c21a8c970b3d219e32588f3092a0f9c1f589cd23da273c22089db1305192e2af85611399167e479849513c247b44ee43b7813213544eb83b711e61ddc64b89e910d219441448956876f275c46d8d571a8d026626a88f30132116c0ad833f07ca0fa4244848d0aba347c2c6809117be1ddc6998342813323cc24a83e507d202641db89111aee159442d87c3091a02447228bde876f0f941f483b681330f941f48099076f16342444099992e0264259890c8133125404c92e1191102662af81d9092a23cc6bb885b0f861d748f68c97142602649428944813323cc3ba83b7092a167c4f1865101324a144b1459f892a1dd41db86ad01321944942897089ab23cc26a89f9141e28248f68a0107ce0fa41f5955d1afd135646f84d5140e12e44f289c309a223a226acc91076e23cc2cf86ff0c9632544fb89f110ce208c4728d7c8243135409048e587ca0f9c1f483eb2aba12244ff855d1145192e479849509a223944e189c90c9619344f0894f23da157c64489dd93c6276e18c8d3a9393324426888e50972270c1db88f3092a27848f689e30d5a0264056890c91cb23cc1f383e907d6238c8f688e50972557447048df93da27244eb89db09a2237a4e4c8f307ce0fa41f589dd139228644fc8a0f141247b4aae8a009433131468e49dd895e2772509d2e111b527b64e189c913da0a1c509864b0ca2256a509cc9110d212b450349ed93ae12e44ed4869895a0edc4798c9510d227da4eec4ad141d27264f489eb098a2722479c8f31b06277450983e714324f3425689ec91e723cc5098d83098e277250cca191b16284a6c1ca131b06) (ReplayFast.packedGroup 6 0x2154417923d1429008e0ac8217128225344cb820d11e6271c18b81fb03f20d8c0b0891f07ce282c0a7833f03ee10cc13080910432165c4ab802320ce256c88c8871070a500482f402392ae0cfc01185e5043e4464438873e8b2f159450a421983ae07dc0fc83c72182417487a882d043e17943e2911923f6061210bc1fb03f20d8c0b0814f129a23cc0ac886112a62554106821912060c5c8cf895d03f607e41b2875906c6058447989030ee210cc1f381c312a2085c0ac8597079e20943f68e390fba242a2cbc1db0b2e230210bc1fb03ee07e486c90c920ce255c3168079042e3ff24aec3e7122a245c2b18853284a4c024a8c9511229256e0fb81f920ae087c8304959806a4f7210cc21910c1255e1f381fb03ee07e483590dd219a441c4ac90ff0c5e01e410b900084330dfc1c0895680470f9c19f85d703f6008c0fb81f920ae42f486485e52802430c01d821909d6431a4acc0130bae17142e985cd090a54424abc8f312d207ec28b82e292ab25fc1bf88fe92a724ac1bf88f690c323cc0ac895310c208344aa495383f607e41b18161129a0f9c4bf898b12a623fa430c8f310c225560fd81f906c605841f3892b126a23dc4a9c9450ab1218647983e703f607e41b286f506c605844308903122a0c5c35989518ad2243a430c3e710c2160c2b889f290c323cc1f381fb03f20d8c1308091029e21844dd87712a1121860fb90f111e60f9c0fd81f906c6058413088610122053c0c283e50b2f02bc2cb4861812215640fc81fb06c6070c1b2875902b21f043f6884d1c7221844d984330fb9253e14c90d0929b07ec0fb81f906ca0d8c3ab9294929706e41ed4949927a23fa4a3c8c709a224ea4a2c09104c123ce2eb85c503e623cc34f4943919e13444bc493d83f607dc593493983ee07e4860822d20dd24c6264892e92435214130491992ee24460f988f2921b24dc0ac81fb03ee0834593898c92130c5c963898c91f753dc87248f984624192479d2851d3523be19688ed83f607dc96348e992460c5c4b048e5936e15d42bb89c7075e240a471c33913890bb67f782c520f90bae1a582eb05da48ea470c7810ce5237e48b83711349234e46c88d506e22302465d0eb22ea08bc84542119196281410889169197232c48a855f121d232e2b2857713e508462b589f482b305641438210913f4c143098a168423056414485c50b9a188410893ff0b8a00448f794fb230d1c9e0fb871f9592539c769421181a6198c10844ab8956228a1dac22f1f75060e165818082b3255438f83b511f6060c0ac894b03f21df4393895f11b61e044a48261012238242ae85650e6e1c144a9472782b2252c3be871f076a23ec1bf857d0e4e25241f389530ab21ce6048919e8e4f1c7c0ac894b076a23ec8cf80911c111c7e0ac894b076a23ec0eb836d0e3e257c46d83ab1292250c39383c7105a1f1446989548e3f0ed438a871f0722252437d88fb02b2252c3b8836d0e711c7e4af88fb02b2250c1d8889f07ce254a1dac955076a15740c1871f11ae25342bc856112be254c3c08d128e3f0ed41d7871f12bd0ed646689490306237c1b683af0752257c4a183b50522232a1dac6fb02b2252c3b881db1a520ed246fc1830522232c4aa919f016e131c4a648db83f607e41cc92c0913f05644a581d7076a209c436837f11b51c9e0ac894b03ee0c7c188895d0aa6251a38fc57512a1060e0ac894b0e4e257c0c1837f06e623ec46689488307256439388df12be05644a5877b11c223ec46683a91292060c37d871f113e20bc69581fb061e0b8a470c72712be05644a588e312a6238446d48e382b2252c4ac872712be1dec1f389490df61ce639c8d6a91c3227c417930a91bf175c2e286a491b715c468843b582b2252c1be81fb03ee0ed41878311258e251a466c1fb03f20e5c67e472782b2252c4ac88cd11f6075c3938399075625244a1895507f220b43e288d3886a2542393c8cd12b205644a581fb03f24b04469872704c1233646688d291af02dc8cf48d382b20a52466c3af066f07e40eac0ab04c1060e0fc863d04c202dc4a6415983f607dc0ac8b27128d05660ac81f311a6056419d81f3066e23344a4949f051e0e8c146895f12b223ec46586fb0eda05540ea818312a1056646b892112ba0cdc18d828f12b20a94308815911a6452246bc33512860564147895882b323344a4895d02b2257c14c8921066e07ec3338611054a0e9489743378bae17141b6833703e61a8a19bc335119a252446b8943250a257c1bc88fb066e3a6a46bc8cd12920dd41bb88fb074e257a469c39d128523360fd81f9119a0e2c1b181b706ca1d3419a83da919b07ec0fc85d70b8a0e3496086a487cf05b41f348c988864d9239cc58312a11c9e3bd8091015e0a1c4a688fb12920dc40aa83430b02254228bc5c50bae145c74d47258e4e1ce439248c5802651f493c48698eae1d3c1c58c9306cd219e36c86e30ecd216e5e7875d9792472a325c50109f2459a26ac6590cd10ede0e785a90f0a195ca8d864b076e1352387c03f00dd1ace3b88d290791135632b87850ce6004c32b80c901a2073c2d486df0de21bbc30c861b080e128431a95112886559400891f109173d7420f848a876f004c32586570f0a03240e481bb0ce61bc430c83b7088a1352325c0c9037614cc32594fb276d192e00981c92a16)) (q (ReplayFast.packedGroup 6 0x24044cc877d07ca266c13080910a7a0d0c3c0821087cb07ec0fc80092582131c1e6c8d5052213144d442d98b3a24f40fd81f70a0e00240ac83bb04c607e416c83e5052a1e041308091290a08441e6849503b206143ca87c30232209c18692d7267e1aec4dc8587138a26ec8f689b6892b07ec0fb85071206244c96185270aa624721e6c7c1104a391c1e642118012157439b870504211176262891a87cb0a442e281f70b9a07e413080e729a6154c30f43cda5ae240a16cc92b0efa53a447b859d001205641dd81fb03ee07e496b882d04c206d404881191c1209be186855d267d060e0c1828f030609bc49b893b051a1344463426f830607ec0fc8009258209bc4d2891705b20e161ba928512ed0b660fb81f9121a4302137c18303f607e400492c1051a09bc149c9a909a22352137c00902b207ec0fb81f903e64a1449e82a5128609bc1068299217909be0fc8995042e26443089114842f23fc1ba89608307060c4de8217049f14f44e0824d898a26c210bc291099a23620c1c21703f607e400492c103060dc448b824d05221334469424d842e060c1b88917040714f41374183842e056413181f703f243048378203122e24dc0aa81d7127208ac1178f1f078e20b441287c5102a060c1a882950a7a28343a080e713aa52cc23b8f96840707e483781f72182056413185c50b9a077c96b882d0f8a060c14a853d040608bca049114840724ec262892e830707e483781fb221a002438a86670522098488b8091290a179422d864310ee1f6412688f7040605540c1424d83f20064008893900de3c7a10bc1fb03f2002496089a503f607e400492c1042e26640fd81f900124b04493815911aa02f448081d904c20244126826b041a25f4127882d0f66037449c822d04620dec836832d12c9093e0fd81f7247a1af41878307135909360ac88d5017a1fd410fc7b30b86037210bc1fb03f2002496082911352131429e899a80f30564106892a80474b5ca7788ea8013085c00488f3052214f2004c217004623cc0ac81f911ae4f2413080910012240c48f88c10ee202f40ed83cd105a1ecc14940098046056413188f3052a085c46b82d903f2098404893c90cce116c00483e500f223d405e821f049a037449c87eb199647ac321424d91e6271c0fd87b110560f1c187831d05c625ea10fc15900f223d405e8023135e23cc4e383e503f20984048821f01ba1ebc3e185971c89087e24a807991e6008c10b88d705b201e446c806702b2236405e899907ca07e4130809101ba1ebc3e18385049901e647983e50046056410b88d705b207e413080912792116c004930b0ab220b43d9821f11aa02f406e89390c5e01e46658797049d087e9858825102a20b43d987c50ab223cc1f283e102b207b410f815527564cac2be818100f2332c47580ef107a02f406e806500c61e4216cc8f3279224ac4a0892711ee087c2be8936851707dc230845d212a43d416c9183045e4cd48cb42178046085c47989b1051623642bcc4c713790a2e479892b03f20a4414542178012008c479815904c607e410b829504c202ac9e485791282249c49788f708be087a2bcc8f302b2098c14a81f90517098405593c905150b663f58f50842f085c4ef829111ea131c50a42178046002414885ad03f21dc41308091290a05c410b837305b220b441387b310da15e44ea880308c21c8a2bcc6fb06e61dc42bc8720842f085c4d243b5876a3e1a2d6c8c70aab24bc2638936871f45e4237918a866f17142e68620852716b406e410790464c5a004c02300120e3c0838a1506e62692083c38f11e64f240fc83370522235c130829306e6041a19bc8f302b2098c14a88f3066e4f221c7c8f3279207e41c789bc82a70a4426589c0801300244798153120626f447981f9071f098405b80ab071d054e0048153123e28548cf80b701560a4a0a9c0090ee20b6441688270f6621b40a985550dee024439f80b70156200c2bcc5790aea272a401c15911d6275405e81db01ba11cc3f5c1f726ad1bde004877105b2209c43681530dee1cfe48b8575121d1bde3b882d9104e21b40a9855d0339155647b89370af2235c49742d983f607dc1e492d7061e242449b41538ee2002401181530e4109be48d84c5120d085e083890082a707e437d8151934a24041308107816e02ac4cd84c711a9002601188f302b207b40b893c9042e15540d5815502a605444cc8927116e2694985857d1052209441388030fda21b468787410dee09c4137820d041e093c4be87eb11da23bc004830f12ca07f408382d88aab23cc01181712792085c2aa882d113a4c2c4cc89bd0df61dbc2be87208aab1f14479802302e24f2410b81f90aaa1cfc4de45558f8a07e42aa89a50e7f25149d14555843e15f42c189f48a7b056413181f9280e0982145c5c503ee17340fc828b04c2039c31094d2870b160c4db421f8ee205540fc8218842f23cc0118171279226bc10b815511e6271c0fc8a150efa08664a28342842f07ec0fb8217132e141c50a85650af6282c4ef821913de12ec25c88f50522286a10cc55d0032173422184070aa9085e47989c703ae25040ac81f7041a0c5c87783c7104a1fb471c89ef0b2e282c22189df0b0227ea011c8f303f607e41f3836506c6253437a814f02c2085c4e38941132e282c48f8317004608642cb853c8433) (q (ReplayFast.packedGroup 6 0x46c49784c5126d046e14c8159077607ec0f681f703f208349228dc3217a416486a87f10fea091c122834503fe07f41f08809036a0bcc08f811b0d621abc3da418182b202f40048005074e0c3c0d18181041a4914a4a82f0830307cc49f40c38d5a060409680c28303056437f834704da24d2061c6ad0ee6056432683bb10d6203c3fb88ab126102fe0ac88cf12f20024002801f03ca1e0c131819b004713244b5401f82b2098c14a400583f607e400492c1000a008c00f89a5070a245a00fc023051a00140fd81f900124b0400f84d111aa23041ba9285119d007e011801f000a07ec0fc8009258226a448d8375042501e630881f311e1008e00f80231382080c4de402383f209840fd81f900124b0400288df003e008c1b889a900f21344469407983f607e400492c1015e13144cd402383f607e400492c1000a237c00f80791235007e0118005030607ec0fc800925820564147829104c2234c048801f11be02fc48088f70682083418b88531052209440487ed05e61d1444840bf83b6056405e8371124e214c10f882c803f0a440fc800904c2521422d828f0cce008c002818303f64b0438a8159003e07dc4de8903133224ac1a08375041a437482c864310e221dc8f987d900f6434c0d0848721aa43642b28cca804700140fd81f900124b0401180c3017e0a3c4bf890313320dd44b4832d023323b44bf40c3804600140fd81f900124b044d28917137a0dd448c40bf804600140fd81f900124b0405f80c3135227041ba891112f1030e0118203000a07ec0fc8009258224f44be9285042d02fe4a4890280f313142688907015e234a011c1f9001200140fd92c10046240447f836f11de23f2011c1f9001200140fd92c106e20dec4be88ef12c900160fd81f900124b0408c8185000a25f447f802312fe1df403c878104c20244704855d0aca1cdc382898a80f32644262853d1301008e146828f11a213444c84005830a09340c181fb03f2002496080051202008c03c8999051a0a3c149407983f607e400492c102b201e4106892680f307ec0fc80092582056403c89a925ae1314108882d133606ac05e80c1017e1f140c0407983f607e400492c102b20a4446a80bd0421008e0fd81f900124b044808185030605640fb873d0c9a194413389a9133e0a3c148899904c2008c0489485105a116c3e288971c9a43bc22189a2800b0614126859d0306002438a8159077607ec0f681f703f2091c03c90d120ba0d241508299018619343278269034a4b5c41681b505d2437c127829104c243d4a4285e508b6191490f8877000a2d32127c1f712f20ce449d82a5142e185487941a5801206944e08213a50a25e20d2c1f720ba002438a81ed051e22e487a824f053d030e0fd81f700f2434414c818306960d240ac8247030a09342ce83bb0426030c13887f504ca06d43ba81a505d20a3c86f88e312d109963fa87f3036a0bbc3a540c383ee05640c180c320ba06140048715003e07e413090f50bca093c322887110ee47cc3ec8dcb00f6482c87790ed005e06840738f0e849f07e4130845b290a0a3414884c51381084e0fd81f700f24344150818306960d240ac8245048e06142ce83bb03f21df496b8211105a209405e80c10f8a1f34358826121ea0244109845b290a0a4423984c50686246a109c1f720ba17940c2824d0306002438a81ed243e22c40c088ba84234b5c92a827080f3060c0ac8247030a09342ce80090e2a0eec0fd81ed04ce084c127907504ca01e43be92d7104a09bc1088155069a116c45887cd22621abc14fc5e5243d09be96b8825102a0564109820d069e1bf43be81fb20ea002438a81ed03f2098489880910bca23dc4598e090af6487a132c159041a0a341478946849f0564106826504ce16741dd834905d61df40d2828f125509360ef81dd03b2240c14688c0834b1df43ba8779138207cc50b4185823226340c1815903f607e400492c1134a091439c8185048e22f438a81ed03ee24dc10690d120ba43d4150829f053217944bb81a51e1e039ca4288eb250a116c4de921f062e08663279216834b17940ac820d03da08ec017920b0f9e1f4c3c687cb10e60304023864f0d6218fc92287f70bed06160ac81f71f26083449b411983f224f40d289bd122e06144758291141a1dec4a2811913aa07ec0fc800925822694704858113e906160d2893d137a245c08c81f901ae248208cc1fb03ee141c4fe85a103ae07e400492c1134a05540ac8261012202bc47580bd023220b4a7783c70eee0c3c1838a10823300240ac83bb03f607dc3e281b5030a046413741a583f607e400492c1034a053c1088261015e086448088c102b612ec48a92ff121508660a781fb03f20024960815502ae23544d184bb25fe267a108c1fb03f200249608211133605544834211898e08440aa88c105221172108c1fb03f2002496083cc834b24f40ac8211017a069446c8291049d080e29e824c834b056410880bd127a06944608291040506960ac818304224b5c41687c5104a1df413280bf018202f40d2859d03f206041f2857b04310f960fb818302b209940fd90d104d207e400492c10776266c1a587cd0d524e6a0c0c1f720ba07ec86880090e2a07b40fc845b04c243d404880af0c5a17940c088af0c8a03bc01b82d990e61e42108c93d03f607e400492c105b2) (ReplayFast.packedGroup 6 0x87c126815482cf054c0ac826303ee2344127829502ce019c778424f83ee07ec0a99059000a0e744b082c51fb909360a981fb03ee025416882c31fe502562f28033000a258497a83ab07520e741c887d70fa6265c47f897f12fa1ea4439930b104a2054995809501ae0a446ee863d132102560ac826311a2025414a40c181b607dc0fd8307000a097c0a9815904c607e482d90bf1f2243ac2f280c101ae09344b092f507520e743e988ff052a21cc04ac0950cce486a126c15303ee07ec867820320b509160fb81fb219e416c3d487d725ea080e1658ff48183001412f81f71f2207e485f807320b600cc87581fb219e22d41b6815903da2344148828d048e26444bf87a10f521e943268d2b22321f5c4128aeb25ea1fb414d827101821e4206dc00504be054c0fd81f703f2036c101905b219e42fc7c890eb00660914109c7a10f5244643eb8212848f07dc82d803303f242fc122c4771bb9080e06d8313062e080c148828d1382132c4de4203800a233c1ce88d881b7080c06b800504be054c00c81f70022036c7c0823702ab01bc76a40db82b202f406b80d901b6055210fc01903ee004412241558626054c00c81f70022087c0aa824580de3c6a10fc01903ee07e4008806f1e11055623b812d02a6056400c81f7002205540378ef082ab18b41dd80330bca4bd497e87cf0fae1f4c88c87a910e62bac9ee86410df60554326876d248a1fbc13288168407035c00c801100de080a109caeb05324bd2101c00502a607dc12f8f9101b23c320a9c5c5002247bc0a941ff8b6a3c120a9c15303ca056410680050b8a17340ff862111de26441d4839d0722184c47f897f12fa19b41fc8981096a20b42468493130a208c21984430aba4e044c541ff82b208340a988ef131a0a44101416780320044148806e82a700140ff83d1042626f40a9800503fe0f4410989bd03ee07ec0b3850713720c3c0ac8263052a23640938553061a1aa43a7875f138a149c3ba81dd000a19cc30686d3111a217c47294f48427059c0ff8213000a0f440ac8263052a07dc0fd85c50b9a049c2a9830d0e9e1d7c28c4217842e14c42928a02842f284429489fc8427059c0fb81fb024e0c343af86a90522154c28381ff061e00141b680190b9a101caa28c9b0eee0f2441488870c2a1b4c294853113f9059e0ac820d03fa00140ff83d102b208344bf830f06da23440ed83c7105a209c3e2886d02ce23341d7897d132e1bec3b8800506da26344c482118aea1c820b3c97f11a2076c4b0800506da23fc4c4862713160f9c4be8167131907fe47681ff02b208344c68203899a23420ffc159041a23b40fec2911322132c4c641e584be00120eac1f703f206d6a658f211de506ae11990708013002424641a5865236dc1198d94834342fc117911283373e441178fac830b07144ba418383b2333a0b3c1d90869056e1e28b04823f1dcc276406380c6535a083c32f0fb503ce2f08e0c8197020c0d040c382ce138a05fc01304c605640654079a98e5512032c76b2851018e11b94dc80471604a5e401f86de2c42004c4930b121162002c0130012001400f811f0f0201e42eb85c50ba617340fc82612492544403189d5126e008c902828b071d008e0098063003e00240028937023e27542eb85cd0b8a174c3c092492a2201e4145802280c7047c004801f0f020014924828f0522030c03c80bf0dfe018c2b084c711b2231c96b882d0516041a031c0c300f2047c004801f0f0200149248291051e07e41308091017e1bfc0ad859d0cce1c540ac83bb03da23744d888bb125e02f40ee92d7105a20943d981b5102a037491c835100ca018c3f580f3048a0b6432140bf91ce131c4e8402380f2462c2e2801123e211a200fc0bf00460024002801f074e030c03c815903f607dc49d833512f206140c18990830b24f400f4023803e24f408f8023130213144c64023800a002400f8783023e061417a8023018601e40ac81fb03ee0a64868820d09a224da0c2c0c3000a002400f83a700f205640fd81f7118e0cd449e88cf11a2060e106894e83030fbc08dd13708ee3e6a03cc0bf00f1032606487dc817f07e40ea800480f3001403c80bf11ae155205fc079017e001408d88d70af226c208dc0c303f607dc1b7811b061e4b1c18781fb05c623a208dc0c300f2056408d923d1052209440487ed0302030c1b78079098e047c4c088ef12d5060605e820d04d622441a0874505e5046e03c81db02b202f40fc811b131a0834130809102a2019c06e415183b61eb43d887ed1056224439e83ce8237030c1b7811a823f235c002411b91de25da03cc013017e030c00480790f0200140ac85d70b8a174c2e688d906de233c46b92492a22231c08d820d11de234208dc8dd03f607dc08d834121ba118486a411b91ba07dc0fc90c508c24332061c00502e207ec0fc80092582054205fc28f00f3007c03c815903f607e400492c111aa26a400281e50f06098c0cd84c9133501e60048005003e1e0c17a801f017e01e449d80c3127a2642061c15903f607dc14c820d20b20b4c7f94079803e002400283a7017e05640fd81f70b9a030c463893d11a20a64106924b00f2436a061c159000a098c004801f03ca1e0c92480bf0336030c49e84c91301030e0098159017a175c2e685c50ba654440048005074e0c3c14c80c30302)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64c08e80431ace3584a8c8d2e8a4f0afc3748353a7ee4d420c9c193022e117c18781cd037e051a0c9c30f057e047402185190e6a064c16882c31a5e35742f48d5a83270c3c3b081cd04160c2c0c98519023a010c39a82bf1aaa0b146c986830ea61d8435082e90de5064e1878519023a010c39a8d27057e169493a86e70b2634bc0b8819305a20b146918dad1b2600c434186a5056e17b46de83531b42363c27c88328a3314642938d61059a359a293c2d105a638aa28ccd971aaa0b3c6cd45178826105c686436b86d60ec2277c42f082a125468644ed9bce169c2d48e6f1cba10c46628cf889cf102c20b8cf889c7398c6d58df0897b28cc5158563145912ae3078613159d12566a48e8888ff0a54234c25b05050eee68485e7263e50ba1c7c3232445047608e8469071e15743ad8753254e1cda08ec1cd037e11fc0a293d10226045c255822f023a0eec2d28494895711fc08e8d270b4e36b46b184e71b610d361a68c8a892b2b1c5ca8565172511fe9ea8db8823b169c23f84f709de125408e8d78892b11fc27b8d2e88ff349c23f8e690a0235d223fcd271aea17b41dd8d2727aa341c23f8deb1a7d11fe0e881bf0b4a02440bd80d901d628b42af8a2a88d30eec23f8469165911fe2d2846308fe157c2b48b3a88ff16942318b370aea2cca234c3bb0b4a11a46028b2888d316946f0445f8dce4b4222ec529193d0eee1c7855d037e071c05b8196871f0e3c2ae81bf038e06641c783af0775114e63584bd19010eee1dd85a507cf0f9c63d8c850ad231c221acc7d0abe31ca1f3c3e70aea157c63f43f987ca2c7c2b18b1687cf31d42b18c6e87cb15942be8c7e879b38a470e438f877616941c783c5878a15dca5f43c5962e157c58a43bb877611cc22f8ea2877716942d4925908a60eec740847f1a690eee23c847b1aa10e3e2d2838f16522c642b38b32871f1694652802318e10e16296892886a30c2c186832d05750d3e05b819c834b3b1c0d2409d86e60272184c32b10d25194184874d12950d3625d84bd19510d2e34c869100310d266139374868f17e42f593fd08090d1615e82b905be30021a1d23126310d0600888c7099a24da183c7a127b90bd68278edf207d055e2b8815685e7004449942f1802224ba177c3a505290bae04a814485d317a4352405b80b6473216cc24d032d0a9622b86350e6d0a860f092bf03290a7e10592b10bfe045a149c0d1004d055e0ab885d284a509a145cc27094a1822138c2891bad09be1d7819c84db1804a81412189560482009c013152d09ae00989e684d3004c2d142678026399a132c0132a9d093e009953a82d7004c0b54175802605d2126c0132689091e009947c848b004c35a421f80264c6a10cc0132a49085e00994e08427004ca44420380263a420fec013114907b600993ac83ab004c9d741af80264ec20cfc0132739059e009929882ab004c5ff415380264b2a08cc01324c9042e009819e81b7004c92740c1802647a204ac01323cd009e00980268033004c2ec4011800a07dc0a9825f00220c3c1e8801905ca0b8419e86db0dd21b946f180950a2e0ca4002836d02b207ec0fb81f90e2a236c39587350ece3ff48008fdd1fe63dcc7f8864908fe18b4109803325fa377414c92171331025600282e1012a030428b88db12ca04244d040c18a2e001446d83af120102560fb86e91bc61b9436d800505c20c3c194836d02b207ec0fc80950182145c38a83af0e5623f448787670532042c3248f8f21ba416423b90bd242e544a060c00512060ebc28b4095867e0ca4002817107621cac3b38649012a25a408489b6812b00141b6815903ae0f1c414882d104a202442f87ed04e206bc17882f705321cec4b989770a5624a200cc01900220ce4199896102a607dc04a8fdd000a262428b8109075e23fa04ac01900221ba419c833312c2054c0fd81f701820b2c86d823b012a3c2a060c01900221ba40a981f71ffe08ec77080958032004419994fb0522184c4c84019800a00441e8801905c20cf200cc019000a00441e8815904c60a540fb81fb024e0c343a7875f0ce617142e68622803307dc0fd8507000a097c06b8291054a02544778127061a1d7c00c81d50e4e24b42f280330bae171423b8dcd26790066008815303f600640fb85cd0282085c2038ffb21ae5514165896e812b0a44152815303ee227c83440118022054c0fb809520b6036c00280c102aa0c8c08c839d11da25820aaca5b11de2652060c01102a607dc04a905b01b60c844768994812b00440a981fb03ee030404a80db219e080c002815303ee0044060809501b643ac2f281f9217e18b412f8f9103f6433c0ac826325ea1f3c3e9911910e62bac150815502ce0a54152839d21d218444bc416783ee07e485f866708ee486a0aac00506da05640f68a5b11e222fc1ce87cb0432271206dc00506260c6c18b8a5b073a2712060c011000a097c0a981fb03ee07e406b8291054a030411c8f9521b6432c884803308ee0b0c2f2920b15c63772060c0d703ee3e448758245048d02564768011000a175c2e28095073a0e9434f409582b223440088995000a097c0a9836d04c6175c2e281f712fe0a5419181db078e1ddc7c890eb242e20a404a87450c92221c15f86cd0d3e18344704011800a097c0a981fb003207dc008830701b603040fe8167046e) (ReplayFast.packedGroup 6 0x1c4638894148f834e54a1b90a8888f111c3ee40438086101a3ddc5a304411cce0f1819687e71ab41f9472d8e5a1cca3dbc6bf03251d868458761204d1ed63bf84e28e4b21b439247b1853e089a270c4e10b1d1ebe38580188f271e4c36080188f5b33743d2c7a5212e106484f47a5884a103485447a18ad2317a3cbc55f0aea318225cca9509722a923cac5411b211cce39981928f23410c823478d9ef23dfc2328f7a8f071664576848c8efb09b4202477b8ef64104777841120891dee3bd8429081e3baa3bdcee9083a40e235fc6c30d7e00623bcc09502391db639581928ec7495c3b147678efe098c0ac86db093209aa31ac63503251d8e2638a9c8ec30b2c894475b8db61b940c94753a16e427420790a48e9b3c0485b842921391d2e84e8fe90a0242d23a0c7411e8a102c7a14741882e108c8bb473f83c2065239ec42122891cee2108fa48e733b7c8c88501206116e6a7685b88e4f1ce43938f4e8e731c9c20b91848e4f10542178f448e4745242178f30896748a42598a788e37070c0dd81988dff1bfc77d842f213d1bfe21084231e091bf60f0886e85670acc00c46f7848a0462377d09308523be236ec13b026a01fa369c13b026a047235ec4cd17c91ad609b813d02390936126811c81d303a4070811c8d6317b459c46afa5363772346c09524311a1e01988788d0b37740d487a08cf3294c52b435b86aa0d6c130465187f20ae2327d1cb0aa617ec31145518aa21912324c66f28bd191631a84588c7f1ba41708dd28c7b1c6c321462f98960f3a313c627193212dc55b4627899a2a821b0c36104b11846382816e8b970efc2e5819281ef01d407b45f9892e1e7a225c16b0896023a2fbc2cb05a2448a2ecc1690baf059401345d3947e12dc2668b8e8b87022c22b426982c609a20a8c317041a05422dac1bb263916b61e08127023916a66009486896b55149de438b8716132c25a8a432a8a2e3a1c5cba3148a12ccaa28b9086130aa41c583088b4f4a8c24645a596be0c8c60840bf817e0a0a2d1c05900aa0472080c1010d1a19e22d0c6eb0b7a1a8a2cecc5d09d1165e044811c8af31b14099886515aa009c0d781690239016e6098b4314b60c645a340438086016a136c04304d9158e02188c48ac3010c4334559808654722a6c0430a9915560218c208a7f010c36e453d80861ffa24cc0430931149e0218ec48a33010ca80407f808601fa28bc0430d0913be021951a89db010ca8244e780864a0a271c0432a45135e021935a892b010c93c445f80862eea1fcc0430d0d0a76021938881f7010c07d428180864cda027c043009d0816021828083a7010c44c41d180861bba08cc0430231073602191fe837f010c91b419380861d9a08ec04303a5044e0f092b3028d025e021805b0809000e0038003012d012e9c883f88087012c02185a70b52102c210841f198a3a2422f8112822f0a4454340f7a5ea00cc9f140f38b92170431040738a4a3282025c1cd037e01cc0258521028d012e02580f708be39ba025c0f7008601cc7178113022e08cc6a48e5d009634d474084d71cc61d8c3a985a90ce6125c3358b9080e7349c07b8e690086064c0a08da11cde35b40788b31006e4fbc3dd87d500e603dc02181411cde35b45988da10326349c73480f127de1edc42085a9281617a43748e5d175a4d3c70940738226045c1178856809703dc6b680f71d0203dc0258e6f1662349c73480f1032614fc6d0404b81ee01cc22f8d2f0062012a039c07500e6138a025cd2701ee39a407880431a92397422f811700960504717811303e20f8c3c687cf01e6368207bd3d500870474021876303a21d4c0df85a9257a125427384ef19d2348c07b8da1053a08146c081131b4a36a46de80eb0ce6371207bc4ef19d213b408980f708223692276c3ed09d913be24a92bd09de0a74217811289df139c0c9811d008633842778cf91b02340c1738d1a89df33942738ce10326145c27788a11a35145e27c8d271a0d13b62148da089af047402185a50b52135a273c11d008650042738113084213b2277c8390fb201ea276c42f19f1139e08e8043280203dc27684e71cb913b607b811d0086500421184e719fd1256424849509de044a24ac0f70a2e3a22153c67b054d10261398260879b1724351429d8b4e1bc429a42058b4e16a46ff85bd19d9071e11682048327071c0c9811d00860a8c2048113053a0f342768425085234321e6c29d038e0474021873503260a8c1e682bf0bda1a9434188491c390a762048113038e064c08e804305460a749ea84ec853b102408981c70326047402182a307da379c2128494838f10240e3829d05a634ba14ec409022614646a484151c85071e0c98519028236c42048d2f1a4e36b4089853d09e6366c08e80430ec61d4c2d381bf038e16a4a00829d1ac6348c282867302f22c8464f45198a3233cc67482d319c9146620485190a4e34bc0c982d31ae6392a293c1931ae636c228cc4090862044a204c5270327064c1e68e07057e047402181cd0b4e1d842d486830aaa044c08b820b06160ae400b85190e6a356c2de85ed081238bc2078e308aab07340df845f028d0f361e682c9058e355229ec4251b410f3614b853d1be614f41e681930596365a1e6c53d05960a5c08e80430aaa044c15183cd0832358c2188ce88aab0474a8c80428a7b)) (q (ReplayFast.packedGroup 6 0x1f74543496d974a1344523482b88c615d4415437397b60dcc5fe44fd859644aa17acedf05ea13f46a042f59dbe351417a43558dca13bc1aa47398e7245f24b5c3b10e22164a4a6d3b3129925a687c909d045e46a22a3c493091a151c32249678856107c8d6496589f246fa4b1d1ad0be642e24b0cc3d189e0dc458f49299252101a388c71104b637ba23ad4f3083e475a1bbcc3106ee319a07bd1891f7603dc8494439887211d2264c4c92921257e6248c3706e6321223ac475235e11dc7e144558ce648bc22a495d842619ca011c0231651256e6078c5f18b604846184837906e19ca2eac5d517c22b941bf8bec86ab1c4c3ad42fb85f60d5408e45d58baa313c1c08b068bab0dec2ea49578ede424a4aac5871b2124a6938826c915f22bc24641b9838206e20c8c191031604720c6c72b09ad061e0c681870239212e2de884a91ff0aeca2b852681f303e447f47a58912129c5d847538f4a1d4a307c60f1251254ea7c92148f23409484482cb224d1e363c6879108d611f481d45afa6fa173c2d749518a9e1102424cc330d0603f407c8849056d253e3188456929b4c9c1d8494b84d6164a31ad45709dd18c631886349273164c24944539272114a4a4cb9709962e524a3cb8909962e1a4a2c7070d49250e322928109c524f631686ae9273495c54784bb18d9213e3b7884f212524d60b3866892672fc42658bf292633314692865f01911ec627187b08af315e40fd8506925f18dc319875a923f00ec48f460f8c2a183c63449298c1e2dfa3dbc3c10f6d249e7e88179209d248e9fa82bc8b4f171c2df85cf0b4d1b0e36193109243171c2df86208a831504a0c4869806a21a248fc033006e3de2229c453151924760b088ec923324646eb491b95fe37bc6eb49199bde36423cac48d0f2a124a48bca7b1a762a9246ec1bd032912ae2558b3d0c2a2b323d6c203094d183e309860f17011e9e938829e8edf1dbc16982c720251dbe89782cb206906e60dc81948e030fb43d64351824e0d42108c76f0421161638087a682eb00140ba457b8af616121f2c57b07c90d16341834485631c2c158468b8d1623720dfc773037d1c263418e3286bf1a2c1af40c38e12030a275c541090216fc22b801d0b8213aa14fc20b053d21963628864922b0784a7f419fa8a6067a489c005042515fe2bf8b3a922314ac2c28b28864b0c948d584711fa90ace0b282b2920f241c80c84f3229d243e9f3825728910e3e1c78c0d06363162486c32d2395242e8d58473234d241e27884ff203d1ffe3ff848c91c71a0c47149039206241c1be837f15cd2426484890b063e23645c5490b96ea0c846264909969223645f0490797ca0e0458549039676319c1bd8bfc843f514c10f473d8e7a4522480cb99294a2de2159c00505660da247fc0fd02390ac61588364903f207c94e921c88bb117465548fd92462494188892a91e72c3c18d8aee915b22b4479431996ca2d4c18c8b7091eb23d447e8be506ea30c247ece9d06f62f6a47acb0b1d3a2c02456c8ad06fe0dc45b948f395a22b0456145858b02161465642af855e0d8a478d2252062423c165912c91df2e9c565837f16f90ace12b82b306cd0fae1f58bd4803f007c4ec40f788d603da476c08904b114ae9c788ec80e714ac298807291db07bc2ba8577163d23ae35c8af891d3054c0c948e7881e45c23c9c793032523963c0873691c71a0408148df8cb2301a46ec357056d039607282bc8eeb168c926446188c23d521c2c7751db60e1246dc4ef26a1236618e832314b5235e3ac873691ab290439b48d3a52232ec66348d19e9610bc8c948cf919e234484982371e9d234611c823d1df1233e8a4907f04763cc2452c8a520fe41741199092914b229411c822b21e523367738ff7045a3f8a2bcc3c10af1231e07d84ea918305940f6423186522304118822b19cd23162d6808b03d922861df88a091830ca4677822d1b2922fe6138bca917b08dc1158f149177194c32a834a91731b1429a48b78416088c14fc329053d22d6024847100e122ce37c86b2916309b402148af8ce648bc94045cb8f0a19bc36f85ca86930d2428348a5a1be08bc8a448a18bb21ad244fd39f158d2276a58814486bf0d7c07e82bc81830f040608027023a03f418645c382d6170a44cc2bd05c5225e79e91710476421a441cbb90e6521e62bb857515a115ce1e28c7b18e215ac58c43c58ae60f12435cb7d174a2db456587771c111a76277869c8827104c67b9199082a46a2209c41f08263142434c0391ee1219e20f920e90c31b04305485fa1c24204117915490bb08cc11c905e8337066c7c248578cb2538a429c2450b9521261df811c80b7304c02d483d959e2afc18c8ac290671d543b286729057157c59b4817901210bc2119154901f1d3c5b048099e66108479f480388c23f2a1dac3b51f2520062de85c90d391ffe22c854909251fde2178efc8feb105420b8f048fe71fcc8dc842f1ec51fce20a84171edd1fc644186cc8a97152c2c947efa7fa2ed23f5c095028d1f6e66c8413083e425a3e6c45b27d91f2e5f58d3b17c11f167d8846b23b9016e02d8a5b064620023e1cb6317060c645d547af8d7e2fea3bcc00b17691dae0de81cb02850e865b686fb174d06fe3ba876b198103961df8193037e1eba04fc0df01ca00f40ea809f0ef10d661ac854b0741) (ReplayFast.packedGroup 6 0x2cd45958569167d0f9637d9462849f20049fc824e80970f940258b19167615b4599436386c610dc2eb493b8326182c1324911837607240a342a185423db411c8f02898f131c481482b810e1eb22b7c61b10550f961f2856e918b47e44cf42f58a420bd213fc05504fd218632f88608aa3022c2a8485386820a4449d401383f2004a415c78510a50a960f388c48107020c15243858a5a0e122e8d48f29d512e660f882b12210d36646834d097105fe4ef817f02fa3dd22bbc5d10aee157c597434d89a20d324efd017228e05ec7d149dd85720adc07e929e83bb0774a1f42b385720acc15b49db86460c6c52f49d981f20ad22b7cb030add274ea538a2314ea0dc451948d193a623424ebcfb901b23d324eac1cf0eca1f72417c1bb105d274e215842d1e9d256e4ad8c5689471f74251865f080d1c3e028870e93a3070c2e184a288a71294613845284ff09fc11046118c222a0a4e7cdb302f6354a4e6c293094d272e4e58a59099a2fe24e5c4cf0996295a4e4c3bf0569111e0138293088d18063008d2490f310448534395872a15ca207c40f1e5115be642856f19790d0e1a182b68ec721e42b943c5814602c41e2456785f237921e2c1e105d5008e1e28567004512be5f18c2d06ea2c22229c4a309420344a6c43eb88a61d8c2574215838606ec0ca415b845e3b8200fc3eb042a056c00f43eb82b60fac10a44c9899a132c52244af89922a6c2578a9c8527033414949c797c22c1c1ba8c2a8e730bd439c49c5a7360cf24e1c52f0a4632d2430c3fb10c1030e06182b4846b41ec82c82351de925fe4bf842d083e10ac7ac49c194f628a41b88a6c937b4e1493e49bb81b2339a272c70509c9227e0bc8fd68f4f1e9c926479385060a521b9c37306ef0ddc1be836f188d15ce44f8b9480470f1401185728b032064901833c8a3704a428d874f0f250dce1b98be4898b13145b745678ae6159c2c08b328f431e846334911967615a4599435f9cb20d7a0f7c91103dd1e4e3ab875f0f2526e615c812302890d7e11187bb06be0a7a07fc0ff15e526de69284129203012420f807691e74e148f1897a88bb01cc22e48d59f16427423390aa8b5316a49f3461194e60dc4518459f989251d458c44b184460a7c383820b0652088c11087bb053e005400b8610854308dc11e90b88503167c15040ad850202b43c281490a6612c2140c0ad0dce0522127c2650ab502b61488341049e02b41478979050222c602d884d901e472a41ec78111a902b612780ad051e21320c1c1831079218e1c78900909b1e0440b9187245e2574200805a905f070c0e788b08b07395caa644bb8b062b2a0c1c8f306460c5c57b40ad936e02b40a48521051e060c2cc843916ea2e1c5c68ac5170a0dfc96f40ad851e0a044db824f030605242908291101e124c24691cb0aba10cca758843107a1f0c05684bb10b2218c221884d105e4c0c9858b7a936f093ca6f44bba9d6210c41e87c3015a218c41784bb26162dda294c52b182a32120c1c24f0a521e040c1825f11a914a612794df257e0a3c12e825f049e29041b488ad2991060e12f8182890b537c2e94183849e060c1408989101e16648e5895d00b5060e14089890292148495f8091049e1214520880f2396097402d94df05c60da44ae883d27ce1f0c456855b030653aa140c24f102d095e641852918ed02ce1408257016506360c682d692f3167c1d482a08d7f1afc8e5476b8bfa0b5a127d3f7049e4d421a9ca3d099a2e1a127d3f7136e16d40a4853506a61dac9fb951f0cde0a44127896e86a70d4c9fb8979136f0eac6e74979829214d43b5848d27ee547c127c66f05220d0413082710bd2373c127845e8ed70d4c1488341029219c4337853518ba14d412f825d2a3e4afc3b582e30bd21a7416b824f275217f49f38b228b3f02c405180952559165e042859681670a044bc40a58166029404a44b1948248bc41984ed230d006e00d84b10b3d1af635e8a50936b005c06a80f893671cac2b049b185220d04329865504d5263e3c2829106821a3c34a81530ce50d761ae898e935f37bc2c7413185220d0445d952a80bf04c402f49ad934e133448140ad83ba02b24d5c62d132d02765218a3b1492027451c49a99476290c5ac8a4880bf034402f49a79442527451249a59476287c1bf8a488037455400d8f32934718b45ec490b898612fc521446d921611b423791c692bb0a441a0878112b926864d0847b08fa45ca4d0cfaf08f23eaa4cfd387180229524cecb791a762e520c1cb6b0305266e8aa8f33047642024ccc289184d265e2f28ceb2415095e12b8018834f45442118f3a80af101c0d38057088a1f724cacba516fa0c7c5a7499395ba2ef41b88bc29323179490d4975802e25d24c7c6370e25263614f877488031824200431196b62de41888b4a931710c47a9498983d21e241ed463383f218cc1a589729087210c52349878bfa010a4c2c4a701a24c324c1c4d7003122f645e9262930317ac964440198ba10049758605061525ee331897a92ff25fc7b584211ead25fe2178423235125f6780841d214925ee069828292f34cbc00c497781061912363c19304da1b1a4bac01502de168a319c6330c6e07322cec59d27cd23e607c82bc917b22f447c49738dc21b5c4b945718ae22aaa4b9c11909de0ba247cc8f91e0125c607c82ba92df))) (q (q (ReplayFast.packedGroup 6 0x17343f58447089e200403c802308722d5c2cd9170830b164c225859882d7241c1d94169860a1b0c5fd40af80220794035805f03ce02bc9ea8413175e2be40a387470252101a057c01103ca01ac02f81e7028e04a41e693d5080e104a008c1e527aa079407381e5026a017c0f382870826038c08e8011000a05a40c293e50b7a093a008c1e5026a079c071811d015e0cb419a8339057e01b403583ab02d6004417988f7125624fc4a089250a5e0fca0b5c05f02d60a442c992a70872008c2ca859b12ce4b32127ccc527ca4ffc2e385c9118e146a0c2c2610183070c0c240af851a02bc00281e7050e079409a806d00d6017c20980e3184e04740b480c1067a052c1308185a8fe549a060cbc90af20304662808b094502be14681e7050e079409a806d00d6017c20980e3184e0474057833d175e052c49b816907621dfc39582190309052e66293e527fe172410b40af8af202bc2034125824a052a0f2c05f03ce0514092c123024a0794a5842178252231c44541fd95f21a920fbc2e90e5207320f5d46f04c103ee31280f30dae17a437082e928be1db207cc26d080d031e21384251e0902be2e4923f274d025e30e935080bf017c04b80c7039602bc07c806d0eca0a4407380fb0a66508c8e884b50366069207dc0490c4a03ec71d8d2d0b3503ee1e083bd01f60fbc5ab40f980920ca41df83bd01ae494c048825f04621ff42f3889319e2345c2378b66818f025c07c806d00d6031c299829101c61ad42e181eb002247444e8865b096903e602f81eb002203e405080a9042d07ae04b80ff8522508a063c287018e039c02f81e72971031e146805f01fe03e409b853503ee251c04b93590522189449b80e303fa164401194b502420e3c0638c1907de46b2090d153084245c207fc09700be14d409480af01fe03e2057d35925a9025e02f8287012e02bc09086e7034904861438097015e017c1488625034903ee31283c1077a0a944318e3a815f02bc143809724a60efc3b281cf07820ef4290829101ae03ec2998949071604848f08cc481f70a4402f80af050e025c929876501ae14d44a4838b0a164f5402480fb1abe13e471a40fb87820ef44f24097812e14cc07d80e3026e07ac00881fd00da01ac45086b5049e4f5400880af0db2099c49c424f9a4a093c2de83f684cf02bc944868f0d2a12344f187ad23e9093e30086e30ac224a4394928883d703ec0718137012e14cc146805f03d6214c1488949026e01b40358521114207f409041eb8522035c42d86690715048609081eb09962dba0f5c4cb12f9025e07d8137051a02bc02f82910a6a07dc4a381eb01fe093c2e884cb0b4a025c634424f8522017c05780fb01c604dc49b81fd0a6a07dc4a381eb01fe099c29a862528ee093c2858be684cf189415290251f5a43a456d817b02f245c46b8914881ff017c09b853503ee251c071893703fa0a3414880ff13ca25243128be7049f12ac39d8421203205ec0bc91531ae2451207fc06d00d6228435a81370522035c28580ff118e0e2c586945683d74f5407dc0af01f3079c075805f0b6903a611c82371eb103865e9831d06263032063c60f0c2a184c04bc3171851017e375805e811302240c2863706c101e60f5869280bf031c12f80050272025c0748b69012201c412e80a901c20a3414382910c4a0504187852103ce14d41278d9f00be0cb416e8951044605540b5836301f616440118f1710d627742628b6680bf097c00280e1051a0a1c19e807901f2341402f8154849f0a4404b91d0818f27a404bc617015e05040f38287051a0014130925f052214d45dc80eb27f6025c16e89192956123c2f680c7049e164a063c48f057e031c14893fb08b607ac394872f0efa0a4431280d70e4e326c2d886150715025e19e83cd0eea025c283844128224d3c3ca85bf04cd185e1468141015e0a1c92f829105c20a8c19e86a1078218d495345b1805a07fc3f985e524161f5c3d4861706da000477681790b61185e30b8edc81d30244991807101d127a60a081e711f9254602f8d9f044501e62838c2708a6254403c49e7a8ee08ac3e0451f9ffe440427c90fa854b32bc53e41f781c64f0c0fb806b03fa0a9411391e30b92181c463851e854b4f0c0fb81e7242219f407c82a5051527962e884cb29a124de008885390a6132c49b48c783ce07f4463467d8cfa4842349c6930e521cbc36349e38e5e1ca40c249e18bda39ea4eed033231a45fc27c899c92fb2e8c5bf92df159904865ce8acb16ba2e845b6856b0241258e8d9945e9277454c32590228ab7156c3ac893a912f1b9c31242a18542225a4a3cc5d0aa614d21e6c5bd079919b634189dc8c6b1cc431a9340864b251c192842b0cd90306a3080c0856347dc15844fd89fa42322e1cd251262171c2e685c284ab09841718255057923f6148897c85e3004417888fd22ad255e11590fa8b2b189402585950872166c4b148518ede21444ab49c99df610c484f499f8b9e0d42141cbcf050625eca3647c58f8a3ef24bec14d23a11d8e3b190e683cb07940aa41d183a21892158c2b1003123064be843108323bf2047c48104b6023a3b1d0b9045644120b4c169118119460e481030525175e53b8d3b151911862308f5a8adb2724328407d80fa035227bc4f7229d12ee3b184bb174d12661358245093115a62788fe6886f) (ReplayFast.packedGroup 6 0x7240dd81c3094217f406489d5094a17242e385bd09ce4f6401e81ad091a238492e41ad89ce00f49ec8141091a4974520869f035a0b740f5440388d6207a1fcc05100dd0d0e01f806e818716642c9848124620d0c98c80c287e719e425b84cd17dd0fc60e181bb032d0a0e5e7897b08060a0a1f2c57d0ae1085e32e8216879f1d3c3ab875f02150f161e183bd0767004414a439b802202a20dfd44f051e06fa1c7c01106820f121c5c0111d0d05560aa8ad286ff1d1c95a436387ca1aca1b0c15505a20b0c80584f1201d012e00881e100960cde0b083bf17a202c4273404b809607840088341078a2f4214ec46b243a01d49ef404b853a14cc0b081e100220d041cb8bd1258a066402580b109d202542aa8337118a4c642c7934701421bac2da433780220d040f08397258a2f4405880950aaa14cc0b08199053a012c2748361066e1c342c7433782c21dfc2c587072a2e0cda1b0c759093a08643f4429d83c200441a08361053a02945e84361872e4de21aec85d10bd0cde41784a08623176494f408f8eae1d3c14f808e83c7078c1888371002229dc266859e86230c442cf43138eee0c8c537431180221334535421382fa34ea0f1c1e30022289a0f1cb0703b60c4c188896106da001419b82130512257456c8b67017a1a5c58e877706460f3c414882d110e1ecc1ae87030e0a12dc0338b1301ba02440f1435d8c1a1b3435486ad15e2125219bc4cf18710c9600884d1144d0c4e4e3831315f60dbc572431386e20dec5eb4311862251ec583431186fe1362182d28f146e1ec204dd2f50fae1ea43e791f3006618ac03a843f25fa026c29b8d4a85fb104c9f2897e85e717b46f542f18bd24fca174c011155d01a601b86870f461e6c03442d98cde2732037c01100dd0a969bf84db0fa216cc9a5426781161ad2127c24f07020dfc5a3424f957a0df4561410b832615849a9810a842f1c0c31d41d581062382012c025015717b40ea40258bda0ebc00280ab033a08540dc91f104c2003401f8e95049e15541d78025042e0674397826104ce02ac0418005050e23841f5428782ce51c2133c68309de0e6c13b9470849f17b43ee84a5040651c4341839a81070ebc13380b101460014041824f0dd21a32041c083112d09b612e879284d32df41898c0e81c30384188426781060ebc055825580224972127c0830c49085e0e288dc83ef1cbc39486970a3107b6397872909de260a0eac0b7016247c2041c1d50105079e0ed80dc83ab1e041d78005016e1634a4c91db267e1cdc2f4845f01b609842fe82891bae12a40ea408385222a1c32b878129520ebc041821504c22bfc3ee4083a7da195c3c0809100e2020c26b81cd2541020e394808283cb2a242668c708107195c3c094a9075e001439b826f0bd2036c04185fd0e3612a20f1c26115fe1a9c3ee41d5875e0d3c08b41d1a01a119480541af82960fc20d2d29d12b1061e375934e830b439c916876282eb17042de87c882ab055427f856882ab426c2798fe480af0a441a086710bd617f428b80190c62144c20380571ba1053634180188297247c4344125974e2db45658d0b2615037e06f91ce8243477c8a9916709e245aa07dc75111ad037e06f943d235503ae25d857281c72d3c2668a3481bf11ec23c8fd481af140423c83ba818b3b6ca1a40af83260bf42ac407388ba01cc4e140ab8b1a0672054c00f002e01ba050c04d01a9025e2138096813f070c3284097881a3d82047c301044501ae460806b1e0901e603c8f7d124d01e68188fb702f64642036cfcf234a119c8dd402583c60092035c41b2151017e1fc835d0325004e3738096802301ac0e2801114c201ac0e581e700be004c0a2405f80be039c00883a900220ebc03581c50e66017c0a087650522035c93a87470a661b9c0d28d25071501ae00880ab002201b40358291066e075439f83a901f501b6148806b0022079ca5880eb262a5074956406b80be039c02f806d00d600440f381750752017c03581e7002201b40ba8079013e0fdc9ac85c503aa0b6407186b5011e1faa04fc05f01c601ac0f3801100da05d403c8287051a0ebc3508747249a154c04f8147025226da04fc07900be004409b86b50322075424982f080f3017c008813500f2037c04f8187000901e602f806d00d600440f381750752017c03581e7002201b40ba81350282038c1e8811d03aa09a42e685c50b020fdc4db405f802202ac0f380eb0b6a004444181e701d62ee439f82a32629012e1cd89ae8023004402f81e500274f544804011850e004402f81e7002617ac9e88deb1139004e009804b05220044312807903ce03cc036833700be02840d78217036607b403581552626154c49085e90dae1b841a5869728be1eb40c982550722096c938844b23a10286091814680f3004400982910c4a017c19b80f301c6085c0d985e928be1eb40fb928923a1012e00882910bdd004e02f81e7024a004402f81e705220cdc00980a101520baa009c0110522079c0a680eb12c60744062854711f9004614381e527aa017c0f280e3082601e40a58011146e032461380af0d2e4a3c073806d00d6079c148814717ea07040918043002617343f58447089e06140258121064a259ca7b407980be104c05781e501ce0044146806d00d6017c0f38291028e4f5c0e081230252180466280431262)) (q (ReplayFast.packedGroup 6 0x4cfc30584ac8b03002c251457d8cae23222b9c9e721f9066e2b9819a86bb0d7442f43fb88b605042be858126b20d761ae83fa8b0315f422d814126b2217a2bec1410afa11bc465457d88de15e62be822b047244222b9c579045608e47ca42ff8ae60bfc2bc847d0afb42ec119906a8af33e341198f808ae7232c23e819a85ff08ac11c8f9508fa4422016c02d05fd15c601686d28ad300b447c43cf805a0f3a2b3c02d0db9099e0168266821700b408541ed805a07b20fbc02d03ed0c160168304815f00b405740f9805a03e217dc02d05f5156e016855a80bf00b402f4563805a27622b0c02d0ee9156601689b2831b00b40c64555805a26322a6c02d125114fe01686c688bb00b422e453d805a25c229bc02d130d14be0168974889f00b42274529805a253a0c8c02d0321149e016892e8a3700b43184503805a1a72277c02d0e59010e016804289db00b435a44e7805a1df226fc02d0eb5137601687ba89b700b437e44d7805a1bda264c02d0b4512e60168562896700b42b04495805a1562231c02d0a991116016853e887b00b429e43e1805a149a03fc02d00fd0f7e01684ee878b00b427643c3805a139a1e0c02d10dd0efe01684d6877b00b424a404f805a013a0e9c02d03a504660168118839b00b40e64193805a064a08ec02d02390d5613d94e2865300b43c0870509ad0c4e1449312860f12cc266922885b3014c70242cfa7ee373a160c4b92732118c6c28ca685170044112425985860b44809424d805a23fc00e89b4846300b42cb8258844b132452184cf174508264868b56822f045c8e841cf802229da0e5c02d03c209320d4c1a9060d035e01f82e881670b1c1044069805a0d5435040578ce219bc00282d9186a129c01e81c304c202cc13840478cae4e144c24003838a40a403490350bd637ac0349035038a40a47bb800327a23b9a001c02d00d240d403090371fc6000c9bf88cd046e405c32381c52052011c815828b040201d41128bcf0de2015c445404781b23f8c81b800326fe08dc80b8061119a00cc0e2902900d240d42f58047200a035c2fc902c81af17fc0e592a2808f011c1ef80d9206e11dc7f1800326fe08dc80b92f5057e018446680330c5a4a4c78380d7067e098c2b39008839700b42ff82731bae023c38584952495000e3eb87a9206e49a48028fe30bca00cc284902d08ee03640018ad70f9e21040e2902900d240d42f5842d2062105c81585fd254619d49fe8069206a071481493c72796140c81784dd09be15ac9f68481206501a603481c5205200449ec8415205507162109035081640ac2fe841f05ae40c20dec02d11b501d62f58fbe80d310bc7734049859a0b041678fde808b1854189402d878a20cc26d852924a614a426d8049039606f41e08075038a00b466f8ce31a2e08c42408d0105ce0b4c0a1863f19e100b60e2804903e200b426d80490bd61d940e787dd082e1fbc69b402d80ea01142f28329045a071429484db005a01242f58765039e4dfc11885090902105c8f787dd0ef23a0a022c4db009235343e6832900ea08b402281c50092036411884811b0e01a474f4231a7da01220e2c04927da0f0c1df84db091e375c0de81c5032e14a41a080490eca073c1de826107c208c42e984a7088a17f4100826b06960ec21f0c4db07860efc2478dd704c20f0431f41f189024fb203acdbb0a52136c02485eb065207c43b281cf23de146c6a9802d1a42339c00587dd1b4e4f840228bb500ea125c6d1407587c201d421e4529a7a2012228dc3c3077e375c26d8049065206f40e293ed1a4226ec6738d8d1aa600b422d8481008a4f840cb89cf11861a1226dd507009111ee008826c8777120423d429b86ea29a20d2c5e3034a486a06bc6af05361a12024c01100921d943aa86731ba901de34180a905790126024950f077e1d940e783c3002209846eb8071891a25ba024d50f00920ca410583c104b601c40a5863f002222d46ea8667015a146c03b84db1ab237a411582d10776035c17384f91bf637d405485b71bed01de02483291b0e38fc11582d10776102c03b876b1d25136e2f383290c5a486c26d899717b221d411587a91abe04244ac451b916a01246a98d8d1b7618b45ec840b00ee0b5c2fe8da28a331ca4397829e8a2f142c67d45078f0a4c3a279c81d0f710ee61dc86ad0b5505f6279817d02f63eea279c89f232913ae2c98d91091d01de02484ff00ed1036a66842f08191366240891a85ff0bfc3dd44c58fda201445544bb8022272a25bc03f07f112b606d873689570be4384449d8d061cd4256447b89d647c4006800f0b5d11e616f8d7a8623116c44a932308ee200a143c005062107e60fc8286855f01543a4414b87da052a0b2c165055d077e148834104160ca43c088e883bb077c00881dc88cf070c3d2445d8bd225ca0c6c731031902ce00280b288a31e5c3d0444f8bd218ca225c40126e9111e22b882b08a110fe0ff87f50fed109e213915f082e3cfa213c415085e3cd2127c24f17062d441bd8ad082ff05fc4ef8fab02f2408a206ceef08423ba21ffc5c90b410fee4ab909e8193197c25083ff1c0a03220e4c9d3099a1992064c1c90cbe12842fe83ff07f603243678785106d07ae29481ee839316f4aab40c98cbe1f740e481bb09420fec06481ad8a6a051a066c28f16ad032632f87dd019a) (q (ReplayFast.packedGroup 6 0x3f922d4d30d29b219ca045d3b5011604722b9d25d186a2a1a2b7c6590cae50e22a5c6e71b9d14fe39193d50e79146e6138c07094d14661489528854b179415244fd802249f227bc8470d411286147833c831b063444b44798006447416882c520e90e9e0f4898903e60e9c0a481e900220f941e143a7874e052448883e50c4a00fc1e08b9f08262f3c20f835c874f00440f481f313121894142802b07ca0e9c26e94f70449113e0a480051a6200f434644238006213c478842509f9105e16f8683015e1a9216bc6e705ae0b3c52683290c490bbe37382d70bfa17ec59142018a3220020d3c1272809059e0ee83e91615056601588670856455203ac34102ce0562015c02b1e7601d48b681a7241201ba0d3c02b1e7600fc8a8886700eb00ac79d807527a2454203ac3ed108a00ac79d80750cce19bc0d3803d05d248320d3d16f1f5200d40d3825b210a443c4d589a3034a042400041a784c2484c205915b0bfa113c3114075a4263efc906402b80c23cec0d380110682108c7d4802b28e6105c06c915b00ea080433382ef22de0a2423b8c27210a22f42f2941f19a2207c887862922c215bc6eb44239e7611e4211915088f3484c6f544159276192c27b43bf8bd64b3a1abd271077d0c5e95992ac808b1aac02242fb85f614f2103c473190907c60c9835707c1071e01b82d31209053642189db029906c6ab184a082ff094c14a414d948e2a0c18b8a66816706c490d405998660f32000c53f2032016400095071ee9016629f851b2031000602c902500023b9429f901901ae105480d405980023b9429f93d1203100068138fe10bca11dc217902501b200ac29f90190002096c801893d24d23c1ca0f833f0f56098c11688771fea486c98692a50cce005c02c898108f2081a000d0271fc2152c80e84770a7e406421790250bd603640488005202e098431c80b30fae1ea400081f102fd02ce2f281c701663fd480385ff0299152e8138fe108ee10bc81280d9005614fc80c85e5103e1e7c333849700ea406a29fc421204a102c20f901b0ed6408228dd025085e105477280d7203512f64de8294838f17940e3449f8992212a062c52d01890bde10688910e8a0bda24ec6d70a3616aa23fc7290e5e064a1f5cbcf00350c9658c83eb064a2c6a1f5c29107d6289a222c24708890fae2668b1887cb06dc64343cda19e08bc89343b98f820d7411c840b0ae50eb612d897a874f07a40938e24868f278c2a5430b893a16a204bc6eb012d054e35d88b681cb0a441a0815301c9031e06389c885df195c1a3425784ae14942988c7884cb064c132852883a3074480a42ab8cae110c24f850b18690a7e978859284fb12f41f28ab10aca2ada0c6d36902820a4437385e905ae4fdc05482cf0caa17ec1e6864f031a117c44c42318d2a1a3c0b387b4837706ec99f86970b4506ee0a489130f020a44486819301524ba4171415984060282057c011015e1a54398872b04fa138c34181fb02ce054c17740af85be08c40dd82df0d0600443518159015e0b7c398872b0bd20e6434182bb002e02a407c8096837702bc16f9203073247f2057c0110d060b7c1cc82bb002e00741d2923f0e621cac0dd80af087906ee0dd868305be0e6415d8017074a09f491f84ed02b21cc439582ab053e0c0c926827b09910aae8e580ad0ebe11fa0ddc68305be0e6415d800f04fa48fc0dd83c3295909f616f823187324f1210bc50f0a7d07e634182df0d45056612f82df0e6a1a0c0fd85ed07320aec15b8689001e0074351883f091e1cc439584e30432250a095c3af0d06056434d81f9056e0aec095815d002e00742de809503c216b40cc82af0e5e1ca46e381e1015e31740d640af815e09f414a865701a907e60b0934304ba1cfa0acc0950d060564351808312b9056604a868303f605642c6872f0e524d3c35180cf074e078496281f9031202c412e804f004e0aac14a88f307d507e60f092c503f608545e882610ad207e414a82530f6d05660ac819c833f103437f82d32991056604a86830d461a0c16e819e82170a441a08152812b0ebc04a40a384c605640b34095809602543bf86970d2a1a3c051819d0e52001439f8d3102be042c0e9c1f904c1072ea6f82248147025405180cf800a0a02051c0e7010602dc4c7925c812b1ba436d877f2492001400881d30162028c05b898f04ba02542948e87042e1d9c1358729019e072a0e9c1e100221b6c0dc830b1d0e074c118826086171b6c3bf80050d1e1a540b381930e5209ba0cfc1e1075a4cfc95c871b07264aec03f8569007a067c028830a81e303c42cd412d825a0ee2264c7310e56064a0e5c71b039508161028554844f132411341e583ca12fc2618aa48b5f0be445b45ab8bd20f7c00c41c7805e071a2d2c3bf0c45099e169887c810f021c13345a3aa3e4fdc0028dcf0bd24d4460e81ec8b431bec617446f9e8211dc76b446195c20c44237823b08c1065612d825d123a06522cfd2b708750bae0f0801106824b14175459b806e3852034c11500d113c627f84f120950d8601e8189078505ae1d492c482ab05ac0aa8361058617dc8084097a3b2166c21280968b37166c20d84191eb1166e4c5919a871f4a1c0f083a9071e065217fc2ff06b90a6e512829b14a1165e0949218808b076c02245958022292c2668bc68b231c0c395933a895b) (ReplayFast.packedGroup 6 0x90432b84a70386461c20981f7270a238461a880f002204f40a091cb0ac2171c14c825b04e206542dc8d6913590a668c38413027a09049c28657094e070c4078141239615842de8bfb045e54ac0fc8260824b4b0c0924241a30e104c008813d04820f0c276828928d509060088241150d09a614493108483461c2098011028251dc117920703ee1ffc329952b0ba615e454f41f783ee51dc1478011061e08bc140949f24ba491c93e422fa30e104c008814128ee00f470b83b9036507de2098141230d068e33b807b27764102009c5e9002607dc0d14227856a11ac2b141eb984e011a0e8c169278106ce11295290ba5068e373880105e106064aa848c82ef2a945518a28829f0f441da411b815e03ea089c52b036607aa077c2450de503769e0856d02d102f691780d481370b2c792409382ee14d2012c025016e3124036c011098629fa02fc0bd181e1744106823f0fc61f7c3d987ed100a03740d182f6804b0784012836d00be01b45f2809310aa206c04d804b186203bc62f8163079615742c4858b0236319a077d23926ee0a5c9728c0e8137024c42a881b00da2f9402f802506da078404d81970796044c0b08c5f186248e49bb8297181e484429a409b80da49d40124093804a024c1d78c66812701b402f8c57004a078438a80930aba062c04d804b186203bc62f858902371d1c0a7811b025304a42998146823701b438a87471892012c02f802506da078462d811b18622f9460793c5053251a47cc880708ee1c920a7c025031601b45f2826903c2046e2a982af0b5903be451944518b6134c40c409b80da1c54350409398ae01b438a81e1032e0f2c0a7816118be11442d0853b1862228c2698c5b10321a82036c3a90049017e01283a9004a07845f2806d0126065c1e5815d02c230c4633830f04960ccc02f8c0e812701b46338be5061e00940f0818b04961d1c151951900960ccc6188c0f278a2df414c82270136024c21d892d024611dc02f85891891024e012806d04960ccc607804b1862062c6338be5061e04d404993590f3a1624471805e81373e3c7cf822f1f05024e01282a32a3201b4125804b06664f145be8c0f17ca30c414c81e103161d1c113809318ce0c3c62b80110152017c2c481811891017e62f8a4d00bd024e62b81e1276e234c2918c5a80db0ebc012405f90321f1c62d402580da2f945be873f02c6317c0a7819d0aba004453f81e118ae0094633805f061e0cb419c8c0f18ca200467a86ad289e4a84033857b0c2a20c44468885111e208c43687e526021c74130819504e6090404d94e702823f4a02fc05f18ca1cfc0af844f03724ab40c693d502c607849c98a4d18ae2df429a861517ce17444a3867d2a6e098202fc73f02be113c0dc806d17ca4ab4290802502c606742ae81e125da00441a08bf50db21a6434886e312b64b9449a805f04c1009662b819d0b1a0094624806d17ca2df40088a7f0d2e04ac63285a307de019c2bd86151eb247240a094c480db1cfc0b181e1272606740088a7f02e20afc2328c5706ee1c542c68c49004a024c526812b012a4d4c72b80ef03a2046c23b84f900d90dde62b82bf0e7e058c0ce855d03c24e4c9768377000613cc94393d5149a35ec68c88f089e70afc29084f30a66256c6bd92e489e70afc35044658e7e07840088465004a00440f0873f08ca0afc9ea92bf18064a1a232cc5702c64e4c976846506ee29347da446598ae057c0b19393033a16346248a4d033a163415f812b012a11949a9845688cb3ed43c682c91f42046c2328f9c87131c3c8f1841281df1e343e280ef05920434279838887473fe416994b685030e8c2f185cb05c60e8c00881e10bc60d0414085cb07b61d3c14285ef239615a41c980a9258a248c130456987260d8438d82e30d0615a21c9c39306c24e2a2f7ce17262209842e381948bc70cd42e5c3a30b9606744df85cd0bb3163435045cd80220a3c92e45cb851e004405b925c85d707840a282eb016206e22bfd37b239515ee6048bf68af30c8c18340718efe01c22bac3af019d069623e81a4805b0704016456f8bda1b52235c2910add026e235809a835f0fb40d742b18af2232a0f6c5e903d901ae290806a82d3049c0b44005800a0ac2063c0c70e9915b62b6830303e1110e2218452846700042ba823904663f722bacfed04563ffa27ac57520aa410427a904a8aeb51742808c5286a7242c1a94435802210d408b855d0682497432b85750e0a1e049b2844d07be1b2c00c832911c115d626684bf152615d454444358af60a4425f84cb086915ee25f84cd1516157c54444b9802225b45d48ba50522133452342098412242224ed507015912662f6818681cf039c903949288c700ac27f8000838b0b4416681c484cb298c2658a6483df4cc413041b38af615fc0f740718d2a126200fc36d269a007a02bc6e70022481c05493d10c3601c436f8649077a099402b8547150d015e36f861b0c321e1402b85cd0366118c40c42658c32186c008834100e21b7c1de83390972172c32481350676481c9e88785076212741328a870b9b0edcaa6449d8926151c1db819080e3186c32480110f0a24449e886190682127403845c58cde16aa2e1c5bd0b921adc0fe45b381a2126c06484068b6300440518e86829717b4341810a8053052c2d88029265116c648f8f890062))))) (q (q (q (ReplayFast.packedGroup 6 0x9b4014848108b6004419988df0cb2194c32a86670ebe0d0434083f7250e156c4a5817103c206542e9871f125a06d405985e50bba07fa153c1e109b614da137c10104db08d405d853304da4f542da826e853712045b4426f96d24ca4240858084db00441a0927d0a0e54ac0a5865327aa4ca42f687af001608a42424235a7aa0522110c0730a6a00aa0c8c4ef0322164a0f7c43525850656293819483db16640898f1680d7230403590b681eb03d415341eb8bd6188a0f3c01102e5075e17c83d707b20d7a0eac14b2a5506f6473915c83770bb4845418d85a20b0c80a40e58022040405d85e9031a052448883e5007a385c05483c30c92193c12f81e904da19c407282cf037606f2072c67107be0d0408085e90dae186407282e308b9063608080bb0bd206342fe8623029217f402b862083632444253418d8022040405d85e9031a4f4432492071222129c0d886230c4a17ec1de8547022d06c6008805724f9063608081518176052201bc03713550406374862500be00441a086e90bd2200467a81010c3d04e620a800081cf076c0eb8a2e81771b9c04fc62500be0b3a03fc07f013e052203fc07f1e65027e99482ef001e0b5a03fc41f081600ac3b58f3480bf017c2ff8291068208d49508653047901f698681eb002a151a02fc0e7052206340a0830f03de19bc1a084452a3e148404887810c1a020c144828f04be0bcc2f4810103da1dac2d283290bf61d043838139027e01fc03e848908ce02d42198459023a02ec0d882dd121a027c269815103aa019c02f41d5899a533a0a8c7070dea202c4e086110da2223441185390982157c516405f899a264c02f83f502a2079a0d8c8f503ba133414d944d0c2101f609f813900fe1c64a099243036201f40b7843c831b07bc073818d0939039e33780e703de0884a8f8291068204042fe95070915039e0f787810442547c1488341240e4f4401e93bd0bd204040f685a50652191424481d501cd088611e861b0c9107be33781ef0f0217a411e872b0b4907be14883410cde08842f4823d2a3e4a840f783290bfa111c95085fd052215ca11ec2910682091c0e641ef8bd219bc14883410f02547c2d281ed09261c1c979800d051207ba11ac26b254108862e485cf0b82135c9fb4201852e4b9460d41fb83ca133c2658aa483bf16340ef41e5995200442668aa683bf02dc137418785c213241d84173852a0f441304123866623cc1c541118a5e1e9a086c3df1b31014e02980f88207266409e40ff81fe0d4a080c6710b8903be1cc888881db09444bd408d80220792042c5ab0dc24a82040c085011a12a202ac1230205010e11080550a3500e6692927f0085009e3c380ee800f179c97a859b0fae001c3d4837680271efc088803902e6009c27f80130fb20402009c3ef0f7e044401c8173004e043407684f909fe0abc3ec8081030e44f4795801326d24504701907680273cac1f684292282004c37380ad0546168a0c3c7d900721efc0b9811109fe043407680270202145c0c382d705ee01ec11a41878f7e044401c810d01da05cc01387d909fe0abc27c80810d0229342a181010a2e33ec28682f103be152a080c07b20f102068a18f2d227e145c2089138804f00e43df810d01da044427c82af0fb2009c08081fb030e08f4255820106061a0c67d8a4d0a1a1c1404082a103bf1b9c2f481df25910c0e6848f032162145c43c423d8d0613e42a5823704020a8428b82f6846f0b74601418783f60404013868300721efc08680ed022213e415787d9030e152c11b418783f6040401380390f7e0434076811109f20abc3ec81870bd208de78b8d0905ee145c858418780721efc08680ed02021f6408882af09f2009c0fd81870402145c410823705ae0bda11bc59d067e02bc38a8387212108061f68f65187624ec11b8d0883f7040434180390f7e043407681fb19f629342868543040208f4009854b0bd2077a11ec7d90f7e00e408680ed004e04040fd851707da01eca1842018fb21efc01c810d01da009c08081fb0402145c67d882107da08f462e82f705ba0a8c60194d31af61c5419f8386840329342a1851707da1c241a28201047a537c17b420184e6301c11184b304010bde1f68d09286107ee080802700721efc08680ed022213e43ec88130f3207ec38482f700f6478c77f841121450bde1f6823d29be342417b41fb87da0b940fd823d00f63bfc83187bd216508f600985e9030e02b20fdc2e50d060c0c17c830b1dfe420c0fd832708521b2485983b90b4507ee11e81fb21650c2e684830b1e7238040fd8f668617380c11b916903f7004c2a587290779040601387d900f60fb4a0b408185ba0402013c0390f7e04340768007022213fc3ec87ab07da0ed41f7802700f61d2a013c5b7004e0fb403d8f8b11aa4cca013ce1719f60c2c01e8a4d03f601ec207937300a6020401383450ace3172207c5130e010c2e01e85e905d24dd49b9830b0d82243a1f7c7d900f61efc01c810d01da0ed428b818d07da1f021dcc2df24e90ed63df811109f213fc3ec807b215e063421090b286ef11f499942f79dfe10a485942f185e2103c79742f1882210a489d42af8a020442120c1e1258a113a113c227092907de1c681f2827b04f400881f7097904f68c3841300220504a3b81f70482195ca95813d0533053426685d0827b) (ReplayFast.packedGroup 6 0xa942848b690d923d1c24088e50bda13da01bd4c91ea23c7c017866b0c5a023c09588cf02a6026c01b800282a700bc2158f4a825700bc2f0866b0c8221dc3ec941b0005023e22d847726463b62016c273011e0a5419583d707b209fc603802c81eb4f542f6849927f23c9407a8f4881374f5424c809b000504762f08d3d27a63b62041c785177e4a3c144815280bb017c04181ad0f020a440958719090e48bc4ae811d027a1bfc2e983f304be0174a6982d3081904ae0d687810256121c9178a4109ce04f2095c781032902f618e831f0971020e0d68189031e1e04148812b00e6013c2b38083051202f42b8412b8f0206b40c4818f0522020c14782890aea263c394812b0aaa203c4ae89c4835b097c072883c834b0bc489a9133083a3c9a0bec12702f9046e08d845e82fb01cc9564175891225dc249412983d204a2054c683051a0cbc61980a9137105ce13994d30515051e16085931e2d03de9ea848c8123024484793d5085a3be2065c42f005d024605d802f27aa10bc77c402f805e4f5423a809102824522048c0f7012200bc0ce919727aa46047dd9093038a032a07bc02f27aa46040488fbb08e203dc1929093232e000c0be814701970b9c0659188828f00bc9ea918101223eec23880f7064a000c084808c822b09d4128853c81ef00bc9ea809109261234065c02f27aa46040488fbb08e2424c23a813d0282000c8a482d10be613e48c7850b0a81024601793d500ef004408e402fa32e00bca698077051500be03b828b299201dc8498f4f005e0044467800301223eec06c80cb232a03dc88a831502e503de0088273052a075c42884d901ed032e2f288a704c21ea413987d7052a482c0eb88508123000c84988cf299217947a7802f0022097488a811524161f3c88c91f30122051c1888473019646540b883bb01e2463a0a3c0111b96462405580ca822b0afc42882f902ea19b46ad4091aa5e462443d849704c6309c8c24077a992424c8cb85e514823d3c0178077022a0984048845b2645045614491970cce004412e8fbb01b2100c8c4827109b25234388919511ca09f2048c077232e199c8498f4f005e445442889aa80ef465c5208f4f21260a2414780771f76010412e91150122116c41f40918c5a199c01789ab19a20afc46794d31a0a1e142d740778512424c8cb85e50cce3d3c017847701b2100c8c4809100ee534a048c0912126465c2f28011147a5084240939680ef309c393407380ee01cc22d8291022e195c9de81d3007e455a03bc07308b6069c03b81e105220cda03bc0770522045414481d12622172405482ba822b01dc1488115024e02a42bf4115851e016a039c1e100ee0a440548115066e0ad409384d5052202a408a81a5028e01cc03b857f07c2385c3878789092624220d2c1e100ee1e14025822707c2049c26a4115828e069404a81a70f0a078403b80b7032e0f2c02b922f27aa04545d88490834b01cc03b828f00b60a240b4414780e6078403b8147034a0a3c02d8127242206b20d2c1e105220d845e88291015201dc15a82bb024e15fc2e48268828f069c3c281e105220d8402b920704da1624457407383c20a440d2920700e616342c48361028e1e1402b826d115d051e03b86a080e706940398291028e195c9de803d007e124a0a3c291240e4f540f08077016e077c0cb83cb09221544971845909662b7a039c291240e07841a083e5028e00ac346804f0b2e0294959803f00e616342c4878500ae012c2a68952834b07840d381a507ca24440fc41a5846a0a440548265034e078403b81a524ea065a0d2c3af16d205c40b1818b07ce199c8a98fab22e6096c0d2911084cb14840f08bd1051e01dc0ce855d0f9635ec024423583a6045a117cd3b06c508a630a862e80ef01dc0f083a905220a2470b83932622098439f85c711d901de1d48241052207841c982e3128e0a4403b422585220a620ffd235022d07e627683c104ae00aa0eacb2309c214d20e9c03d0a31069e08b8657034e072e01e82d90969069e02b8785032b48bc08b411d807a2abc11740898bda07e2016c02d011204720a8c6570b6a129a091c9990cf903f613284cd099e3092024c4790092000416982c920e5030e00885ba8013169c004401d8186004400e825b024649f200ec0c3003a03e606b838b270a13f200ec0c30dd60074061838b00224a1c9db833909fa4e1429b89cb10a210ac47840c3803a0064994800b001e010401f8143256603f497281490b6a4afc0618533002213f42538bcf0395030e299801900221d443ac80f919f6155c93e8341270a086411482c1018503f6994803f02a1030e0c2822480eb00441e1401d803a14cc2748019002202ec24c93290d060bcc9ea8143295a003c95981a7057a1a5c9d982c10542089200ec011184617b4341823506721c2442493c51372007403a894509bd0066136833900320ccc061804b056a376415b40c38052006413683330672030c34782b7057203f46e4838a818709b419c80190666030a014c01904de075200cc26d067200441a080290db61b942f6847f07be04543a3801880874e1402140298bda47bc5b484810bda500413686eb0052002c006803f250e4c540ca868f0e6a3fac0e9419584da0ce4008879d288e128c93e40298cae045c24385ed04da1bac3a886570eb209bc0859447078a)) (q (ReplayFast.packedGroup 6 0x420c011845b02920f8c839867b03ea03d43c885dd256a416c2fa921e8253030c3bf816503261a3c34a81290119059634786950216080c177415d8d2e03dc49941298d72112412240f78d1e1a54078c10b047a2382061c697018603c45f840c38e0e058c34b8095018604a425740c382c6025407d815d102a209407b81e501864b6c268828c82bb1c1438381630d2e0254078815c82c70a3c0fd415d994630fc47a9377040248e2094c36f06f62bf2078c0f101ef091c52040f189960792077c1e129710356093857e80d31d6403440b18dde0f0a055c33b025101fe38380ee80eb040403f40698eae0d1a016c2db05f5004e25c8b55055e2f045c140098202013c12a80130012013c0f0802d003a02541c580b700ea0ee4025806880eb198c33082fc805b077c00486a08027004c02781df04a9004e6018009809e01d422d833506720cb4a8a82bf03c205c40b58d4f075202dc0ef858927264bb4124878b149a05fc01683b304ee0f7c38985030326176c2f68009270a085c1458013084210ac4b4401380263fe484f80f12345004e00990511fda13c42f94013802620e40d7841f12c901d612a804f80520ea403a80f70052013c2c5824a80cb142c09e404f805203dc01281170cae163c277804f00ea0a3c25088b90b3d009607b858d051e00a4055830f0aba01d4027858906da0e5c2cf8521016208bc0328025099a0bb2058c0b11a762e9c0c78cc301831854a4140b1804a13340c64065845e00940cb85a1099a08440d6889b0c2a221c03240ab875200a2027c101028201d401483a909420e5c07b818b0ae202ac069886503c2013c1a185b3082502ae01481e101ee062c02782d70ae20a2406a407581ee00a40c581e1016215c403a8289076e0ae2014c0f7015600a43c281e101820d4c02b82d70e7e06540b188ae818302ac058c33901ee02542ae828f061e02c408b8361060e0e242c4837d11660ada058c785076e195c91784a70de24a1c15340ab81ee07840ae8199022e03040c4835301620e3c21e8293015609740b240ab8332057407f80f7018206240f0832d022e0d4c1c7843d01a61374058829301560174147830f0202148408b855d101e24b4a6981d5093611844af84cd0695030639f815d03c24bb40cc811704920a240604199816e03dc2c6815d0e7e09241448cf51239058691a8307056e22cc1c4415d81ee176414792af02ba08d421d805d1805057610a873f022e03dc2c1873f022e195c07b951f11c21fea07bc16101ee0674376871b033204041a780b1022e0a2432b815d101e0d04aa68c27133e458a0ccc19902021e1407b834f03290666144828f067a03dc376819d00ba1c6c6a7811703a603fc28d928701763c5c4968c8f086a081a0cbc025099a0aba0afc09d099a2df45d383a10d6503de07b833303b903de07b83a90dd6128207bc1e104be065c0af83cb0332077448a8785032a48bca95928101ed07761d483af0d410666338816103c20ebc12f819707e20f2c0af83570332547c0f592a7022e115caa6419980ae1bc4943416183c205840cc825f032d059e1a284cb044d03ee15d81dd01f6059a0f8c3d503e109ee1ea827b0ad90f1647984fc844f13341134043a3c6010a1e1c09121190f06196817c877704fc00e43b98b120f2a1dac0d91f5506860d0906c86bf1754263830280fb0a2403e408b891a022c3ff41db8f024c3c2d440fb83b607e2047c0fb06bd0046008808e805b004401640e78022039a1c9c0110aed009e49b802683f700440fd43898022189a042c93701090e1e008839286ef00441c44177802205da0d9c01103650d8e0088a9e81fb004407e41678022059a0bfc01102fd09f6008827c846324dc118436180220fca071c01101c50d7e49b84ac86a700441b0424d80220932183c011060d09ae49b826a869b24dc1e741c9802207221a5c0110bad028600880a0813b004404e4071926e01c21a2c0110a390d0649b89cc866f00444d64293926e0a4a195c01113510ca600886bc829b00440a640a5926e029218fc93712f10c5649b86be862300442e9430b80222692181c011134d0bde00889d285e324dc3d642ef80220d32176c011122d0b5e0089206859f24dc45d42c9926e0d2a15dc01107d1091e49b8246848b24dc1224219926e086215cc01128d5080e49b8202856f004454c4119926e046206dc93701b5035600880d4855f004451d42a5802229c214cc011149d0a560088ab485230044554428d802229ea13fc011156509be0088a8084db0044546426980222a42132c01114c5089e0088a2e83f3004451641d780222ae20e2c011157506ee0088a7e835b0044541418f80222ada0c6c011150905ce0088aac82a70044555412b806e00bc11d80908197032c01b412585c22b7a075c0eb115a049208ec2dd1c3103d63b0818d0375026e3c28454811f0d042e385cf080e1eb201bcef901ca00dc12e808f005e00dca648f510cd6178476c803308ee05cc3938b692a6e534c08e82a50fa6142436488731e8e190c6eb84810e2a3d342f693f9069e3b449d98436811f023c01b94c90512097404d94d32a6e1c9a04dcf511db211dc019802f0cd6178408e82a50f9e1f4c28488d10d921fe44398f470136190c6eb8715067e03d2047c8cf005e00dca648f510cd617841458a4104ba3b6408e803308ee) (ReplayFast.packedGroup 6 0x13402780451332013c023811680af14845cf84b926ea14c441d404f96d201340028128809b045c32b81012a56045c08080050cae013414780ff1482238402b84a1009e0d7c09581ed00db195c4cc82f9094e070c1b540578202045c32b88e101fe0014027832d008607b202ac0f701b646da026c1170202001432b88e101fe04f44cc804f03d901169f680ac807f181c9884005802e013401f8005008a455c147804500aa12fc0364055808a12fc0d3804500aa130c14a4055864603fa022c005034e01cc02a8257008a03342e68071121201dc0f7805680ef0db46b281e2808b01540398325000a069c0008045051e01c2022c25700ee320c5c3826d008a31da03bc21303dd015602a8005022e195c0d8800500ee00040308087034e14840468501051e01c41a58d3b190603045c3407780aa01cc1928005034e03342e69375242201c44848521055202340f192df00af320c1918b8680ab001408b8657034e01cc026803f0736015409b8517011a14d42878057027203344cc8bca80af11fc2cc4055822e195c0d3805700a901be231808680af17f4a8f808480ab001414781a7009a00fc407899904120562002c073009a00fc16b839b02820a3c08b865700de015c03b849b0ae20404470880f1482001422b8e5702da153c02a81870e720232002c5c70b7e113431c812501be0474002816e80ef0404026803f0279015e00b8057013501be08b8657002e01bc02b952a80df01bc08b8657019212945db80770106030c147806f00e20c3c69d852d0119020e08b80c90cae2edc25280ff051e01bc0388073064a03ec0a0830f00c2320c5e286150eee18bc1068c17065a1b14901886509a6117c642859902ae4bdc63d407781fe0a3c037807100e603ec0a0830f00c2157421a8c83178a18543bb862f041a305c19683490d8a219408d811280df040408b865700e6013401f8017087223842cc404d80de013417481fe80e7013c0394017802e01069ea80e500ed005e0208101002d017625c80130a5a4b0a020c017051e0174027808300820c2c058c4cd11dd020e041825f0161020e02e8017051e013c0e4836d0106290412e82dd06c902c60588037047600ba041c017009e0a3c02e83370083097c065401780821e140418507148219cc91781310caa097418894df0b52088c00b92e51af6097c95f8368810702ec0208785010628dc3394083808212740728082814f019c13e404182aa4c8c24180a701ca203c0208121051e042c229821f029b1744266814c82170d8c085831082ab0394094c1030159048617980e5015a266400d411991b20ca2085c323060d029602780f1014a0c5a07bc43108323d7a078c04f255903862478593055614d206fc4df15bd036e7b6841b2389030e2668268812b0a140e8408f80020fb423181390a02145c0de408781ca02060198081010e023c27e83551c2e010c09382550926110c09e85152a6e2f240c88260811f0d74145408780e6040c1ae80ff062206cc917803d0f02491a040d3d5006501d615f8c32806700cc12d8080806700cc76b825f010100ce7a08ef70bca3c740478f3d010e00cc000817b016619ac03a40819e82020479b808f1e7a00dc00081c71ded0206000808100eb01d479f4081806e023c79e80811e663d04043866b16d2120c76b863d10ee1f641338ef6811f02047998f41280201d476b8f3f0bba19ac0008031011e00dc0bc829d0129023e0408f33011e025614d8f36811f020479985ed082e3c8c00094011dae3d0477b82cb05cd021e0408f331e8211cc23794011e7902061f68075101101e60898599054100e601c85fd0c0a1bca038c1cf099a312202ac1e309860bda011c36b06cd0036072800d0676021c0a4800d004615640f940238eb200340388a5c801b003407b84fc801b03dc04380710d2a1dfc10c800d0dd61564259870700460154047808104e64cc202aceb10185008e0068219096603dc34786950766034c4bd8eb105e1003610c8087001a137c0a4400d8d2a1cac383870500aa00346f585910d2a37ac07b808700e2008c34b809508120a2c78b94d3072623d2006c00d265101569478333008608643bf87070d2e4a3c1998495010e4a1c98a869501b61cac07b886108f6139402a80788187537c145407980e2008c04a877f0e6e161417a80df00f2124c1924087818602ec07088e101860384259870527aa01c4043817523a1021e06180e109661c1434a86d902324f54038877f0192021c29481cb0925038634a868f0406042c27e40c381c2030c070868f0d2a042c2d840e18d2a0fdc07280e109be1c1c395809500e2008c1cd833b0b0a1ce417a846d01e2078c02e849281e3008c03880950d2e039407084df0e0e1cac1cd833b0b0a1ce416a84f50cd62ba2070c69507ee01c434a868f0d2e07f447585c301c2008c35d92b5267e02bc09080f102aa038a078c18506ba13eca7b40e1873633ea038c68f0d2a03c403840c381ca28da038c7290e6a07cc1d9823100e2094c1e2402380461cd434a80c30efe05940c986970d6e137c271815d0d1e0acc024402381861dfc0b2869702c6138c070809502ba030c3bf816509c6137c0c986b909661cdc057802b039a1a5438a8149000204a4a0c802305964494890816b0a0a014c88f416b993e32742b28b248047091431486b7210e))) (q (q (ReplayFast.packedGroup 6 0x43a41688ffe8143098c00b409d899e132c14a4005800a0eea04dc00501f1024e00283c4803b001400e408d800a039a045c00503c9022600281e6810b001407e4083800a05fa03ec005049901de002816680e7001425d406d800a03ca034c0052859017e002825480bb001427e405b800a309202bc00504fd0136002826e808f00146314045800a075a021c005038900c60028c44805b00145e64029800a32fa012c0051981008e0028172802f00141d94015800a0e2a009c28b000b03940098061005200941478043010e0fb41448025002601cc16b802d002a008c00280170442203c4ae848d248e1e0c2c98549014213b49454013851200a40128013006200a401294df23c604f2009c28f005a15740148023008a090c1128023181612e400a8025051e00b42ae8029133a0c7c07d801316ba2df43568cc88027008c25c8029115234ec42c8b4100261fb46a18781245e2dda022c02318160054012828f002e0984124836d07220eac02285d103060c643e186fb0a21011660580330172027402e80d910d5010e011814c805b00b40148023051e0892018d40329bd00b60128077006600541478023005229044ae802d1816011a016d4df23c6109a014c025005200c44a3802d133201dc213402d804a008c0148221002a00c41e08947000a266433e8587005a109a018c029004a008c002822124223174362844b2516110ca434029804600a41478781245e042a014c02502fa00c4021802300520a3c002813d008a042a018c029004a008c099921118ba1b1401680310882521c2a1854502a2042c3c481e9040900c6012899918b900b60128c5d000a00b42008515053d00b60128c5d096e005c3c184408053005401482ad004a0e6c1448169055201a425b880f06a100a60128029005a0e54018812318b900c60118031008700945e7884c806314d4026402d805200b4188402980520b040168023051e042a016c00526d648ba014c2a1004b00941708014804b0014147802500520054016810112ba07249ea80ca805b005c00a8261000a009408082dd12ba29046f78367036e07040e184eb02020014016828f004a00a418780170cae010caa684a70902035c0a285210582051c19580b113ad00a600a82e100520b740808017002a0014246895d248e020a016c32d002b00b40118005002e00c42508301002a0efc03e83bc802b0a24018828f000a009407d802d0046128417c830f0416017c1b68c27148200543b48781076201b41b58711060e0c441b181c302c2029c114401580be00c4147802d000a009401184a105f216a400580152652001400b8493115e161c4b5403180461a84144802d0062237c95288e0806300c4144805f073200b46138023012500c60168149096e0c4c081402d805a00c40a4802d006202b41f680e5051e008c40791cb00b6021c00294df0622195c4708a4100be0db400b8521008e1574240815f072e0382023c311000a005c2be804706560e541da4031805a01840448031010e107c042403181124f44018828f005a017c1b68023000a005c02d89950eba015c24984cd0aba4b0c157408980460a3c01688b1005a01dc011927500bd01de030808707da01a60028017092500c61cd8061005a017c011800508b6005c333806903360ac412d8233006201dc04381a1134649d4047407780d200b403b88fb051e008c4a3805a80d301dc1478023010a046446c832100d1021601680bb005501de030802d00ee107c0434077851e00b4011811911b20c8402d8c6518ba149462a407190ce021a034cc65099a06b2016c101005a017c0348005254e0a8c4bf406980461284093805f101e0224186402d802e001416b828900be008c2508073026a203c186802d0142195c47080d10686491a016c13b0d0600b202fc005002e017c034865711c201c403b93d5248d01de02f80690cae2384917878900e20cdc065406980be2904407807700d2001400b8127061a098404288e111ca052c0c0408580461a82038c07300e1020e00b82891232098203bc05f00461a845208005002e1e040ed88e5001600542c39329115d017e01193f700be4bba038c017037203c2034c0230942001400b80e500e2018416b807300d20a3c188805b0512098404093c107da229424684930b4e2ecc19b407180e2039401184a100ee010c46f83110ce62384467878907120df4183407781ca008c25094df0622195c47086a080e3039401184a106c2010c03494df01c501a601184a101ca48bc3c4805b0cae238403983370a7d015603484b280470a3c011404f8e8e088a026c0551ed1008e07280232a55011e00280730149008e167804706220c1c1b0831d0eb203943c2804d13620e241be804f067e01dc01180710736215c2a98c3280e30c4432c8759000a116c00b866700e2096c041871f125a06d431692972526446443889910be23c12041c6590eb218242d7842680ef19643ac8073291a0e5c038c8cf0b5e534a027c9b101ca011c188830706c20e241be804f076201cc002831d0ee20f24413886d014a011c1838771000a15742c482b70df21c82027c659000a005c130827128e2123416b812a809b07040238653000a005c0db808b06c20c1c18886550eb2039400c848f04d62ec41c4854f06fa25349ea812a808f1e14072922e808b120461a4005800a) (ReplayFast.packedGroup 6 0x154000403b805e0a1400880010f1e000409f802f00220be4341811512f60c42008c059000300a400080030292000c0088013009a018c8f18fc8802300bc001803b00c609e410d821d000e0174299869900220b2201dc2bf0006068c3ea88110075010e075804680770b9400389470d9214cc19383ea8067010c11d815a805f005c014804e8003000c039803b006600041699145085200ba02ac333000d014618e8012805301441e8825f04b60b7c02a8d050051015602883d1002e0b7c02a868b00b6137a02ac33300a3000c0a480af046e02ec16f80730006205c168840c809b000c05e40418ade0034358403b859a0342015c2590f21000e00980e5009a014401d802b00c2021c9ea804100060afc03785f3084a5202001c073009a014400180170082000416980550812229202ac073009a014400082cb00c200ec03780870006005c131804104b6015407a910b0fce3e6202ac041009a0e6c0288061010e00ec037807300020b2c001825b00aa082c169802b008e220490c842500c901560cd82b1079a015c6b78d7a807701441cd804d00064f540208001007601cc16982cb00aa22941e68c33015e154c3504055802e0d5413c83f9081213b402a849300bd01561ac84b3000d00ee030804d00a2021c1cd82d70006005c9ea8041057e00ec1aa827908120274276839102de01547d38549134101562f9800700aa023a01dc061009a0144043800300f61f5c000803b002e098c020819b07f60ac493d9267114a096c02b40518736000c00b804d008e4f54020823904560c7400380510a66019c67d806d07f6036a036d3d500a2001c2998bcf027901460268003002e011c18e8073000e0e6c0208911018628dc1f28af500d20144182874f08120b7c5fd837680d311a42a980e280cf098c033835c809b013402cc339000d01360268003002e0e6c003833300b2094415a4059866600b2026c04d027605046118006809b000c19e800d01ca05049ea8041009a0dfc00180b100b9013603980170812214447884250745000e00180358676001a001c39b009a0afc001860d04720004165803500b2013415f80350736025441a92b48007013415f800300020b4c165806901ca449a034c39b00d20324036926a80d300bc1c68d7a80070e6c02682bf04560b3416182d1000603941ea8fff20260d5413d80dc80cf09cc8d880d71f890136026804e80cb08fc3f083c71a56023202dc66300b9013e0f98006806b0a1401840278e86009c12f836d073a0a1402d804f04b6015c1e9801d0bbe0bfc1ae803507ba0a1402d82b1007e01cc1198163020a04240d480b3041e184c052906880b700c49e04027873a0e341cf8787050a0f4ca6f811100b601f40328331004e088a032c6d90e8e04ba02dd4df088601e2027c14f0335010e7f68fff045a3bba01fc03f002a001a01fc0e5008600fc02740578342029c11c822b2195013e0398017293e0a04009859500ee04240278232807f00fc00b4043802e00c401fc021000d00c6093949f020e05a4334839b00624c4401f81f103e6212a018c1e9239603543a7838d07b500b60498016805302e402e4025875a0172011c27329bd001e0038029004a005c0238013064600b42988d3b099a132c03b805d00be159497d8022805b00a4012804700260c8c0348017000e03ec056809f00ee01740698663005a015c033862f041611a4076802f06e200c2016c05f00ba009400b84a508664bec9c2800700ee00a407d8013008e0c8c9f8882d104620a4443811f099e0a440a983fd2606063c01682a5270215ac0bb402d80be0e64128828700fe372405a835a804b004c0408029015a027c0128061005a00bc021805f010e0e9c844845b07da000416985f317ce0194110404383d2050419a807301522142016c3a5073a1a82012c081013e00941e8828529be309c21340258102001c01480ad004a01dc1c284cb011500960038077010200a40568007008601cc04f802f010a019c019832f07b207a41c0809900b6009414284b128b600b204cc029015a001c040804300e6027c01784cf010b015c0fc82850ee60e041ba8299031e0a9404c82650d5a13143f840438102001c01480ad013e4a1419a81bf22ea3cfc03380850a420a141ce802f00ee010c02b8299031e193438b8379025a0a941848264808707642658043018a022a042c335073a0e9a040c02900260c6c0408107010902061878029013e004c142831b010a049c45f93d5027901361ce8072800f0a0401480ad013e01340b881e10012017c8ba80b717a23eb4077800100c20204844810f000e45a415f91fd0f2102f6074899a809b011c05e807307520c3c1208047017a01cc1d4830f009a0384073409d87520272026c30f063d011e02680f1099e011a078c4cd0099039e1d481e1063e0e6c1c380e3a7d60332070c94701bf385c04e404d8376132c02640db8a3e17ca06cc80d002d035e933911a813b102400b400b85c2002c1c1404580e61d1c920801b8ef6006c16281a480171cc499485ed0ade0d341ff800b021a2c8c33184048053027401484cd008903461688002804f16f42e385ff0c06181c013849e819b0b8c0248072819307cc04f40c381ca4a3a060c1e90676050a025c00d1206012c1b940b992f60222058c3ad002d02b630a8012814f415c0d581a0814b)) (q (ReplayFast.packedGroup 5 0x2e003800500060e6c00581f301be154c01a400b800e000c12d800b0a66003c07280270025003e05080168017001c00180c3001602ac0f4878700a6007400c400b81ca011c0018061000a014403840058006001406680e5052e1a0c003800d0042005405080290016148400d800f001200442a9802f00660e6c01180428037000c00280cd0d06001c01080a1002a00a4130802b0736037c01e801a8057002c002826105e6001c01080a10a66009407291868017000c00280cd0d06001c01080a1002a00a4488814907ca0e6c06f800b005d0016002825b0056001a00bc025002e0172015c015082e4b94015400381ca000a01ac07500910016131800500e5008e011803e8067039c0394031857e098c018402f80d200fa016c2bf0089008601080728057024c01f4029814600fa012c283007d0006000843e803f0afc2b1401b817e00fa00cc0010fb5005e9c2803e802b1a64039401184e600fa007c275007d0026128803e8007000400182bf001e05041cd800701360ccc19d80150ea6002416c8011001a30cc00f84228023000400383330282026c3a991e306760afc05893e5001a1d1a007c0350012003c001819f00020afc0488007001a012c2668302801f0004003801504b6003c06394310a660a0a007c001000e0ccc00a8003057e00a403591e30049002e00b825106d21d6406c40018002017a002c39d002d000e02c807280030004002825f019a0164002825f0006002c0394003816e097c003800d0dd607cc127800301ca2342002c005001e004400082e28023003c12d839d0002001c972802c801f001400080cd001e01cc00280110c1a00aa008c00700e60004001801b00220e940f483d5015600e402280c08023000c03980010036001c12d8017050614cc2cb80410925003e0028001019a001400380010006006400e800d062e06dc1e9836b0cfe00ba005c03301ca000411d876e800b001c19c80070016001408086eb001d001600380e5000a00da005c10100b2096c04480110506002c0018007007625fa020c007001a00044b5403b80822062008c25b00220222005c25b01120a8c24986eb001500ae00080e5005500de039800111e21dbc21880338002000c01b82d3058e3b8a007c00312fd0006341800f000200be3ce800d268100a6002833c801f003c1798000801f0b7c007800103e64a144f0400f80b2000416f85ed0d06005c13084090106094418a82bd001e4ca2008d38500b900060728011000200bc00182850052496c04b8d048053004401d80730052000ca6982d3000600ca01dc02f050a00440008029000600ec175804d067a0034127887e809b) (q (ReplayFast.packedGroup 1 0x32c0048023115900160058007000a000c12d800f0a6616d400080a10062527c0fb80c103d2007c00e80bb0059000601280e50001003e00580030291) (ReplayFast.packedGroup 0 0x1c001800b000a033c0f9800d0142003c29980bb0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30755 : (runProg 6 (evenMask 217) (s30755,get4 s30755 0) p30755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h36 h40 h74 h76 h82 h84 h86 h88 h100 h104 h106 h112 h118 h122
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30755 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,(R (R Z7066 u74 74) u118 118),(R u1 Z4 1)⟩,⟨(R Z885 u22 22),Z4684,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1812 u100 100),Z5587,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2632 113),Z6340,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R Z7228 u82 82),(R u65 Z226 65)⟩,⟨Z1174,Z4856,Z1174,Z1174⟩,⟨Z1955,(R Z5811 u112 112),Z1955,Z1955⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6564 u118 118),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u65 Z452 65),Z4142,Z7385,(R u65 Z452 65)⟩,⟨Z1376,(R Z5134 u112 112),Z1376,Z1376⟩,⟨Z2154,Z5998,Z2154,Z2154⟩,⟨(R u127 Z3151 127),(R Z6759 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z692,Z4434,Z7694,Z692⟩,⟨Z1519,(R Z5266 u84 84),Z1519,Z1519⟩,⟨Z2366,(R Z6158 u74 74),Z2366,Z2366⟩,⟨(R u127 Z3292 127),(R Z6901 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3604,(R Z7113 u74 74),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),Z4754,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z5639 u112 112),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6438,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u86 Z276 86),Z3880,(R (R Z7255 u82 82) u118 118),(R u86 Z276 86)⟩,⟨Z1248,Z4882,Z1248,Z1248⟩,⟨(R Z2024 u104 104),(R Z5841 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u122 (R Z3014 u106 106) 122),(R Z6623 u118 118),(R u122 (R Z3014 u106 106) 122),(R u122 (R Z3014 u106 106) 122)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4194 u84 84),Z7572,(R u15 Z531 15)⟩,⟨Z1409,Z5166,Z1409,Z1409⟩,⟨Z2242,(R Z6034 u82 82),Z2242,Z2242⟩,⟨(R Z3200 u58 58),Z6790,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4486 u106 106),Z7755,(R u15 Z726 15)⟩,⟨Z1539,(R (R Z5303 u84 84) u112 112),Z1539,Z1539⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6196 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3372,(R Z6969 u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3697,(R Z7134 u74 74),(R u65 Z68 65)⟩,⟨(R Z996 u24 24),(R Z4779 u84 84),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1897,(R Z5694 u112 112),Z1897,Z1897⟩,⟨(R Z2776 u22 22),Z6494,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u15 Z317 15),Z3978,Z7296,(R u15 Z317 15)⟩,⟨Z1289,(R Z5061 u84 84),Z1289,Z1289⟩,⟨(R u40 (R u36 Z2042 36) 40),(R Z5870 u112 112),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨(R u127 Z3061 127),(R Z6683 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4250 u84 84),Z7620,(R u76 Z611 76)⟩,⟨Z1452,(R Z5211 u84 84),Z1452,Z1452⟩,⟨Z2326,Z6082,Z2326,Z2326⟩,⟨(R u63 Z3238 63),(R Z6827 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4542,(R Z7835 u118 118),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5457 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),Z6242,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3451,Z6996,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3763,(R Z7180 u82 82),Z141⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z4833,(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R u40 Z1927 40),Z5746,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u127 Z2850 127),Z6539,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4020,Z7333,(R u88 Z382 88)⟩,⟨(R u122 Z1327 122),Z5103,(R u122 Z1327 122),(R u122 Z1327 122)⟩,⟨Z2122,Z5956,Z2122,Z2122⟩,⟨(R u122 Z3108 122),(R Z6732 u74 74),(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u79 Z647 79),Z4370,Z7662,(R u79 Z647 79)⟩,⟨Z1493,(R Z5245 u84 84),Z1493,Z1493⟩,⟨Z2350,(R Z6124 u74 74),Z2350,Z2350⟩,⟨(R u127 Z3258 127),Z6853,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4624 u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5533,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2545 49),Z6282,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3510,(R (R Z7041 u74 74) u82 82),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R Z7096 u74 74),(R u1 Z18 1)⟩,⟨(R Z889 u22 22),Z4700,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1817,Z5596,Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z6406,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3861,(R Z7235 u82 82),(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4869 u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5818 u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2955 113),Z6584,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z478,Z4156,(R Z7395 u118 118),Z478⟩,⟨Z1390,(R Z5141 u106 106),Z1390,Z1390⟩,⟨Z2214,Z6010,Z2214,Z2214⟩,⟨(R u127 Z3162 127),Z6764,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z706,(R Z4442 u106 106),Z7709,Z706⟩,⟨(R Z1526 u22 22),(R Z5282 u84 84),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2383,(R (R Z6163 u74 74) u118 118),Z2383,Z2383⟩,⟨(R u127 Z3299 127),(R Z6907 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z35,Z3616,(R Z7118 u74 74),Z35⟩,⟨Z969,(R Z4761 u106 106),Z969,Z969⟩,⟨(R u36 Z1834 36),Z5650,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2700,Z6450,Z2700,Z2700⟩⟩,⟨⟨(R u86 Z285 86),Z3884,(R Z7262 u82 82),(R u86 Z285 86)⟩,⟨Z1262,(R Z4890 u112 112),Z1262,Z1262⟩,⟨Z2029,(R (R Z5847 u106 106) u112 112),Z2029,Z2029⟩,⟨Z3018,Z6660,Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4208 u84 84),(R Z7576 u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1420 u12 12),(R (R Z5174 u106 106) u112 112),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u36 Z2250 36),Z6042,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u122 Z3209 122),Z6809,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u15 Z731 15),Z4502,Z7760,(R u15 Z731 15)⟩,⟨(R u86 Z1543 86),(R Z5310 u84 84),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6204 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3378,Z6977,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,(R Z7159 u74 74),(R u1 Z102 1)⟩,⟨(R Z1044 u22 22),(R Z4783 u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1905,(R Z5721 u112 112),Z1905,Z1905⟩,⟨Z2806,Z6514,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z335 79),(R Z3984 u84 84),Z7303,(R u79 Z335 79)⟩,⟨Z1294,(R Z5068 u84 84),Z1294,Z1294⟩,⟨(R u40 Z2046 40),(R Z5887 u82 82),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3071,(R Z6695 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),Z4322,Z7640,(R u76 (R Z615 u74 74) 76)⟩,⟨Z1464,(R Z5226 u84 84),Z1464,Z1464⟩,⟨Z2330,Z6090,Z2330,Z2330⟩,⟨(R u63 Z3244 63),Z6833,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4592,(R Z7846 u118 118),(R u79 Z751 79)⟩,⟨(R Z1628 u24 24),(R Z5495 u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2531 113),Z6248,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,Z7006,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3773,(R Z7185 u82 82),(R Z162 u12 12)⟩,⟨Z1145,Z4838,Z1145,Z1145⟩,⟨Z1932,Z5750,Z1932,Z1932⟩,⟨Z2860,Z6548,Z2860,Z2860⟩⟩,⟨⟨(R u88 Z393 88),Z4032,Z7340,(R u88 Z393 88)⟩,⟨Z1344,Z5112,Z1344,Z1344⟩,⟨(R Z2133 u106 106),(R Z5964 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u122 Z3112 122),(R Z6738 u74 74),(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u79 Z658 79),Z4378,Z7675,(R u79 Z658 79)⟩,⟨Z1497,(R (R Z5251 u84 84) u106 106),Z1497,Z1497⟩,⟨Z2354,(R Z6130 u74 74),Z2354,Z2354⟩,⟨Z3264,Z6874,Z3264,Z3264⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4636 u112 112),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5541,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6302,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3522,(R (R Z7048 u74 74) u82 82),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,(R Z7102 u74 74),(R u65 Z22 65)⟩,⟨Z934,(R Z4714 u112 112),Z934,Z934⟩,⟨(R u36 Z1822 36),Z5605,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2665,Z6411,Z2665,Z2665⟩⟩,⟨⟨Z247,Z3866,(R Z7244 u82 82),Z247⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4874,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z1975 u118 118),Z5825,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u122 Z2995 122),Z6592,(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4164 u106 106),Z7430,(R Z482 u12 12)⟩,⟨Z1395,Z5147,Z1395,Z1395⟩,⟨Z2224,Z6018,Z2224,Z2224⟩,⟨(R u127 Z3166 127),Z6769,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z713,Z4458,Z7723,Z713⟩,⟨(R u86 Z1531 86),(R Z5289 u84 84),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6182 u82 82),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3321,Z6920,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R Z7123 u74 74),(R u1 Z40 1)⟩,⟨Z978,Z4766,Z978,Z978⟩,⟨(R u36 Z1838 36),(R Z5659 u112 112),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2738 113),Z6460,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3903,(R Z7279 u82 82),(R u86 Z290 86)⟩,⟨Z1268,Z4897,Z1268,Z1268⟩,⟨(R u40 Z2034 40),(R Z5853 u112 112),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u63 Z3036 63),(R Z6666 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4224 u84 84),(R Z7586 u118 118),(R u79 Z556 79)⟩,⟨Z1427,Z5180,Z1427,Z1427⟩,⟨(R u36 Z2259 36),Z6062,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u122 Z3216 122),Z6818,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u15 Z737 15),Z4518,(R Z7766 u118 118),(R u15 Z737 15)⟩,⟨Z1549,Z5420,Z1549,Z1549⟩,⟨(R u49 Z2511 49),(R Z6216 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3395,Z6982,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3737,(R Z7164 u74 74),(R u65 Z117 65)⟩,⟨(R u86 Z1051 86),Z4815,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1918,(R Z5728 u112 112),Z1918,Z1918⟩,⟨(R u63 Z2826 63),Z6522,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3998,Z7321,(R u79 Z344 79)⟩,⟨Z1302,(R Z5072 u84 84),Z1302,Z1302⟩,⟨(R u40 Z2050 40),Z5907,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R Z3095 u58 58),(R Z6713 u74 74),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4342 u106 106),Z7647,(R u15 Z619 15)⟩,⟨Z1471,(R Z5234 u84 84),Z1471,Z1471⟩,⟨Z2341,(R Z6096 u118 118),Z2341,Z2341⟩,⟨(R u127 Z3250 127),(R Z6837 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4602,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u88 Z1643 88),Z5510,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2535 113),Z6258,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3489,Z7027,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z194,Z3810,(R Z7199 u82 82),Z194⟩,⟨(R Z1154 u24 24),(R Z4845 u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z1937 40),(R (R Z5798 u106 106) u112 112),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u88 Z2903 88),Z6554,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z415 1),Z4042,Z7349,(R u1 Z415 1)⟩,⟨Z1362,Z5118,Z1362,Z1362⟩,⟨Z2138,Z5986,Z2138,Z2138⟩,⟨Z3117,(R Z6748 u82 82),Z3117,Z3117⟩⟩,⟨⟨Z671,Z4392,Z7682,Z671⟩,⟨Z1503,(R Z5256 u84 84),Z1503,Z1503⟩,⟨Z2358,(R Z6138 u74 74),Z2358,Z2358⟩,⟨(R u63 Z3268 63),(R (R Z6884 u74 74) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4652 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1737,(R (R Z5568 u106 106) u112 112),Z1737,Z1737⟩,⟨(R u49 Z2595 49),Z6312,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3539,(R Z7053 u74 74),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R Z7108 u74 74),(R u65 Z26 65)⟩,⟨Z941,Z4724,Z941,Z941⟩,⟨(R u36 Z1826 36),Z5623,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2678,Z6426,Z2678,Z2678⟩⟩,⟨⟨(R Z271 u22 22),Z3875,(R Z7249 u82 82),(R Z271 u22 22)⟩,⟨Z1236,Z4878,Z1236,Z1236⟩,⟨Z2015,(R Z5834 u112 112),Z2015,Z2015⟩,⟨(R u122 Z3006 122),Z6616,(R u122 Z3006 122),(R u122 Z3006 122)⟩⟩,⟨⟨Z512,(R Z4176 u112 112),Z7445,Z512⟩,⟨Z1401,(R Z5161 u112 112),Z1401,Z1401⟩,⟨Z2237,(R Z6023 u118 118),Z2237,Z2237⟩,⟨Z3192,Z6776,Z3192,Z3192⟩⟩,⟨⟨(R Z720 u74 74),Z4470,Z7736,(R Z720 u74 74)⟩,⟨(R u86 Z1535 86),(R (R Z5296 u84 84) u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6190 u82 82),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3328,Z6959,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R Z7128 u74 74),(R u1 Z44 1)⟩,⟨Z985,(R Z4772 u84 84),Z985,Z985⟩,⟨Z1886,Z5677,Z1886,Z1886⟩,⟨(R u113 Z2745 113),Z6476,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z295,Z3931,(R Z7287 u82 82),Z295⟩,⟨Z1285,Z4901,Z1285,Z1285⟩,⟨(R u40 Z2038 40),(R Z5863 u112 112),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z3050 127),Z6678,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z4240 u84 84) u112 112),Z7601,(R u76 Z601 76)⟩,⟨(R u76 Z1436 76),(R Z5187 u112 112),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2316,Z6068,Z2316,Z2316⟩,⟨(R u63 Z3232 63),Z6823,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4530,(R Z7794 u118 118),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5443,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2521 49),(R Z6224 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3415,Z6988,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R Z7175 u82 82),(R u65 Z128 65)⟩,⟨Z1075,Z4823,Z1075,Z1075⟩,⟨Z1923,(R Z5736 u106 106),Z1923,Z1923⟩,⟨(R u127 Z2841 127),Z6534,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u40 Z366 40),Z4006,Z7328,(R u40 Z366 40)⟩,⟨(R Z1314 u58 58),Z5093,(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2096,Z5939,Z2096,Z2096⟩,⟨(R u122 Z3100 122),Z6720,(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u15 Z630 15),Z4358,Z7654,(R u15 Z630 15)⟩,⟨Z1483,(R Z5239 u84 84),Z1483,Z1483⟩,⟨Z2345,(R Z6110 u74 74),Z2345,Z2345⟩,⟨(R u127 Z3254 127),Z6845,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4610,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u88 Z1650 88),(R Z5525 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2540 113),Z6272,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3496,(R Z7032 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3823,(R Z7222 u82 82),(R u1 Z213 1)⟩,⟨(R u88 Z1161 88),Z4851,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1941,Z5805,Z1941,Z1941⟩,⟨(R u49 Z2930 49),Z6559,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4124 u84 84),Z7357,(R u65 Z446 65)⟩,⟨Z1369,Z5127,Z1369,Z1369⟩,⟨Z2145,Z5992,Z2145,Z2145⟩,⟨(R u63 Z3127 63),(R Z6753 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z688,Z4410,Z7689,Z688⟩,⟨Z1510,(R (R Z5261 u84 84) u106 106),Z1510,Z1510⟩,⟨Z2362,(R Z6152 u74 74),Z2362,Z2362⟩,⟨(R u63 Z3272 63),(R Z6891 u74 74),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4664 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1763 u106 106),(R Z5581 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2621 113),Z6330,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3553,(R Z7058 u74 74),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R Z7070 u74 74),(R u1 Z5 1)⟩,⟨(R Z886 u22 22),Z4686,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z1813 u100 100),Z5589,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2633 113),(R Z6342 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3858,(R Z7232 u82 82),(R u65 Z227 65)⟩,⟨Z1181,Z4857,Z1181,Z1181⟩,⟨Z1957,(R Z5812 u112 112),Z1957,Z1957⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6570,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R Z455 u74 74),Z4146,Z7389,(R Z455 u74 74)⟩,⟨Z1382,Z5135,Z1382,Z1382⟩,⟨Z2189,Z6000,Z2189,Z2189⟩,⟨(R u127 Z3152 127),(R Z6760 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z694,Z4436,(R Z7695 u118 118),Z694⟩,⟨(R Z1521 u22 22),(R Z5267 u84 84),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2367,(R Z6159 u74 74),Z2367,Z2367⟩,⟨(R u127 Z3294 127),(R Z6904 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R Z7114 u74 74),(R u65 Z31 65)⟩,⟨(R Z965 u84 84),Z4756,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z5643 u112 112),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6439,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u86 Z281 86),Z3881,(R Z7259 u82 82),(R u86 Z281 86)⟩,⟨Z1256,(R Z4884 u106 106),Z1256,Z1256⟩,⟨(R Z2025 u104 104),(R (R Z5843 u106 106) u112 112),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u122 (R Z3015 u106 106) 122),(R Z6624 u118 118),(R u122 (R Z3015 u106 106) 122),(R u122 (R Z3015 u106 106) 122)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4198 u84 84),Z7573,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1412,Z5169,Z1412,Z1412⟩,⟨(R u36 Z2244 36),(R Z6036 u82 82),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3201,Z6806,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z727 15),Z4494,Z7756,(R u15 Z727 15)⟩,⟨(R u86 Z1540 86),(R (R Z5307 u84 84) u112 112),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6198 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3373,Z6971,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3701,(R (R Z7135 u74 74) u118 118),Z88⟩,⟨Z1023,(R (R Z4780 u84 84) u112 112),Z1023,Z1023⟩,⟨Z1899,(R Z5698 u112 112),Z1899,Z1899⟩,⟨(R Z2777 u22 22),Z6500,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u15 Z320 15),Z3979,Z7297,(R u15 Z320 15)⟩,⟨Z1290,(R Z5062 u84 84),Z1290,Z1290⟩,⟨(R u40 (R u36 Z2043 36) 40),(R Z5871 u112 112),(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,⟨(R u127 Z3062 127),Z6691,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4314,Z7623,(R u76 (R Z612 u74 74) 76)⟩,⟨Z1454,(R Z5222 u84 84),Z1454,Z1454⟩,⟨Z2327,Z6086,Z2327,Z2327⟩,⟨(R u63 Z3239 63),Z6829,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4544,Z7837,(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5460 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),Z6243,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,Z6997,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z147,Z3764,(R Z7182 u82 82),Z147⟩,⟨Z1129,(R Z4834 u112 112),Z1129,Z1129⟩,⟨(R u40 Z1928 40),(R Z5747 u112 112),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u127 Z2852 127),Z6540,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4024 u106 106),Z7334,(R u88 Z385 88)⟩,⟨(R (R Z1335 u74 74) u82 82),Z5104,(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨Z2128,(R Z5958 u74 74),Z2128,Z2128⟩,⟨(R u122 Z3109 122),(R Z6735 u74 74),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u79 Z648 79),Z4372,(R Z7665 u118 118),(R u79 Z648 79)⟩,⟨Z1494,(R Z5246 u84 84),Z1494,Z1494⟩,⟨Z2351,(R Z6126 u74 74),Z2351,Z2351⟩,⟨(R u127 Z3260 127),(R Z6854 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4628,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5535 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),Z6284,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3514,(R (R Z7042 u74 74) u82 82),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R Z7097 u74 74),(R u65 Z19 65)⟩,⟨Z917,Z4706,Z917,Z917⟩,⟨(R u40 (R u36 Z1819 36) 40),Z5599,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨Z2645,Z6407,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z238 65),Z3862,(R (R Z7236 u82 82) u118 118),(R u65 Z238 65)⟩,⟨(R u88 Z1218 88),Z4871,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z1972 u104 104),(R (R Z5819 u106 106) u112 112),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2956 113),Z6588,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z479,Z4158,Z7411,Z479⟩,⟨Z1392,(R Z5144 u112 112),Z1392,Z1392⟩,⟨Z2217,Z6011,Z2217,Z2217⟩,⟨(R u127 Z3163 127),Z6766,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z707,Z4450,(R Z7710 u118 118),Z707⟩,⟨Z1527,(R Z5283 u84 84),Z1527,Z1527⟩,⟨Z2384,(R Z6170 u82 82),Z2384,Z2384⟩,⟨(R Z3316 u112 112),(R Z6912 u82 82),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,(R Z7119 u74 74),(R u1 Z36 1)⟩,⟨Z972,Z4763,Z972,Z972⟩,⟨(R u40 (R u36 Z1835 36) 40),Z5654,(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R u49 Z2706 49),Z6452,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3885,(R Z7267 u82 82),(R u86 Z287 86)⟩,⟨Z1264,(R Z4894 u112 112),Z1264,Z1264⟩,⟨(R u40 (R u36 Z2031 36) 40),(R (R Z5848 u106 106) u112 112),(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨(R u63 Z3024 63),Z6662,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4210 u84 84),Z7578,(R u79 Z550 79)⟩,⟨Z1421,(R Z5175 u106 106),Z1421,Z1421⟩,⟨(R u36 Z2253 36),Z6050,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u122 Z3210 122),Z6812,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u15 Z732 15),Z4504,(R Z7761 u118 118),(R u15 Z732 15)⟩,⟨(R u86 Z1544 86),(R Z5312 u84 84),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u40 Z2465 40),(R Z6210 u82 82),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3380,Z6978,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,(R Z7160 u74 74),(R u1 Z104 1)⟩,⟨(R Z1045 u22 22),(R Z4806 u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1906,Z5722,Z1906,Z1906⟩,⟨(R u63 Z2814 63),Z6516,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3990,Z7304,(R u79 Z340 79)⟩,⟨Z1296,(R (R Z5069 u84 84) u112 112),Z1296,Z1296⟩,⟨(R u40 (R u36 Z2047 36) 40),Z5891,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R Z3092 u58 58),(R Z6696 u118 118),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u76 Z616 76),Z4326,Z7643,(R u76 Z616 76)⟩,⟨Z1465,(R (R Z5228 u84 84) u106 106),Z1465,Z1465⟩,⟨Z2331,Z6092,Z2331,Z2331⟩,⟨(R u63 Z3247 63),Z6834,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4594 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1629,(R Z5499 u112 112),Z1629,Z1629⟩,⟨(R u113 Z2532 113),Z6250,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3464,Z7013,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3774,(R (R Z7186 u82 82) u118 118),(R u76 Z172 76)⟩,⟨(R Z1150 u24 24),Z4840,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1934,(R Z5792 u112 112),Z1934,Z1934⟩,⟨(R u40 Z2871 40),Z6550,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4034 u112 112),(R Z7341 u118 118),(R Z401 u104 104)⟩,⟨Z1355,Z5114,Z1355,Z1355⟩,⟨(R Z2134 u106 106),Z5966,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u122 Z3113 122),(R Z6739 u74 74),(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨(R u79 Z659 79),Z4386,Z7678,(R u79 Z659 79)⟩,⟨Z1499,(R Z5253 u84 84),Z1499,Z1499⟩,⟨Z2355,(R Z6131 u74 74),Z2355,Z2355⟩,⟨(R u63 Z3265 63),Z6875,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4640,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5555 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2570 113),Z6306,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3524,(R (R Z7049 u74 74) u82 82),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3587,(R Z7104 u74 74),(R u65 Z23 65)⟩,⟨Z935,(R Z4716 u112 112),Z935,Z935⟩,⟨(R u40 (R u36 Z1823 36) 40),Z5606,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u36 Z2666 36),Z6412,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z260,Z3868,(R Z7245 u82 82),Z260⟩,⟨(R u88 Z1228 88),Z4875,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5828 u112 112),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u122 Z2998 122),(R Z6594 u118 118),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R Z483 u12 12),Z4166,Z7431,(R Z483 u12 12)⟩,⟨Z1396,Z5157,Z1396,Z1396⟩,⟨Z2229,Z6019,Z2229,Z2229⟩,⟨Z3175,Z6770,Z3175,Z3175⟩⟩,⟨⟨Z717,Z4460,Z7724,Z717⟩,⟨Z1532,(R (R Z5293 u84 84) u106 106),Z1532,Z1532⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6184 u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3324,Z6921,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R Z7124 u74 74),(R u1 Z41 1)⟩,⟨Z979,Z4767,Z979,Z979⟩,⟨Z1871,Z5660,Z1871,Z1871⟩,⟨(R u113 Z2739 113),Z6462,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z291,(R Z3907 u84 84),(R Z7280 u82 82),Z291⟩,⟨Z1280,(R Z4898 u112 112),Z1280,Z1280⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z5857 u112 112),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u63 Z3037 63),(R Z6667 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4226 u84 84) u106 106),Z7588,(R u79 Z557 79)⟩,⟨(R u76 Z1430 76),(R Z5183 u112 112),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2278 76),Z6063,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3219,Z6819,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z739 15),Z4522,Z7787,(R u15 Z739 15)⟩,⟨Z1553,(R Z5424 u106 106),Z1553,Z1553⟩,⟨(R u49 Z2514 49),(R Z6218 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3397,Z6984,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R (R Z7165 u74 74) u118 118),(R u65 Z118 65)⟩,⟨(R u86 Z1053 86),Z4818,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1919,Z5729,Z1919,Z1919⟩,⟨(R u127 Z2834 127),Z6523,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4000,Z7322,(R u79 Z346 79)⟩,⟨Z1305,Z5088,Z1305,Z1305⟩,⟨Z2083,Z5911,Z2083,Z2083⟩,⟨Z3096,(R Z6714 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z620 15),Z4350,Z7648,(R u15 Z620 15)⟩,⟨Z1478,(R Z5235 u84 84),Z1478,Z1478⟩,⟨Z2342,(R (R Z6102 u74 74) u82 82),Z2342,Z2342⟩,⟨(R u127 Z3251 127),Z6839,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4604,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u88 Z1646 88),(R Z5514 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2536 113),Z6260,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3491,Z7028,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3813,(R Z7215 u82 82),(R u1 Z200 1)⟩,⟨(R u88 Z1156 88),Z4847,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 Z1938 40),(R Z5799 u106 106),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6555,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z420 1),Z4044,Z7350,(R u1 Z420 1)⟩,⟨Z1363,(R Z5120 u106 106),Z1363,Z1363⟩,⟨Z2140,Z5988,Z2140,Z2140⟩,⟨Z3122,(R Z6749 u82 82),Z3122,Z3122⟩⟩,⟨⟨Z677,(R Z4394 u106 106),(R Z7683 u118 118),Z677⟩,⟨Z1504,(R Z5257 u84 84),Z1504,Z1504⟩,⟨Z2359,(R Z6146 u74 74),Z2359,Z2359⟩,⟨(R u63 Z3269 63),(R Z6885 u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4654 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5569 u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2596 49),Z6316,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3540,(R Z7055 u74 74),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,(R Z7109 u74 74),(R u65 Z27 65)⟩,⟨Z960,Z4726,Z960,Z960⟩,⟨(R u36 Z1827 36),(R (R Z5634 u106 106) u112 112),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2684,Z6430,Z2684,Z2684⟩⟩,⟨⟨(R Z272 u22 22),Z3876,(R Z7251 u82 82),(R Z272 u22 22)⟩,⟨Z1241,(R Z4879 u112 112),Z1241,Z1241⟩,⟨Z2016,Z5835,Z2016,Z2016⟩,⟨(R u122 Z3009 122),Z6619,(R u122 Z3009 122),(R u122 Z3009 122)⟩⟩,⟨⟨(R u15 Z524 15),Z4178,Z7450,(R u15 Z524 15)⟩,⟨Z1403,Z5162,Z1403,Z1403⟩,⟨Z2238,(R Z6024 u118 118),Z2238,Z2238⟩,⟨Z3197,(R Z6777 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z721,Z4478,Z7738,Z721⟩,⟨Z1536,(R (R Z5297 u84 84) u106 106),Z1536,Z1536⟩,⟨Z2401,(R Z6192 u82 82),Z2401,Z2401⟩,⟨Z3352,Z6961,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R Z7129 u74 74),(R u1 Z45 1)⟩,⟨Z986,(R Z4773 u84 84),Z986,Z986⟩,⟨Z1892,Z5678,Z1892,Z1892⟩,⟨(R Z2750 u118 118),Z6482,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z300,Z3939,(R (R Z7290 u82 82) u118 118),Z300⟩,⟨Z1286,Z4902,Z1286,Z1286⟩,⟨(R u40 Z2039 40),(R Z5864 u112 112),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z3051 127),Z6679,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4242 u84 84),Z7602,(R u76 Z608 76)⟩,⟨(R u76 Z1439 76),(R Z5189 u112 112),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2318,Z6070,Z2318,Z2318⟩,⟨(R u63 Z3233 63),Z6824,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4534,(R Z7806 u118 118),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5447 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),(R (R Z6226 u82 82) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,Z6989,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R Z7176 u82 82),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4824,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z1924,(R Z5739 u112 112),Z1924,Z1924⟩,⟨(R u127 Z2846 127),Z6535,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u40 Z368 40),Z4008,Z7329,(R u40 Z368 40)⟩,⟨Z1315,(R Z5095 u106 106),Z1315,Z1315⟩,⟨Z2099,Z5943,Z2099,Z2099⟩,⟨(R u122 Z3101 122),Z6727,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u15 Z634 15),Z4360,Z7655,(R u15 Z634 15)⟩,⟨Z1490,(R (R Z5240 u84 84) u106 106),Z1490,Z1490⟩,⟨Z2347,(R Z6118 u74 74),Z2347,Z2347⟩,⟨(R u127 Z3255 127),(R Z6846 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4612,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1655,(R Z5528 u112 112),Z1655,Z1655⟩,⟨Z2541,Z6274,Z2541,Z2541⟩,⟨Z3498,(R Z7034 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z218,Z3829,(R Z7224 u82 82),Z218⟩,⟨(R u88 Z1162 88),(R Z4852 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1942,(R Z5807 u112 112),Z1942,Z1942⟩,⟨(R u49 Z2932 49),Z6560,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4130,Z7359,(R u65 Z447 65)⟩,⟨Z1370,Z5129,Z1370,Z1370⟩,⟨Z2147,Z5994,Z2147,Z2147⟩,⟨(R u63 Z3128 63),(R Z6754 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z689,Z4418,Z7691,Z689⟩,⟨Z1512,(R Z5263 u84 84),Z1512,Z1512⟩,⟨Z2363,(R Z6154 u74 74),Z2363,Z2363⟩,⟨(R u63 Z3273 63),(R Z6893 u74 74),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4670 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1808,(R Z5582 u112 112),Z1808,Z1808⟩,⟨(R u113 Z2622 113),Z6334,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3559,(R Z7063 u74 74),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R Z7071 u74 74),(R u1 Z7 1)⟩,⟨(R Z887 u22 22),(R Z4694 u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1814 u100 100),(R Z5591 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2634 113),Z6402,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3859,(R Z7233 u82 82),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4858,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z1959,(R Z5813 u112 112),Z1959,Z1959⟩,⟨(R u113 Z2952 113),Z6580,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z469,Z4147,Z7392,Z469⟩,⟨Z1388,Z5137,Z1388,Z1388⟩,⟨Z2191,Z6006,Z2191,Z2191⟩,⟨(R u127 Z3153 127),(R Z6761 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z695,Z4438,Z7702,Z695⟩,⟨(R Z1522 u22 22),(R (R Z5278 u84 84) u106 106),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2368,(R Z6160 u74 74),Z2368,Z2368⟩,⟨(R u127 Z3295 127),(R Z6905 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,(R Z7115 u74 74),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),Z4757,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u36 Z1832 36),(R Z5647 u112 112),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6442 u118 118),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨Z282,Z3882,(R Z7260 u82 82),Z282⟩,⟨Z1259,(R (R Z4885 u106 106) u112 112),Z1259,Z1259⟩,⟨(R Z2027 u104 104),(R Z5844 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u122 (R Z3016 u106 106) 122),Z6654,(R u122 (R Z3016 u106 106) 122),(R u122 (R Z3016 u106 106) 122)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4202 u84 84),Z7574,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1416,(R Z5172 u106 106),Z1416,Z1416⟩,⟨(R u36 Z2247 36),Z6038,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R Z3202 u58 58),Z6807,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4498 u112 112),(R Z7757 u118 118),(R u15 Z728 15)⟩,⟨(R u86 Z1541 86),(R (R Z5308 u84 84) u112 112),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6200 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3375,Z6972,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3703,(R Z7142 u74 74),(R u1 Z91 1)⟩,⟨Z1037,(R Z4781 u84 84),Z1037,Z1037⟩,⟨Z1900,(R Z5702 u112 112),Z1900,Z1900⟩,⟨(R Z2778 u22 22),Z6502,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u79 Z328 79),Z3980,Z7299,(R u79 Z328 79)⟩,⟨Z1291,(R Z5064 u84 84),Z1291,Z1291⟩,⟨(R u40 Z2044 40),Z5879,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u127 Z3063 127),Z6692,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4316,Z7633,(R u76 (R Z613 u74 74) 76)⟩,⟨Z1455,(R Z5223 u84 84),Z1455,Z1455⟩,⟨Z2328,Z6087,Z2328,Z2328⟩,⟨(R u63 Z3241 63),Z6830,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4546,Z7843,(R u79 Z749 79)⟩,⟨Z1606,(R Z5477 u112 112),Z1606,Z1606⟩,⟨(R u113 Z2529 113),Z6244,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,Z6998,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z153,Z3765,(R Z7183 u82 82),Z153⟩,⟨Z1141,Z4835,Z1141,Z1141⟩,⟨Z1930,(R Z5748 u112 112),Z1930,Z1930⟩,⟨Z2855,Z6546,Z2855,Z2855⟩⟩,⟨⟨Z390,Z4028,Z7338,Z390⟩,⟨Z1341,Z5106,Z1341,Z1341⟩,⟨(R Z2130 u106 106),(R Z5960 u74 74),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u122 Z3110 122),(R Z6736 u74 74),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u79 Z656 79),Z4374,Z7673,(R u79 Z656 79)⟩,⟨Z1495,(R Z5247 u84 84),Z1495,Z1495⟩,⟨Z2352,(R Z6127 u74 74),Z2352,Z2352⟩,⟨(R u127 Z3261 127),Z6870,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4632,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5538 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2548 49),(R Z6286 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3515,(R (R Z7043 u74 74) u82 82),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R Z7099 u74 74),(R u65 Z20 65)⟩,⟨Z922,(R Z4710 u112 112),Z922,Z922⟩,⟨(R u36 Z1820 36),(R Z5601 u106 106),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2647,Z6408,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z239 65),Z3863,(R Z7238 u82 82),(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4872 u112 112),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5820 u106 106),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u113 Z2958 113),Z6590,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z480 u12 12),Z4160,Z7412,(R Z480 u12 12)⟩,⟨Z1393,Z5145,Z1393,Z1393⟩,⟨Z2218,Z6012,Z2218,Z2218⟩,⟨(R u127 Z3164 127),Z6767,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z711,(R Z4454 u112 112),Z7719,Z711⟩,⟨(R u86 Z1528 86),(R Z5284 u84 84),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2394,(R Z6174 u82 82),Z2394,Z2394⟩,⟨Z3317,(R Z6914 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R Z7120 u74 74),(R u1 Z37 1)⟩,⟨Z973,(R Z4764 u112 112),Z973,Z973⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z5656 u106 106),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u49 Z2707 49),Z6454,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z288,Z3886,(R (R Z7270 u82 82) u118 118),Z288⟩,⟨Z1265,Z4895,Z1265,Z1265⟩,⟨(R u40 Z2032 40),(R (R Z5849 u106 106) u112 112),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u63 Z3025 63),Z6663,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4212 u84 84),Z7583,(R u79 Z551 79)⟩,⟨(R u76 Z1423 76),(R Z5177 u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2254,Z6054,Z2254,Z2254⟩,⟨Z3213,Z6814,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z734 15),Z4506,Z7763,(R u15 Z734 15)⟩,⟨Z1545,Z5418,Z1545,Z1545⟩,⟨Z2477,(R Z6212 u82 82),Z2477,Z2477⟩,⟨Z3392,Z6979,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R (R Z7161 u74 74) u118 118),(R u65 Z115 65)⟩,⟨(R Z1046 u22 22),Z4808,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1911,Z5723,Z1911,Z1911⟩,⟨(R u63 Z2815 63),Z6518,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3992,(R Z7305 u118 118),(R u79 Z341 79)⟩,⟨Z1299,(R Z5070 u84 84),Z1299,Z1299⟩,⟨(R u40 (R u36 Z2048 36) 40),Z5895,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R Z3093 u58 58),(R Z6703 u118 118),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),Z4334,Z7644,(R u76 (R Z617 u74 74) 76)⟩,⟨Z1467,(R Z5229 u84 84),Z1467,Z1467⟩,⟨Z2338,(R Z6094 u118 118),Z2338,Z2338⟩,⟨(R u127 Z3248 127),Z6835,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4596 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1630 u24 24),(R Z5503 u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2533 113),Z6254,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3465,(R Z7014 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3792,(R Z7190 u82 82),(R u76 Z178 76)⟩,⟨(R Z1151 u24 24),(R Z4842 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 Z1935 40),Z5793,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z2881 u24 24),Z6551,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z406,(R Z4036 u112 112),Z7343,Z406⟩,⟨Z1356,Z5115,Z1356,Z1356⟩,⟨Z2135,Z5968,Z2135,Z2135⟩,⟨Z3114,(R Z6744 u74 74),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z660 79),Z4388,Z7679,(R u79 Z660 79)⟩,⟨Z1500,(R (R Z5254 u84 84) u112 112),Z1500,Z1500⟩,⟨Z2356,(R Z6132 u74 74),Z2356,Z2356⟩,⟨(R u63 Z3266 63),Z6878,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z811,Z4644,Z811,Z811⟩,⟨Z1712,Z5558,Z1712,Z1712⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6310,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3536,(R (R Z7050 u74 74) u82 82),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R (R Z7105 u74 74) u118 118),(R u65 Z24 65)⟩,⟨Z936,(R Z4718 u112 112),Z936,Z936⟩,⟨(R u40 (R u36 Z1824 36) 40),Z5607,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u36 Z2667 36),Z6416,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z262,Z3873,(R (R Z7246 u82 82) u118 118),Z262⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4876 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z1977,(R Z5832 u112 112),Z1977,Z1977⟩,⟨(R u122 Z3002 122),(R Z6596 u118 118),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z484,Z4170,Z7441,Z484⟩,⟨Z1398,(R Z5158 u106 106),Z1398,Z1398⟩,⟨Z2230,Z6020,Z2230,Z2230⟩,⟨Z3177,Z6774,Z3177,Z3177⟩⟩,⟨⟨(R Z718 u74 74),Z4462,Z7727,(R Z718 u74 74)⟩,⟨Z1533,(R (R (R Z5294 u84 84) u106 106) u112 112),Z1533,Z1533⟩,⟨(R Z2398 u112 112),(R Z6186 u82 82),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3325,Z6929,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R Z7125 u74 74),(R u1 Z42 1)⟩,⟨Z980,(R Z4770 u84 84),Z980,Z980⟩,⟨Z1873,Z5662,Z1873,Z1873⟩,⟨(R u113 Z2743 113),Z6470,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u86 Z292 86),Z3923,(R Z7283 u82 82),(R u86 Z292 86)⟩,⟨Z1282,(R Z4899 u112 112),Z1282,Z1282⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z5858 u112 112),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u127 Z3045 127),Z6674,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4234 u84 84),Z7594,(R u76 Z599 76)⟩,⟨(R u76 Z1432 76),Z5184,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6064,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R u122 Z3222 122),Z6820,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u15 Z741 15),Z4524,Z7788,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5431,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2515 49),(R Z6220 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3405,Z6986,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R Z7167 u74 74),(R u65 Z126 65)⟩,⟨(R u86 Z1057 86),Z4821,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1920,(R Z5732 u106 106),Z1920,Z1920⟩,⟨(R u127 Z2837 127),Z6524,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z349,Z4002,Z7324,Z349⟩,⟨(R Z1310 u58 58),Z5090,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2084,Z5915,Z2084,Z2084⟩,⟨(R Z3097 u58 58),Z6715,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4354 u112 112),Z7649,(R u15 Z621 15)⟩,⟨Z1479,(R Z5236 u84 84),Z1479,Z1479⟩,⟨Z2343,(R (R Z6104 u74 74) u82 82),Z2343,Z2343⟩,⟨(R u127 Z3252 127),Z6840,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4606 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u88 Z1647 88),Z5521,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2537 113),Z6262,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3493,(R Z7029 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3816,(R Z7216 u82 82),(R u1 Z201 1)⟩,⟨(R u88 Z1158 88),Z4848,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z1939 40),(R Z5801 u106 106),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2912,Z6556,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z426 1),Z4046,(R Z7351 u118 118),(R u1 Z426 1)⟩,⟨Z1364,(R Z5123 u112 112),Z1364,Z1364⟩,⟨Z2141,Z5990,Z2141,Z2141⟩,⟨Z3124,(R Z6751 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z682,Z4400,(R Z7685 u118 118),Z682⟩,⟨Z1506,(R Z5259 u84 84),Z1506,Z1506⟩,⟨Z2360,(R Z6148 u74 74),Z2360,Z2360⟩,⟨(R u63 Z3270 63),(R Z6889 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4658 u106 106) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1761 u100 100),(R Z5573 u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2598 49),Z6318,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3542,(R Z7056 u74 74),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3601,(R Z7110 u74 74),(R u65 Z28 65)⟩,⟨Z961,Z4728,Z961,Z961⟩,⟨(R u36 Z1828 36),(R Z5636 u106 106),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2694 u100 100),Z6432,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z273 u22 22),Z3878,(R Z7252 u82 82),(R Z273 u22 22)⟩,⟨Z1242,Z4880,Z1242,Z1242⟩,⟨Z2019,(R Z5838 u106 106),Z2019,Z2019⟩,⟨(R u122 (R Z3012 u106 106) 122),Z6620,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u15 Z525 15),Z4182,Z7567,(R u15 Z525 15)⟩,⟨Z1405,Z5163,Z1405,Z1405⟩,⟨Z2240,(R Z6030 u74 74),Z2240,Z2240⟩,⟨(R Z3198 u58 58),Z6781,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R Z722 u74 74),Z4480,Z7745,(R Z722 u74 74)⟩,⟨(R u86 Z1537 86),(R (R Z5299 u84 84) u112 112),(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6194 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3357,Z6963,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,(R Z7131 u74 74),(R u65 Z62 65)⟩,⟨Z990,(R Z4775 u84 84),Z990,Z990⟩,⟨Z1894,Z5679,Z1894,Z1894⟩,⟨Z2767,Z6484,Z2767,Z2767⟩⟩,⟨⟨(R u15 Z308 15),(R Z3959 u112 112),Z7294,(R u15 Z308 15)⟩,⟨Z1287,(R Z5059 u84 84),Z1287,Z1287⟩,⟨(R u40 Z2040 40),(R Z5865 u112 112),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3056 127),Z6680,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4244 u84 84),Z7618,(R u76 Z609 76)⟩,⟨(R Z1442 u84 84),Z5190,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2319,Z6078,Z2319,Z2319⟩,⟨(R u63 Z3234 63),Z6825,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4538 u112 112),Z7833,(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5450 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2525 113),(R (R Z6228 u82 82) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,(R Z6990 u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R Z7177 u82 82),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4825,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u40 Z1925 40),Z5741,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u127 Z2847 127),Z6536,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4014,(R Z7330 u118 118),(R Z374 u24 24)⟩,⟨(R u122 Z1318 122),(R Z5098 u112 112),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨Z2107,(R Z5947 u118 118),Z2107,Z2107⟩,⟨Z3105,Z6728,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z645 79),Z4362,Z7656,(R u79 Z645 79)⟩,⟨Z1491,(R (R Z5243 u84 84) u112 112),Z1491,Z1491⟩,⟨Z2348,(R Z6120 u74 74),Z2348,Z2348⟩,⟨(R u127 Z3256 127),Z6851,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4616,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5529,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2542 49),Z6278,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3506,(R (R Z7037 u74 74) u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3830,(R (R Z7225 u82 82) u118 118),(R u65 Z221 65)⟩,⟨(R u88 Z1165 88),Z4854,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1943,Z5808,Z1943,Z1943⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6562 u118 118),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u65 Z449 65),Z4134,Z7367,(R u65 Z449 65)⟩,⟨Z1371,(R Z5131 u106 106),Z1371,Z1371⟩,⟨Z2149,Z5995,Z2149,Z2149⟩,⟨(R u63 Z3137 63),(R Z6755 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z690,Z4422,Z7692,Z690⟩,⟨Z1513,(R (R Z5264 u84 84) u112 112),Z1513,Z1513⟩,⟨Z2364,(R Z6155 u74 74),Z2364,Z2364⟩,⟨(R u63 Z3274 63),(R Z6896 u74 74),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z878,(R Z4678 u112 112),Z878,Z878⟩,⟨Z1809,(R Z5583 u112 112),Z1809,Z1809⟩,⟨(R u113 Z2623 113),Z6336,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3560,(R Z7064 u74 74),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3574,(R Z7095 u74 74),(R u1 Z12 1)⟩,⟨Z888,(R Z4696 u112 112),Z888,Z888⟩,⟨(R Z1815 u100 100),(R Z5594 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2635 113),Z6404,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R Z7234 u82 82),(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4868,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z1968,Z5814,Z1968,Z1968⟩,⟨(R u113 Z2953 113),Z6583,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z476,Z4154,(R Z7393 u118 118),Z476⟩,⟨Z1389,Z5139,Z1389,Z1389⟩,⟨Z2212,Z6008,Z2212,Z2212⟩,⟨(R u127 Z3154 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z705,Z4440,Z7708,Z705⟩,⟨(R Z1525 u22 22),(R (R Z5281 u84 84) u112 112),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2382,(R (R Z6162 u74 74) u118 118),Z2382,Z2382⟩,⟨(R u127 Z3297 127),(R Z6906 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R (R Z7116 u74 74) u118 118),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),Z4759,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u36 Z1833 36),(R Z5648 u112 112),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6443 u118 118),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u86 Z283 86),Z3883,(R Z7261 u82 82),(R u86 Z283 86)⟩,⟨Z1260,(R Z4886 u106 106),Z1260,Z1260⟩,⟨(R Z2028 u104 104),(R Z5846 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u122 (R Z3017 u106 106) 122),Z6659,(R u122 (R Z3017 u106 106) 122),(R u122 (R Z3017 u106 106) 122)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4206 u84 84),Z7575,(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1418 u12 12),(R Z5173 u106 106),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2248,Z6040,Z2248,Z2248⟩,⟨(R Z3203 u58 58),Z6808,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4500 u112 112),Z7759,(R u15 Z730 15)⟩,⟨Z1542,(R (R Z5309 u84 84) u112 112),Z1542,Z1542⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6202 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3376,Z6974,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,(R (R Z7150 u74 74) u118 118),(R u1 Z92 1)⟩,⟨Z1038,(R Z4782 u84 84),Z1038,Z1038⟩,⟨Z1901,(R Z5704 u112 112),Z1901,Z1901⟩,⟨(R Z2779 u22 22),Z6510,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3982 u84 84),Z7301,(R u79 Z331 79)⟩,⟨Z1293,(R (R Z5066 u84 84) u106 106),Z1293,Z1293⟩,⟨(R u40 Z2045 40),(R Z5883 u74 74),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z3068,(R Z6694 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),Z4318,Z7639,(R u76 (R Z614 u74 74) 76)⟩,⟨Z1456,(R Z5224 u84 84),Z1456,Z1456⟩,⟨Z2329,Z6088,Z2329,Z2329⟩,⟨(R u63 Z3242 63),Z6831,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4550,(R Z7844 u118 118),(R u79 Z750 79)⟩,⟨(R Z1627 u24 24),(R (R Z5490 u106 106) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2530 113),Z6246,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,(R Z6999 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3771,(R Z7184 u82 82),(R u36 Z160 36)⟩,⟨Z1142,Z4836,Z1142,Z1142⟩,⟨Z1931,(R Z5749 u112 112),Z1931,Z1931⟩,⟨Z2859,Z6547,Z2859,Z2859⟩⟩,⟨⟨(R u88 Z391 88),Z4030,Z7339,(R u88 Z391 88)⟩,⟨Z1343,(R Z5111 u112 112),Z1343,Z1343⟩,⟨(R Z2131 u106 106),(R Z5962 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u122 Z3111 122),(R Z6737 u74 74),(R u122 Z3111 122),(R u122 Z3111 122)⟩⟩,⟨⟨(R u79 Z657 79),Z4376,Z7674,(R u79 Z657 79)⟩,⟨Z1496,(R Z5249 u84 84),Z1496,Z1496⟩,⟨Z2353,(R Z6128 u74 74),Z2353,Z2353⟩,⟨(R u127 Z3263 127),Z6871,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4634 u112 112),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5539,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),Z6298,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3517,(R (R Z7047 u74 74) u82 82),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R Z7101 u74 74),(R u65 Z21 65)⟩,⟨Z923,(R Z4712 u112 112),Z923,Z923⟩,⟨(R u36 Z1821 36),(R Z5604 u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2664 36),Z6410,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z244,Z3864,(R Z7243 u82 82),Z244⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4873,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5824 u112 112),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u122 Z2992 122),Z6591,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4162 u106 106),Z7429,(R Z481 u12 12)⟩,⟨Z1394,Z5146,Z1394,Z1394⟩,⟨Z2223,Z6016,Z2223,Z2223⟩,⟨(R u127 Z3165 127),Z6768,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z712,(R Z4456 u112 112),Z7720,Z712⟩,⟨Z1530,(R (R Z5288 u84 84) u112 112),Z1530,Z1530⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6176 u82 82),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3320,Z6919,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R Z7122 u74 74),(R u1 Z38 1)⟩,⟨Z974,Z4765,Z974,Z974⟩,⟨(R u40 (R u36 Z1837 36) 40),Z5658,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u49 Z2719 49),Z6456,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z289 86),Z3895,(R Z7278 u82 82),(R u86 Z289 86)⟩,⟨Z1267,Z4896,Z1267,Z1267⟩,⟨(R u40 Z2033 40),(R Z5850 u106 106),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u63 Z3031 63),Z6664,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4218 u84 84),Z7585,(R u79 Z555 79)⟩,⟨(R u76 Z1426 76),(R Z5179 u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u36 Z2256 36),Z6058,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u122 Z3215 122),Z6815,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u15 Z735 15),Z4510,(R Z7764 u118 118),(R u15 Z735 15)⟩,⟨(R u86 Z1546 86),Z5419,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2510 49),(R Z6214 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3393,(R Z6980 u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R Z7163 u74 74),(R u65 Z116 65)⟩,⟨(R Z1048 u22 22),(R Z4809 u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1912,Z5724,Z1912,Z1912⟩,⟨(R u63 Z2824 63),Z6519,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3994,Z7320,(R u79 Z343 79)⟩,⟨Z1300,(R Z5071 u84 84),Z1300,Z1300⟩,⟨(R u40 (R u36 Z2049 36) 40),Z5903,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R Z3094 u58 58),(R Z6704 u118 118),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z618,Z4340,Z7646,Z618⟩,⟨Z1470,(R (R Z5231 u84 84) u112 112),Z1470,Z1470⟩,⟨Z2339,(R Z6095 u118 118),Z2339,Z2339⟩,⟨(R u127 Z3249 127),Z6836,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4600,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1631 u24 24),Z5509,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2534 113),Z6255,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3488,(R Z7025 u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3794,(R Z7191 u82 82),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1153 u24 24),Z4844,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z1936 40),(R Z5797 u106 106),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u88 Z2892 88),Z6552,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z414 1),Z4040,Z7345,(R u1 Z414 1)⟩,⟨Z1357,Z5116,Z1357,Z1357⟩,⟨Z2137,Z5982,Z2137,Z2137⟩,⟨Z3115,(R Z6745 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z669,Z4390,(R Z7680 u118 118),Z669⟩,⟨Z1501,(R Z5255 u84 84),Z1501,Z1501⟩,⟨Z2357,(R Z6136 u74 74),Z2357,Z2357⟩,⟨(R u63 Z3267 63),(R Z6881 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4646,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1723 36),(R Z5562 u112 112),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2594,Z6311,Z2594,Z2594⟩,⟨Z3538,(R (R (R Z7051 u74 74) u82 82) u118 118),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R Z7107 u74 74),(R u65 Z25 65)⟩,⟨Z939,Z4722,Z939,Z939⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z5621 u112 112),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨Z2669,Z6418,Z2669,Z2669⟩⟩,⟨⟨(R Z270 u22 22),Z3874,(R Z7248 u82 82),(R Z270 u22 22)⟩,⟨Z1235,Z4877,Z1235,Z1235⟩,⟨(R u40 Z1978 40),(R Z5833 u112 112),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u122 Z3004 122),Z6610,(R u122 Z3004 122),(R u122 Z3004 122)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4174 u112 112),(R Z7442 u118 118),(R Z485 u12 12)⟩,⟨Z1399,Z5160,Z1399,Z1399⟩,⟨Z2236,(R Z6022 u118 118),Z2236,Z2236⟩,⟨Z3186,Z6775,Z3186,Z3186⟩⟩,⟨⟨(R Z719 u74 74),Z4466,(R Z7730 u118 118),(R Z719 u74 74)⟩,⟨(R u86 Z1534 86),(R (R Z5295 u84 84) u106 106),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2399 u106 106),(R Z6188 u82 82),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3326,Z6935,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R (R Z7126 u74 74) u118 118),(R u1 Z43 1)⟩,⟨Z984,(R Z4771 u84 84),Z984,Z984⟩,⟨Z1881,(R Z5676 u112 112),Z1881,Z1881⟩,⟨(R u113 Z2744 113),Z6474,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u86 Z293 86),Z3927,(R Z7284 u82 82),(R u86 Z293 86)⟩,⟨Z1283,(R Z4900 u112 112),Z1283,Z1283⟩,⟨(R u40 (R u36 Z2037 36) 40),(R Z5859 u112 112),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R u127 Z3049 127),Z6676,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z4238 u84 84) u112 112),(R Z7595 u118 118),(R u76 Z600 76)⟩,⟨Z1433,Z5186,Z1433,Z1433⟩,⟨Z2295,Z6066,Z2295,Z2295⟩,⟨(R Z3227 u118 118),Z6821,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4526 u106 106),Z7791,(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5436 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),(R Z6222 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3412,Z6987,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R Z7173 u82 82),(R u65 Z127 65)⟩,⟨(R u86 Z1058 86),(R Z4822 u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1922,(R (R Z5734 u106 106) u112 112),Z1922,Z1922⟩,⟨(R u127 Z2840 127),(R Z6526 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z353,Z4004,Z7327,Z353⟩,⟨(R Z1311 u58 58),Z5091,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2095,Z5931,Z2095,Z2095⟩,⟨(R u122 Z3099 122),Z6719,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4356 u112 112),(R Z7650 u118 118),(R u15 Z622 15)⟩,⟨Z1480,(R Z5238 u84 84),Z1480,Z1480⟩,⟨Z2344,(R Z6106 u74 74),Z2344,Z2344⟩,⟨(R u127 Z3253 127),Z6843,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4608 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u88 Z1649 88),Z5523,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2538 113),Z6270,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3495,Z7031,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3817,(R Z7221 u82 82),(R u1 Z211 1)⟩,⟨(R u88 Z1159 88),Z4850,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z1940 40),(R Z5803 u112 112),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u49 Z2927 49),Z6558,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z429,(R Z4122 u84 84),Z7353,Z429⟩,⟨Z1366,Z5125,Z1366,Z1366⟩,⟨Z2143,Z5991,Z2143,Z2143⟩,⟨(R u63 Z3126 63),(R Z6752 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z683,(R Z4406 u112 112),Z7688,Z683⟩,⟨Z1507,(R Z5260 u84 84),Z1507,Z1507⟩,⟨Z2361,(R Z6150 u74 74),Z2361,Z2361⟩,⟨(R u63 Z3271 63),(R Z6890 u74 74),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4660 u106 106) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5577 u112 112),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2619,Z6326,Z2619,Z2619⟩,⟨Z3543,(R Z7057 u74 74),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3602,(R Z7112 u74 74),(R u65 Z29 65)⟩,⟨Z962,(R Z4751 u84 84),Z962,Z962⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z5637 u106 106),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R Z2695 u84 84),Z6436,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z275,Z3879,(R Z7254 u82 82),Z275⟩,⟨Z1247,Z4881,Z1247,Z1247⟩,⟨Z2022,(R (R Z5839 u106 106) u112 112),Z2022,Z2022⟩,⟨(R u122 Z3013 122),(R Z6622 u118 118),(R u122 Z3013 122),(R u122 Z3013 122)⟩⟩,⟨⟨(R u15 Z529 15),Z4186,Z7569,(R u15 Z529 15)⟩,⟨Z1407,Z5164,Z1407,Z1407⟩,⟨Z2241,(R Z6031 u74 74),Z2241,Z2241⟩,⟨(R Z3199 u58 58),Z6782,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R Z723 u74 74),Z4482,(R Z7746 u118 118),(R Z723 u74 74)⟩,⟨Z1538,(R Z5301 u84 84),Z1538,Z1538⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6195 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3366,Z6968,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R Z7133 u74 74),(R u65 Z65 65)⟩,⟨(R Z995 u24 24),(R Z4776 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1896,(R (R Z5689 u106 106) u112 112),Z1896,Z1896⟩,⟨(R Z2775 u22 22),(R Z6486 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z314 15),Z3967,Z7295,(R u15 Z314 15)⟩,⟨Z1288,(R Z5060 u84 84),Z1288,Z1288⟩,⟨(R u40 (R u36 Z2041 36) 40),(R Z5869 u112 112),(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨(R u127 Z3057 127),(R Z6682 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4246 u84 84),Z7619,(R u76 Z610 76)⟩,⟨Z1447,Z5191,Z1447,Z1447⟩,⟨Z2321,Z6080,Z2321,Z2321⟩,⟨(R u63 Z3235 63),Z6826,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4540 u112 112),Z7834,(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5452,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),Z6234,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3420,Z6993,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z139,Z3762,(R Z7178 u82 82),Z139⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4827,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u40 Z1926 40),(R Z5743 u112 112),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u127 Z2849 127),Z6538,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z380,Z4016,Z7332,Z380⟩,⟨(R u122 Z1321 122),Z5102,(R u122 Z1321 122),(R u122 Z1321 122)⟩,⟨Z2109,Z5954,Z2109,Z2109⟩,⟨Z3106,(R (R Z6731 u74 74) u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z646 79),Z4366,Z7657,(R u79 Z646 79)⟩,⟨Z1492,(R Z5244 u84 84),Z1492,Z1492⟩,⟨Z2349,(R Z6122 u74 74),Z2349,Z2349⟩,⟨(R u127 Z3257 127),Z6852,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4618,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5531,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),Z6280,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3508,(R (R Z7040 u74 74) u82 82),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3832,(R Z7227 u82 82),(R u65 Z225 65)⟩,⟨Z1167,(R Z4855 u112 112),Z1167,Z1167⟩,⟨Z1944,Z5810,Z1944,Z1944⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6563 u118 118),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u65 Z450 65),Z4138,(R Z7375 u118 118),(R u65 Z450 65)⟩,⟨Z1375,Z5133,Z1375,Z1375⟩,⟨Z2151,Z5996,Z2151,Z2151⟩,⟨(R u63 Z3140 63),(R Z6758 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z691,Z4426,Z7693,Z691⟩,⟨Z1516,(R Z5265 u84 84),Z1516,Z1516⟩,⟨Z2365,(R Z6156 u74 74),Z2365,Z2365⟩,⟨(R u127 Z3291 127),(R (R Z6899 u74 74) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z879,(R Z4680 u112 112),Z879,Z879⟩,⟨Z1810,Z5584,Z1810,Z1810⟩,⟨(R u113 Z2624 113),Z6338,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3561,(R Z7065 u74 74),Z3561,Z3561⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30755 ok30755)
