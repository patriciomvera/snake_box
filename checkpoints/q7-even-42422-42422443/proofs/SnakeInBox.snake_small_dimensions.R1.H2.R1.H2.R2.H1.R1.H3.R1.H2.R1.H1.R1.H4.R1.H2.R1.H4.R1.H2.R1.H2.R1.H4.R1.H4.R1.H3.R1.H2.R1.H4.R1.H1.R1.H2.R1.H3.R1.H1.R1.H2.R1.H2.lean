import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s26078 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10939293740) (lf 155655) (lf 155655)) (node (lf 303139) (lf 8264979100320919928860) (lf 303139) (lf 303139)) (node (lf 5436432397) (lf 1004406082137194534) (lf 5436432397) (lf 5436432397)) (node (lf 16577880243) (lf 7453286327881157722132) (lf 16577880243) (lf 16577880243))) (node (node (lf 684626317392527492) (lf 102265520603176) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1351112876580175884) (lf 1080987063388209192) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 16577650839) (lf 127558314950736) (lf 16577650839) (lf 16577650839)) (node (lf 16846250203) (lf 1098979475154960420) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013756563) (lf 927843788759089210) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 1008916279774150708) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12987084341976450695248) (lf 909828288926007304) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3490065) (lf 8560136020396645777450) (lf 3490065) (lf 3490065))) (node (node (lf 12550643867) (lf 8265069165716397735952) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 105014366601228) (lf 532543) (lf 532543)) (node (lf 66528037642341) (lf 945849385739436044) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342661) (lf 8117513251714218213436) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 927831143100301328) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 98967120789636) (lf 8855446047466539712540) (lf 98967120789636) (lf 98967120789636)) (node (lf 131405532717255) (lf 860290894329774122) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712114357) (lf 7748479269057321205780) (lf 16712114357) (lf 16712114357))) (node (node (lf 909820593553129611) (lf 100060054863916) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 16107552912) (lf 1116991671687872556) (lf 16107552912) (lf 16107552912)) (node (lf 1843353) (lf 1044909887320064008) (lf 1843353) (lf 1843353)) (node (lf 1153058959936684220) (lf 8560199067492894195748) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10537312403) (lf 113263121031246) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 1116994970222854202) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925349) (lf 9002902895471056437256) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 9002893911361545863218) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663781805736280076) (lf 109961363685400) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 122609103093772) (lf 1614019) (lf 1614019)) (node (lf 1958123) (lf 12348686348) (lf 1958123) (lf 1958123)) (node (lf 3359063) (lf 9003056054142271029322) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221666949) (lf 927831143637172248) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 837765192095219752) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192721) (lf 122608701341764) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781975) (lf 9003056024455457079316) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956875) (lf 837765199141748782) (lf 9731956875) (lf 9731956875)) (node (lf 8929061900174174208146) (lf 131948912050220) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 121510733373595) (lf 6567779555349635563528) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023615) (lf 9002812839971183280166) (lf 2023615) (lf 2023615))) (node (node (lf 5838921751) (lf 1008923977362178134) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 981897981886939214) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852597349) (lf 101165002031116) (lf 7852597349) (lf 7852597349)) (node (lf 3326251) (lf 891820490707484740) (lf 3326251) (lf 3326251))) (node (node (lf 1319067) (lf 819740897712603164) (lf 1319067) (lf 1319067)) (node (lf 113812943986823) (lf 882810540257738772) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584210991) (lf 111056043720716) (lf 7584210991) (lf 7584210991)) (lf 3539297))) (node (node (node (lf 11208417415) (lf 89620667170844) (lf 11208417415) (lf 11208417415)) (node (lf 58827026554891) (lf 13422297128) (lf 58827026554891) (lf 58827026554891)) (node (lf 2007261) (lf 1004418178778546244) (lf 2007261) (lf 2007261)) (node (lf 16712114361) (lf 8560054952304818077732) (lf 16712114361) (lf 16712114361))) (node (node (lf 10035389081661512728584) (lf 981891933230809140) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 134702591025331) (lf 900818893197967406) (lf 134702591025331) (lf 134702591025331)) (node (lf 14832853149) (lf 6567806576947399835656) (lf 14832853149) (lf 14832853149)) (node (lf 3187075) (lf 8560199068592405823526) (lf 3187075) (lf 3187075))) (node (node (lf 101715094462601) (lf 1008885487810969616) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548349) (lf 1004384089891045384) (lf 1548349) (lf 1548349)) (node (lf 7986815079) (lf 990882084149297164) (lf 7986815079) (lf 7986815079)) (node (lf 3391803) (lf 134152767570000) (lf 3391803) (lf 3391803))) (node (node (lf 2214830097) (lf 927827290380140572) (lf 2214830097) (lf 2214830097)) (node (lf 15638012041) (lf 882810541331480612) (lf 15638012041) (lf 15638012041)) (node (lf 13577380161132323209296) (lf 6936714443421567451156) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3277173)))) (node (node (node (node (lf 1138821) (lf 119859854393379) (lf 1138821) (lf 1138821)) (node (lf 1351843) (lf 927827290380304412) (lf 1351843) (lf 1351843)) (node (lf 6241787973) (lf 1004413778718703654) (lf 6241787973) (lf 6241787973)) (node (lf 9224480056519836713138) (lf 846777894948012052) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 900803498022609028) (lf 113260637044776) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11142328850567594852366) (lf 819750793317302316) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1843415) (lf 666607512983797768) (lf 1843415) (lf 1843415)) (node (lf 16846332093) (lf 7748479277853414228004) (lf 16846332093) (lf 16846332093))) (node (node (lf 1220629) (lf 1008908582051905594) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 8855364995867386429492) (lf 101717107957927) (lf 101717107957927)) (node (lf 12987084341976450596896) (lf 1098979473275912200) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3293461) (lf 8560280135584721895466) (lf 3293461) (lf 3293461))) (node (node (lf 12550627467) (lf 702645107706527768) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 105014769303564) (lf 1564859) (lf 1564859)) (node (lf 13282160193960349040680) (lf 101167015542796) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3375437) (lf 9003056046445689634876) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2483101701) (lf 1008895936393117712) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682161262724) (lf 100059182366760) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1071978770998050958) (lf 105014769614890) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443547829) (lf 7453367392674450538516) (lf 16443547829) (lf 16443547829))) (node (node (lf 24740957921293) (lf 13423108140) (lf 24740957921293) (lf 24740957921293)) (node (lf 32439150206995) (lf 1008906378532012076) (lf 32439150206995) (lf 32439150206995)) (node (lf 16711950537) (lf 6272559592575707807752) (lf 16711950537) (lf 16711950537)) (node (lf 974959) (lf 1098968476817162276) (lf 974959) (lf 974959))) (node (node (lf 99516071190661) (lf 131954818441328) (lf 99516071190661) (lf 99516071190661)) (node (lf 136901614297241) (lf 1117002671233892410) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925351) (lf 945830694042075144) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 1098976173398556722) (lf 3227941) (lf 3227941))) (node (node (lf 990879889489084564) (lf 109961363849240) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1613893) (lf 120959097602060) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 134152767569932) (lf 16040943819) (lf 16040943819)) (node (lf 3539287) (lf 1044956066809086032) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1006706695) (lf 981891931351760920) (lf 1006706695) (lf 1006706695)) (node (lf 1035923583015338118) (lf 837768490630152232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12470404365078690807826) (lf 134153237889140) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2039929) (lf 6936723459416915230756) (lf 2039929) (lf 2039929))) (node (node (lf 11745222795) (lf 109964250431534) (lf 11745222795) (lf 11745222795)) (node (lf 33538661834773) (lf 123158724870188) (lf 33538661834773) (lf 33538661834773)) (node (lf 8191345281055680184474) (lf 7453223270889304653832) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034801) (lf 990893084232089638) (lf 8658034801) (lf 8658034801))) (node (node (lf 12282159251) (lf 1080987066810892384) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 1080983770759037018) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852564517) (lf 945837291111350284) (lf 7852564517) (lf 7852564517)) (node (lf 3359023) (lf 1044942878038360132) (lf 3359023) (lf 3359023))) (node (node (lf 1826977) (lf 927827290380107804) (lf 1826977) (lf 1826977)) (node (lf 7896134315035445444742) (lf 105013293219860) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194319) (lf 120952453726220) (lf 16175194319) (lf 16175194319)) (lf 3342691))) (node (node (node (lf 22541666164743) (lf 927848736091652124) (lf 22541666164743) (lf 22541666164743)) (node (lf 129205167055019) (lf 136347495432232) (lf 129205167055019) (lf 129205167055019)) (node (lf 2007189) (lf 1099000917779185732) (lf 2007189) (lf 2007189)) (node (lf 16712016057) (lf 7305712384087305895972) (lf 16712016057) (lf 16712016057))) (node (node (lf 87970662170760) (lf 1116999922052169780) (lf 87970662170760) (lf 87970662170760)) (node (lf 134702859493557) (lf 7600896326860307644468) (lf 134702859493557) (lf 134702859493557)) (node (lf 15101304989) (lf 7453250292487068925960) (lf 15101304989) (lf 15101304989)) (node (lf 3326211) (lf 9003001991155533185062) (lf 3326211) (lf 3326211))) (node (node (lf 10268876937) (lf 927820693310373904) (lf 10268876937) (lf 10268876937)) (node (lf 33539064504365) (lf 122607895642120) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040927463) (lf 801731996492808204) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 1098999267706437724) (lf 3350935) (lf 3350935))) (node (node (lf 4362346521) (lf 1116978477548273692) (lf 4362346521) (lf 4362346521)) (node (lf 7181393995) (lf 105014366961700) (lf 7181393995) (lf 7181393995)) (node (lf 1974505) (lf 8560027921910960783380) (lf 1974505) (lf 1974505)) (lf 3375481)))) (node (node (node (node (lf 1138823) (lf 89619861667856) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 927851484870721564) (lf 1351717) (lf 1351717)) (node (lf 1495239061718728716) (lf 1004418176765280294) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 13724918087124272316468) (lf 101165002522644) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5033271307) (lf 123156241842216) (lf 5033271307) (lf 5033271307)) (node (lf 16040452267) (lf 1008901980485435436) (lf 16040452267) (lf 16040452267)) (node (lf 15101255881) (lf 801715503818178568) (lf 15101255881) (lf 15101255881)) (node (lf 2105589) (lf 7453367401470543560740) (lf 2105589) (lf 2105589))) (node (node (lf 29138736029701) (lf 113260637044800) (lf 29138736029701) (lf 29138736029701)) (node (lf 135802102669479) (lf 8855446060660679245876) (lf 135802102669479) (lf 135802102669479)) (node (lf 942181) (lf 7748479262460251439112) (lf 942181) (lf 942181)) (node (lf 3473689) (lf 909828291744579634) (lf 3473689) (lf 3473689))) (node (node (lf 1286173) (lf 83565836828696) (lf 1286173) (lf 1286173)) (node (lf 1441222253865320508) (lf 12819300364) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 9150666052579048063176) (lf 945853783786012684) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359055) (lf 1044942872669454404) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630618117) (lf 89620398538776) (lf 4630618117) (lf 4630618117)) (node (lf 56628003282983) (lf 113254932512808) (lf 56628003282983) (lf 56628003282983)) (node (lf 7583965263) (lf 105015306485810) (lf 7583965263) (lf 7583965263)) (node (lf 8121147447) (lf 909808493958610964) (lf 8121147447) (lf 8121147447))) (node (node (lf 80999653353768227677749252) (lf 119857706909740) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 92487031319405306755432466) (lf 1008908577555300396) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1794139) (lf 7231790284410349322248) (lf 1794139) (lf 1794139)) (node (lf 2105583) (lf 9003001990056021557284) (lf 2105583) (lf 2105583))) (node (node (lf 10537312389) (lf 963883583041880142) (lf 10537312389) (lf 10537312389)) (node (lf 1116994424628740248) (lf 113263120072768) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1990891) (lf 8117513223126915891208) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 882808893406216252) (lf 3162407) (lf 3162407))) (node (node (lf 990895282853224596) (lf 1080973871933161496) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 15369543813) (lf 134153237331980) (lf 15369543813) (lf 15369543813)) (node (lf 15772246187) (lf 945859281344233484) (lf 15772246187) (lf 15772246187)) (node (lf 3293533) (lf 9003056064037875679324) (lf 3293533) (lf 3293533)))) (node (node (node (lf 4764852231) (lf 89620666974236) (lf 4764852231) (lf 4764852231)) (node (lf 57727112241189) (lf 963869282075574312) (lf 57727112241189) (lf 57727112241189)) (node (lf 16309248211) (lf 1004411581171810364) (lf 16309248211) (lf 16309248211)) (node (lf 136905775554745) (lf 8117315080136474017828) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13892968591) (lf 981891932828155950) (lf 13892968591) (lf 13892968591)) (node (lf 64324987412501) (lf 1008919572671741996) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810525) (lf 6272640657369000624136) (lf 1810525) (lf 1810525)) (node (lf 8657969217) (lf 7748479278952925855782) (lf 8657969217) (lf 8657969217))) (node (node (lf 1253401) (lf 702640709391581200) (lf 1253401) (lf 1253401)) (node (lf 138001260109995) (lf 9150666037728258162766) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638241477) (lf 747687700647411724) (lf 15638241477) (lf 15638241477)) (node (lf 3162419) (lf 1044943977549987910) (lf 3162419) (lf 3162419))) (node (node (lf 1826971) (lf 1080949679992406044) (lf 1826971) (lf 1826971)) (node (lf 13490512069) (lf 1098983322371915796) (lf 13490512069) (lf 13490512069)) (node (lf 16040911055) (lf 1044950569250865164) (lf 16040911055) (lf 16040911055)) (lf 3309929))) (node (node (node (lf 9740061023700435124228) (lf 1008895937198424092) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1053944578863022218) (lf 123158724870184) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1761367) (lf 1099000917913403462) (lf 1761367) (lf 1761367)) (node (lf 8255266907) (lf 9002812838871671652388) (lf 8255266907) (lf 8255266907))) (node (node (lf 5570256915) (lf 963877534855512118) (lf 5570256915) (lf 5570256915)) (node (lf 103915996881045) (lf 109963242897460) (lf 103915996881045) (lf 103915996881045)) (node (lf 778331) (lf 9002776794681489833992) (lf 778331) (lf 778331)) (node (lf 3211529) (lf 882806693443436586) (lf 3211529) (lf 3211529))) (node (node (lf 12416393353) (lf 9150395787665754980368) (lf 12416393353) (lf 12416393353)) (node (lf 35738221977629) (lf 1004413776705437704) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040911047) (lf 909818389160312844) (lf 16040911047) (lf 16040911047)) (node (lf 3473729) (lf 8117450201319434911804) (lf 3473729) (lf 3473729))) (node (node (lf 6510092321) (lf 900818891990007836) (lf 6510092321) (lf 6510092321)) (node (lf 120410416439435) (lf 1099000915631702052) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679251) (lf 9002758786880050085908) (lf 7852679251) (lf 7852679251)) (lf 3539321)))) (node (node (node (node (lf 1204363) (lf 837759150552727568) (lf 1204363) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 8265069172313467502620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535523106831) (lf 1044957720237375526) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007283) (lf 7231970434992514236436) (lf 2007283) (lf 2007283))) (node (node (lf 13624270987) (lf 98959536521251) (lf 13624270987) (lf 13624270987)) (node (lf 16174669969) (lf 109963242799148) (lf 16174669969) (lf 16174669969)) (node (lf 14430052505) (lf 909801896485683208) (lf 14430052505) (lf 14430052505)) (node (lf 17248788669) (lf 9002893903664964468772) (lf 17248788669) (lf 17248788669))) (node (node (lf 86321931657363) (lf 123156241842240) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968320663) (lf 109963645550650) (lf 135801968320663) (lf 135801968320663)) (node (lf 843811) (lf 882780299124572168) (lf 843811) (lf 843811)) (node (lf 3490077) (lf 7231970451485188653106) (lf 3490077) (lf 3490077))) (node (node (lf 51129237020685) (lf 1008889885857480728) (lf 51129237020685) (lf 51129237020685)) (node (lf 565315) (lf 122608163454988) (lf 565315) (lf 565315)) (node (lf 1117024664621465800) (lf 103366441533452) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3162451) (lf 990900775847329862) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10000343173) (lf 878300893584719896) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 131948911886376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843434513) (lf 1098976173398679602) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130775) (lf 1044916484390387732) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301723147) (lf 136350381572140) (lf 5301723147) (lf 5301723147)) (node (lf 102816619585683) (lf 113254932676652) (lf 102816619585683) (lf 102816619585683)) (node (lf 50033349713947) (lf 8117233999950018412552) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056415) (lf 7231889380094826070054) (lf 2056415) (lf 2056415))) (node (node (lf 1237015) (lf 1008919579315667022) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 1008919572671742016) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 738671705165299724) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 945859288189517884) (lf 3162411) (lf 3162411))) (node (node (lf 221207) (lf 9150593950447406153752) (lf 221207) (lf 221207)) (node (lf 12027736546106338197510) (lf 1004393986301149204) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 909834881834975244) (lf 1957999) (lf 1957999)) (lf 3440993))) (node (node (node (lf 11208302727) (lf 878300893853155356) (lf 11208302727) (lf 11208302727)) (node (lf 32438747504683) (lf 109963377033256) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728709) (lf 909834889686761540) (lf 1728709) (lf 1728709)) (node (lf 17249018101) (lf 7231889378995314442276) (lf 17249018101) (lf 17249018101))) (node (node (lf 18143082815497) (lf 98966985769012) (lf 18143082815497) (lf 18143082815497)) (node (lf 64324987297813) (lf 1008926169741606956) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321693) (lf 7453232278088559411208) (lf 6510321693) (lf 6510321693)) (node (lf 2105569) (lf 7453367402570055188518) (lf 2105569) (lf 2105569))) (node (node (lf 1261021641035644936) (lf 7600761199080276983824) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9224227824150620029098) (lf 122606687084582) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876133) (lf 882795691481792524) (lf 1876133) (lf 1876133)) (node (lf 3424567) (lf 1044946176573243466) (lf 3424567) (lf 3424567))) (node (node (lf 1826959) (lf 819740897712635932) (lf 1826959) (lf 1826959)) (node (lf 13490512009) (lf 1004396186398179364) (lf 13490512009) (lf 13490512009)) (node (lf 62129856913489) (lf 1099005860212703244) (lf 62129856913489) (lf 62129856913489)) (lf 3482023))) (node (node (node (lf 110510650499207) (lf 10939105320) (lf 110510650499207) (lf 110510650499207)) (node (lf 33538124898317) (lf 1080977167783411752) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430134471) (lf 1099000918181838922) (lf 14430134471) (lf 14430134471)) (node (lf 2056411) (lf 101166076264484) (lf 2056411) (lf 2056411))) (node (node (lf 12013707411) (lf 102265520652346) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 1080962874132135988) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827035) (lf 8117369107938839773192) (lf 1827035) (lf 1827035)) (node (lf 3244301) (lf 7453331375972059414570) (lf 3244301) (lf 3244301))) (node (node (lf 6107144219) (lf 981894679593959440) (lf 6107144219) (lf 6107144219)) (node (lf 12685107381) (lf 1098953083654496264) (lf 12685107381) (lf 12685107381)) (node (lf 15503777959) (lf 101166478606348) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 945859281344397372) (lf 3178821) (lf 3178821))) (node (node (lf 10805780625) (lf 6863008536317934354460) (lf 10805780625) (lf 10805780625)) (node (lf 1053962173196812426) (lf 1004400584578973734) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577896691) (lf 9002776801278559600660) (lf 16577896691) (lf 16577896691)) (lf 3359103))))) (node (node (node (node (node (lf 155659) (lf 95668450910254) (lf 155659) (lf 155659)) (node (lf 319523) (lf 8855274910680699322396) (lf 319523) (lf 319523)) (node (lf 6241738821) (lf 882810541465698342) (lf 6241738821) (lf 6241738821)) (node (lf 16846315731) (lf 801722102901522452) (lf 16846315731) (lf 16846315731))) (node (node (lf 900799099506311300) (lf 10939269160) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 1117015860944044072) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 134153237332048) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 7231970443788607258660) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161240211) (lf 963872585778118714) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 1080973873812209716) (lf 1499191) (lf 1499191)) (node (lf 12986944728738600452128) (lf 101164197216264) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522833) (lf 9002857878166480322602) (lf 3522833) (lf 3522833))) (node (node (lf 14698127515) (lf 8855364976076177129488) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 122606552645644) (lf 516155) (lf 516155)) (node (lf 66527500738601) (lf 990885382684229644) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162439) (lf 8560235109484052758588) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 927848735286345744) (lf 1089541) (lf 1089541)) (node (lf 125356406513826) (lf 9150593952646429409308) (lf 125356406513826) (lf 125356406513826)) (node (lf 113813078204559) (lf 846770194809847850) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114405) (lf 8117414150532183326740) (lf 16712114405) (lf 16712114405))) (node (node (lf 24740152582155) (lf 102265520603180) (lf 24740152582155) (lf 24740152582155)) (node (lf 1966224) (lf 837769590141796396) (lf 1966224) (lf 1966224)) (node (lf 2040009) (lf 1098953083653816328) (lf 2040009) (lf 2040009)) (node (lf 1056891) (lf 945846087204864036) (lf 1056891) (lf 1056891))) (node (node (lf 86321931657349) (lf 117661167542358) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653868811560468630) (lf 927851486883987514) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990885) (lf 909801896888844296) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 9002902918560800620594) (lf 3522847) (lf 3522847))) (node (node (lf 103914386186389) (lf 927825091356885016) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630403) (lf 12818448396) (lf 1630403) (lf 1630403)) (node (lf 2056427) (lf 115461069619212) (lf 2056427) (lf 2056427)) (node (lf 3424599) (lf 990907372917112912) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221798021) (lf 927848735823216664) (lf 13221798021) (lf 13221798021)) (node (lf 127005338427527) (lf 95661806960680) (lf 127005338427527) (lf 127005338427527)) (node (lf 1728595) (lf 122608835559494) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 6272640672762163413028) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956871) (lf 95668450885678) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 136347495432236) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410684874907) (lf 828752500516749320) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958111) (lf 846777896155971622) (lf 1958111) (lf 1958111))) (node (node (lf 10268893331) (lf 1080981571400237142) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550600218) (lf 1008919579651211342) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258181) (lf 846758097832804364) (lf 7047258181) (lf 7047258181)) (node (lf 3375405) (lf 909834889216999492) (lf 3375405) (lf 3375405))) (node (node (lf 1319063) (lf 837755296490520604) (lf 1319063) (lf 1319063)) (node (lf 127008023060679) (lf 1004410478975811604) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449731119) (lf 990902974870536204) (lf 7449731119) (lf 7449731119)) (lf 3162467))) (node (node (node (lf 13355901063) (lf 107212853215260) (lf 13355901063) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 113254932676648) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1810581) (lf 1004423676336767044) (lf 1810581) (lf 1810581)) (node (lf 17249018089) (lf 828760198977306660) (lf 17249018089) (lf 17249018089))) (node (node (lf 10035389081661512712200) (lf 1008905283517022260) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 134702322573477) (lf 9150395804158429397038) (lf 134702322573477) (lf 134702322573477)) (node (lf 14832853149) (lf 828755799051681800) (lf 14832853149) (lf 14832853149)) (node (lf 3219847) (lf 1044926379995037734) (lf 3219847) (lf 3219847))) (node (node (lf 10268893321) (lf 1116971880478474256) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026805) (lf 1004392885984198664) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047274567) (lf 1044925280483049484) (lf 7047274567) (lf 7047274567)) (node (lf 3506491) (lf 990907379091210322) (lf 3506491) (lf 3506491))) (node (node (lf 4362346525) (lf 963856087935975452) (lf 4362346525) (lf 4362346525)) (node (lf 1044945627757707400) (lf 1004410480049553444) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194345) (lf 7305649324896429572116) (lf 16175194345) (lf 16175194345)) (lf 3309941)))) (node (node (node (node (lf 1204357) (lf 878285499884830736) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 1008892084880932892) (lf 1368227) (lf 1368227)) (node (lf 5436383245) (lf 105014501179430) (lf 5436383245) (lf 5436383245)) (node (lf 2007157) (lf 882806691967041556) (lf 2007157) (lf 2007157))) (node (node (lf 1138699) (lf 117658683621416) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594819598) (lf 837765192095219756) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761481) (lf 738665108095467528) (lf 1761481) (lf 1761481)) (node (lf 2056413) (lf 8117414159328276348964) (lf 2056413) (lf 2056413))) (node (node (lf 15944596496403) (lf 1080966176089964602) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107957911) (lf 9150512901047276126260) (lf 101717107957911) (lf 101717107957911)) (node (lf 1153045214564941984) (lf 7231970428395444469768) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326229) (lf 9003056036550084984874) (lf 3326229) (lf 3326229))) (node (node (lf 14698111115) (lf 702645109048705048) (lf 14698111115) (lf 14698111115)) (node (lf 1564855) (lf 122606955347980) (lf 1564855) (lf 1564855)) (node (lf 13282196222757368004648) (lf 846774590507466764) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3391821) (lf 909834882237677636) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630585349) (lf 1008913528579162128) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 102258474057768) (lf 1368103) (lf 1368103)) (node (lf 1071978770998018190) (lf 1099000916034355242) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007221) (lf 8560172037099036901396) (lf 2007221) (lf 2007221))) (node (node (lf 1946296333) (lf 13423370284) (lf 1946296333) (lf 1946296333)) (node (lf 63225878454323) (lf 102258876825644) (lf 63225878454323) (lf 63225878454323)) (node (lf 16711950489) (lf 6567707497755597504520) (lf 16711950489) (lf 16711950489)) (node (lf 115457138689183988937637950) (lf 8117513238520078680100) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10268876933) (lf 131954818703472) (lf 10268876933) (lf 10268876933)) (node (lf 136901614280857) (lf 8265069188806141919290) (lf 136901614280857) (lf 136901614280857)) (node (lf 1990887) (lf 990866690986868744) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 8117513246216660074546) (lf 3260709) (lf 3260709))) (node (node (lf 8117414157133615939732) (lf 1008889885857677336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1459221259480481796) (lf 122610311200780) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943787) (lf 882808885621522444) (lf 16040943787) (lf 16040943787)) (node (lf 3359067) (lf 8560280157574954451026) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1543577607) (lf 1008913529116033048) (lf 1543577607) (lf 1543577607)) (node (lf 1035927981061849222) (lf 98960341893160) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470512451469747699730) (lf 134155385372788) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1693423836756623476) (lf 7305658340891777351716) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 13892706443) (lf 927837191689322542) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299827) (lf 131954818023468) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956933029675162) (lf 738665111048454152) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034785) (lf 1044936279760633894) (lf 8658034785) (lf 8658034785))) (node (node (lf 12282159239) (lf 1080987068958376032) (lf 12282159239) (lf 12282159239)) (node (lf 103916399583387) (lf 1080987069293920352) (lf 103916399583387) (lf 103916399583387)) (node (lf 6778560549) (lf 990873288056143884) (lf 6778560549) (lf 6778560549)) (node (lf 3408175) (lf 1098986073566904388) (lf 3408175) (lf 3408175))) (node (node (lf 1269911) (lf 963856087935942684) (lf 1269911) (lf 1269911)) (node (lf 8486430125394151096454) (lf 122605479264276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194287) (lf 127550328799244) (lf 16175194287) (lf 16175194287)) (lf 3178857))) (node (node (node (lf 22541666164741) (lf 963877533110681628) (lf 22541666164741) (lf 22541666164741)) (node (lf 837765199679471754) (lf 113263120072744) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16443482309) (lf 1004413780866187334) (lf 16443482309) (lf 16443482309)) (node (lf 9445854497302812360888) (lf 801730898994544676) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1204243) (lf 837769597188259894) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 8043618184630142189620) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810589) (lf 765686708812726280) (lf 1810589) (lf 1810589)) (node (lf 3350935) (lf 8117369126630537445418) (lf 3350935) (lf 3350935))) (node (node (lf 12416393365) (lf 1008885487811002384) (lf 12416393365) (lf 12416393365)) (node (lf 33539064504349) (lf 882810539452432392) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577798375) (lf 101166210138124) (lf 16577798375) (lf 16577798375)) (node (lf 3375425) (lf 1099005864776204392) (lf 3375425) (lf 3375425))) (node (node (lf 6509830169) (lf 8264925057125391384604) (lf 6509830169) (lf 6509830169)) (node (lf 58829979639883) (lf 122606553006116) (lf 58829979639883) (lf 58829979639883)) (node (lf 2105585) (lf 9002749779680795328532) (lf 2105585) (lf 2105585)) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 89619861700624) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 1008916278163537948) (lf 29140078370853) (lf 29140078370853)) (node (lf 1495245659191197708) (lf 990896932522786854) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 1675403390463279156) (lf 990893083024130068) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 2885804043) (lf 131952334995496) (lf 2885804043) (lf 2885804043)) (node (lf 11745419407) (lf 819754091852234796) (lf 11745419407) (lf 11745419407)) (node (lf 16711950551) (lf 101164196659208) (lf 16711950551) (lf 16711950551)) (node (lf 17248985277) (lf 882795692287361060) (lf 17248985277) (lf 17248985277))) (node (node (lf 10182728842672787832836) (lf 113262784528448) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802102669463) (lf 9150593965840568942644) (lf 135802102669463) (lf 135802102669463)) (node (lf 876647) (lf 8117414143935113560072) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 101167015788594) (lf 3490073) (lf 3490073))) (node (node (lf 15944730714125) (lf 810731499300388888) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806492703664705601568) (lf 14966784012) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1117024664621465828) (lf 990889780730806284) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408207) (lf 1098986069003206724) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2483200005) (lf 89620398571544) (lf 2483200005) (lf 2483200005)) (node (lf 30239321546759) (lf 117653515894824) (lf 30239321546759) (lf 30239321546759)) (node (lf 5436465169) (lf 1004418177570586674) (lf 5436465169) (lf 5436465169)) (node (lf 7986667575) (lf 9002920916466635718676) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171471) (lf 123156241842220) (lf 1171471) (lf 1171471)) (node (lf 102816619602099) (lf 1080966172666970156) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133398278219) (lf 7305577260705321746440) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105535) (lf 9003056033251550101540) (lf 2105535) (lf 2105535))) (node (node (lf 12147990677) (lf 981897979403911246) (lf 12147990677) (lf 12147990677)) (node (lf 1116994424628740248) (lf 123158724870208) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1925315) (lf 8560280116893024223240) (lf 1925315) (lf 1925315)) (node (lf 3211559) (lf 891816092660973628) (lf 3211559) (lf 3211559))) (node (node (lf 270363) (lf 8265069170114444247064) (lf 270363) (lf 270363)) (node (lf 1026930679425286276) (lf 134155384815628) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1974507) (lf 990895278289027084) (lf 1974507) (lf 1974507)) (lf 3318163))) (node (node (node (lf 4765048839) (lf 89620667007004) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241161) (lf 981883680853491752) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698569875) (lf 1004413780195098684) (lf 14698569875) (lf 14698569875)) (node (lf 16712130793) (lf 9002758795676143108132) (lf 16712130793) (lf 16712130793))) (node (node (lf 1187857) (lf 1008901984982138926) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 1080977167783411756) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510321755) (lf 828753600028393480) (lf 6510321755) (lf 6510321755)) (node (lf 8657838145) (lf 8117414160427787976742) (lf 8657838145) (lf 8657838145))) (node (node (lf 13745439023113) (lf 702640709660016656) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001260109979) (lf 8855446081551400173658) (lf 138001260109979) (lf 138001260109979)) (node (lf 15638241445) (lf 765702099425329164) (lf 15638241445) (lf 15638241445)) (node (lf 3227955) (lf 111063023091786) (lf 3227955) (lf 3227955))) (node (node (lf 1237135) (lf 1116978477548240924) (lf 1237135) (lf 1237135)) (node (lf 128106595147973) (lf 1099000914557960212) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911023) (lf 1098993765584617484) (lf 16040911023) (lf 16040911023)) (lf 3342697))) (node (node (node (lf 9740061028098481635332) (lf 1008913529384468508) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8633913991695749628042) (lf 131954818023464) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12617996332616565440534) (lf 122609103142986) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8255135803) (lf 846777896021753892) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570453523) (lf 981891933365026870) (lf 5570453523) (lf 5570453523)) (node (lf 134702859460773) (lf 927840484519837748) (lf 134702859460773) (lf 134702859460773)) (node (lf 778327) (lf 6936777487219280986120) (lf 778327) (lf 778327)) (node (lf 3260681) (lf 101166478917674) (lf 3260681) (lf 3260681))) (node (node (lf 6789122479188201341064) (lf 900822189719633936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738221912093) (lf 1044940126038065160) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040911015) (lf 91264834125836) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 8560172059089269456956) (lf 3506497) (lf 3506497))) (node (node (lf 10805813401) (lf 8043591149838238384156) (lf 10805813401) (lf 10805813401)) (node (lf 1053962173398212802) (lf 860280998456541222) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852679219) (lf 6936741465019331723284) (lf 7852679219) (lf 7852679219)) (lf 3187075)))) (node (node (node (node (lf 1335435) (lf 107212047908880) (lf 1335435) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 8855364982673246896156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 61028197523471) (lf 1098983323579875366) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662517) (lf 7305757411287486660628) (lf 16443662517) (lf 16443662517))) (node (node (lf 11476885643) (lf 98966985670700) (lf 11476885643) (lf 11476885643)) (node (lf 1425552) (lf 963869282075574316) (lf 1425552) (lf 1425552)) (node (lf 16711868569) (lf 74772159496200) (lf 16711868569) (lf 16711868569)) (node (lf 2007261) (lf 9002902910864219226148) (lf 2007261) (lf 2007261))) (node (node (lf 99516071190675) (lf 123158389325888) (lf 99516071190675) (lf 99516071190675)) (node (lf 7010591510958326464662) (lf 927843783054721082) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942187) (lf 8560172030501967134728) (lf 942187) (lf 942187)) (node (lf 3359007) (lf 846774591849726002) (lf 3359007) (lf 3359007))) (node (node (lf 51131384569877) (lf 810731499300421656) (lf 51131384569877) (lf 51131384569877)) (node (lf 581699) (lf 107764957872140) (lf 581699) (lf 581699)) (node (lf 1117024664621449416) (lf 107764488110092) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3277139) (lf 945866977925791818) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11074084997) (lf 878301993096364056) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 136347495268392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7584096337) (lf 1099000916571226162) (lf 7584096337) (lf 7584096337)) (node (lf 16712130743) (lf 1098959680724140052) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154239495) (lf 136352529055788) (lf 3154239495) (lf 3154239495)) (node (lf 6863008549520194945170) (lf 117653516058668) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 67626072694811) (lf 8559955857719852957704) (lf 67626072694811) (lf 67626072694811)) (node (lf 2056383) (lf 8117333095634495160358) (lf 2056383) (lf 2056383))) (node (node (lf 3691192343) (lf 1117005968225271886) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 1080977167783411776) (lf 33539064487979) (lf 33539064487979)) (node (lf 1597603) (lf 747678904554258444) (lf 1597603) (lf 1597603)) (node (lf 3195179) (lf 990895284463304764) (lf 3195179) (lf 3195179))) (node (node (lf 188431) (lf 85764860084252) (lf 188431) (lf 188431)) (node (lf 12027736550504384708614) (lf 860285395295158292) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211051) (lf 107757508788236) (lf 7584211051) (lf 7584211051)) (lf 3473761))) (node (node (node (lf 13355786375) (lf 878301993364799516) (lf 13355786375) (lf 13355786375)) (node (lf 25841543503883) (lf 1008906378532012072) (lf 25841543503883) (lf 25841543503883)) (node (lf 2007251) (lf 1004413780731969604) (lf 2007251) (lf 2007251)) (node (lf 141303956283577) (lf 7453250307880231714852) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 44531361882121) (lf 109964250480692) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916265447603) (lf 1080987063388209196) (lf 103916265447603) (lf 103916265447603)) (node (lf 1567305453124927516) (lf 747672310303211528) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 17249018097) (lf 882796791798988838) (lf 17249018097) (lf 17249018097))) (node (node (lf 1261025489527685128) (lf 79167790317584) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9224227824150620029082) (lf 122608834625599) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443547813) (lf 909817289648668684) (lf 16443547813) (lf 16443547813)) (node (lf 3506487) (lf 115461069619280) (lf 3506487) (lf 3506487))) (node (node (lf 8191210140627507527822) (lf 837755296490553372) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 128106595147913) (lf 1004400584444756004) (lf 128106595147913) (lf 128106595147913)) (node (lf 70926084153425) (lf 6125057704176870785044) (lf 70926084153425) (lf 70926084153425)) (lf 3506545))) (node (node (node (lf 84122371432581) (lf 4496654376) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538124849165) (lf 1117005965339246632) (lf 33538124849165) (lf 33538124849165)) (node (lf 16577650899) (lf 122609640030288) (lf 16577650899) (lf 16577650899)) (node (lf 2056379) (lf 945857087824085028) (lf 2056379) (lf 2056379))) (node (node (lf 14161191059) (lf 107214866481210) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 1116991671687970868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827031) (lf 9002812823478508863496) (lf 1827031) (lf 1827031)) (node (lf 3293453) (lf 846770193803214890) (lf 3293453) (lf 3293453))) (node (node (lf 6107389979) (lf 1008916277358231568) (lf 6107389979) (lf 6107389979)) (node (lf 12685107357) (lf 1099000913752653832) (lf 12685107357) (lf 12685107357)) (node (lf 9076870068535266164902) (lf 846770192460890124) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195205) (lf 990895278289190972) (lf 3195205) (lf 3195205))) (node (node (lf 15100813465) (lf 837755296893321244) (lf 15100813465) (lf 15100813465)) (node (lf 8634058124478159274122) (lf 105015709843494) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846332147) (lf 828760197903564820) (lf 16846332147) (lf 16846332147)) (lf 3383707))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107214463729699) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352291) (lf 9150422815860589019164) (lf 352291) (lf 352291)) (node (lf 5033730061) (lf 1004410480183771174) (lf 5033730061) (lf 5033730061)) (node (lf 16846315699) (lf 8560090972305744085012) (lf 16846315699) (lf 16846315699))) (node (node (lf 900803497552822404) (lf 13423108136) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 25841409253391) (lf 1117024657037197352) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116066455) (lf 134155384815696) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846119099) (lf 7453331372673524531236) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161436819) (lf 981886984287633466) (lf 14161436819) (lf 14161436819)) (node (lf 11437512784544503578646) (lf 1117002670831239220) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12987084341976450695200) (lf 990893082218823688) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178773) (lf 882798990822244394) (lf 3178773) (lf 3178773))) (node (node (lf 12550627475) (lf 8855446040869469945872) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 105014500835340) (lf 516151) (lf 516151)) (node (lf 66528037642281) (lf 1044928579017981964) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260743) (lf 8560280145480326545468) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 963877532305375248) (lf 872488965) (lf 872488965)) (node (lf 125355399856260) (lf 95660598984744) (lf 125355399856260) (lf 125355399856260)) (node (lf 1071978770998051014) (lf 882810541734133802) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712114357) (lf 8560136008302017871892) (lf 16712114357) (lf 16712114357))) (node (node (lf 24740957888523) (lf 10939269164) (lf 24740957888523) (lf 24740957888523)) (node (lf 1466419) (lf 100059853537324) (lf 1466419) (lf 1466419)) (node (lf 1646745) (lf 6051198663690790535176) (lf 1646745) (lf 1646745)) (node (lf 1056879) (lf 990882084149657636) (lf 1056879) (lf 1056879))) (node (node (lf 99516339658901) (lf 119860190797914) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107974297) (lf 1008916280176803898) (lf 101717107974297) (lf 101717107974297)) (node (lf 1876163) (lf 8560199052099731406856) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 9002920932959310135346) (lf 3178789) (lf 3178789))) (node (node (lf 103914654638229) (lf 1008889885857513496) (lf 103914654638229) (lf 103914654638229)) (node (lf 1663171) (lf 14965932044) (lf 1663171) (lf 1663171)) (node (lf 1925323) (lf 120958627840012) (lf 1925323) (lf 1925323)) (node (lf 3473751) (lf 1044950569250865232) (lf 3473751) (lf 3473751)))) (node (node (node (lf 882795696851320965) (lf 963859940656201752) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 819750800901554310) (lf 109962840096808) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 63228026216531) (lf 122609640865874) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577650871) (lf 6567788577942053109796) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745239183) (lf 107214061174830) (lf 11745239183) (lf 11745239183)) (node (lf 1482805) (lf 113263120072748) (lf 1482805) (lf 1482805)) (node (lf 138003407790235) (lf 6936714436824497684488) (lf 138003407790235) (lf 138003407790235)) (node (lf 1958079) (lf 882806693175001126) (lf 1958079) (lf 1958079))) (node (node (lf 10268893319) (lf 1008926176385433690) (lf 10268893319) (lf 10268893319)) (node (lf 103916399648939) (lf 1080977173689270350) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047258149) (lf 882786895388639244) (lf 7047258149) (lf 7047258149)) (node (lf 3391789) (lf 107764488208452) (lf 3391789) (lf 3391789))) (node (node (lf 1319055) (lf 85766202261532) (lf 1319055) (lf 1319055)) (node (lf 127008023109831) (lf 1004411578487455764) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194347) (lf 1044946171204288524) (lf 16175194347) (lf 16175194347)) (lf 3260771))) (node (node (node (lf 13356032135) (lf 109964250284060) (lf 13356032135) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 123151745286184) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 2007237) (lf 1044942878508122180) (lf 2007237) (lf 2007237)) (node (lf 141303956185273) (lf 6936777502612443775012) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9731956873) (lf 1008913530995081268) (lf 9731956873) (lf 9731956873)) (node (lf 103916265447589) (lf 837768491032854580) (lf 103916265447589) (lf 103916265447589)) (node (lf 1843421) (lf 6936741458422261956616) (lf 1843421) (lf 1843421)) (node (lf 3285391) (lf 8117513239619590307878) (lf 3285391) (lf 3285391))) (node (node (lf 12416393367) (lf 810727101253910544) (lf 12416393367) (lf 12416393367)) (node (lf 35738222026797) (lf 1004393985495842824) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047274535) (lf 1098968476816801804) (lf 7047274535) (lf 7047274535)) (node (lf 3277117) (lf 1044950574619754578) (lf 3277117) (lf 3277117))) (node (node (lf 6509830173) (lf 1008892084880769052) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 1004411579561197604) (lf 1663051) (lf 1663051)) (node (lf 1974511) (lf 738671708118220820) (lf 1974511) (lf 1974511)) (lf 3342709)))) (node (node (node (node (lf 1335429) (lf 734172510832263184) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 1080949679992602652) (lf 1400995) (lf 1400995)) (node (lf 6241787917) (lf 122606687223846) (lf 6241787917) (lf 6241787917)) (node (lf 66528306044981) (lf 891813891221798932) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1812045835) (lf 117653516083240) (lf 1812045835) (lf 1812045835)) (node (lf 11745452199) (lf 95661806960684) (lf 11745452199) (lf 11745452199)) (node (lf 2040023) (lf 747672307484426248) (lf 2040023) (lf 2040023)) (node (lf 2056381) (lf 8560136017098110894116) (lf 2056381) (lf 2056381))) (node (node (lf 15944596496389) (lf 1116994973108994106) (lf 15944596496389) (lf 15944596496389)) (node (lf 135802102669491) (lf 8265123228703135580212) (lf 135802102669491) (lf 135802102669491)) (node (lf 843877) (lf 7453331357280361742344) (lf 843877) (lf 843877)) (node (lf 3375385) (lf 846777896961278002) (lf 3375385) (lf 3375385))) (node (node (lf 14698373275) (lf 900805697581842456) (lf 14698373275) (lf 14698373275)) (node (lf 1564847) (lf 105015306240012) (lf 1564847) (lf 1564847)) (node (lf 136905372803303) (lf 891810587452260364) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457357) (lf 8117477227315245695044) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409392645) (lf 1116999919636250640) (lf 1409392645) (lf 1409392645)) (node (lf 30239724216359) (lf 4295327784) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092016033906830) (lf 882810542271004722) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 9002893894868871446548) (lf 2023543) (lf 2023543))) (node (node (lf 3020038157) (lf 113260637044780) (lf 3020038157) (lf 3020038157)) (node (lf 32439284424723) (lf 109963645501484) (lf 32439284424723) (lf 32439284424723)) (node (lf 16711753881) (lf 828743704423596040) (lf 16711753881) (lf 16711753881)) (node (lf 2105595) (lf 8560235096289913225252) (lf 2105595) (lf 2105595))) (node (node (lf 12147957909) (lf 136352865214584) (lf 12147957909) (lf 12147957909)) (node (lf 101717040857240) (lf 9150512904345811009594) (lf 101717040857240) (lf 101717040857240)) (node (lf 1892547) (lf 1044909887320621064) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 9003001997752602951730) (lf 3309861) (lf 3309861))) (node (node (lf 990895282853224602) (lf 927851484602286104) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 15369576645) (lf 127556167467020) (lf 15369576645) (lf 15369576645)) (node (lf 16846250187) (lf 909830483788398604) (lf 16846250187) (lf 16846250187)) (node (lf 3391835) (lf 9003002015344788996178) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617319431) (lf 1080971123154092056) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 109963242799144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12470512453668770955282) (lf 882810542942093372) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1693423836756623464) (lf 7453232293481722200100) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 11745222791) (lf 963877534318641198) (lf 11745222791) (lf 11745222791)) (node (lf 29140480991253) (lf 136352864600108) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029609626) (lf 8117306057544056471560) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658034753) (lf 7231970444888118886438) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429905047) (lf 1117015865977405536) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393259) (lf 1117015866312949856) (lf 138001394393259) (lf 138001394393259)) (node (lf 1908965) (lf 1044916484389896204) (lf 1908965) (lf 1908965)) (node (lf 3440943) (lf 108863999836230) (lf 3440943) (lf 3440943))) (node (node (lf 1269903) (lf 981870486713860124) (lf 1269903) (lf 1269903)) (node (lf 8486466154191170060422) (lf 1004418175557320724) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943823) (lf 134148203872268) (lf 16040943823) (lf 16040943823)) (lf 3211625))) (node (node (node (lf 22541666230281) (lf 981874339434151964) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053944579064422562) (lf 117661166649384) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14832672917) (lf 1004418178912763974) (lf 14832672917) (lf 14832672917)) (node (lf 2056315) (lf 8117369123332002562084) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 109964250497078) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025317) (lf 8264979113515059462196) (lf 134702591025317) (lf 134702591025317)) (node (lf 1826911) (lf 8117333079141820743688) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 9002812842170206535722) (lf 3482023) (lf 3482023))) (node (node (lf 10805780617) (lf 1080943082922672144) (lf 10805780617) (lf 10805780617)) (node (lf 33539064438813) (lf 1004410478170505224) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638257863) (lf 846767993437601804) (lf 15638257863) (lf 15638257863)) (node (lf 3408193) (lf 7453367414664683094076) (lf 3408193) (lf 3408193))) (node (node (lf 4362346513) (lf 6862999529118679597084) (lf 4362346513) (lf 4362346513)) (node (lf 50033081278475) (lf 1004418176631062564) (lf 50033081278475) (lf 50033081278475)) (node (lf 17248952553) (lf 828753600833699860) (lf 17248952553) (lf 17248952553)) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 783715955024183312) (lf 1335431) (lf 1335431)) (node (lf 29139809902597) (lf 1080973872201596956) (lf 29139809902597) (lf 29139809902597)) (node (lf 1695823) (lf 1004423674323501094) (lf 1695823) (lf 1695823)) (node (lf 16712114419) (lf 1044936278552674324) (lf 16712114419) (lf 16712114419))) (node (node (lf 5033517067) (lf 95668450738220) (lf 5033517067) (lf 5033517067)) (node (lf 16040452263) (lf 837768490630152236) (lf 16040452263) (lf 16040452263)) (node (lf 15101255833) (lf 846751500762972168) (lf 15101255833) (lf 15101255833)) (node (lf 2105565) (lf 7748515306650433257508) (lf 2105565) (lf 2105565))) (node (node (lf 10182836929063844724740) (lf 119857706909760) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135801968418983) (lf 9150666023434607001652) (lf 135801968418983) (lf 135801968418983)) (node (lf 942183) (lf 8560136001704948105224) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 1044936280565940274) (lf 3375389) (lf 3375389))) (node (node (lf 18143888187405) (lf 83567179005976) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441222253865320480) (lf 105015977410572) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1080992019110461640) (lf 1044932977064558604) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457359) (lf 8560280149878373056580) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630683653) (lf 107212584615960) (lf 4630683653) (lf 4630683653)) (node (lf 56627600613383) (lf 119852807585832) (lf 56627600613383) (lf 56627600613383)) (node (lf 62128917192783) (lf 1098976173398417458) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130803) (lf 945837291111841812) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154255887) (lf 123158389325868) (lf 3154255887) (lf 3154255887)) (node (lf 133602945179827) (lf 1116994970222805036) (lf 133602945179827) (lf 133602945179827)) (node (lf 67626206978131) (lf 7453151213295266594824) (lf 67626206978131) (lf 67626206978131)) (node (lf 2056439) (lf 828755801064947750) (lf 2056439) (lf 2056439))) (node (node (lf 12147925125) (lf 981897981551394894) (lf 12147925125) (lf 12147925125)) (node (lf 136351858475160) (lf 131954818023488) (lf 136351858475160) (lf 136351858475160)) (node (lf 1925283) (lf 9003001974662858768392) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 909830491170488380) (lf 3309863) (lf 3309863))) (node (node (lf 270359) (lf 8855364980474223640600) (lf 270359) (lf 270359)) (node (lf 1630279) (lf 1004392886789505044) (lf 1630279) (lf 1630279)) (node (lf 1974501) (lf 1044938474622779404) (lf 1974501) (lf 1974501)) (lf 3375457))) (node (node (node (lf 9597689991) (lf 783715955829489692) (lf 9597689991) (lf 9597689991)) (node (lf 57727112224777) (lf 1008905279020367912) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929206034056095482002) (lf 1098983325056270396) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775456441) (lf 828755800930730020) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9346855575561) (lf 1008913530592428078) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325524299813) (lf 1117005965339246636) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332555816989) (lf 6936723444023752441864) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105593) (lf 8560136018197622521894) (lf 2105593) (lf 2105593))) (node (node (lf 18143619751945) (lf 6641530507245635469328) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001260044443) (lf 9150593986731289870426) (lf 138001260044443) (lf 138001260044443)) (node (lf 2007269) (lf 101166075904012) (lf 2007269) (lf 2007269)) (node (lf 3309875) (lf 945866984770912330) (lf 3309875) (lf 3309875))) (node (node (lf 1826967) (lf 783712100156801052) (lf 1826967) (lf 1826967)) (node (lf 110514274869385) (lf 860278799299035172) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040714415) (lf 1044956066809085964) (lf 16040714415) (lf 16040714415)) (lf 3285391))) (node (node (node (lf 9740061028098951421956) (lf 1080953531236483100) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 33538124898341) (lf 136352864600104) (lf 33538124898341) (lf 33538124898341)) (node (lf 12618104422856248672278) (lf 1004423676739420234) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056435) (lf 882806693040783396) (lf 2056435) (lf 2056435))) (node (node (lf 10134659219) (lf 1008913531129298998) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 981883680853590068) (lf 134702322458773) (lf 134702322458773)) (node (lf 778319) (lf 7231925392399170682888) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 1044936280029069354) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 109960826978320) (lf 1269787) (lf 1269787)) (node (lf 33538661785629) (lf 1098953083654234120) (lf 33538661785629) (lf 33538661785629)) (node (lf 16577781959) (lf 1044926379994693644) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 9002893916859104002108) (lf 3522881) (lf 3522881))) (node (node (lf 10805813393) (lf 8264952078723155656732) (lf 10805813393) (lf 10805813393)) (node (lf 981897982089117834) (lf 1004396186532397094) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8255332435) (lf 7231889370199221420052) (lf 8255332435) (lf 8255332435)) (lf 3219847)))) (node (node (node (node (lf 1597579) (lf 109962102702096) (lf 1597579) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 8855419025868775440412) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100949364644900102929465358) (lf 1099000915765919782) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712114405) (lf 7453331363877431509012) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624369291) (lf 98960543219756) (lf 13624369291) (lf 13624369291)) (node (lf 1966254) (lf 1008905279020367916) (lf 1966254) (lf 1966254)) (node (lf 1843401) (lf 945830694041518088) (lf 1843401) (lf 1843401)) (node (lf 2007229) (lf 909817290051633188) (lf 2007229) (lf 2007229))) (node (node (lf 10268876947) (lf 131954482479168) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 1008908577555349562) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106994141370981130044981282) (lf 7453376393276635529224) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 8560136024794692288562) (lf 3408159) (lf 3408159))) (node (node (lf 51131384569869) (lf 837753097467297816) (lf 51131384569869) (lf 51131384569869)) (node (lf 614467) (lf 122608700391436) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 108863999754252) (lf 1925227) (lf 1925227)) (node (lf 3293523) (lf 990902974870585418) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13221568645) (lf 837759151089598488) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 810743593928343592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6510223377) (lf 105015978426428) (lf 6510223377) (lf 6510223377)) (node (lf 16577880279) (lf 8117513229723985657876) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301723143) (lf 810743601377476654) (lf 5301723143) (lf 5301723143)) (node (lf 8929061901273753084066) (lf 119852807749676) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 67626072629275) (lf 9002677715489687502856) (lf 67626072629275) (lf 67626072629275)) (node (lf 2023663) (lf 8560054953404329705510) (lf 2023663) (lf 2023663))) (node (node (lf 5838675991) (lf 1117005970372755534) (lf 5838675991) (lf 5838675991)) (node (lf 33539064422427) (lf 1080987063388209216) (lf 33539064422427) (lf 33539064422427)) (node (lf 8929278100447367282850) (lf 765693303332175884) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244331) (lf 1044938479991849020) (lf 3244331) (lf 3244331))) (node (node (lf 516111) (lf 783712100156768284) (lf 516111) (lf 516111)) (node (lf 118211393167559) (lf 1004400583371014164) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211047) (lf 990899676335603724) (lf 7584211047) (lf 7584211047)) (lf 3490145))) (node (node (node (lf 11208351879) (lf 837759151358033948) (lf 11208351879) (lf 11208351879)) (node (lf 58827831877675) (lf 109963645501480) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728661) (lf 122608700489796) (lf 1728661) (lf 1728661)) (node (lf 16712114409) (lf 765702101975515172) (lf 16712114409) (lf 16712114409))) (node (node (lf 10035389073414974177288) (lf 927840490224205876) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101716973740197) (lf 1117015860944044076) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101305051) (lf 8117315064743311228936) (lf 15101305051) (lf 15101305051)) (node (lf 17248952545) (lf 8117450189224807006246) (lf 17248952545) (lf 17248952545))) (node (node (lf 1261025489527668744) (lf 109960826781712) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9224227824150619963546) (lf 122604673400840) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15369543845) (lf 90165322481676) (lf 15369543845) (lf 15369543845)) (node (lf 3522871) (lf 120958627840080) (lf 3522871) (lf 3522871))) (node (node (lf 1318945) (lf 85766202294300) (lf 1318945) (lf 1318945)) (node (lf 15638012101) (lf 105015709827108) (lf 15638012101) (lf 15638012101)) (node (lf 1657395039200723048) (lf 6567779561946705330196) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3539313))) (node (node (node (lf 110510650499205) (lf 95668450738216) (lf 110510650499205) (lf 110510650499205)) (node (lf 1351112876580225060) (lf 1008923970718318632) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 16577650887) (lf 120959097602128) (lf 16577650887) (lf 16577650887)) (node (lf 16846315739) (lf 990893084097871908) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013723795) (lf 109963646361658) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 927851486481334324) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827023) (lf 846777894142705672) (lf 1827023) (lf 1827023)) (node (lf 3375377) (lf 7748479281151949111338) (lf 3375377) (lf 3375377))) (node (node (lf 10537361555) (lf 1080973871396290576) (lf 10537361555) (lf 10537361555)) (node (lf 12685058205) (lf 105013292728332) (lf 12685058205) (lf 12685058205)) (node (lf 1908841) (lf 882798990016725004) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 1044938474622943292) (lf 3260741) (lf 3260741))) (node (node (lf 15100813457) (lf 900822190524940316) (lf 15100813457) (lf 15100813457)) (node (lf 5436432453) (lf 122607895887910) (lf 5436432453) (lf 5436432453)) (node (lf 16443662515) (lf 6936777493816350752788) (lf 16443662515) (lf 16443662515)) (lf 3506559))))) (node (node (node (node (node (lf 1106053) (lf 117660831105059) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 109961632284700) (lf 417827) (lf 417827)) (node (lf 6241738765) (lf 1004411579695415334) (lf 6241738765) (lf 6241738765)) (node (lf 16309182643) (lf 9002812830075578630164) (lf 16309182643) (lf 16309182643))) (node (node (lf 900803498022609030) (lf 13423370280) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 61026049810471) (lf 810743593928343596) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798001593970114710) (lf 1099000918718709842) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056437) (lf 846766895268331556) (lf 2056437) (lf 2056437))) (node (node (lf 7748434236364146507923) (lf 981891933633462330) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503480342) (lf 8265069185507607035956) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 106390194929471084095471648) (lf 1044936277747367944) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3277077) (lf 8560172049193664806954) (lf 3277077) (lf 3277077))) (node (node (lf 14698111123) (lf 702645107438092312) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 122606686879756) (lf 516143) (lf 516143)) (node (lf 13282196226605860044900) (lf 1098971775351734284) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3342663) (lf 9003002003250161090620) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 981891930814890000) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682161262724) (lf 98959536521256) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 999912930287337614) (lf 1004411579963850794) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2007269) (lf 9002857866071852417044) (lf 2007269) (lf 2007269))) (node (node (lf 1946263563) (lf 13086752812) (lf 1946263563) (lf 1946263563)) (node (lf 32439284441139) (lf 109963377033260) (lf 32439284441139) (lf 32439284441139)) (node (lf 2039961) (lf 6124985639985762959368) (lf 2039961) (lf 2039961)) (node (lf 1007735) (lf 1044925280483409956) (lf 1007735) (lf 1007735))) (node (node (lf 10537345173) (lf 123158725681248) (lf 10537345173) (lf 10537345173)) (node (lf 136901614297269) (lf 1080973874214862906) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876131) (lf 9002920909869565952008) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 945853783786258482) (lf 3195173) (lf 3195173))) (node (node (lf 846764701413228692) (lf 900822190256504856) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1728707) (lf 122609640030220) (lf 1728707) (lf 1728707)) (node (lf 1925291) (lf 127555697704972) (lf 1925291) (lf 1925291)) (node (lf 3490135) (lf 1098993765584617552) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 963877532842246168) (lf 1105927) (lf 1105927)) (node (lf 1035927981531652258) (lf 1008901980485435432) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 50033618214931) (lf 127556168122472) (lf 50033618214931) (lf 50033618214931)) (node (lf 9150697582724241866934) (lf 828753601907441700) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892722831) (lf 109962841055278) (lf 13892722831) (lf 13892722831)) (node (lf 33538661834789) (lf 117661166649388) (lf 33538661834789) (lf 33538661834789)) (node (lf 9224371956933029675210) (lf 7231862342004387381256) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445859000902036996286) (lf 101166210482214) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282175639) (lf 1080983768276009050) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648923) (lf 1008926176720978010) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852564549) (lf 81369229328396) (lf 7852564549) (lf 7852564549)) (node (lf 3457325) (lf 990899682509815876) (lf 3457325) (lf 3457325))) (node (node (lf 1564833) (lf 109961632088092) (lf 1564833) (lf 1564833)) (node (lf 8486466157489772093634) (lf 1004413777510744084) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194343) (lf 115454224498700) (lf 16175194343) (lf 16175194343)) (lf 3309923))) (node (node (node (lf 1122313) (lf 927831143905607708) (lf 1122313) (lf 1122313)) (node (lf 102816082649227) (lf 131948912050216) (lf 102816082649227) (lf 102816082649227)) (node (lf 1613973) (lf 1098986074036666436) (lf 1613973) (lf 1613973)) (node (lf 17249018041) (lf 7231925407792333471780) (lf 17249018041) (lf 17249018041))) (node (node (lf 10805715081) (lf 1116991674574110772) (lf 10805715081) (lf 10805715081)) (node (lf 103916265447573) (lf 900822192135553076) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101304989) (lf 7231889363602151653384) (lf 15101304989) (lf 15101304989)) (node (lf 3293443) (lf 8560280133385698639910) (lf 3293443) (lf 3293443))) (node (node (lf 101715094446217) (lf 109960826814480) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738222026781) (lf 105015709597704) (lf 35738222026781) (lf 35738222026781)) (node (lf 6912794663) (lf 765703198936973324) (lf 6912794663) (lf 6912794663)) (node (lf 3309885) (lf 1044956072177893468) (lf 3309885) (lf 3309885))) (node (node (lf 2214797329) (lf 1080949679992438812) (lf 2214797329) (lf 2214797329)) (node (lf 6107553867) (lf 1004413778584485924) (lf 6107553867) (lf 6107553867)) (node (lf 16175194345) (lf 8117306064141126238228) (lf 16175194345) (lf 16175194345)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 878287698908119056) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 1116978477548437532) (lf 1466531) (lf 1466531)) (node (lf 6241689613) (lf 945860936248999974) (lf 6241689613) (lf 6241689613)) (node (lf 1675405039932162148) (lf 909828289731313684) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 2885787659) (lf 119857706909736) (lf 2885787659) (lf 2885787659)) (node (lf 11745452175) (lf 109962840096812) (lf 11745452175) (lf 11745452175)) (node (lf 1761433) (lf 765686706262343688) (lf 1761433) (lf 1761433)) (node (lf 16846135485) (lf 9002857874867945439268) (lf 16846135485) (lf 16846135485))) (node (node (lf 29139004497941) (lf 13423370304) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107859607) (lf 9150566944242804670516) (lf 101717107859607) (lf 101717107859607)) (node (lf 876645) (lf 846751502105542664) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 882806693980307506) (lf 3424537) (lf 3424537))) (node (node (lf 8043618171440365453450) (lf 8264843990133075312664) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1441187619047702560) (lf 122607492284428) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 136905372803273) (lf 97861903990796) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490125) (lf 990899676335702084) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483134469) (lf 878287699444989976) (lf 2483134469) (lf 2483134469)) (node (lf 25841275035655) (lf 13422133288) (lf 25841275035655) (lf 25841275035655)) (node (lf 6510223439) (lf 1004411580500721714) (lf 6510223439) (lf 6510223439)) (node (lf 8121147479) (lf 9002902902068126203924) (lf 8121147479) (lf 8121147479))) (node (node (lf 3020136461) (lf 117658683621420) (lf 3020136461) (lf 3020136461)) (node (lf 92487031301390908245950482) (lf 927843783054671916) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1117015867253129368) (lf 6936642379230459625480) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2105591) (lf 8560280132286187012132) (lf 2105591) (lf 2105591))) (node (node (lf 99516339626117) (lf 963883580894396494) (lf 99516339626117) (lf 99516339626117)) (node (lf 136351858475188) (lf 8855446063959214129210) (lf 136351858475188) (lf 136351858475188)) (node (lf 1892515) (lf 1098953083654373384) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 9003056040948131495986) (lf 3326245) (lf 3326245))) (node (node (lf 990895282651873428) (lf 1008916277895102488) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 13490495621) (lf 127558314950668) (lf 13490495621) (lf 13490495621)) (node (lf 16846250155) (lf 103359462211596) (lf 16846250155) (lf 16846250155)) (node (lf 3490139) (lf 9003056058540317540434) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4764803079) (lf 1116999920173121560) (lf 4764803079) (lf 4764803079)) (node (lf 22542605918217) (lf 927840484519739432) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698602707) (lf 1004410481660166204) (lf 14698602707) (lf 14698602707)) (node (lf 16712130805) (lf 747687703466000420) (lf 16712130805) (lf 16712130805))) (node (node (lf 13892706439) (lf 981880387217866798) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412517) (lf 963883575726948396) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956382669815962) (lf 9002749773083725561864) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969249) (lf 846767994779959334) (lf 8657969249) (lf 8657969249))) (node (node (lf 7896026202252887867526) (lf 1117024662070427760) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 102816351084699) (lf 8855446074954330406990) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443580645) (lf 1098959680723648524) (lf 16443580645) (lf 16443580645)) (node (lf 3506479) (lf 945864785747656774) (lf 3506479) (lf 3506479))) (node (node (lf 1564827) (lf 1008892084880736284) (lf 1564827) (lf 1564827)) (node (lf 8486466157489704943750) (lf 1004423673115541524) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943791) (lf 990907372917112844) (lf 16040943791) (lf 16040943791)) (lf 3260777))) (node (node (node (lf 9739988966106397196292) (lf 981891931620196380) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1053937981793255562) (lf 119860189937704) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1098999269451923604) (lf 1004423676470984774) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8255332443) (lf 8560090981101837107236) (lf 8255332443) (lf 8255332443))) (node (node (lf 5570207763) (lf 927841589735833654) (lf 5570207763) (lf 5570207763)) (node (lf 134702591025301) (lf 9150422829054728552500) (lf 134702591025301) (lf 134702591025301)) (node (lf 794719) (lf 8560054936911655288840) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 846777896424407082) (lf 3178761) (lf 3178761))) (node (node (lf 12416458905) (lf 900818891184701456) (lf 12416458905) (lf 12416458905)) (node (lf 35738221977645) (lf 1004411577682149384) (lf 35738221977645) (lf 35738221977645)) (node (lf 15638257831) (lf 882796790993436684) (lf 15638257831) (lf 15638257831)) (node (lf 3440961) (lf 882808886426894396) (lf 3440961) (lf 3440961))) (node (node (lf 6509830161) (lf 810733699129049116) (lf 6509830161) (lf 6509830161)) (node (lf 129207314800843) (lf 1044940127917113380) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990771) (lf 6936723450620822208532) (lf 1990771) (lf 1990771)) (lf 3506553)))) (node (node (node (node (lf 1597575) (lf 878300893047848976) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 1117002669220626460) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535523139655) (lf 1044940128051331110) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712114419) (lf 1098979474081218580) (lf 16712114419) (lf 16712114419))) (node (node (lf 11476787339) (lf 95662008287276) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 98960341893164) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711868617) (lf 882780298318807048) (lf 16711868617) (lf 16711868617)) (node (lf 2105533) (lf 8117450188125295378468) (lf 2105533) (lf 2105533))) (node (node (lf 10182836931262867980292) (lf 119859854393408) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135801968418967) (lf 963880283634581558) (lf 135801968418967) (lf 135801968418967)) (node (lf 843843) (lf 9002857859474782650376) (lf 843843) (lf 843843)) (node (lf 3391773) (lf 1098979476094484530) (lf 3391773) (lf 3391773))) (node (node (lf 33537050976269) (lf 109961363652632) (lf 33537050976269) (lf 33537050976269)) (node (lf 1597507) (lf 103360468844556) (lf 1597507) (lf 1597507)) (node (lf 1117020816129425608) (lf 1098976173398310924) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490127) (lf 909835981749305414) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4630814725) (lf 878297595049787416) (lf 4630814725) (lf 4630814725)) (node (lf 30239724199943) (lf 123151745122344) (lf 30239724199943) (lf 30239724199943)) (node (lf 53331750412305) (lf 1098983324385181746) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712130791) (lf 990873288056635412) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301739535) (lf 131952334995500) (lf 5301739535) (lf 5301739535)) (node (lf 133603213615283) (lf 13422297132) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133398278171) (lf 666607517010395144) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056431) (lf 6936741474914936373286) (lf 2056431) (lf 2056431))) (node (node (lf 6641530511650192507012) (lf 1008919577168183374) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 136351858458776) (lf 136352864600128) (lf 136351858458776) (lf 136351858458776)) (node (lf 1990851) (lf 9003056017858387312648) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 103366441697340) (lf 3326247) (lf 3326247))) (node (node (lf 270351) (lf 8855446045267516456984) (lf 270351) (lf 270351)) (node (lf 56630687883271) (lf 860278798225293332) (lf 56630687883271) (lf 56630687883271)) (node (lf 16108044516) (lf 1098981670956531724) (lf 16108044516) (lf 16108044516)) (lf 3408225))) (node (node (node (lf 10134560903) (lf 878297595318222876) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 1080962874132037672) (lf 1400875) (lf 1400875)) (node (lf 1810643) (lf 1004411581708681284) (lf 1810643) (lf 1810643)) (node (lf 16712130745) (lf 6936741473815424745508) (lf 16712130745) (lf 16712130745))) (node (node (lf 44531361898505) (lf 1080971124630487086) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325524299797) (lf 1008923970718318636) (lf 64325524299797) (lf 64325524299797)) (node (lf 6241869853) (lf 7231871349203642138632) (lf 6241869853) (lf 6241869853)) (node (lf 2105585) (lf 9002857875967457067046) (lf 2105585) (lf 2105585))) (node (node (lf 1261025489527685140) (lf 900805697044971536) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 7010609527555859234970) (lf 9150666047623862812768) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876165) (lf 846766893925957644) (lf 1876165) (lf 1876165)) (node (lf 3359031) (lf 990902981044699210) (lf 3359031) (lf 3359031))) (node (node (lf 1564815) (lf 810733698323677212) (lf 1564815) (lf 1564815)) (node (lf 15638012103) (lf 1004393987374891044) (lf 15638012103) (lf 15638012103)) (node (lf 1974385) (lf 1098999263142838284) (lf 1974385) (lf 1974385)) (lf 3457393))) (node (node (node (lf 84122371432583) (lf 1116999920441557020) (lf 84122371432583) (lf 84122371432583)) (node (lf 24741897609229) (lf 1008919572671741992) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856248573974) (lf 1044957722653294666) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056427) (lf 909828290805055524) (lf 2056427) (lf 2056427))) (node (node (lf 10403094675) (lf 1080971125167358006) (lf 10403094675) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 1008905279020466228) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1843423) (lf 801715505831755784) (lf 1843423) (lf 1843423)) (node (lf 3326217) (lf 1098979475557613610) (lf 3326217) (lf 3326217))) (node (node (lf 3959660571) (lf 927851484065415184) (lf 3959660571) (lf 3959660571)) (node (lf 11658630518499183001628) (lf 1098983321566609416) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 16577781927) (lf 1098969576328445964) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 8117477222917199183932) (lf 3547567) (lf 3547567))) (node (node (lf 15100813469) (lf 9150395794262824747036) (lf 15100813469) (lf 15100813469)) (node (lf 1053955576127045770) (lf 860285396503117862) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7718199347) (lf 765693305882492948) (lf 7718199347) (lf 7718199347)) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 109964250185744) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 9150566931048665137180) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 100949364644900102929432590) (lf 105015709876266) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2040053) (lf 846758099175309332) (lf 2040053) (lf 2040053))) (node (node (lf 13624500363) (lf 100066497314860) (lf 13624500363) (lf 13624500363)) (node (lf 16107552912) (lf 1080962874132037676) (lf 16107552912) (lf 16107552912)) (node (lf 2040033) (lf 990866690986311688) (lf 2040033) (lf 2040033)) (node (lf 1810621) (lf 8117477209723059650596) (lf 1810621) (lf 1810621))) (node (node (lf 99516339626131) (lf 113263120769102) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 1080966172667019322) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892581) (lf 8117459179931387346952) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 9002857882564526833714) (lf 3440927) (lf 3440927))) (node (node (lf 85835946946058649289785356) (lf 83567179038744) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 680003) (lf 122608834625548) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 111063023042572) (lf 7181262891) (lf 7181262891)) (node (lf 3342675) (lf 1044946171204337738) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11074183301) (lf 109964250251288) (lf 11074183301) (lf 11074183301)) (node (lf 100617059360903) (lf 819750793317302312) (lf 100617059360903) (lf 100617059360903)) (node (lf 7583965201) (lf 107764958822468) (lf 7583965201) (lf 7583965201)) (node (lf 16577880247) (lf 8560280123490093989908) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301985295) (lf 878300895061114926) (lf 5301985295) (lf 5301985295)) (node (lf 8929043885775664726162) (lf 123151745286188) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104576584825608357357895706) (lf 6272631650169745866760) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023647) (lf 6936777503711955402790) (lf 2023647) (lf 2023647))) (node (node (lf 5838659591) (lf 981902379597906006) (lf 5838659591) (lf 5838659591)) (node (lf 67623924949035) (lf 1117024657037197376) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876069) (lf 801722100888010764) (lf 1876069) (lf 1876069)) (node (lf 3309867) (lf 1098981675520393276) (lf 3309867) (lf 3309867))) (node (node (lf 86441664369572614215221262) (lf 810733698323644444) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007486189767) (lf 122607895740436) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211023) (lf 1044942872669356044) (lf 7584211023) (lf 7584211023)) (lf 3514795))) (node (node (node (lf 13355835527) (lf 878304192388087836) (lf 13355835527) (lf 13355835527)) (node (lf 58827831894059) (lf 1008908577555300392) (lf 58827831894059) (lf 58827831894059)) (node (lf 1810629) (lf 945863686705791044) (lf 1810629) (lf 1810629)) (node (lf 136905641238713) (lf 8117333094534983532580) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10035389081661512728588) (lf 927848737702264884) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 101716973740181) (lf 810743594733699118) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810651) (lf 9002758780282980319240) (lf 1810651) (lf 1810651)) (node (lf 3162371) (lf 8560181054193896308774) (lf 3162371) (lf 3162371))) (node (node (lf 10268893333) (lf 927820693310341136) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 860268901815189512) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 945846087204503564) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 127555697705040) (lf 3359035) (lf 3359035))) (node (node (lf 2214830105) (lf 109961632120860) (lf 2214830105) (lf 2214830105)) (node (lf 13490495625) (lf 122607895871524) (lf 13490495625) (lf 13490495625)) (node (lf 1657395039200723024) (lf 828752501322055700) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3178869))) (node (node (node (lf 110511187435657) (lf 100066497314856) (lf 110511187435657) (lf 110511187435657)) (node (lf 1351112876580225036) (lf 1008926169741606952) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 14430036119) (lf 122610311200848) (lf 14430036119) (lf 14430036119)) (node (lf 16846315707) (lf 1044936279626416164) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161207443) (lf 109964250529850) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 981894682009878580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843297) (lf 891813890416492552) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 8117414162626811232298) (lf 3457297) (lf 3457297))) (node (node (lf 10537361547) (lf 1117002668415320080) (lf 10537361547) (lf 10537361547)) (node (lf 103916332548252) (lf 122605478772748) (lf 103916332548252) (lf 103916332548252)) (node (lf 66527500754985) (lf 93463857414156) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293509) (lf 1098981670956695612) (lf 3293509) (lf 3293509))) (node (node (lf 1335331) (lf 7600896313666168111132) (lf 1335331) (lf 1335331)) (node (lf 6241787979) (lf 860290894061338662) (lf 6241787979) (lf 6241787979)) (node (lf 16577880275) (lf 7305712375291212873748) (lf 16577880275) (lf 16577880275)) (lf 107212047671312))))))
set_option maxRecDepth 524288 in
private def p26078 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c863e4851c8e3f1f1c28e41bf8e4206fa38dc723037d1ba638f81be8dcf1c6c0df40058dd2001236fc6e700090e0e36f800486830e0c1a0434387060d0a23ac4f308e911ce279847288ef13cc23b441f89ea107a226c39f0899141627785048a0313bc280450389de140a147c20d051d41c627c907aa0d707c4838504f871241aa331c4f90cc54126105904e96430834590502187124122804c5792041090e3699008812b167c04a40cd819a090a812c6072049022610480889ffb0e6c7fe5005874240127e4c4e31f91088601f8220852f0e3414b42238412088a216c4fd085909ae106826a84df0834137426d841a09b21d9c3a10765131e27c84c687f70e941fd43f5874a0fd21f9c3a507e53f161078fc4884f13f4213442589fa1092215c4fd08550c761c5831c86430e2c190432387160c8a1afc38906bd0d661c4835886af0e241ab424b8416092a123c20b048d0936105824c84e3083413842bb841e0aea15fc20f057d11561d38454848b082c12243cd87460f32243c4fb090d0c6e1c5831a863f0e2c18f42c3841e0b0a15ec20f05790b0610782c084e7083413943cf87460f3a1e5c3a307950f1e1d183c687930e8c1e443f7874a0fda1fcc3a507f1133e27c84ce899713e426544c989f21322266c4f909993f061d28fc08a1713dc2855057874641e281fc20d207d14ee29d905685eb156c17a42278412089a0d8c20f03613fa61c58fe8a123055c847c7b90e1f1fb438742498af2092238ec71d037d423601a83aaa11703bc50750898eb61e9e3df87a68eb31fb43ac508780ba076a842c61121070eac840c77f0fc541fe0768a0e851f0a3c04b826ea0fb16cc2da853ca0f7062c331507980ca15e41e75077841e19ec33a82c281930334064802087570e641d55075801e14947e750738a5a005c80b507189de1b4c282506f831603040ed505b83e2416a836c1f902e541ae33d83588a1313bc28445c58b8e171429e50698716051c18d50678f721fae3f687eaa0c7418c833819b033a3222833ccb9032e327a832c56f0b25418e6578c950332344a830c0590072020282fc28d04d940d62ae9034956b1d443bc4a0f873200d408a90370755281655a8a0f140a0d944f4505d8dae401c826853ca0b713bc369850520b340341c94b21874a16c429e4ab596422b0c1b38ab4a0af14b400b824a86b70e241ad50558382072c0b947418ed21d02829c00f002e0202828d04d209f0164125504d8aee15cc36342af840e0aba825c1f302e52c861b683731641412633d835aa00f1b5c80350478ab23f3a3e8c7d10deb1ecc37a5045807205a4042435d87120d72821c3890cf60d72820c181035940fe2d8809f04e140f62a1858a8b9f174c2e7853c84cb08140478264a077150c1d54f8d881a102c2008f8ca07300fc09b4095840a0254132477f8f661dfa113c55d0086089a384c7b30e1140de3c0870b8ed21c2a81ac0431f9d1f5e2bc87d6a05715342b7901884871aec35b8243052d10a627b80c708511bb62e086ec85eb082417a902aa0671d443825031a0321b543634665874613f427d83ce8cab195433286c6a05f0a5c04c80d107ed1d463f98750a05b0824175902b807e089a814c1f9204f031c0745025820a1152182c38506091bc6378877aa0130e0480450238746017c06883ce8493082c03282950491408618487d6a03f1dac3a4c7fb0e9140760e381d701d1406e3db87178fee1c5a80cc6770cea14f280bc20b04911f5e10587d6a02b05e425f4fdb89fa03447ed50138a9a40462d285b6a01f13bc0f890090a0e40363b987bd8f7e1ef2805c385201307c41ca468387121a0c803c5c50d8d401602083b2a007187c35041b18c0e041415f41af835e07040d8500185a203b408b4fff8a8a08727fec56700a60eea7fdc24f1ff3086c7fbc0710feb1c9c378c7f50de13fd63bc83aa9fe70a0c069829e9fe319ec3634fef84aa086a7f6c20105aa09d410f4feb8a4e148413746e58dca1f843094fe98c8a053418f4fe781de045a7f2c54905b2087a7f1c1e5037e141438d87fb0f693f861cf85f101de11327efc1171fbb1cac383c7d50e0d3f5638987bf0fdd1cee3ab87fb0fd1198e33c84ca8113154c11140878112001c04342258ca6198c36340f7874a16c404f83f681eb03dc07a81da81af035c11247319faa1cc2112c73b0412008c2ac82249fb717542144fd9828e0c940b9473789fa10a2375c6eb0e6d1e0e2ad82288dc31b843c14fd78f063f563f987ca8f1b1f643c647398fe61ce23cdc6e50f351f362b183b88dc71b8c3e6422184120bac1104fd38aa63f3a7e8c20904411cee01480251ab91cce39987f50e753f3e10482248ea71fcc398473d8ea61f9c39e4229841208a27e6c7bb0dff1f6437f4fcb83ea06a20a4c14b029200820a1c145028600827e4c6790306132a7e3c0b501c11f5e032824a87270e041c946ed8f761bb43eb85de9f8b03e42fe82be9f87070c0e581ac9eaf3f0c7a384051ead3f0e203840f1e853f060bf818307f13efe0e281cd03593da67b482d51cf9086e100821a9f7b362c6ab82cf1b6d3eee7dd8fbd05960b547314fbd9d020b1c78b4fbb9ce63c341678f3e9f732d2c21e897c9f6f10ec2188b429f6b3c4c73c82c71e6d3ece7d98fb5004a00a469c4fb59f6632940178c889f67009c01680331915) (q (ReplayFast.packedGroup 6 0x18c41835131829a121a897c1eb02b544b60f590c8a25718bc32551278276449a07fc10301fe076a894c1ad208205fc13851278d9643ae0f590eaa24b0e240c081daa21f1754068842a95df050457750ad834a03d2339c2c516263eea1a1c1f104b20d94339817b215a0d0c3b0876ca20f169c1374289a03e0a2287ac37b221d1d1e0f890ac8e8709641b2827f0e861d1c3a4877105121a941c950a3885e10f44bb4703830240822ccc5990a3e166a095c6cf03de1c0a08ec11d025600827dfc04d04752e8e2d78270962b04f40df4b1381f20aea585c45508dd2c161d383a5099103860dd80e095df18cc1824aa1802604da4fbc18703b523a626681cd0e6d239e0268565200d09a613489f703ea43d485188e911ce2c144b8c1af1f7e06b45d180e884d327dc87a826903ee2c4c550897083ef07dc8794269962a2bbc4b88269161627dc0fa90f5214623a44738b05204e06bc0d68ba3807201e488b426984d210d45d150f589d627da86ed0dd072941e61c4910695f700e402a802093ef2e8c57d89f709b243d483c50a98e1e2c3e3b7839495df09a42208ba2954310f4134cafb2152424c5898aa104d207d4851912520822bbc1b28b0f21d9449627590a8a22309d46ae50a9954227dc0579124a05707f47f5c6d9212d3f162ad82229a5b3f4411180091fd52e8e8158b1295c71e8c3dc4269a24e2a8485188e911ce2bec13481af15c62e946d78ba306ca2bbc0c0867b06b60a8c36b86a10bfa3f142f2907d0c861b1a571c971015a2a82134d12721262c4c369897103de2a8485184d109c642a41dd83650f7602b457786ff2222060433d835d01be2b8c1348267016e0fe47ed8b0a99b734b4665825119b5449e550897113ee02a4892d0a315f60dcc6d751239f9a43e2890c7ad0f6d139e0fb86dd09cd447e1c981a10e321dca88ec0b701bd439e87383aa8e0716fc05b8702a2371e843da8508857308fc15c8020a2331804323511782fa05fc0104b0fa14613442698b0ea22b04ec0ad51138f5a1e4a888c1ef214602d406f86fd0dfe1d243dd83bb0d4a0a2412b825915de443e0c09042a11f1424847815ca21b18f4363510b87ce44262e1841ca20f19fc1ad91058c021b1a881c5c30511440601f8228a1ff1b8c3934b0f961e06b287ec3830e4a087a87dc0b50b821c0a87cc0b501bd43de35e8296a1eb0dcc55050f38dba142a878c5a704d943be0f680ad21ad424e36c9092a1db07c485450eb8a12423c0ad50d58da24352874c21d21cf1cbc3c050e58e921bf2871c1d302e5438633983e7097d437e1c990dda0f6056a86dc1490641107e05f841e899f1a1426750d9828e0c7a86bc3932162037a86ad0bd217742742ef50a3a17640ac589836121460dec57d86d303e242b43b987bd0a1207c4856876d0e8a2a84577843d12e20a64571825920f2103413f50a3a0562c4c4fb84d92145434e0a38320a1a3016480b41b383660d0a867c6dd213143360b88086a19742c41c950c9827a056a273c4e70a15431e0c184cca18b15e41e650c3839a03a2860c1f3024e06a284ad0950bbd42fe0c68685099942ee85d8b04a17b078c85950bb962a0d8424e8b130d9e10ec57d81f1217342b485bc773216b1ef428450b38da20e4a858c7010ee542be0f886d307261db413ec74504f9424e274909285030e4c14087470ee142b63698392a15700ec114501ba0360682854c6d3072640341dd50a7a12a1782852c1770341428e1b09078a14319e4266509f872642763ba87dca13707f4285509983fa425e272850aa12b417c284509383ee142a83dc7130ee541e682d8afaa0df0eec82fc7bd0fb5417624483cca0a3170c145503b880a3a4a817cfcd01c140ae24e8b04a02b1dcc3de906a8e3f1dfc38f47418e821c82807c55904452c3e0c18b0ea017025c04f873680ab015402b81daa00f1b7c38f50038a9a164a381c0df0bbe1c0c3ee50018b9210aa7ffc01101013fee2a390849feb02dc0704fed80763f427f2c75f06813f8e082860705813f1e105905c8ffb151c7fa47fb89de3f8a3fcc20b20a11fde1d2902e8fe700a47fd47ed8702403a3f3c4f920dd1f86015903a8cef19dc80347d98416417a3eac20b20551f36278901487370e6c3e647c980663f923e3c5491fd91efe1008ffe8f671b4c80547af806a40023bbc6d5200508661008218872b0e041ca4289870e0a22131c20504c5141e0f68fc6877713bc283438587360eea183c385060d08ee101823a8473080c11c423d840608f2145c38705150876100821c843f080410f42b1840e0ac21c8c38107210e3e1c0838e88970e7c22543b987360ee2224c39f089112fe27884be883b13d420e471b8eee1c6a3bac7770ee91d763bb875c8e071ddc38141bf8f7e06fa38cc7bf0e311e3e3df878e8f2f1efc3cb47698f7e1eba380c7bf0e011c4e3df8712800b1da4002472f8ed21cba37bc7690ded1b7e3d986de8f631ecc3d846fb8f661bea3cec7b30f391e563ec87948e8f1f643a347a38fda1e8a3d6c7f70f591e2e3fb878a8ec31fdc3b047458fee1d123e1c7fb0f851b9e3fd86e68f571fec3d547a18ff61e823c8c7fb0f211d7e3fd875e8eaf1fec3ab47c58faa1f823b2c7d50ec91be63f386f88e471fcc39143838fe60e0a3ccc7f30f311aae3fe86aa8f871fe4355451d8f8a1472391c7c30a39) (ReplayFast.packedGroup 6 0x169401e8d1d080e0812002c0230326152416c8043007a06542ce85f1073e1c2c3978fe70f9208740cc8277014a001422486e50a391126294803d000e08d422485a719c2466c66844498d3e3412102c45f1a3d064e021803d0b4a33242038192832b080410285a7197d064e22f8ccc827f04fc16782d1194904fe65582d9198102ee01e8d091a4e010c6678201008232f40778b7516f20ec4011800d0016002400383a1073e110c2d283f909622ddc39c8799089a467c224851b0a2217bc67d91ad0a7a345c8db91c319e2023c132826307060ce405d8cdf027e0b0469b82c5175a1cb43848117032a064c0df87631a412dde004803d0086333c0208cbd01de0ebc1d880230016001c3928d35059a0b4c67d8d1723862dda69ac705022e066422f8d349a4317d42fb83409a1300f42008d2e96ef34241698d17059a33ec1628b7716f62eb469b85e92389337e2b7856d19be014c69051c58b2a166c295856905820d2432a51c384ee33c48e0c5a7236946b613d91aca37f3f9c22687990e0946f61e68cb28f3b1e743aa51bb996e1a7c2068cb8a3730b5413d821ea36f169c34f914904e146d61a28270a3670b5c0cb8fe6a36319e426351af8b4e16da5d6c545043e086c166825119f6342466f8309175a14ac12551ad85a6065c7ef821ea35716941fb51a984de14a480b51a58b620fe25d4d0ff043503c61848ba8811b0e7c078808d070505960b7816503b546862b1804f07711e6e226879b0735466e184824a977715947df4bb18ac6162a5d6c2c5057e0c246844ba985b60afa5c6c64522612dce01b821e8cbf11ac1c58251049e0cb419781670cbe2dca5becb8118aa2e6c01b854b175a2ec45c68b7d172a466c16680ed043e1cb43848ba9022d2ec65dd854b006e2e345ca919b1762087c2f98bfe975b2e0462a8b8d16fa2eb434e8bb0975b17cc166846b071a4694128916917592eee8d08bbb05b230da8d3c5490be6087415787510e494696019854917fe08728d1c6e70ed5447e0f1911ea3430b3c1668bd0a33f03cc2fb844ca33b13d43554ba983361a6c5d4519b84ea45dc5c451998cd216423f8c7750fe1465e0f48394a3271b341ca4c5598aa464c5c051958bd216da8c9cb9122db0b748b6517d8ea608e262acc550a962e6a62acc5522f946460269188a2fb45f45d64c5588d60e241c58251173600dc62a8b13058a464262acb7d1736315401b846b04a2464687387be98ab460c1c4838b058a0b6416982bd0bfa315434f846e8f4b158c027858900e210e41dc446b88d6457c80e87a4a31f01c43e88588a31b2e6c13b8c24a317158c2c44c59811e02446128c0f18b1462601583ab0de201c23c2c6e50f091d062cf87410129461e0038fce97df2fbc2a2854317c12fbe632854b17dd1e961c6829a8f2b1e543d251858a3e14a42db517f81f20b0a8bdc13d22563f567ea8156a2d718943355163809e01ca609c037182542d61c5916aa14700dc60dd0e704391ca61c4838b18ce1ca46164c1786762ab2609d0e70435303e1c4838d181716c404f82729807001c1d94bfba16a1d6a3cdc79b0f092fde36984d30fd91fd63fa821a89eb13d405f81be814f1c9439683830e12029c08b4bf38dbe1cb25dbd0a3168610cc4bd4b858af20194126446b88d62edc5c2846718052e16605840b17092f5602d83cc88d72fdc39587c508d62fcc5ea8c1a97e7458c162918497ab2fcc2308c1288d745ec5ea8bf31826152c2a48c0308d6306a5fbd17f22f62f54019820122c60b1410f87c90a96306c5fd8c0297e745ec5ea8201181e306c5fb8bf30f912fde6078c1b17ee45ec5ea854922c60b145ffc6e50e552fee8bd8bd500662ffc2a28c1717f6197c2f4917987ba16625ffd17b17aa458c162821f22f22ffc1748bfa981f45ec5ea803322c60b142328c030a96303c3968bf3043d303e8bd8bd5181e00cc8b182c50e12045c0cd869d17fd46165fb8612a2ff45ec5ea8bf3a2ee2fcc13b8b8497ef17cc8bf8bf6981f03bc0768c0f17ee460e1c4838b020b041430382c2a30300f41d9517f87120e2c2f785f105860414607517d871a45a28bcd17b17aa09d48bc517b97f6458c17282ed05ba0bac5ff8c1b17ee2edc5c2917b206a300a8bdc1970be603b48b182c50f5e1c143a882b1067645e65f9917787120e3487847298bfa0af237cc6f90e514226844913ca2eb192419851738ac6013c1c24fdd822a3f7410e5171843e18448b7c7c50e5545b61c4838b057a0aec291800b045145ae8b0832ea2d317a414e5167a11211da8b1d16307162fec8b2c4a70659458e1c5832f17f54586359838b0d8219ac0b5832c8f0700ec3c1515f87160e348aec0590489456e3ab876aa1af07b486b5159a2b2456c5a1843912f5456e220843512ed45664be8b45086e2d2a882c6052209455e7088f6105b239e28aac0330431454e05581e10341454636e909aa29f186431385cea21302fc884514d8c5e04f423b47ef83ea06b2389c62f027a1b2c0f581570e1a1c4c3d087ef08ee19341da914b8afa0f8a8a4c18d0d0a132a8a3c0c1018600828a2c17f02fa450e03d8077004142c68588394a283190c191513f89a60f9c2178f9ca23b07bc21b911ca27b18cc0a08306a27704f43178474a2731cbc39051378a960eaa89ac4351429406e0f2817909aa406c28251338276))) (q (q (ReplayFast.packedGroup 6 0x318c2078cba99bf13ec27e85650ac6302482b8c6a8e4313ec27e87209983150c12a858a9977101c62d4cb989f613f42b28563196b301482b8c56996700e40b38ca980b20212653c4fb09fa307482b8c70994b03e41604c6398ea119c2028c62990313ec27e85650ac6305482b8c6e98ef1b3c84a4bcf979e101c5e34c1b8a8a00bc10f4baf8966467a5b9c54b16e50ee6029856707712eb62f883b11fcd1e7e6408baf08021e7a5d3c6cb0a0a2e7e833864c8c1f183c3be4b9985a2184a5c7c7a30dd12e2e02d866496f317cc3094b778a6211525bac4f909fa027c2d883fa936b10ec4da4b5f8d4a0eea05ec0b9017a0e0a307c7c50c1d045601a854701de17c408a47e387b203a23ecc4fb09f21cfa3e3c62b0d4104561d881148f3f0edc63b4763817e440a3a0c73f08dd1c861ec82648bc317841dd46df82e203a2144c0bf0b860a222f0d05f0bc1179e184832c846b2ebc2a1823517321b7c3a085e716fe00d41d587810e161cbc3b1879f176611845d5819b022e0b4c390479f97320b5c10e87208ec713ec27c80eb01de03b45d38b8f0c0e11522f3c741175e1b7c11a8b990a8607240e8846308d211740d68bb3174e17c43b183ab0f021df437b87c50bce184c16a82cb17062e3c07c90388ec71d0401b851d17051d065d785430e8200dc5c1876317251d065d78b93058a1b7c2a1876318362e0a36fc2350a862e4c36f82c50ec62e0c01b825104aa2e1c5ae80590f3e2dfc17782df17661d045c7479f97321d8c5c180370f3e0b841848bb3048a0a341d58b8b0f021cbc3e3479f82122e643b18b83006e0b1417f8b8f01da11841d58bab0f02066c38581168ec70b1417582ed05ba2dfc5d98b8f006a1d062f986e587561b943be46df8dbe2d7412a8721a01e2e0a36fcfed170600dc7f68b8304a22e1c5c98171046a2e642a184fb09f21b7c5bf82d30e4219243308bb3210a17c42f98ba7171e1cfe1d390248e432e6435c81d106660eac3c0872f16e609d41848b8b06b6169c3ec46df972605c401c9047170609445c38059208a11262518336846b150c2248235172617b45c1825104aa2e1c5ae81710dbe0cb419b83090c9219845c78bb3059e17cc84246df858a0b9c17482db16fe2ecc5c780ed0be60eac84287790c921d4419a8303055d17b62ac82e50445105601d9046846b11242a18415076e1e0411a872f1756118c5c986df058a0b942f646df96fe1a745d9900f1706184616c821c8bdb08745c1459b8b362e7a2f3c4fb09fa05440b48b5d22c601cc5cf804d0b37415c5c3451d8ab24402224c037006a2e0c5bf855905e2440220ac3b7046a2eac23183ab006a2dfa1dbc4f909fa0ce62d283f284cb016c1e442358806103c5d041958d0a06341ae419380ca431205dc3792041029e89a8a10814b1b5c7f8404181da17cc168811520660ac2011c1c12185001601e8043000a117c666840d1995001605d85f10402152405382d9000a09dc0c94005832a008c13280bb014e0b6400285f1007a010400483b7046a1c247f380a504e20d1422f9062846b152419c41958046099405d8549014e0b6400285f1007a002411a8277032a0ede16c85490be2066408b83b18e120ce63f18612832b0654052827106720ac43a887df0c2508d62a482d9040217c40c9420580a608e20cac45f19f1029e13280bb0a9200142f8803d008601040118009014e04fc0ca827b237632ba053c03d0082029c6564195832a087a053c009008200f4002820504ca02ec2a485f1075e0ec4011800d0016001c1d080a7043606563928799089a12c41fc8cb509660652053cb6116be08d429e86052336029c6534235840a15242f8839f076e0fe465a8415058a08d220ac55f0a562d845af820105820afc19c830d06121d046538ca904a20d4465d85690caa1b1c2f6859a876f15242f88443096211343cf872f043e0b1416a84150d3e32ba132c0bb0a9200141d783b1007a0104011800b0012110c07980ef195608141328725043e086c16282d5195e32b41db83f90d3e1052210c5950b2e172432a4415a2920b0415d852b0612329c1288cbb0cd2165a1dbc2050a92087c16a8caf196a1a7c2038cb884cb03bc020803d017600141328cad05aa32bc16286e1001203cc6558b6116be00041d783b10016110c34f86971972101c65a83f707f24524160852b220a0edc2e4919919750ede1fb841508420e6c65942658be215240118009008200f407780f31956081411ac21f0e561f142a48612840b09ec13b8caf236a32a2002c03d0082169400280ef196a101c0cac45f1971029e1288cbb0b2e16542f38654800b02ec2d285310b3a17c41d7803d00860104011800b000e0e7c0028ca5196a08042a48091032a1c9405382c5027e0b5416082bf195e32b419c8345061232a4653827704ca086c3a0873f046a1b7a0cac5290b3a0e7c3cc87230706112c23883b72379029e10f82770b4e32a2002c5a5007a010c0028cc90802332a002c0bb0a92001416882070be2029c0c9cbff0f91029e13b85a5007a169c6748407014b117c6764005807a010c0118195032615248d680a50e5e00143e482770b4e3392052c1930a920b64021803d032a14a42ce85f1075e0ec4011839f0f3e1f94390844b0c2219240528563076e029c3e482770b2e169c67740a5875e001c2948471079a) (ReplayFast.packedGroup 6 0x329a089c4610ac20e640498b650fc21de402482e30096081c2fb87230b3a13f427d811320ae1e6427c8c15175e0fcc60442e380ea14ec27682e300ea3f1429d44ed82260e8c2b0839901262d943f0877d0f8a329c276861300ea14ec3328d34822715841cc809316ca1f843be87c500ea14ec69a80eb0226329c2bf8c6f08ae31b40a9804b0b36283c332c2d7188617b405c459b980e01d429d815118860b742f3415387321f843bc87990ea20b4450781530cc915fe653810909f613e4268846f074e40942768b990095044e60385610732024c5b287e10f021c2c3bc80750a7634d401380490ab6116c63684610afe31bc0898c4305da08a4004859b02a20ccc184804a8b371e6427c84fd040e17dc5d7872318d616741fd411381d6044c0cc859a8aff1984621453b89f613f465d40758a7601d22b0c4fb09fa32d229dc0eb01262d9401482550a8a13ec27e8561043a1c94396872b0ea21e643bf87c51fba15fc621815320ae14ec025866518da1c6c35f91a708b6329a38dc4fb111a1f8422c8c568d7f422423946658bee0abc225913d0c66459a29dc4fd09f6415c0498b650fb20c24636853b073e1f8462b8465194e13b430940eb81de03b40758c6d0c0e012a2bfcc0701262d9412a80290a8a087439386e30e5a1dfc7ee8151009213dc27d83ab0b16301432483d1095d158616c82d3194e1a7405c451986120cba05cc4fb09fa4312049c7210172024c34e8c5081271c84049851f0b3614640aa8be48a33024c2958545178e03ac28bc033235903ae27d84f901d603bc22a8c6c8173024c2968ca709da1c8405c44ed89f613e42f885f318da409402540b980ea310c6038059194e13b45f280b90ea20b648b782450a82024c2948049051a309c28b8bff18ad145e10084f909fa0e64391859f07e631aa05ccc070a821de403a803318862ffc05c44ed8126147c0aac03b1f9d024e0498155009502e61d58c5681272e2c603805903aa1afc1528093063e092a049cb8b180e4124868807501262f942768ca705a213b46538541017113b617687828173301c2f9916f0eaa1dfc5ff908d18ad024e03a8033059a15141418c070b360a346138277011e087c39287390ea2098c28d916e8093157c2b28563017201245b28b8b012634d45bf8ce90a2e012c16784ec8a2f157c2b2856300922d940aac155188513b62348ca682ab2e2c88140938aca158c0248b6501720b142af8c0702aa33a485587830a46329c1688c430126012a0aac2cd009644046214093980e0c2415f8013233501262b18565009201d65e3859a8093158c2b28049194e420c05c82c50abe0b641688ce9009601d40038fd080eb19948cd8c06809713ec27e90c28093158c2b28b6f197200ac5ac85610a1a145428b851909f613b427e84691772118422d83ab190231b43bc80ef0f32112c22684b3096e337c5ba804b02aa054c23b87a90e3601241c1809317e9012e03a85650ac6116c6368461190214548418469177203bc5b78cb9005614341d587790f32113425b844b0f021bdc385866116b2158427b84ed02261354025857f137101d62b2856308b631b42308c810a2a420c2348bb901de2dbc65c802b0a1a0eac3bc8799089a12dc22587810dee1c2c3308b590ac213dc2768151094a044c0c8804b0afe285a025c07500e607840258049171e11da5b7c5630aca310c874855f210a158c2b28b6f08ca329a5b7c0b90ac60b5c16c8c2f19d102e62b185650abe420c05c8cb9210a301c5ff8b6516de43a62338b7e97ff05c41ef803d19512dbe2b1856516de329c2868515004e43a46748bff0eb543a62b18565017232e422c8c6d0aca158c84180b91972157c8428c2f16de329c2868bad08be3202842c4fb09fa0f441e34c2f98a20b941134bad83362eb25b7c0b908ca32e23adc255043902e684280350ac615948418b590ac2143428a85170a32157c27d84ed09fa43a465383ab0ef21e043cc870b185e415c3328721008e2d943ad8bf90fb20b8463680ef089a112c5078117070605e409e847702aa2dbc05c8b8e985f421401a850d2106158c2b290e9194e0eac3bc87510ac214542af8c0722de41245b2875b185e17f417082bf0026092a3adc03507561de43cc875101da283c1578153060e1d6c22d87a718da11dc225516f86060c2461780ed055d43a6842850d0a2a00d43724b5b806a0eac3bc875101da0abc8998a0e96b313ec27e8b5b20ae2d62842c5630aca143428a8d3516fe33a42348037194e42141d5857f21d144d68b7821ca207301c880c0592335431662890571801430e617905717f1420e2b28563188531b627d84fd1822415c6364b6f89ee13f4583846109aa32025b2c4fb09fa2dbc82b8b64988713ec27e8c4320ae2ff22cdc4fb09fa166a82fc30905be0cb281cc7530ddd40563098037210533a627d84fd19d13fc637b8786846b08d45ce4b7f978e2dfa7f7c171010134de0ab907b072534d65e38cf916fd2fd6613905717e9349e00c81368fe701343f94bc7876e2f1a690c4a50105347e20b83b89a3b1594026825304712f3e2a28fee978f2f3c2318bc69a13169c1384cf9807e411a674c5650ac632ee5eb905717c9318e0f886d3202a0e525e3cbcf178e117c2028bc2979f318c5e74bb989f613f42b285631772415c5e24a17942e13545a64c6388ce)) (q (ReplayFast.packedGroup 6 0x118c0d351f1924e10bc4904c5798ae26ba833c6c50d861af419181db20ce437e36286c301fa437a2d5c09b0b5547be79482c71d5147b67438f1b059e3dfa8f5c6b70d62137c3e351e98ae20f3a8f3c0c7084d479636586cd1679478e2188a18a1071b348414ff980523fe2842c6cd2109406e0148ff70431287626c84d31439262e0f881e503d6262a2d5c5ab04e52cee2b883c6962f04f409d8b16935726ac0ef8a0a967304f480d4af5967610ec2188b3895e72bdc579913f15e9257e21e842f12bd47862d5826ea3bf10bc52751dd87c612641e751db8136076a8e4c143239200828ecc2b30176072c18f50c3a18612ba8d9d1b31665475e48d842f1225475626c905a89d313a48a851d382720c8a3fdc4d502f21fea852d0a50a09315e21a89ac97f707ac8cf87b90fd61b2c09d8bfb18ae449a30dc61b0d4140b609d86312059474645588a90a79473e87a8a2aa39b08b489e51cb86c628aa8e4c11b02e5471e0f784370a1145be315916e952b10bc60449db93b6275c1b38a949f8f1b1435b86c30d7a17147e3820d041e470a4edc37106c6276a0a5c31f063a052c80b51c5831209ba8e1c32303960d7a8dec20b041e0c728ddc5690b2546de2d085b68eab17443aa44bd897a107215bc2b706b5406e0f4810f06e234da62bcc5718d920d641988350a7922ee45c88bb0a7922d645988b50a79140e0f285028ccb02bc80d45038a061edc05787170cc9444e04b826e980f301c8898c08a14b1edc0578717214946d609e8e68a36710bc59851a7a34e12ba8d6cac9085e2b128d3c44f1719138e27190c69fab3f543254345868a09b28cfc6cb0a11466e05589dea33305341914ff189b202ac6e44e6f80da449a62bcc571969378e3658a84941f283c6f18e6f1d652d665ac8ea91bca0b447354ccf809e45cc7f88070827f04fc6674e6f85a20b6473749eb93d6175450c517d83ea211a8b7c4eb0d41459e221915b821211ba899c2b3017544c615980bb03960c8a88dc13b060942960f2836d21492d5e1b78fc896a32d442178b56a2171b2c881c1eb17f5440636785089bc7283c6f44a17942e378a874c4dd0999438682b83e297f72fec89947d1809e1f448c550a78d9e429a86fc10103b543163698e68a187117424350b980522f3c0278ff6a16b053419050aba2fa1c92102c5670409423e3348598827f084409f8cbd059a33ea0aec34505f905660ae81b502b142362578457090d3a6e3668e6983d2437a6f1ce9b1bc60b447345089949a265c08789c696772cf42178b3aa10f019480b4dff85d2198419b47318aca34743988588999f04fc66749858d9a07a46ff4983930610bc4c2508583d2420e1c987f10c9911fe031847f0799419e1a382c0a0732a0463c8a66a05b1c3c3ac87eb2059315e0138c56a05b0c140ab82d10c954096004801101093f7e02c805706453f7636581eb0a113f4e2178cb88e671ccc11c4fc983e231e2702c759227937fe899915b072533a60138cc699bf02f43ef4cbb869609c265cc1e918f132d68488508994f03e415f4c8181ea04da63cc6d321711f463e8807098df156c54d40ff81fe11525cfcb9f0a1131b6318864c98d7419c2844c57809a3474628d03900e1310e0fa81a6986700d4617c5f31ff530ae09e90ea984f016c1e54c198be603b415847fd81da0aba1ccc3990ff930560f5908e8573083c15c412b887204aa3fcd15f0ff11fde1c687f6970f15a45c349b9820226e23d4c1e50f51199626a86648eb715143ad4c118a864232052c3890149197e177865e981b00b48d944f5870e13d2604c0bf2215301e0bd90e085eb0bac17a47e98c8a1fa2602c37321792f3e0148bce9777094c5dd47e187321f823e4c2010f91300601d8fd297f3042469a4bf5818e40025dcc4f91f91024e0498c18975f06041af497183ea25c25d6c05b07b241122b5c5690ad61b1a182c63106092e660c184ca971f018c1e44b8b8396070c0d44b878b42153429e4b758ae20f2a02fc05f03b52dbe0fa80c303b52d962b2823896b32d6416682d91e512d6671d82cf1c05285e50b82cf059a38ba50bcdff05b23c8a507ca0f1e5e0b647024a0f859e0b3472049f788d6094462342f585ea40b42a990b4828b41341258145210d26e60e881cf111b4414160484789fa031c0ed484583d2055a3f6c20b074615e480c47e988b644c23d4c4d50a091e0e42288470a791d562e6853c8ea31b4c3f644c1813a13041fc471b83f21f9c8a184f913ed1afe0fa90268ccb05e40f281a08b371b2c895457f98f22dd461542af8be60aba2adc6cb03d6446c89d44ed85b20b445ed42f381de03b461942e380663f7c10e41538ab60bcc11140eb8f421fa205cc6cb2035024e0498bc7170d024e0a98c050126150c1d5877d0f8a02e460880eb182a118460e820705b20b5c5eb8bfd0bda3002103c5f10c25054e22f8c1501d730341ff83b7181102e605c8459180902e62a1809307561df43e284fb09f20e9c8128bf908b630741688b78812700d401b8d3517ad01d62188a768097012c2a08ca70a8611942b0404b81262d9403a853b1a6a009c27d84fd0096157402180eb194e117c22c8c6d1886054c82b8c15022602e4172822882a731bc617811385ae2eb2075c4650097012c636845b09d9012e2b0809316ca01d429d8d3501d60b8c025811302a6) (ReplayFast.packedGroup 6 0x46dc53c853f18a2352c11e840f1aee35941288dd8847b103c11e4d4b8756102401a80371bc908f63bc877d0ea61f1430985150be636346b480530479314650c840d165f3a4c76d82511f2128666b78d5904a236fa28dc98b0baa0a0c35e83230b7246dc84e853f0a4e05240458a19165e146c1d580350062352a597cfb11d620944774451b8efa1f143bc87390c26146c2f98d931dd639b413b826294333b7474b82511f29177657a8c63143242941b385dd165d29e6628807594f210ec03a40478bca011a599c1e31a212cb616e83228eff28442188a148bbb17742c2843116591bce379877f04aa093c77349a9935247dc8378b3324363442837c1eb165515ce2b982468bbb177490c4b2b8d9e41bc2ef4a1994320d9c5954d119a224862859c2b3209d427e22f86a0a13b4274628921f18ee318c533509d94f22bd46318074a07315140278ee0a0370a4414e4ad395b610bc5694a7994f210bc54042ef86fa1adc35882eea00f29ac538843514e5282e9068a0a8bbb42742ee4f0b94ca273c1b98a369dab07e40744e5994c228bc1b989c69aeb3444859404799b2011c91286b70b7246dc2ac829d0baa0314148802301d242540fe81f5131e35d262bca2d1f9228da628cc51207126c662b89b09aeb427c727921d014e1364631498d8b7226349134d3398ee2cca688d09d242d34365018ac099c7396413c8d5899bb09ec13a8d66999b09d46474cc3a0e246aa628cc5118ee273a628cc7721aa2992379ccdd199a094469940478c56011a2cfcd63049e35d2023c29d008e174c2ea9047206a15640038ed51a1a0f8a023ccd9008e034c14e82830ba61754062829101d207740fe859f0d3e48422cfc2c50d6e1ac435083610946400c66986f30b3e330c73f8d551c8e3474012804d18a1167e2cf8c9304ee338a2cfc59f1a2a35ac13b8eb4808f011c2ac91b6808f128c0234ca19942322c677c279197d331e02990069943323413b8cd0991b32341288ca09403358c1298d508eff3abc1298e508de728b451c8a31146e10d463c459f8a8a15246ec82771e15011e14e859f19b2008c90280d30d6e1af4062829101d242540ee81fd03ea07e419a8323041e0b7c16d82b5008d167e1d183a10a4a46ec1f140478d6e1ac435084d11f6617542d082c50b72173c5c3853f0aae0f8c8f5848b08ae0fcc8f480470de6331c688859e8de71dfc677901b0de51dfe3bf8cdb135e2bd41b9836518c62802677ccdb135e2bd46318cee8eff34443bf4b7396e6152c01b90e69a0f341c19a4eb38a8e3aca726cea104a63932617c02b185d3b2e1808d0786120bfa669cecb1986334c6834ecb9d96391c1298e7e9d9709541278eca93d715cc80b41a195ea416c0d089eb214b10c45104ff78ae60a5480b4ed58946164a669c25119a53a560158ffa93fb0cd44fe4d15849e3fda38aca030e293446502921f0d96318c4d590a49a1b122c8f44cefa40e2792668ccef04a23342379c07123121bcc74c8e950f8a081a4d7c9af1a2a33141288cd4935f26bc74682531c9126be12782551da9167e3bf8d171a2a33146888d0d19aa33943df856504020e7c2f8859f22711dfe3bf8e4923223a0a3bfc21d1dc21cb4026877f07563b324d4c9af0ea226a2592ca6b085e29c2591c365164610bc592498d98ee2634599522796963f2459a509f99b6489a4c6c6d1131a427c90b522794c229cc86a89c6a44b15a4911c54d0b29488622b8335171a12ba59fc367167d487e53289cf06ce297a2f0c6cf0bc147de59a875116953ede51b905b14593b8e7638e79049e340a75ecf5f1d8e094c6814d25866a0b6c8cc4cdb9a4a336a727cac916662d2c5098fb706e6435268dc42f1689336614a829c99af335c12982551c85335e730824f1d79331e66d8d1b19ae094466483fd198d335e66c83fd19ad3496692825304aa393a692cea7049e3b8a68dcd1b07fa34927fbc04d1dc300a47fb821c967b083c8fb4b1d806a3fea58ccee3082e3b82505cb1d14151c5659e8a0d03ca1c524fed0df05f9263e4fe8a07156e0db458c498b931e262a90ecb3508762cca7f2c7490ec52c7658e836d157d27f64fe837306ce2ab24fec9df06ca27f259fc177223d1c5690e8b3e8343447c0d086a30da21c547f28b2ea12b0de41ae49ab8d9e42524c5c98b135548768f290a4956718bc8414a039566279c1b28a02a12b10ec84a521b83e207a44d7520f9f6e2d2a4c6c1e903c626324a3cb33241e2cd243ac87509aa251a90cc6d10729485e36885dea42b18ac909c6a12423118c180516f86fa1adc358916ea16f42dc121520f886a2cc2852cac1141a483c8528b1ea41f136450642ef8d420bbc0d7520da40e28041b289e48bbb1b442ee520b8d621af48b54ab386e60d9c559520984b23bba903c37306ce2ac28e2d04f238a4082902c1c303a603a24cec37306ce267284cc6b121313dde7bb840907fe3db27bbcf7707fa3dc24c7c98b03d2078c4c750dfa1be0b0a635c4051ea5050e3658c6b0b3502860e581d30142050a901c3e71b8148067f18b8c8477014c11d51ff826606ba8fec0ab09ae36ca5a7c433169d1fc63f8912aa3f70b4c71d47c78d6e1ac427287c69e1b382478682cd1ce547e60f88508a3ef437c0104b9f8d9618bc5cf504b824a412a8fac1c10a151fd63fa80728c130ad430451f3835a)))) (q (q (ReplayFast.packedGroup 6 0x289217ac2f508d60e241c681d7151608b451542f587120e2c55181d7838e2f848bb918c838f30fc51f8c2d05ea2f0452082e5189a075c0e381cf1736069c0cb89c314870cec4fcd1771849270e23583890716270c11689f894830e3414d8fed203928fe8b68c3e83af30fc0eb916d1859075e5b5846b0712075c0e3838d147e48345204a3f947e30fc23581d7038e0e34153829b180231941298a43147a28941728365189928fe23581d7038e0e2c1c68a3f241b094c14d8c0118c92dae20a8b6a9faf15942c446238ede1fac3d1870f03e2188c365914d027a42942cd9099225e15040278fd6a26b051c1c586c721a60c8c1928353137143fe20a80e8998f080c6634c7f88762b4263ac5e90b292eae5d583b718ea100463f500da102081a399c549226a081a287c5f108991436806850f0a1a1ccc131500d8436403439285130e72098a855c54504aa2f3c87f8bb0a01b42ac10d462389e2403490c46178c46185c29e45d3871a174c363520b8ada0f1a0c5c4dd0cc5061e0c58186a40f19e40e6845b099547de0c6868506b5061e0c38020a12b425429e51eb8b4a0fe28f4c425084e1af40e98486899f063426746818db213748fa8e428cfb19f4340853ca3cb172439b51a58a920b54103519b818e10aa8c8c5a5230302741fc51718bca1b1a01dc17100750f5602d83d5010945be1de8bf4a2730b643ad510985060a7a01dc03b010944062ab83df230143de06982a281f703ec01050e98dc245ca571c02500e111de8808ae308ed402e2e4900b220d3a3605f8e8ca1cf302c39b50df871618ec36350cb813e4692861c06521854316056919aa18715e41e54ba3869a2e8a85dd1050579180e2a491708bff180c2ff86c6a16f18f43638603090d1fc62ab83b28bf717ec2fc86c68f3b1b343f88394855f17cc07982af0f3a112a83dc67b06bd4146090813101911e6e0f683650725176605f9050896b1b4c0f883950ede1fac317864d0ee61ef4284813d20f618bc36981f109de0e0421a85d918c60e543b7876b0e1e1e8c3e18845229a44ec2fa84b501de013c3cd4fd78ede1dcc3d187bd229a471c8c58fd7073518d631b86350a7942d61da910e8c2b1b6c83e86350c2a19aa858c5bf0872177a852c62f0c99427619490d2a13301b483dd12f20f6090a278c6cf03de110428444bb8b860e1c278876f0ee61dac3d184f50f8612ec23a4c01980203a23f1c0c717ea1afc02d87e30b921cdc2d98fc1208a425e0fa8c430d3e06a284ac01b07f1421e1c5833513ef27dc5ee47e397ea031c0fa87e28907120c03183cc8763151c3d785f307612cee1e38b3b20df15d436345918ad616427d7c20b052d3e8687b832289673e847d884b31f5d3a362e191091d1a0a2a80dd0b101bd3e560c982969f2316fc6ba4f83a196038a775c12703553ba62df8e88915322a445580209dcf09c414b4edd8c3e19aa764c1f1216d3a5e3b191091d1b1e5c3a7428985121d1a744c6d121760e4232ac54d0a52168c32a859297e72fcc10c412583f204948a281a69cdb19ec84a4e4f8d924792721c67921d1107e2e1841e8eb700a43ad44e38cf2138a6c9c64521691c0e2bc90868c530dec381442189fa1082303c62b060115a62ea85c90539011e2b480470343178c9124047808e10542d081a10d7a181c0fc816900ee03942f28ff721a618a42db4d8d8c560bf2314c5230c520c0417e837921bd181e2b480470c0e33662ab91808c0f011c2b481a12416105435880e501ce179466c829d0ba6175461390970c0d356e34f89fd8d360c02303c6bd0c5612bc6ad90b506f21a7c303904500ae430a303c2fd08de181c4fe4d779ebe3b1c1288e7894f31b2c28245698bca011c0d08a790c5615a253cc3e1241515a653c8569200529e624e8a7898a3368477982771cf129e602384150342356c02381a100fe105466c829d0baa1a7c1be836107be16e44c58a791ad231446b7c40f081236826b4cec91ece094473e4d5b8d6e1ac49094d518016004c04241a18bca06826a5ca73087629c2688c00d002a02125bac05b16e92cae7468db504ee3c020d0c62b03412c5e24683348343068414e49a99656344455f498d85de397413c8d5c8f8f3b3c4d48e8683432c5c3e3804702e206842ea86b70d622c5c35085d3184e019c8b784d124420c9c246898c935309447be498d8b7226a44a3898d0eff46b41b9877e962f2c5c14e4ce382b62cf683d838e965f01644f54b178d3e1ac484d81a1008e17541be836102e2019c35e8cd9165e0c9c246898d931616e44c68e4f1362487458b90c4965f3494257477d8806370238ac2771df5068684c81a08bc335741fe8d5a8bbb354413c8e4285df09ec13a8cdd04a2361211ecce304ea09ec6be41a18c56011c20a80e701ca0f6403e807907c20f7c0b8829d19b2406c14185d5047a1a7c17782df0342310c8db817f0a4a2cf20d0c69f05de068429fc4a3066906864c582a509a20b1436286c30b721af419391310616076c0ba91b708ae14fc84e8b2f03421c542ee8a0b0bc2161450241a1834200c41d5877d0f8a352c1038f831da209447444d4b9f123b5c1288e8e834306846d74b2f965e177428dcecd1d0609447b942ef88c60bfa11ec4a305de1adc35886a105ce0b6c1bc82c5066a11bc1d386b70d621a841b085d50506146c181898b0b72) (q (ReplayFast.packedGroup 6 0x2e7c1cdc5410f0a0e6a158c13d1e860e4c3c482b110b220144708817123a2394365881b0ff520161c98f43001e007c09b88590c5e04f40ef8c07123a23942ad86cb100a0ac41cb879311be3a5c77b8143173e043408584df0be21504470861319be1fea603cc0707460e9421e8f77102d3d0e1c9859b10723d0c84988e51f0610f440b4f83a12623941d183a51eef479c21788de9e87166c2758ef72126239277bc13d07420e9c36581eb028632d4305915a8b3713ac1d083a70c563dda1c9c3930b36212c29b85250a6614b458782a116ae20d2587c43d085e202c3c988428b37424c1c98b0f058a007c1d0800f074e04dc417846f0c16166c4258b05893a20fa2cdcb0510921b2c3d4859b0f713b760548834961f0e4c29b85250a6614b427584e509be20bc42588490d9620d4332c3750cc90e4e09e862f05421b340f48b3907262c3c38787eb02ae0b5c325439383d21b341d083a7072634dc3b7877302121fac3de864b0c1611bc26884eb09ca41ac439473ba2561cec1824e9787420e9c36581eb1faa055c305870f08de1ee42688a789bbb077c0f3880e980f239448ec49d11b5246e09e8844922f12944964913894a249a3d6c381070e1eb245fc0b7016a22fa413c0b5104d243e26885050f721fac8a5864c8b371fac2cd48fb8b864672462c413106d21ee2df887a8bef0e8c1d2843523ce248204ac5f7012910b6063842c917f24e475988d4916b0dcc45a473d9d023bdc13b8da885630e041c38413117d03ce31d831c812b03cc19d82b10e7a0252453c18106ad218e100802f012243f240dc0b71036237c75988be903702d405f88170f26237a3d6c4131191159e0f486cd21b908ee2b3823a8b8317044d543bb89a6301a150c2a107761e4e1d183a523cd0eee1dd89170f13137c58243bb921e475c489891b0826231426983e71812301c3c9879111f61eb43da83bb10c643d412b8e9687771f3435183ba8543104c1508f830f12246c40d891d03de104c46283a5074e229c05690f91bba1bf412c879111f6302476e478989ca206c5828917147e3d0c489878912353e860f780de923b110421b891d1f0728fc4894f43874a28fc89f8912947f0e8c1d28e268827104c14c85250a6616da4fcca3f13f12806188824a91ff0e941d388ff099e24922cfca0104aa167a666c2c11f412d7e64a8ccd19152c161d283a723611e362df8c768827104c48d881b1d66244c3c4c4331e85104e209891709be2c12209cb0509a2206c0f78eb3122610cc05b83e70f12104c05688a68f131e243c687910f762d7c20e4b059d66244c40d8433074a44fc48b8b051fe2218a7bbc13308dd3d0e40d83a521261a0443189170156480a487c49d121d3ace2ea8eb29dbb133c48b4eb387460e94068842c9d230e8c1d285c90859389e2e48424960b060c5824ddda23a43943b1415d82ba0c026b8c1f3224931ae2aa85b698cf319c16a89f898cf319c6f582cb1bb9319e16482d71ce1319634a868b0d8d317e159833698b315d43228bd494a7134c5294c558daa3b72626c5c916e930fe2d085a30d8d30b689f888e9827152c6094c259eee3dec600cf6f081e36ba5f9c4d520b52fbe31c864506652f862198a769783031c06083f697373d7c2058da696d735542058e789627152c8514aa3818e4792549c3e7015e104a1ddc1e509aa0eea545cdaf15131c54743479583de467a21cc62f027a10e42df80b7083a1e5423a4a87945e259c03689a0948719148cc43bd877a466a520d0c512cd16c604f85b104dd28fe16782d505b237f24fcc9f9059a0b4c78f49f99c4e0b1c70349c38c7642724dbc1ed06e602a47c149b5a4023fa24d9c2552171228627d910c912f4414161487b887235d2288c0af223d121624283ce836f15248dc40fb81de145c1698511237d038e01c80fa81bb03740db80e28fbb1f744db843113651f7621789b4897f134c1f384be8f9318fc1908323056a0cda25fc3bb224212fa3aec2530c990ade33f82b68e531d743ee426b84d6025c8ed46ed84b2395a278c6cf09e2110437646f985be0cda32fc15903d242a22aecd7307fa35c217ac2f520763a7217ac40108163a42156c2ad1b3636841fe8d9e855b0ab47a284011e850ab62058c6a854f150c759421f805e087c37c80b0846f14a42908592846714bc2938592845f08347d74219a22e069a0ebc0430aba0eca0e3c1c717c20e2c17a81d7045e2e6c62c802f054e2f041198c2d0e520b6410c8a92846711ac1c582cd046608dc54942a7838e2f845cd802f18b2075c11782f508d60e241c58b13185a08cc11b8a93059e319c61f865f145108de10182ad054e08b411b889d17e508ce1c5838d150e0a9c544422f97360b140e38be1071a00bc117821f22d22fba117c9c3185a08bc0768bc113f2270c61682f5067631341738c3e845f1c940e38be1005e31641c5823311420e34544846b04060e0c1178a288467270c61682f5038e2f84235838d055a30fc51f8c4d05ce0ba45e08b7d18ce00cc62c87c90e4a08cc44b822d10f508ce2358203071a0e0c11b8233144928fe52182f49387270c5e082df187d270e1c582c5043228a40e38be108d60e344e14219838e2f84235838d0432270e128829d0bd2319210cc38b0712041462f839f038e2f842358c55005e31640778203071a08643928383046e) (ReplayFast.packedGroup 6 0x94c75684b91d41143e0f4801f002e00740078923115204f4287457d854207a42be876f0e1e166c0ad813d1245166e40f806d110d15f615082430acf10b402845118da63b22287c36f19c50eee02883bb094624aa1ddc2a10a1e1444028857d077641cc759905307460e9c5c6841b110e20fc491813d0acd15f6829813903a63a4420d8887107e159e0f4856700da207a2b3c3a3074a33fc680815b0e221bfc49084171fea207a288c0510946014431d86db0a1e14442f4866a8a23003c00b808520ea014432e829920e6334c443450f894e0142283c797152912ee40f81ed05621b4c28484bb0f76248437f8eb30a0e2322281c0510836129c41f44f1815a037a25fc49700a112f636a916a897702dc21b902f238d12de2f48cd2888b1adc350442d893e249a20fc8870837128c02843bb8c760c821c9cf571b490e0635a86a082f305e426b83730a210c1666e85dc821710f40f78795015a448a05cc42f0775014615080510a6e1494299852d021602e445d410b80a2042c182894c8217042c0288381127a20b47e48441147e253a1c0c051021620b41c0894d086e3f221c0c051060b1274496410b80a240ac4a680510a6e1494299852d11760c14028810b109e07ac15086d323f202e482c430580a20e8c1d291e7085e24f2085c051122d02e6028836f06e609a42cd887680a302e425280510172123c49140b98702122c18283a307020e941d391e9021647c42eb8b8d01721b2c0288789083e106c3dc87b5107e207c49288ed12421fac3c886311cde440c63691271812192c2a0873082170e8c1d38381171a0c1405c80510f120e941c991e9085a042c20fc0d30d961e2420f8fdd0a02134c424441f8f6a1e443dc87eb0d9620fc4768921027618c48818c6d224e10643ae802717f6333c20f442d8d9613bc8ac841b103e1ed40f7883f125624943d688ed12421e4409d86310b7e02dc37384bd0f85106e7ee8795101510660f58cb48727122c1c0c0510702250c18280b90a6614b429285370f0607ac1c98931072f10d43c6439387460e9475991e7119a13c44124381860a02e4299852d00a2149429b878303d61e2449f88070d960e5c1d083a3074a0e0451f893109a644fc21783e70a0a13ac7cb8f8b0f6a21ac25783e108c61eac3e68f9f1c6219c433785431822158c38f4381860a02e4299852d00a2149429b878303d61e2449f86cb095e0e0426884eb0a0a21ac3dc81790fd607ac36583a1074628fc1f189310afa10bc25f86a70c990e063c4893f074a28fc89f8930860b0144244849d124502e602889410916249a028c0510942244c05c8051060a0e0440f87950f761bfc0f78789124a0e9445580ad21f22324759920312410e062528050860b1294158c81f086e11044908a3f125502e602884a107460e9425280b923ce47c2085c5f7125502e602884a50942249c02880b90d9612943c488db124a042c43286651155042e1d083a7024e13ac237860b054207c40a140b98f120e841d3862b0b3604b4150846f09a212944928865003e005c00e800f11520dcc28140518f120e8c1d283931e86014441c8849105e0ac442584d502161edc3c580b9008e2c3c182842d10850c1629b85250a6614b45498834817320bc4058305087a02e2182c5370a4a14cc2968edc8173202c3c48849105e042c3dd86ff03ca14dc29285330a5a02e441a90f906e62312158c0511609043636c909a82171b2c3d440519e861e241d083a7027a0ac4315810d10de077c028870d0f6a042c237810902ad042e3c484d109ca29e44a240518f123d0c086886f03be0ac409e839309e61d5c3d08051021624d475988d1070e1b9c0ba8177120e44cc05d88f3054a0c12085d13b0f122494085849d1289042e21786cb03be04f465a8143173e042c28785410f3206f63ef820680a3453489d8789021a20247a1886f027a0e4c31784f308e20e840de84b7128a1b2c25783811fba1ee43de870f083224d420d86ab0bea111438981090216014220cceb30f26209c468438181660e8c1d28419070112de3c4849d12490e06213893482f704f42b3410d821a1c3c3b782a10d9a465a086c10d056204f47a184f302f60a846ee862b0a6e149429983a10a5a0e9c1c08845021211bc26884e510e620ac0bc88bf0e3a1c5c45a915282f70434158862b027a18bc292853307420e9c15086cd03d22114084846f09ca1e4c49c817b088f0a642db417b91aa12ec1ca410d856218ac09e8f430c5e11c41d083a3074e13fc36581eb021a12bc3c9817b088a055c084890f08dd1116033912e82f707ac365813d09e61c3438787a10f7244ec8a68a791fba1ea425b844510d21064374410d85623d0c1c981eb0d9604f40868109196a05ec21e880e82f707ac365813d21221ea2086c1eb0d9618ac09e84f307420e9c23784d114f21ee43d1914d02f604343c283a3074a02cc20c8427087a208a0bdc7b90eb21ed4407844502f61b9c05b80b510d23acc42b417b82ea05ec42f80bb22660a9488d885a888b0e041c3841310ad04360f583a10c560e9c23784d114f21ee43d1913b088e1114365813d021a1e163fd8381054104360f583a10c560e9c23784d114f21ee43d1914d0f0a1ffc028c05103d604f431783971d2e050c5cf810d0a820e6c66f86128f0b07ac53c87b90f46453402880b70286))) (q (q (ReplayFast.packedGroup 6 0x140e107820d209e02cc12c885d06e623e212ec2cf0be6180a0ffc25d041e083482780b30506082c45288b310f20a6c14e84b90da63adc1c881ff045a1dac672889f0e92290c3b1850317ea22b212ec20f041a413c12e88f909720834059820f209e0a0c4408421053909762cd825c884308341048e5704163adc12885e91e0109762c7887101660974107820d209e02cc1048527041614bc43084b90e8e0d0c6108eb71cae1dac43687490cf221443b1825103fe219c7778f0119ca2fd41ed84208b1f163c430859b841a0db40578d7a8b1f083c106904f097235ec77d80af10e210f4406458b9d1609dc6d945879c923adc13b8d6c8afb468c1c7456791fa12a4486453381660a0c14d45258412082c7678e8704a217a47be4503802a14bc1ec83cc89e318b48e9443783e63baa20fc0b3070e083c105822d050a227c52189c3115e20cc2798b1484bb0a0c14e422f845a21e20ffc2090416083475b824f1cad02ce0ff85250a6602cc1178567086e2042117c25d0532222421a8892816714cc29281ff0166204414c80c5045e21e444188930b721adc0f8841f11020d946ba441f81f6107c281888f06c2214426a90ec83df0f9c48a40b38166149444140b3816607fc29285330ace02dc369887906ca43ba059c52503fe02cc1b0841f110102ce0ff85250a6607bc107820b041a43b405985cb11020a5c0e6907a816702cc107890b01f618a4278456784ba22220f7c1ef04ba083c2b390ed10f6240407d893309aa18a4433456784ba0d8420f8901114604ac29bc209041a09e413d8e5c8a67149405988908a4b07fc20d82990a4a17a42878015001a082c1048fef19b514960ff841b053202cc29288290532097421788208a4b07fc12e841b0416172c106829703a614940598433126d14b683d837e8a4b10dc48f8911041e082c2928a43064624bc31d82431276188c2964525922223bc292852d894a2102292c13b2131143e104820b1aed140e107820d175d13c643a8948897312e44298367114512e61b2837310b9107e107820d06ae0d640e686b7045d02ce0ff825d0416083420f841b0b960a5c05981cd097214d400d83f70a0613c428788a5015a37041f38e431229143e29a801b07ee083c10681ed0a1e21e405680df0dfa1bfc721907b0f221dc4447888107ce1e6c352841c8a1f143c24e8539002a149c29a852f001a020c2cb8487015a4742287c53500360fdc00a82090a4e082c00684a90766020c156866919b513c6107820d104222b448881ed09e21bfc3b8907b12020d941c745038a06127448f4503886612e624e881c890f082410584478b3e3234645441f8a6a149c223441b8a4e14d42db425d81a2175411741ff853a121c461841b083e20540f681ff18f2234a0ffc895083e2054056841b0972200c107820903fe082c10686dd0d3a1a7c6ae8d7f1b1e35cc6e6850b0bd215242f982cf0382372c309907b0aca1f7c460825d0e45107e25c841f11a612fe34f9150883f106c24388c3003614d487684d909a6215446787e307ee138a20dc00f112a230c29c85270a6a14bc20f88d30da610f4217881511962a8c3f1909510aa03ec057841a897312e442a8487112a082429385350b6e02bc2f48d57097621f225cc4bf097112ee10584bb1ada09446da44bf8536424c469829d0fc610bc46544bb8416083413b8eb704a23c0225cc487112a08241068a89090e36ba25bc7151b5d121e44a88c306ca0dbc460842d1179110609682fc81f7063407d442d841e08341bc904e883f1274463441b91a6215446084d9167d048e00781f90246451c074441389d60eee1be91fe824b003c09243a788f2064a075d0a501d645321d2c28d05390e8e32786590d8d0e860c98c5921a50e161bd81aa860f15942a282510b150ac631b857a854300f404142299b5e3dec0cc8e1e81f7083c106868506bd01460cb80fa803b0534322908c801f0144251800f00a2128c2b3400f8542003c00e8510803f151c1d5401d8bee0ac200bc1ef088243ea007c41f002e003c114801d054212fc02883a3003e2fd414c84a509520c1c47a88d5045a0e12183c1f104861dbc3878759060e23c4864883a860f14dc29285330a5a44543c191cd106d007e028858f07420e8c00f905307c50076114801d083e003c18382a0870b01441d183a7127217643a6870f0eb244f44a0849b0c72121c425813903d2056a183c051074623b440f8bf50532248446480bf0b8608b4145874d0e921d643b5913d0f66248c2498926845324ac00788f7083e005c02884bf094a12a44a1884d129618cc0a0912f0e1a1c3c3ab876f060e08b446b87b30825007e2568050803b106c00b82a101a6014425d842c802f014425380510946019c007801d1256005c296824b110e41d425b401d803a005c007852d049601441d186691256221c41f88ed053201a4464822d003e3b7c12a90751c95007e00788ed12560a64464822d07462fd449083a504522c642a1801e84530e841d28ed9082e3b6a00fc22d00a219242b185870f961764370874d1c0a0e1200ec59b107d003e02883bb064e0e8c1d38b8d083619a4281892b11b61494007822905420e8c2be8bf50532143c00e853304de41cc0f4801f002e003c1d283a7110e248c45488c91242335c09e836f042609641c788ff0ee61dac27a87490bb2) (ReplayFast.packedGroup 6 0x3cc45c90691066290c45788010462082410688b7046616143648ef51e2a369c73f80eb04be023c0ff42ab86fe02a2153c04101520d84059828305de0ca414e829b114a22e40d986cd06fe214c1c880fb03c61dcc45887bd219e22cc26a8a7885130104105820f016608b444f8a43115e02d4419813d01520d8419388a5117207a474d862f04a6420a05ac20f04160c94834404181660a2415582a7064a02d4020822d083e05c41cc404181520a2415380b505d20b9c155815102e202cc107820904160e642438fb304b209dc7228ddb0082394a144c0b30412082c198822d1c8e02d414443318556083c1059069054e1084198841f883e02ca210c2ab041e082c83482a70166108420fc259083d1086105820d1d6a083412880b51de90a9e15580b3050602a4107820d054e0a7414d81b306fe41ec0b88022854f0aac0598283054e0a7c2f4800d002a082c1048d2119a50a9e15584a70556108403f820f041641a405485390a4e14bc2cb8289054e106c0d985e506fe0294247864688430aac1048527041614bc66985e90b2a12b42c942ab816a0aaa20fc0a906f223aa0a5c0b30506083c105852f041a052a198c209041a3952177c0b305060cc40d9829c855702cc14180a9002a082400d820d001a0bbc14e829b03660cc41558399010a0f7c1ec8bf523561a7c20f8421090a094472e8f8d1aa51216105820d1d72103c6b34421841a3c1c2078d84883f0824105820d1e123aec1288e5e8733082c106820919ae334465f4331801e02cc14180a9053a14e4107852704160cb419b837f0c763f1c19181d501490aae05480b304b20a0c14e81b305560cc42438379015e2172198c0b304b202a4033837906610cfe0f48ce2866302a41b08903107a23e409e8e9b1cd2159c369890885df082c1048cd3001a0054287808507be0a241048d55081639d2155c20b002a082400682ab19a6122c04242ab8416083c5218b1682970c6c0a581cb0d6a0d7a154ca4306690a9e1048bde8513082c106828504ee3ad41288ef4850b35ac1288da684fb0d8463342178d9a2ce210ac575090906de01781b68427152c15341f186f242ca064c00f050602cc0644037806e0e620f7c255207106ce0548361016606cc29984e90fc607bc12c88a5116622b40f887470da61dcc0fdc7bd085e14220f7c53309d2083c31480a906c223e448481f118f2083c31487e309d20cc20d9c0b305060a6c107862901520d8405984e90fc606cc0f788a5051222b20f7c0a9041e18a427487e306fa07bc0d9821303f506ce05483610166242448c89370ec61d2c3a487610ed60e441c786a3036507ee3f180a906c202cc0fd89110ec609f43a541fb81520d8485741ef81520d8405988e311b20a2446e40a9816607bc0fd841b042a096421080a92126224410b80b303f6085412c820d03de3bec2178811083602a43f18888842f02cc0fd821504b208340f7843d1df5085643c841b015208543f18813212622cc21e81ef0a490856054853500360fdc27181fb016622b445880b9212622ca0ffc217042a0aac1548cc683f714cc20d820f041a413c0f780a9003614d427487e312120fdc19888f909c6241426990ec83df07fc14280a903f6424c299820f041a413c00d85350416106c3f183f709c60cc40f785e905dd0cc6484842f120107be29a801b07ee02cc104820d04b20d9472d81ef12210a160ff820d041e413c4408365110507fe05481fb212622cc299843b085e22dc3f188ac83f707ec43c8209041a14dc8888d7e83f7149c29a85b70152424c2998209003614d4105820d0fc60fdc27185e9131a22944598bf71161078606387368317083c105813b027a21fc521888a802f1b3c00b40a9815202d62938535232902a6107820d209e02a442e80b3041202d442986ed016a02a442984bb10a102d6107820d209e02a425c8860815307fc05490cf083502a6054820f041a413c0598813067e2062054c28503fe02a427291fc815313c420f828503fe062c054859b016a227c09d85dc81531b6427b820f041a413c48288a30cf2137405486a1172a1794363850b1b3219440fd862b066102d620f817701660a140f080b5070e02ac5cb857c8317107c14281e103fe083c106904f0166082c521818b0b1e140c2798c2312060964457458f8b1e166c457813d0bbb1284419459b83c202cc05a80a90e85163e107820d209e240c09e84a11079062e36c820f041a413c0ba8177120a19e426e818b08b61a82281c0b3016a0e1c2be44f19fe602ca20fc20f041a413c47c80b3114a0cfe12c859a850b0a141b3836d11490a16107820d209e12e447c422f8e8e407c14541ff8a0607fc107820d209e12e445241ff8a0622cc42981e5041e083482788a302ee07fc20f820f041a413c45182091cca0cfc059820b1c920a14143822f113e229427780b3070e083c10586d30e8e1dcc3b581bf09e21f0a117c22f0165107e28188b310a60794107820d209e228c0bb81ff041614cc20f8ebf067e214c059820b114a1d1c3b9876b0ed21d242ec88ad08362a8c1f2858f1162136426f8ed28b1f13543e6441f8166163c107820b148622bc45288790e8e09443b9841f156622e22c7c22f113d140e0ff80b304b2140c2c7820f041a413c20d88810bd212ea2c7c503016609641078209041a413c42e80af1aad)) (q (ReplayFast.packedGroup 6 0x462a0e4c5432115024e0e481d50d0a04240b982350b8a2eac2308092846b2da40258bdf04c2310411a82611882012458984a30c9508d602481d98f3e074612a8b128097012c2e28457175504562a3867c8097012c62286a30096312c2f880490b8a2eac22f8463188219bc051c5470dc9024e62580490b8a2eac27b84fb08ae118c2578c45177e117c32485f1163a3102044c0491796321463d811518b9012e0258d350f3e2fe42e28bab09f213f419c85ed08be19bc11a808908ae024c3f087810e16028c2028c52814701240cb811705e60b748074093880a2dc2044c1c903a2069c27e84f906721e7c0ec8235189e2db462d819701d2317406d895112b2094c20b8560809719a404482e50d72074416e835b0aa61b0c0ec81c9208e17a4004823720ca09c414b80e9053d012602482c5201d01262e28bab08c61a8c355809317e22ed402486490cd21e7c2c3862904c22f8c3078c1080931a8c2ee8093176a03bc5f8862900960e7c27684f909fa028c12d83e107be1b9c3cf8be317d62f5c0248587006a304410180530ef20e0c39186e10116167468f83fb17cd096e0498b63176a1a8c2ee8bf10c52012c27686ab058a14645eb83ed04b6054419b43ed8406009c02780ef073e1bbc370879907060ee422683ed076e2f9a12dc04b01262ed45b18027009e19c403740a38d46024c5f8804b0d5617145d584f709f612bc22f815102e219bc5f18b630a8e013c1d587810dee01bc06986028127024c16c8b7e812717145d5845f0d462f4c01985dd01de0804025839f09da1aac376854b012619a431986f1009e0eac3bc838304b6304c8c480a31765096e35186ab058a093c28c8c1c81271a8c3768bd309da1aac162879f18221de43c0877b0dee1b8c29d8b7b02e2096c12885e70125096e35186ed0f3e012c5e98c110ef21dec37187530dc2012401985dd01de08041cf84ed182640f432486e70dd2024c68f8053040a15fc12d83828a771b84025854b0d462f4c01982550f4a1ba2025c6ab058a13ec27e804b0dfa415c318872101261e7c378804904c21bb43f080730ef21dec0a887530dc62eec660830322e909862e2845f1755012e35185dd073e17145d58bf10c522f9429d8bb50c621c84077879f16c6161c129804b004e09843bc87e10e1b117c5f1426184060e0c045804904061d4c391838316ca0984141910717b11bf63518bc505b231c2378c6a316f60b645b046ed8d4631a416c8bc28dd31ba45e54073805201cc89b46e98d46321416c8bea8dcf1aac162851880e71bc4014804d049e01ca355c2c50dce1aac1118bde8d571a8c3558c4a8dcf15643518c4b17be1aae16c86848d4f001c55046a58b8a118c5d546a38b8a11845d54685978e2e4a33ec2d120fd19c65c180db17d519be337803500562d82337cbc3004e2db2325c24f0c962ff2332c039026d19662b785948c9f2ddc1fd464b8ade18d62f490028c670f840b886328bbb13e427d84ed0e7e17745e6463389ee13ec33484ae8c6313ec27e83d7241518b62a482cf16f118a62f885f317da1f645ed43b185a20ec222ac01908a9185e25184a5066918568b2832e8acf07a42b3422f817e170c117460b8f761bfc7d0460389ee13f45db8bea8bef004404145f5827a10622eecc8705b22fb2276c4ed17a62ed41678bbc89db13b461d82cd17e1173e29885230b6d17162ee84fd09f2173c1f985c480970134027804a8b9f173c2eec3ff080e2e922e7c5a50b8b31cc2068ba08b0f15042a28bf089bb137484d4305860a161a2cdc4311dd1164e2f591708b1f152c80a44cf831a1a140ca835b0b6206c4267457d9aaa36a41678d888ae30b646fd4567827a34da29ec06910f1017e031805e8a6f08c40d44535890e06a21c2c1810709149e74782d11cc9149606780208a1f0dcc876444d81de1132281c069110513ce35e86b10cd5048e08c812281c715c4837400f801e038a278c00f0c2d135600790948977003c33e4187801e061a10cc00f043112e60079050890f003c88b4485801e1852216c00f0c69108600790da8143003c050441f801e47221cdc00f0ea90e66007871a8663003c4b842ef801e2e1a15cc00f229d0aae0079142854f003c8a24289801e451a08ec00f0239097e00785ce84bb003c15c4231801e2bea0ffc00f20f906ce00785c48297003c3ea4149801e40c207dc00f203103ce00781488043003c01040eb801e14f205ac03304b901a605982830536010407580b500d211ac054836101660a0c14e88a50366214c36b804703c60e3c3b7876b0eb21d2489e85d9115e22b427d8bf5154603cc33c847d0d8d03ce00785390a4e14d42979094816b0104054836101660a0c14e829b114a06cc1bf885301f6078c458838f0ee61ef486788b30da61ea2034c041113e01a4153814b03fe106a034c0410416083c44f8a43115e02d407988b90836010421688a30c5e04f416280eb01520d84059820f0412082c0d98853114a077c0bb86cd210a3a6c1c8825500d21dbc3b9862b1c8a394c3d184f50be60e6c8a640eb81d602cc116804101520d84107820b016a14cc44f8289114a03cc18d88b9027248140338e9a816b14e429385350a5e227c05a883481e7083c105832701e503ae059822d0082227c44d82a7029603ac0ffc1b3055503ae059822d113e052c451820b041e) (ReplayFast.packedGroup 6 0x1fe2007c335204a34442f2869d0b661a7c34682ad23560fe45fa87e3100e073c1c48663001e0dfa02bd0251a22021402d805717ea46ac42687cd0f92190c0ff484d866a0ab2117c22d045d180e422884904a6180a425c8451092094c7668def1d7e30cc76b48499ee63e2478e8c331c49211668b8d0b195e30cc67948439bde045475f4841a06a345c6858cfd04420b74657811519e520fe2a286c2907b2cb419a48339d8620cc798434b841241b41a5851c907708b44c248398642317c191483788be454241acc8f106635f2415c5451055007600e84ae906700ac361482f83960c3c417482b805220aa361c2530d8520be19a81f90f1920b67268cc88f9b32a43e6482b84aa1f42414cd25066d1f3681280f30f99209e0208884904b10bc444482394c23f2453843e794c21444538426187ce0982402c389069e2012410c09b00411d0e19b8742903f19140a6832105ba290a1e4c3c70792147c8c3481d9496295465c89929037091c122851f1805206666989f7076e091a1a5c1f9069641b240bc54709ee0bfa40ac5b30b6a03ec3ef48138d1a199a0a7c639029d20464f884d91601203e09d833e84db11f421241a58f12436209bc5a7220e43c4889826d01d60024008801903b6228431f81a506f204da406c09b19751e6e2a3879a9017026c138478b8a9a16da33fd1df14a919361c483790f1515ae364864c883f0224237434b8252107a135c54d0d2e1a342b541db871207640ed867e82c7058c35c834b04d52026883874d22ee030407f480780b60d3636b834d03b116be1fe8dc284db16bc136480581fe03f4351447b88f612ba355c0110d55200e02483ce869b038c1e6863d03fd09b61a6826c90031a341e5478b86fe1e2c2d9878901491e3603082448d1f1a3c3c647ff8dae1ff434683828ffb172c14180b3071a1fee2d986d70ff316d434687df8f1207623ecc04706fd1f567408e6305a2377a3e6c32106460b6c19b47c38c760c9c25e47bd8daa13f23dbc5cb050602cc1c686db085a07623d9c3b704951eb60ec83b70f12092a3d5c31103b11ea62d1867f8cfe03aa3d2c8a10c8203aa23dc47b08dd1e8609f8a0f0fa2285a3cfc5cb050602cc1c685b50dcd1e6e2b0846e8f2713c4279477184e214a43b8478d8d3207621e5c0e307951e2e1bf86970d4641ea3c4c6430c7e03aa3c2c18709991e0e23e90568ef710ec3bd45ad8b5a07623bdc43d13051dc629886468ed3191c0ec47618b4e03aa355c019029d003e00786aa8eaf1204257475583b20d7c27b864689db12040ec41a589da06940d186ec8e9b0d2c04d8d088e9712040a747478d1a1a5c0ec46678cae199c0ec47439b2612ba390c0e303fd1c7e506836d163d1c760f981a68e3710b43354717815e02b44ab47158af603ea301ccd51d9a3afc6f786031dad1c4e32385c4803f350c6d58db71b161ff455a801e8e2315dc500470d9df6100477c470b845611ac27b83150bba03aa301c02b0c051bf624681928de3341c19b46ed829e03fa374cf3f05b23822352c6a51efd1b9e21681488dcb1a442a346c79d16100c74246c3809a15948c746b982c605b407f44cb890e03fa083c1cd03a6041a263c187099512ee25d84c68d57041417e46118a9200cc30846a585b2387a351c4f7057d02d66418c3117d202d45e443538a56016402b8013065a0e2c8a084fd00aa0d4c16046859fc642fc39f468396062bf421a8b008cfb06240c280208aa3154463a467795322bc457f8ae115ce0d0c5804289851203a2338c1c521c519be1c5814701fd19560fc80c501fd149e4fc85271bc1192e192904a8c67099c0ca40c981920a5a318c28d0b610186030805d01fd00b601681991fcd18a607380fe8c1f10c463f46038f5e40dc00f45e78072179a2ffc0d1200117ee04d80fe87eb0fdc1fa85ad0995017e07f84870bcd0126024805e81c701240714537809214da2c9c0490b250e8e02483a28bdb012485d45e7809232022eec049187d174e0248d708b8b01246324225809208920b2c04902c909ae024826a8b3b012444b45918092174a2c7c0492269161e02490b68aff0124446456b809216422b0c0490bfd151e02485fa8a77012459d45198092195227ec04921bd0516024814489f701245b744f9809215aa052c049014913de024910489db0124856441780924492118c04904610fee024907880ab012402a43ed809219da1dbc04920990e0e02487f8829301240a441db80921a0a07ac04901e9076602486c681ff01240ed4089809217fc07f404b94d629145388a5d017229ba024c1d90092102c1fe83b7174101260ec808900960f843cf8543009217145d58463179600d42308457075632148068c7a811307641d4804b0b8a2eac27b84fb070612bc0b4846108ae054404443838d4619242e28bab08c6115c5e581d90092321458e85f118f509861168e8c83b309840ec42f3832e09ec10f41d998ba0edc62d84011739024e2f8858e8097012c2e28bab01261c34025809316c62e0c01280490b8a2eac230845717e22fb42a3900d003d024e049804905e60e0c11a81d887070e0c13086a517850e0e2e28bab04c22e74230845718d231842a480ef0a2e313c2e2869f17550bce2e28bab05e6117c5b642f396ba10141db8b7084b707ac3178ba6846b153433485e9046e16da0eac7270dc6))))) (q (q (q (ReplayFast.packedGroup 6 0x13f42ee8815014a1a1c33c818f0cd60fe407f8aa3029a2e3c18782b0898b1784073821901ca015c1c585e70bd6179400780a909460cdc2d985b50f12164c2e280a50d0e19e41ef83d9136a107a079c38b01e6008407f81010645015e2f0800f065a015c66c90250c821e84156847f8bd646ac8f5847f17ea19e4071447f81ca039c8d591eb17ea2f5423f847d01fe13142c94641801e178419685eb0bd202a42d985b50c81015e00785e1065a039407385eb0bca02a403c807d07be0f645fa84a30f420ab48d583390bf219e402b45f98b4a1d522f0c21901ca039c2f2800f015216cc2da85f907161e2405285930d0e19e42f090251aa2063c07f823106020c2c17f45e18bf20e2c2d985b5001e02a43c485930cf21a1c2f285c50532029487885eb102a17a4162855f06720f7c1ec857b1d961174363823d0f9e178413a8d87012636023e7c27904f6101472d46c78d8e36ac6db8db10126355a363c7cf0d8e09dc78180931df91f3e7b784011ed90ffe376870d1b5e36b41ff8db28e1b09dc38645f98bd6003c2fc86bb22ee1e8431086a108be071c050846316f91e868bb8335172230f413c8c1e8bf30a648ae85b50b66086407385eb0bca17a4007855d0bf240946a887a1066a433c257862b00362eb418047a181521884216871b0cce029433c9077031e08c417f45f9801e15742f585e50bd20a6403c82450bf20cd41ec857b0d6a48523aad1ab0cfe1aac07f45f987b20ac22aec5b50b6617ac2f280a90dce03ec0ff833503b218042fc82f886a70d4c2ae46ed9aae3a1c2068e8a8cff061c8c0421981ce003c054867f0b66086407385e5001e02a4376833709d606b41988fc119b20ab239ec4eb035d1bb60998c43035e073c34d8d5b0b8a0bfc18683348abb0bd413d855d14310d4e17a825104f60d4c6e542f585ea17846ac435384a209ec6df83fd1b89086607385eb0bca17a400780a90dda16cc2da842d0826086462a832d071620542e28353208a06ba10cc0a900f201f419882190d3645842e246ed815219fe03b807b02d20862326d20520d9190630f871a8b0f34147b382551cf9157e1df8bf48a070f145fa44cd80463f2a1a2ccdb043b1bcc20684091431081e011901d204e200a0b1c40d07fe10246dc41459b7609dc78240a1881630a413b8be880830154376400f8d3e454434685b50b66003c05081f9028a03a4813901d00462f042c984cd085a01044488c2d111105162da85b30d3a003c36d85e900fe0514413842c828b05c433540a18d3e454434685b50b66003c36d83610142179480e81d9085a140c020814511221f8c4128fc88143003c3468163001e128c0504163871618ec2c941458a06010444891d510a102862da800f0d1a16cc34f869d0db617a46888cd90e3610b419682e70b26012e0e3816316f9003e05084a50b0e028425281450bd20a6434f91510d1a16d42d980a103f2003c1d9881b0bca481401180e9204e4304005800d101219345e084cd0096336c379840d07fe167c64c418b97ea2c9441141458bd21b5c14c869f22a21a342d980a103f2003c80e802301d2409c0a280c3178213340c582ad065e0de41be804b19b61bcc10384d709a6284a103cb47085e2d020c5c3e301c6477209bca7f09ae273a050c4bf01421f340208136827f402c8838011079d04de1b081370f99028634f91510d1a1b5c00785e906c20cd414c8819014204de4488503031647543f188508143003c19a85e90d3a175c06980a108d62d9c5ee8c47189200a42a486c281430d842f4800f0d1a1a7c8a883350532179436b8819014216d42d9869d0bae034c2c9813707a2119c22c8bf50046198c09f8339038a0a3c3c686410e7a3ecc2a08207043a20742af867e827f1a343d2845908ce0cd440c869f0d3a0d840698663067203a40fa8fb3040e0dfc40e867f027e0d14320873d0eaa15042bb821d0abf0b646aa84011ced08766f686c3195904fe09f8a0f142e1e8441585411d01081e34e82c506f2363487886010c821cf407585410abe16243e987cf0e5e1f1410e82071cf520768ab881c826f1b5c34685e9001e1a7c8a883350bca0d8414c881901420f8c07181ff0f361b5c34680e30b6a1a7c19a85e5053204dc2768806814329844118a71164a47543f189c6801f003c050807f0b0f209c3e6416781ca1ae2050c00f00fe209c007807f19b2028403b80e50bca1a7c3468167069a2fd48d5809d0d71059e66c81c702c613b40b38b7c82c7103c2058c7c8143003c03d85e9053217942f580e701ca2a8c0b180a100ee091403f869d0d3e1a348a8816902e220c41cc8587083d20c60e7838913ee133402545878b6a16cc1a68587003603aa0b1d17702c5003e14c800f041601643e682448c833bd46d382771cfd0f5601e83d4803719042bd400f801e0f7c00d418b8a06010441888891fa6224200dc06706c2006c3e68503008220c40c5833e909b3b1473a82511e91178617a85e089db35bc7ae840b1b490a161428d5480af13b43f3401b801e01f403c80e70d1a015c00d83d917e9006e19a85e5003604168d582ac80371a7c2da801900360ab419c809d20e2117429a864d06fe04146c648079de2366c13b8e7480af17ac2f2829922ee202488381d909021aaa007ccd91a22015c00387cd001d1fe62708fca8f9b0e2c2f585e50b66) (q (ReplayFast.packedGroup 6 0x26ea0aac4bf078609840aa80e50096003c17b91ad15462fd423e8485082a071a242c07b00ee003c29e81cf07da19fa0e3c169038e1ae20aac3c304c20b140258154838f071c4fb8b7d081e3eda0aac07b00ee0394007853d05ee46b45518bf517aa147c29481550cfe1ae40e38bdd13ee2c4a1e1c26100ce003c1a6cab7154e203c4d0426187b22fd403e807900fe0394073804b001e14f420a82c509160ab42fc81c716e62f720b0c5e90096003c29e80b5890a18dc25e404b8096003c29e80b50699012e1e185e90095054e14c800f02a646b4130825a82a70584551404b80960c9417281710dae0a64007869f0d1a454481481530456091c1dbc46b076d0f0e252804a816b129c025c00f0a7a012c3e6832c8097003c29e83c305b60b941738dff0d3e18048a88649001e128c05a91ad17ea40741ea804a82c307e41fc9029013a058442346018bca204a1fec6d70e422fd21e1c7cd06690d363e6832e8697003c29e87cc85ef2b24130c511156d062e268818a84b72a4451b8aa915a2098456c418b956e318c5644153a35a336c62b403f957e2aec561825b133d003e00785590446411c01f8009082a0a6488380230786425c736898f0786003c20a901d208e002400385e5206a08240a9834b0d6a0d345fa91ab03163cd479b83fd1e61062e00785590b6608241a5878905ee0cd4250800f206a411c01f85e902a610542ac822305ba0bb417b85b304120d2c3c4833502a219042f586b50d42001c38885e5203a0f0c1a682c50316210422b86148697003c20a903502a6411c004901d0bca164c2e2867923d6309217bc00f0ab2088c17682dd0bd2105481a81530046411c0048299220e39b42d983c3203a0b1401f80070bca082432487c3085a091433385c50cf2454430182f682a70f0c0078415203a48142ac8223208e00fc0048007206a054c17286010d3e1a341a5915108f6164a320cf731c4a3e2408a8f1c8c2b167c2a182531da2422c6f74603909221143018253015e35b2300c00f0ab2088c17281530bd617a481a82090e36169415645e18a821b0a29fcf8f1f1a36f21e1c00f206a10542f483e3203a17ac823803f0016179429f852b078615d407185c50d0e19e4585453f894614fc0079035082a17a41f1901d0bd615641119047007e179410481ff102a081c2a384f7066a0bea2cfcd0b04a63b3229fc00f206a10542f483e3203a17ac823803f0bca082434f868d01c61e6c0ff44c599663b2a24cc1fd01d10ffe76182511e790d16042867d0d710c167458d1304aa3e1217ac27719c9084e6b082791cbd06ae13d82751b0504fe26984d91399015e01181aa801f084c2ab813f0716015c2f28299001e02a401182f5200a0ecc6218009220e16cc82187890b26171433c91eb131e0ffa17ac0570046084c2ab813f071617ac2f285e90532003c05482f50b6620543c4855f014a164c2e290f10d0e19e48a8833907fe0c142338ecb068a0dbc1b4837513f50d16300858b06870db44f7430587a215ea17ac0a903ea0cc423681a68427003c2f48057053217942d9813f015216d43c480a521e20e2c2e291510b2619e4011821305ee059c3818bf5067230943f7898e8427015c00785e9053217942d9813f015216d43c480a521e20e2c2e285930cf21a1c2f588150bae034c1f1855f0e060ce41828c2505ea08f413d8275042620d46c2420783f212641034167935e328466b82790b3d04fe02b85eb0bca003c09f85b30b6a059c0fc8343200a0ecc80e802301d219c4005828f08ca1854821859d05fd0d0e0b381f90b6604fc02b8299001e407401180e90f1a0a3c5e09043068a29745308a4505ea09641b2870d1af5059e2da85b3027e015c2f48299001e02a4262834310360ecc80e8cd3001208648838a5914c229144cb8a7503d21b341ca876f0eb2446c15291c502ce29721a1c4c5027e015c2f585e90532003c011853f10321ad41a1453f94c20ab42d890430aba0d9452e44c58b6a16cc09f8057001e02a419a832d085a188426290050766407417f800b20ee164a262c00f066a16cc05485b5085a0d0a1a2c13f00ae17a400789af19b6263c3f19093164646ca1a1c00f0bd2015c14c85e5014a04fc80e8023240a164c2e2867922a20bdc1a282450fae004427d8bf52356263c61242f794ba29845228a6f068629c209fc00f027e45dc30b8c3d183e09d45ee413f894a14fc09f83d108ca003c14c8057098a2fd42f585e50bd2034c84f86b50cf619e4345857b06724544122801320ee119c17b8fbb0bc218041b28af28c032bac576913f15d117867998cfd1ce607bc79e458b86ca0dcc4f6455d9b3239cc13b8eee898b02a42da85eb0bca03ec0ff8547213d08662da85b30bd617a4216871b0d0e164a09fc53f00ae17ac2f48299001e0f8c3818cd3027e157c071867906720ab209fc5b50b6617ac2f280a90aba03ec0ff81d90c02151c45091c51f7604fc5248a4b147a059e1b292088143162c77f405780ae01fc66c800f02ce45dc0e380a1172a2e2413a8b8082cf08642d9805700fe336403d8077001e02a40b3867f055908660b880578bd6179414c800f0152178402b838b098a354410c83370b6616d440a87890b8a14ac2c980a522a21a1c33c82c11f7619da10cc4c51aa2409402b838b0432039407385eb0bca17a400780a90c76) (ReplayFast.packedGroup 6 0xd84007853d03ea047c0fa80e500f201f4265404b80de0cdc19a800f0a7a04cc025411fa40a008c07481a709f6030408f812f004104ce36e91510716011c40a86430b89012e0378057009612ba02bc299001e2b7454889a515ae05ec36681e90c5e0e543b7876b0f461fac3a4914d0eba0ed42ec8bf515a1012e037833700960cd41c5802b06c2003c29e8057048a0f8c81a8465075a119c17f830d056a06cc2bd83ed01d5015e121876f0f4601bc63184d10a220cdc0258335071600ac1b0800f0a7a0ed436b80470c561a8440a867b0abe015c0dc842f026506e64ce898882672b3c8a68ad480b71b5c40a405783ea04cc02b404b80560d84007853d00ce05845fa817b0a22318c02d84d10662012c21789a282f72b744d2817b15ad012e121876f0e1e318c369804a82c30f64257404b8cbe012c897406f80de128c007849f159104e601187ee80df1234251800f156e13fc251800f00de2fd4088d1ad0a2101be251800f076a2adc251866100de003c2f281390222058480e81570ccd058628884ff001e2a8c8d641578aae0ecc33c800923d504e600789a08223090c3b787a30e1e318c2688ac7027a246c8b3847280df003c0338ab700b7090c3b7870f134244b4563404b827a066c4f1403b894228da015c5e90056003c51784a5001e00ac517800f005626440258a3b145a07a41c7876f0f4600ec24e8a3700b60f445fa8fd31461016e1f183b5229a122c519404b801e00ac2518a2e8077003c015803b00fe28ba01dc00f00562644025803b1475012e0258067001e00ac51686cd04c246d4407876b146628a43a481c71b25012e0b88067007600ac0078a2d132207a41c7876b0e92071c3af8a3b066a1b3474d838b236a04e40dc8a330c8a290c41c82a514560d043368592807700ac0078a2f0056003c516899103d20e3c3b7870f00ce12a424b8a37132244b4519402b8bd2012c01d805b023640d408881510532034c67e8f3d1e62094c0158ec30e063ccc027806f0dee1e043f041118bd2016c01d804b0532175c06981570221016e2f4816100f601fc01d804b05323cdc6cc840b1e6240d402d90d10a3e0eca0b0c5e9009600ec6cc8f3708163cc481a803d00b60f7c6544111809600ec2eb80d302c204420abc1110e060f8c81a811b9e7a39cc12a8cfc8223334c81a8f3d1e6233f42a1883280b70ffc739403b8bd2016c0888299001e00ec115870317ea046a01dc15702a200ec02589af206a08bc80741578bd2044419b82c5066a016c01d804b001e05844d790350442207c16e82ed158e055c55b89a10c5e04f43668391210a0cfc3b7859f0b06094c3ac8ed71bde3afc2f98b5a84c31b341c8405b8bd200ec088804b00b60f8c81a89af094a09161f19035066a0cdc103c46708ca3b2a02dc299009600ec088870307a226bc02d8151045e088c28f8206845f26bc11082dd05da1904420859f04a6210c76b405b80b6481419b82dd05321c0c19a881f22820f3c0c5c007208d016e14c8703240a0cd41c58337001e14f441e87c90d6a0ff201dc5e902220a64007803b17ea062c117841500b508be115811b959a2adc5478ac50d9a176480f839080b705c40c58111066e0b1401d8bf50096003c3e3811b00b5062e20a83df00fa01e40888171066e0b1419a838b00760394073804b001e14f414c805b062220bc07f8187053243442948b2f07be0e2c5fa804b07e61714612405b8f8e146c5b9840b1aad00ee0888299001e1c0c02d817107b200ec19a9087189a31640c591510dba1a2c0ec418b82e20cdc1ea833507b22eb42578a4308f20b840c5846e8223012c14c800f02220ca42558669095a126c0b8822f0e0626bc81483c8845f2fd41174185830a0aaa117cab7151e2a9c564822f158904462f486490096044433084a302c226bc0ab900e82c30a64007828882af0b144d7903504420b7442541118946055c193838b0bca409414c800f08fe2a8c0b08703022243420b0cfed0096003c3e3849f2359055e033800f09460d3208dc00f106e46b2088c2b104560982025c2450096003c51684a1146e3edc288800f085e136451887e31375012e007811b048a289c516804b0bae034c4c881e9071e1dbc3b58749038e055c51d86cd205a04440b04157848a003c08d8157144d071e0078299038e2892088c6cd03d20e3c3b787eb0f46159c895914d214a46d4088860d0fa1055e0078a2d132207a41c7876f0e1e09bc0ab813d091a28ca137c00f145a043c4dd849f146e144421787e3146109162f4811b201e0d14007811b009614f414c87cd19a6091412382f10022004c294852b038207d413782bf0a590d1608d8fed001e012c29e82990f9a45741428d77081a1a7c6b4428984561c0c5fa8261956e2a3c4d08ac503d2176480f838e838f08ac38185d917ea28c20b0ca331b2628a20aac3890689046e2f4811a82531e242bd411b8696012c08d9101206a0a6400781291036334c41b81c68253003c094849d038d04a6025811b220240d414c8cd313ee091c2bb868d0b25046e0b0804b001e14f40aa8261078607e4326812902360a221e1c299001e2adc5178a8f159a2a9c41d89a085e3334c4fb80230f19098624e815507c640740078299038e012c381815519a60bc429e86d7008e1a3434f85590b66038c3cd80ea838f28dc7db84d906fa))) (q (q (ReplayFast.packedGroup 6 0xff68658fda87e70c2c07e882101fd0c4e3a38313062203fc3a6829687db370413d8e9c8793103c3be427f815e09fa0e1c1cb03850f0e7ed9056876f29c45398a6b086a0f9a1cecd4b07cd044601080fd81fa04421caca030e3e34321c9c5c70af50e4636086b30cd50e3e0c187f885c33d5c1c982e10806367a1c3ca2f159a161456543639c2a39fc1668f1486b70d041f9434d9496144452a434b96021444578434984d229342c28b02868b1b5433543418b5216b219fcdbb080e3e2a19ec2cb05aa39aa198c3070a8a2ea2194ca55149e10d452b4265962210bc584415980ce127c246898b04ca479c4d880a7128e1a0c0878371167a0562132c26517aa17440f042f389fa1eca178c61d029108b632d822c81ef03dc2d842e19eae366a15ac6d50e350ac636a86a085330e2c3ef428b9ef637240cb8e368513011c2e2427382c21e2a137c5290a42165207bd10f01ed02e60c080b884c32b046318ada84b7114425d40a7814e284a122c2b306b61ad441c422f8aaa1a442ee85b6845b19442ee84f0842b04e401c8081023e1be47ef41c38386069a0ffc2d305e507ee2188f9083b7276c1b7858a838f16cc3cf41b9871a19520d9c6d909b9018e031821482f716d42d9800f0a6603aa0bbc22b076d058e1ce886280a300cc02841618b4214620adc2530e61054e0548330828f2e6c7a4413b85a60b5470b413980123ffa099c0090bed03ce7ef80f2825f300420684091b55049605a8f9d1b9210147c740b582c602d2091cb6b1ce9047e8de8420817f13b405f840d1b35044608080fe817f13b47a340b9813609ca05ac53f1f1a16ba04ac7a503b101be7358ea31d3a397404a8e8680d7172c2b9405785fa0de4161403f953a09a4637899a807712bc22e8b8c80570d2416d857e801f003c14c802b06c200fc516803b00ae01ac1b0853d00de02d451381812395015e01d800f007e28b401583610532264402b806b93760d9c1b88a2b144e16cc0354057807e003c5168299144a00ac27487e3146e28c402b8a2706c628ac12190f5025e1daa02bc00f007e28b42748a370da607a41ca803f001e011c3f18a3109d228dc36b8a2d03d200ec1c58299144a1dcc3b587970e92015c09e8a330c8a076433c8a95146900ee007803f022200ec01f800f005628b41b080bf13760d9c1b88a2b144e19ec36b80b8817f00fc007802b145a044414c8a2506c21f8c51880bf144e0d8c5158243099e1dcc2838a34817f14f409280be8223433c01f800f1452264409d8a2d03d200ac1b08a3704861dcc3b587490dae015c4dd8367145619ec1b88a27017318ac35084d118c5015e0078299007e289401587e314621d8c27a8257067a473a01fc03f0942015a05ac1f90cde0394091871c80df051c092864a80af003c02b803f094a2ada02bc5e900ad01ae15991c480af02d401f81f90056003c29e82990dae02e4099805700d604441218c63018e2fd42e4876f0e0616d42d9875900de19bc3c4858e80df16d4111829917ea1c0c015800f065e01bc08f819d0509015e09980b9007e07e40158299001e1f8c02b81110716051c54e8363156243d40c084171a5a13ec8d680c101ca46a466d4133805618ac01f812d03f20d8409983251fb2105418041338dae16cc007802b01722b24315803f025a07e41b0811118c6031c26886a10d7619e40a990ff060104be12b8fe4817f318c26881388173129401f40b5894e00fa02bc7e300560a64007811106c22a741b18ab1099e46b412d403f8bd200fa025c62b066d00fe007803f156e433c01f800f00ae012c099806f8dae00ac007853d0b92140c0ff85b50c7a076c4c74057807e05ea025c04b007e12ba025c04b001e14f436d80b500ae19ac7e289f70431015e3608218807f12740258299001e128c02b8ac3133e2a3455f81eb00de277426c8a79007e1ed48b780b90e92176455c403f801e2aec4cf8abf03d62b0c14c8a8d14f200fc3dc8ab90f462fd41da914c80df003c02b899f157e07ac2518ac30d960a64546804b0fc62ae403780b90bb207ec3a7406f801e015c25187e315720a64546802b06c214f4037803f933e2aec09e8abf03d62b0c53c803f0f721ed4387874902b6094c2ec40b9845608b46c98aa480af003c251804b00ae318c28880b9017e45bc09740bf8096128c02b80b90a22318c05f800f025f136421789e0823f278c4ea91cd13b102fe02584a300ae1b5c0078c6309a200ac1b0853d05322fd41df870302c216d40ff8cd301f6186c1114057801e0a6456e8a91134a015c36681e922de0e54568876b0b8602fc3a4828b045608b46c98aa88173003c01583610a7a318c037c4d1066101ae54e837113c9012e007804b156e003c025806b093a2afa035c299001e012c546899f00de2b0c19a838b066e01ac4ee811f1576191436b8047014a0ef40ec8aab157219e405c8abc823f07ac36584ef0532003c5468387071614f409e862f0dae011c40a86430abe02940ec8ab9155619b40bb88fa80d7003c025899f00de2b0c3658337058a00ac0c8811f157604f41bb87e30ece2ae4384842f0ab643ac2fa806b1fcd012e025848900de04bc19a804b0c8a0e2c19b802b001e14f40d986d7008e029450588150a22140c8d641b3825e05ee00787e3026746b42888ac8825f122c025411f866a05341c583370056) (ReplayFast.packedGroup 6 0x76c1b489fa851700246934131868e0762090c13102420082114c2290515167e7048f3b033236622cec4d713c90ff61fe83f2896f167c21e843b12d90afe7a98f45080a368215ec2bf057a0404821429b8536167425b434383b62b941a18a968b5b1b440bc45a9815a25522d0cd9b162635522cfc96b087e2b6a0d5c1ab0141167613d82751afd0a6e6ae8e5d04f23a1a09dc29b02763a0416b8dde89bb1abc26e45959446135c5aa458f8d2a11ba2c5cf691e75160e26c84d3143d15ee6cd80931b4515de73980931e7115ce71984011a9d0aee07e82ba8acf326c0028d288abf408c82b82968ab7388c74582d91f0d151e1c5830d0bb914fe26984d913e50a8602c82a0819f3f6c38180ce84530b1c11440cb819610aa1c4c389057514f62ba91188a5b151428b42c7833606746a3421f843e0b4c1638e028a53122c4e545259f7210fc21d897a8a03182c28044278d92177a1e1c3c307c51096907843b1a35033e2138425019e27aa23cc47920ad022e3bd808a813302648d542c985923792045c08b130210c44c140cb8196149202ec05d0855149e35383ce8a373a4c2078d5c881310342048d588a3310ac06591ea888b1ac4222450781fa167209bc13f026d12563a082fe87031abc1c043c599860ce200dc3c500350cf619e91ec853b153414e44938926125419b4503960610fc4b744f78fae092414c44f589f2400a278ce831e320b3c7ba44ef832e37521abc35906ae1ab48fa44ed84aa343a274c3051d16304c7b8433d867a47ba26ec6b50d7a1b0404a44d5a21e1f5c1f944bf864a007210ac0e301d5049609282151d520b5c6f243fb81e6012c2e586d7017e12fc15685b50b6617143fb84c101ee15d41fd4097812e17ea07cc0f90afd133e23e83b687231c5c52042198432187c1c844cb8e6e098406783cc898b28dc2888a2c897f1a7c05f44b9881635020d4c1c5097206a225dc4f70a8e0bea256c453173112ae23189fc80af015c18044a98c32189c075449b9e1e39d41678f4a892f0be48bf8300890f257c5f0896087f72c841fd903e890b031424c433f867e3c4a23fc17b054511ce72c882288a308fc02544219926369c12a8d54883f13e40754417a35e46dc14b4403815e02b44a843f38baa0fca1ffc95d087a29c21f9c0d1052d0fb6146804a879315648d743b783b2038c323438380960a8c0628296853f443c14f418f869e063a1adc55320c90d567af8d0304aa39e211bc2370f150d4e1da8476868f0a448f0433f9ec20b3c73c43138b4a0c2e1cd81e084bf097c025429d8ada165214dc6e91ce5099e34285b1032902fe05f84ed1e8909861cd8424803b105400e80f3871a012e20b829a803b03cc19b83350096021c07380e51aa240943158feb008e12bc322814d01fe0074173837d06f220a4347818f17fe113c237401d866a021c0738feb095e05343228337008e18ac007829d01ca131400e9131052e0e0c0acd03f1fb500762448335029a191419b8d51204a00748d387e923fe063c262883881e703cc13383270c76012c043800f053a039c0728d51204a344418983530d3e1a3414a834706fe14dc0e585cf20cd03ce24682670096021c007829d01ca40941a980f306b63e52079c04b204a021c007829d04ce0d4c33483270c76039c0728d511a22173c0798cd902b103ce01c85e7196603cc87a82c082b34094043800f053a443c8d58353091a18ec24f80e701ca354419f898b061616e435b82950eee13441308159151626341db4159801e0562130d1ad13520982185c6d50c3e18ec3de85c50cf2107a133c04b010e003c14e80e5204a0cb4185804b204a0cb43128087008e354407280e7001e0a7413382ff1a2208c465982970cce0d54684438386b63164043800f053a03948128c27218614a441c8ee686b715a45ba43539a120a4433d87bc867f003c84b81af039606042e28d09052a173c666430b808e1b541bc868d1a120e0c14b42678daa41dc2ce838303b20a5c31c834f008108f659b85851669019e83b86a08097019c330804a843f3c6c1668e1e80cf019c224421585aa47ea092c6a51d0d022e21f8b4e80cf022c2f480670536019c251808b0bd60cd409282e720c208542318380824b019c251808b07b204942f585e5066a14cc3e6853305fe0c342bd8814824b17ac2f283350a66090440a40f5816a04941e4833e8117019c151406f887610c4583406780ce01bc251837d066d01be03e80790152039c033848723e5019e033800f053a039c07284a3066a0cdc023831280cf0f64007806f053a443c1d280a900fa01e407380e500ce0f7c25183e1093a0cd419b83f301ea0bfc010810908c6027c133835b184a003c0338a051416393c60a8511132a0d4c4cf406f8916003c1ec806f221e0a72037c49d07be01f403c80a901ca039c251833701ea00841628335001e019c045810908ba01bc1ad8f7f1ede3a1c0498f7881170bfc185830d0fce0a243a0406f866e022c162800f01a6019c08482df08ba118c1ad9071067201bc11e83ed08060492037c21f16e601ba10fcf931f1e3a4c6dd8549033a087a1dfcd43080238721adc3ff15ea393c3688b5086830d0426a83bf06b5105e007829c868f470c185834701fd03d607a80fd05fd0b2e16582d5058e3c82165ce990596399a13ec27d0a4d0ffe57a865f0fb9)) (q (ReplayFast.packedGroup 6 0x3641ed85e9053901ce0428ec1074239c412780731626054478b82c50cd20f0206cc5e91e4603647908f170cd245e206cc3a11ce2381c0428ec11e2e036412785f719f50366019854b07561de43a980b184ca0812046c5e90a9a058431a4085810a3cbc2b7804b052a30dc31a814b0449021678b8d97074239c406a8cfb04aa00a42a2804b051a3bb414a8283186e30e461a808504ee0724392872d0e4e1ce437d86e304c6144c2c485d7011a3c8c3eb83110e8e171478f8f2d033a43dc05840d58bee3c5a046cbcf0e4a1b840148201009e26cc85583e1234245cc06c80d50d9218bc09e808d0fb642c2046c7a7037e023423a41d58a8a09540ea8bce87c3151412a804f03850f3631d834487830cdc78b40858122023c1e08f248107020c03b8084878318c47764089801202221d0cd97206a3c842058f2881130224883439980ee00721cac0e50c510d7e3d485d50b760d7a1c3c4b504d10dd619b91330669090e299800b002614d20dec1ad02fe0dd205ec6bd0d8a08bc222403f933607ac36584ff0c92227444c84710c5e04f41218a9f08763f7401f8477028630ac5cf84190f6a15042f88791037a03bc01385630dc21e641e08723234211341f580bd0839090e54c849d153a128c252848b1536266c134800f12ca090c54b436984ee3bd210fc1cd0302087a178c6d70a9e1a1c2d985e30dca107a168c22b08d6082c178414f89fa053a070c0e1131212944ef40e193be0b4425189e913760da44f286cb03d614243dc87eb01c2279c2c2856b0d52429a070c36913ca128c4f486cb03d614243dd86ff1376003c4a9806d01c243aa168c36905a227920f4c1e90f390da624e89de8487188c12142d1887610f44f3800f12a50a3e2d28c6a84df09bc3678de284df2a043648a8282c305843734237894608da098cba302610936007824587c209bc3c542218b8a043206ecfcd01b90726017821a838700a43fa411585a23062044c0a90ab2169c82380091a1209342e58089085a0292044c5590b4e088481a900f05da0b7482380091a1209341c6800f068217a42e591f7058a02a42f5828f051a070c05280bb07fa1e2426e81c1066a02240a88391022a3fac5db8dbb1a8e07246e341c38386174c0c0824506690936151900f208e002468482dd017607340e090fe80bb2e1402e824c80cf019c17f40059a62001464f42478622091a17acb5f06d209ec17a4375815204820afc39502be0e5c5054371953a2c4457b89f50b5a2c321b6cc6306d90dbe58089f115e22fcc57f4313862616da133c26708dd0db657c85c115bd0d9e0fa836686d7117c1f143678046069a1a3c5830b290ca62ef8a1d0c01057e0af832913fe0d94504432986da0dcc58d42a789b214fa0edc1db068e0dac1a142238b9e4614389421f90160a5a0fcc1cd0b56439a0e9c0e3079905ce7dd832902e505660ac84d4839f0f148d841b9938e29ac5398a611cb217e20c2c27d209e0d0a0b9c2f91f760d320afcab913c20d9c5574155853608a409289d6823b0a543d5407f95f2416c58840778c0603cc072807700fe1ae42fd82a68193478c51040c39efa13b474340c1942a10ec509407b80f6277c1b88ab6813740844c7407b86de0dd4503407788a6026c054807703a60304061811d01ca41b203bced500f6026c0b48453208e181c76a807b208e129404d80a900ee05540b484a70942123c22981f9001e03cc35c815f074202a4025910f019204ec15c8691137210947da415f81e6003c15d859902be0d8c7868347070d057e2cc834906863cf2064c5990d060d241a18f7c8137032404d80e5025b03cc35c40c988a6193404d80c88203147c11140c982be06e204dc023082a114c1f3802300f6073c0e681cb03f2012c14180b3030a0e643ec862b088204b408086990d1e026c06483150a0d04b6096848f02e6110410f846e87cf008c1bf804b030a0a0c059436b95560dac4ee41159b7e35346ec81151b2908f611e83e68207040c2614347868e0d0a261c09d0986193a2fdc069110905ce0b9807f19b105ce0fc8453240a119c0b9459d81e603fa132c283009501be03782648b3729dc2cd8a808a7f167456c418f8a7e17ea04dc09b031d0d2e5ac834a847b182c288823c8c0707e4074c60301d1182e5a685851695114e2298603818a012a229c1f90dbd0b262ab91ae8557183c569421fa306087a0dcc1b90095087e107873f03f2114c3f382aa8313087c73582c91d0d06160c481848c03135c5a945fb8bce135c58645f983c607ea133c73f04ce3f8a278cfdb009504a62da85b30252016a165c2cb09e112fe8c285cf236e191c3a3438987121a8a1fac3f50991085607985dd04290d0625182a3094a0d0419b409581e602521a0c341097e05c419a4341894a17a41f185e501e616d42d986d70a660cd43c482990b8a19d433c834101e905160a28e928bef05c400e415b8a82056a267c5a3099e17722fac561076d164632185908bcf14fc4fa4107852e041c06445df943a28822ecc66323d5016e1c5805a89c319cc09d402b8d5a00aa00dc5d1003512b627084ac8bab08343b045c78a66003c49445c38a66003c44945bd83d626aa2ddc20f0e1500ae35b802a878316ec2de8722842704ec6538fba83570f0406540a18356084c05045af8b3e06740cd8d4086d333bc662434786ea) (ReplayFast.packedGroup 6 0x9e4595420f86d239fa100c021001e10920f3cc9b19d609dc66541d5805200cc65b41d18db2171428541c38aa61962026cd4f03aa07441118deb1c2e32f40e18e41009a353a0e1c1d117a209ca026c545009a07441078e2f038609dc1d28df883a307446a741d583aa38ea0e8ce3b03a237ac0ead035081638b20e8c5e91c82074465e85d7009a38ec06d882b1c5e15e410041d1801e385c0e890cc8387095402780290386086c7fc90ab03aa079c39286c922f643a2111c2a300ee007470b420f8af238ec100c40b1c5a15cc2ab820b01f6169403c85eb09ed07460e883df1c59074601083a90682385a0a5c5e9048901360148e3b1be2094c2b2804d1a9e036c0a54071809a09542a280290e6a1d4c37a87cb00e210fc7eb405d82ee01720e4c0db0bc1048e09184ae831f0a9c07041239fd216ec6c9411186c20b1c0d780e080a70a8c02585cb052d0116022896b085e25a2022c433087a2b4201fc02100ee003c03e807f230a173c22284a30246063c022849d02a6008c0f0848b21421cfc0e484670592089c15e803f0222014a0e4c02100ee11bc29383e2831f01dc19b412382460b7416f807d0946111403b800f066a1bc415983830b4e46bc81f880b0aae122c8508494824701f40c78559206a048c170418f8602119c05f4187801e461401090350792157c1f1403f8b16028401f4045804201fc091849d09161564007807900fa128c03b81530046061c2378267008a1cfc0d88fe300a618cc12e418788ba0a2c2ec4123801e4042088c467040e04ec0c741079f5234ac75281d11f1d03f600780fd1f92166a07ec077001e08044ca40d981b201f400780fd017e155c8db40fd8042407406c848b09461a5c346807d001e1d1c07e820b02ee041c2ab8467206a173c25f84cd062a0d7c17e837e820f036403e80be81fb036403e80bf001e0b241c140d98d2e01dc00784a3066a0e2c06c8557075e119c22c85b7236e46bc2a385dd0096010408340d9894601dc03e83350716122c34b868d004248140258337018a0474023837905ce0a5c3e4846f0b4e40fc13890a108a9014e180805281630d0c2ae803e813f15dc79f409d81e6158203ec07d00ff003c11b407d80420dac22f800f0b9e13ac27280770d3e01f44c584a3006e02a426f84d10042122c2319057011e14842ac8d5b02760dc401f807f07860db203fc3710d3e134486584c120860a6c1a1843b00fd023e007831280fb00dc251822b08d601dc0208289066d010603b8311066900de010800f006e01042d3878b06d5010600785cf0d3e02a402082ef0705010601b802106d500de01b804108c60f5c34f803709ca0084251848b00ee003c029d00f19a604ec528899314aa295c1c38a4a80831a7c0078047008212aa01bc69f001e00bc02380370512122c251846304460c3417f80418ab246bc1c14037801e45dc1c1402f80ee1122010c077003a0f7c010802f07b23d32017c021005e0f646ce402f8042102c1ec8f408043061c0108ec71ad6102c0e44021876a10540c3824d005e3684142802101ee367c68f87870dd602c2010c021082a00bc1268187050a35546c4800f006e0104167869d1b510106017824d082a061c14283df0b4100de6bc8d891b320cec13a8036805f008401780411e26003c03c840b1e1d010678984011e2100be1da800f005e03dc020402f80a600ba03cc5a501b1014e0c3800f0d3e02fc2ab91b7070500be1da8415049a014c7798e551dea3bbc13d802e80a70ed420a824d00a6157479b8f3d1ce600be047802e80a710540c3824d0676014c6bb83df08162132029c2790042061c007803784720d64515402187b2039c072807900fa003c010803700830b241564037841e303c04f81108043093403b8187082a083c07380e500f201f402982851aaa36745c88d6b01fa00841ef80bf055a366c04e869b1b5200dc37087531ffa08ec23883030081014e1268187054a105402980e5001e102c09188070aae105c0254123849a061c152841500a6048c205824f07be3b1473a802f805e09441984123849a048a127c24d011e048e1ef8146811f1054091840b030e0724128808e83930f7c762408f8816023c20a824f0f0e1cbc13185810392048e1ef812284c7003c51c424f801e0ee42188a38811f0f7c7a040539cf23b1c6bb8f4d1b423d7c7798545005e014c0478277043614343928727050e1b843a986e31ffa08ec183918b15de1ca421342398d6e0e0a01fc269153a00fc54d4187847201e403e83df01ce3fdc8af80e5017e082c2e2831901fe061c123d191055908e603c824b040b003c8c2420194ce299453181eb072d025e3558096837f1ad43578177048d0586357830d0711050628c833881ab009c16c80d384aa1cca042cbb1231646848b9843922c501ce1d08e71010a3b0479480731e5e151412880d301aa33ec014804d1b2e036c57186c30dde175c3a991091a3903662ab85b681a703540398f2f1e52036479180851d82014c0698565074239c4128854519f600a403886c3199e1bbc37b85db0ea61f4c7df8bb102821cea06cc0d91e4201dc23383d5074239c4703803301a6021476080731e5e15941288cfb009a052e03886ef0ea6099411c407380e60364790407388ce01ca06ccf290816365a039c0d9029633ec0398f2102a30f4c2b685508297)))) (q (q (q (ReplayFast.packedGroup 6 0x386c6f785eb0d16057205dc0bb009a0744106802503960b242d885d7051a072205dce1f081a02ea0e8c22107ba17a48478e0880f701ec54c8af106e627c20d9c031201d061e1429049084104564268d7708160a12051c0350145039e073819b033236d2073c4ef1f09026e0ac804a811b14441bb4081a21e012a035c1e3232501560cd81971bad010601080808063010401882e505ba0bb41759047082a015481a800701ce0d0404d806b030e0454046827901c2229c13c8aad0676102c67a411599ce33c41d88ce0813740d417582ed05ba0b940188041082a0154823800701ce418c0c8834101e60a8c2f285c50e22014c0e6809b1a16343c2058c9481cf03cc007804706ce0e0c38880e70512418a073c18701ce171408a41879a2e342c1d88cf2822b339c647840f19d9039e0708279011b325c64883b1194501ae67b8d191a5e343c675833b0f5e40cc08a404392ba10cc535404180820b94175873c808340d40208341001e08248c2804701e602340078559009608242e7808f0916061a020d0350ab20b9402a8041208e001c02191b701e60e0c388828903a9010e151804185ca015481a82dd05da0b1400785e9209e0e444c78dab1b6e362c0e88db480630104195801d0c920bb4175804d05ba0b140218cab191217cc81a8cb100623fea021c04105da0bac02682dd008634fc2f990350c9201341628e951a89010e17582e500820154195832701ce01ac8238007008606cc1a08a87080a386413c8df48367003c0238383230a092a073c041064e0b9482380550096135400491aa80d70bac17682dd008240d40268649058a38a46178e008083411c021804106820bac20a82e506ce06cc1f1804705ba01dc007805505da0b141c1804b01d20cd424281dd0606012c2ac80e7001e013410485cf011e061c23c815f08e238841578dfc80830b9420a82eb00820d9c1758415208e010c0358c891962102c65b406b85d606cc823804300d63534715840b1c7101ae17582e5208e010c02a82dd000e010411088a7035e03cc03582311c0637dc13c8c1680d734fc69e833b12e62974594806d04a616144d38d3b164e0c9403587110b8908c617582e5208e010c02a82dd0082088445380db12ce25cc1b289748443350c106ce190816387a020c2eb05ba0b940d984150ab2411c021805505da01020e4cd431c4a387c0e48dee808303cc106904f0442003c023828900820e0a110c391131e350a106c04d058a07541c88d45191234fc0e88d4c83ab003c2db85a501e907462f985430355072e1df8e1e8373011c1c141b38bd219a42a98599237641948bc83410363006c1c141ab8c2642043f0402783aa37940138cca833b008435f40458556003c022407d8d3601f20a7c63f0c11005600a814e829b14ac0a641618d7a0582015c6bb0055006e007801a82e70e6c265415d841613da0a7c00703550536291825a81fb102428d40e7801e006c82740c9887e10cc5a240bb8d3a1a6c711409788060384055895a8113032421d842f143501c66d78db51ada32546ab80711a3901560449046806f01dc196401b812e012c148801b00aa00dc8158077003a02ec0118374817701dc4c5903f03c201d40af80fc806f40ac2d3878b00aa006c01b8d4b014f08f47af4037806e08e42d3803f101a036201bc05500960a3411c80770176364c18d831d039640ac2578037014d02ee02a801b00960a441c680970176039c2e7918504421ad411b81b881cf10a40d990ca81770f2400d82390176039c7dd82f914ae295421d834c81cf012c02a85cf230a006c148838d0e8e191c1de839c817701d407e836105f205ca053c0d90701015600d804b051a025c02a83fd0366128c6a5847280ab128c0dc401b80960a34148838d012e08e402a801b207e342400490470176029c345868d01ce19a422389af0de60674070827b080e20b2073c04b051a015400d8d090012411c2d380e68177012c00d8d090012411c02a828d0b4e02ec073c78b19a502ee05d804b012e006c03b898b071a0a44146903f03c2057c6848009208e006400880550472083419a833701ce26bc346869f05ce0b6c3a38785148618fc1648b0a81cf169c3c540bb80960154242401b80aa012c06284990472012c1c68291051a015433d801b014f169c10682250cce334c2ac82b48037006c03f8598803701dc025805500460dd41468291071a025c11c85a7041a334c2ac900f206a33e48998379056e02ec0758ebd01ce171407f803f095e006c05340e78172137429e83e280ab012c148838d00ee169c010902501ce3544684867b029a1a7c34b880d0e8e04341ca8055029e1d5a0a6c0770042012c8128d091aa2105407385f7049a0a3414880c5071a025c11c814d02ba08c41ca80552042020c01e81d1047620140d8858e84770f343a141d18db2074418b8804846301dc01090251a1217dc0c682c9048d0536106866505f20d3c11840ff8b5e167c6d281971c2502e626e842d095d025e2d381f5012e02e4878909706f6118c820409789d6025c062807722ee424c0fa82390b4e08ec346880d01fe053406c84af05221ef204bc0c500ee45dc0fa85a709d608ec406837b01fe342404b848105221d1a11dc1f50b4e44a211cc555235d08de36c84910ed1089e2e7901305de0782111c55700f20c2a10dcd631cc2) (ReplayFast.packedGroup 6 0x179a016c00f090e1b5c34687fd013605dc0c3840d0b0d00ae00785330055009e1d7800f0a66009c24390470096172c146802b82520cd466940279c4e17fc0fc400d9b4636a41678d54800700040068003053e022a006c00308be119c2328001001a0f7c1ee83ad0946008c013919b005640d403b804b018a105c06c86f080570eb41d784cd011201d40128fcf0b0e0664210402788be119c00683df0006000403c91e7004e133404480770fba0094087804700dd009e001800d000201e48f383ad08b2119403a80690d6e128c03b8617066e053c12f400d800600040e4807923cd000e8158001053e12740648977086225f2000c45f07a2155c1d98007001a000c00040058e061bca001c68d0d2e074c23e823b0b9e0852000c00107a2155c1d9800903ae119c8808fb302a211642328003000a009c015854905aa469408987e50e661cbc0db8c8904aa3532015c04d00aa03bc16981170e0e1cac015802d00a20acc25891eb096500b665182551bb100ae16991550f7e09ec6ec402788ca0f440eb846702a2440400084590006001405d80ef004e36dc7c48d170332151412a82e3081a0492013c15107a2075c167811b135e1f5c0c98207091e123419b4005804e001437640279aca103475440059f6600146f48d390a8210340134005822615046b1840d1d4d000e1cf8557076600240eb8fb3000a000c6b08e8b1bce3ac47578c0d01de17c42a087050f323f8422584b108e247ac0c98e9f1ca202441f482028007000c2ad82d305aa0132001cfb300060c143998f868007000c0268fb11bae03bc29640039f66152401580ef0006145c3838dd50e561d6a015cfb301a638fa001cfe701aa039a000c3d10aae0ecc880815108ce11640eb846500023eb47558fab000a38f42a0802b00063e02015c4590002373c1e884671c7a11947d681d71d560b648808557076600140a88fab22721cb4384872b0f8a15040058fa301b634547b18ee51d5638f416c802d0c5a17bc0788f2a8007373c28b800303fe036c7d1400187a2155c1d9800b22020544233845903ae11940468dd31a92357c6e88c9d0a820b6489c82550e5a1cac39387090f8a1b8c6e38da301da00ac6d8819b005a0b8c28a80010b1210fc770402b88b20f442338d4903ae357c6d184651ba60b642ab83b30016001c0ab8d9105b600ac40886970591055e1e8845908ce35240eb8d5f02a237442328dd32202327489c872b0f8a18b2076cdc71a9206440d784cd05c603b46c882db0056058411d8502811b0f442ab83b30012075c233910102a21164232840d080e3e940ab8ea31f4e34a471a8f9b0a8a09540cc82d9227216941fc82e30e5a1cac258914901da1ec43b28f271eb60bec16e827b01190bee16d837e82af11641e88557076600247cd85a507f2055c5cc41f983f2432a013c0271bca044c74342038406239a0fcd149181607e426441c780b6071c19a41a9839a06a2012ce111a820bec0128e150bd212e417f8e0a804b0c1c25c8e0b01b600942ab90350802377c7078255105620fc2d285c31c1a37b43eb85790f120bca183c4b91c16175c17fc40100f2383a17dc2fb19590bf634b868d049e0af418a829504c50bee8808e0b0972384217cc5eb01310bce2ab807901f608ea178c2bb0701047e003801108a2047a0dec1f5037a06ba177c5cb0dae164402d42ed885a08c2175c39713910b9603b82e1866e0cb431d826281bb03743ca408d811a136a154c2db05510b7e2728bb685bb3dfc7bc8e87059f00cc16c8732859b19ec011835c8593038c82e42c788fa09aa15ec177202d0aee34e869b08d206ba15bc3830136012a148c32d04820e0a13cc6870d220a4413c42b58d261a240ec411d8876171a04dc11d066902662f2809b0102026c07b800f0a661694346828507ee0264008824f00a50a1e1d983fa813716d400785330b4a098c216868d012a0a1434f87d7050e0f14211809b2196014a04dc69f0d1a16d400785330b4a098c2168095050a0a1c1e2914901350ace13d82d318350abe669800f003606e60dc900e855b07d407442439a120a6a08cc1f300ee046412141ed83da406a098c77102610aae0fa802101d10186030824e819b00445d180cc805b184c2a085491d5e358c6f4802d1d5901ce3ea82ab009a0b3403942ab859e15c2153ca690a222a0a152d1c118a104562fb841522020452079c0f322f90a4607982f0826303cc09841d381e6074a08ec0f302390a2e07982ba851303cc267428781e617d2142c0f30ff509e607984f484ef03cc28340f981e603e2139c0f3097509ae07983b684cf03cc179422f81e608ba131c0f30e8d08b6079822c84bb03cc40b425b81e62002129c0f304d5094607983ca849f03cc3d9424d81e6199a123c0f30dcd0186079806080bf03cc02f404981e60122071c0f301c509160798536847703cc2c9423981e60e8a11bc0f30bd908c607985c482cb03cc0b2422581e615fa110c0f30a75083607984fa841303cc27c414981e605220ecc0f303b1075614a8b2e807300e4654802120c1074607987ac82bb1fb40ae41cb81e608920e4c425001e2eda018c2ff00620bea05dc1c9017632bc66c8220839302ec65783df044102ee6a180bb1bc206cc70440bb841a155c0e88e250a8a387c06d80bb1be609dc20681cb13661fcc71185a500f2)) (q (ReplayFast.packedGroup 6 0x12c14180b303520a8c02187ff00a5010e268874d218100ce2718bb900662ee422e838e806719e4151845b01a5005e01980170086134409b806912c202ac33c88911e160a8c36b806b0d421ddc315804b05de0cbc6cc406b91221b5c33c85b50b6601d404990a10096179407581cd101a05dc14b406980ee26640ef800f1502299451b8f0b217a02bc0fd876f0ee61db453b87a30eb21c643c7874504fe095c0358175031a067c52f8109021e096452a8a470c56011c1f9822b018e027c03491b108de0f941d480030821031e33c86d5091a13f453e913d14b501ae0078a81217a1dbc3d18077133219e43318443089e01a453e809f027a1ddc02b8d4b08ea1aa486a40698886113c89d8a7c80871b64268909b09a200cc26b849d05462984250899714de25740558069018e010a034c48903c6127c04f86cd14da18bc10b8a2f1cb207b403581e9136e0a0406b87730e66037a019c017139e12744e3401789b204fc0738679002e261c0078951012e10f44e380e10b6a16cc2eb81eb10a217a411d8dcb09461e2426e809f1382272c06e810b2216056c0a14017930e274421d8017138e14a44e389d103d6214409e82eb0042173c034822718ee0f8c3548352802f274421d898703d625444e380970256005c4e489bd0916272c09e85bd0d5200ca073c4d9094a271a06fc7a70e0211d40dd81b501bd03660c48a4c817f0b9c174846e802b004c00a40938a720532043c361030901a6007822280b3134408840578d3a036202ac531051100e61628212806b00d41ec8039009617fc01083df0bee129409c8104807303cc01ac14b006a17ac007808702da0154285803902d204cc2fb84150126045407640558bee01a401a4039806a00e402c85eb00aa1a2c127405580960a0c059803d8482015201cc035001e021c0258293025a024c150816908de0e9c887848f020603d201ac2a3006a04342fb804c806b0a8c00d804b0bee105402b80351aee0fcc1004035854601dc654803d00b23fdc01c85f7082a024c8c2804d209200d423d8263017d015e6a582a300ee024c00d80ff0072354481285f7082a455c02b83cd22ae12bc1a68fe901ce0c0202bc039082a41242958057069903fe151804b0bee0e0c1f984f30402029a076c07707fe03b2078c0251cfe0b647b540e584a606843298262817f04ec1808349028d024e05f80930aaa03c402580f3010e039420b40f380420a8a05fc0bf01e305c425280f0817f003c23280870682118405f409381261294049807701e5024e0ea84610d0e024c11c80fe8127008409c84650682155407a85a52356024c14740ff8d0e0164348824f057a05dc34e869b0aaa03cc0078077017a026c84d812281e701643438691049e05dc34e80a90aaa021c866847f0a6217f40d240f188c2336405f40eda2ae2934180844101cf0d841528c5681b716942da80db07f246ac1fd845f018d036e0048286818f003c06a40c180ee0cd2051c0db001e13fc05184d90181028e06d84d109fe0724051818301e2466c35b84ad018e03b41f8811d01cd03c605184ff0392134406d80c701da0fc40c180f30cf22ee425684830a5e039a076c7370d6e431a073c1f5048a1afa06dc0a309fe0724268852501ab19e42e488e901a60fbc36b81d90a6612a42ba92070855034e36b80990d4103260ae83fc814710f421d84d312f2003c5a4409f813e28ec05189d309b213fc064826f150a028c4e981e501a61f0428240d38eea301453440c9801e258c05189d3147610f426c850f14d1028e0648a85001e258c21e80a28193175c15180c909fe0a9a064c00f150a10d453a819d14f5028e534841304d22d5c51d409f9506127453a404180824812049c6d7009617fc0ae83fa812307248cd8524811b17942f487150475022e11481af05360382044c1af02a9020e168834480f318dc2c6839280eb169417c85b680df14947138bb680db2cac10d827504f63612020c0410105016e8498a7080ab179402d404d80aa117c34f869b00d213ac27284df00da15642db804d0b4a072415f405580d20152036c463095604ec03d836e80d313ac03680690d3e1a6c028845700de12ac34f80a90b6616d4345823b0f12179410c8695082a33e481a8273058e0f8a037c00f201e118c012813b00de065c04f845f1e6101be2d480e080db1a7c34d80511b4e01b403784571b4501be1628da90a8217c40378d5508be10546cd81ab192501be1628da90422024c180846d1b3501b634f869b1b3236a48078d5505aa117c22b857a80d31a7c34d800f08be115c27583911b5236646cd8da30be2118c01282d7014501462f4805100ab01f415140518d2a1a2c104854d0b2e072c2f191b6809b173c8c2869f015246dc2db82310b4a09b40b940358c7608bc1e64033a16a11da016c035006633a2001c45908be000c013802d0392128424f90f3038201340e481f7001e021c021805100aa25e44bf89570d9a05e44b34055886628445a089ad0156135c0368c9e80a32cc42198974809b0fd400487f0805b000c22f84590002172421581cd0cc6000c000802b9c4e17240a040278006117c22c8001004e400471385c9039a198c0a0402788b2117c0e7800108ca1164233845f00060f7c1ee849d09461294013804b0b9601140078487206a00ac01681af01421bc407f813b0c0e) (ReplayFast.packedGroup 6 0x10c299801d0032032c0ae821c803b47ac05a4011802200dc118800f003600dc03b86af0d6a093415b4011802601dc00e8037001e006c1c18011066a0c440258241003e430c184803f015206cc0f082f30091007e007801b002600dc1c1807700220cd40d9803f003e003c00d8037070601dc0088335061e012c06281fd0b3a0074011401f807612bc3f486f0802300dc126800f006e006c0098383003e0c9c3eb803f0366127c102824b0022024433d824305ed007e007801b006e012c01f80a900ee0cdc148822d008a00fc00981b3001e006c01b838300ee0cb41848053010e02ec13e804b0522488c18183370152007412685a3048e155c016908913e20c140cc801e808b003c009801b009600dc03b829124460e0c1968309066e014c01f81b3003a0934233849f0cf201ec022836f1f7a103c165403780ee00741568055036600fc00981a100960a5403b801d006e26bc2b4800f19b61dfc4a340378ad216e402580c500ee007401b40558096031403b801d093100de0078037002629844e38b330932401a01fc05f002601dc00d800f007e155c34b868d1806015a01fc69f002601dc00e80e900be003c00d838305ca0b9c17481fd03ba0d842378055074e00fc913919b0b7e2cc47e48b4280bf0d840098077003a003c2dc804b0ad203a424281dd039200fa02ac02100aa072202bc38304ce0ada02ac0210366012c1cc801b0ad2443c1f984d520120c4413180498096006c35f904f131e443c14e812f008b02841828a2e80870ffc0078d4a807f489c7448d32806316d42d982ec800f00fc03b853303661b5c2da85b30bd2010c01880990d1a1a7c25084f1176e17940228cdb02ee07440bd8007013a0ecc05f4045812e005c6e440318dae17a40218325036605ac02585e504ba05ec018910f02b219ec071403183661b5c2f4804302d600fc19285e504ba05ec0258045052605dc343867b006205bc13b404580ee01142508bb70452336c4e280170ea2273a022c077008a336c04b8e591b5d011603b82de808716cc2da86d700ee14cc02585e5008a010c02486790192443a024c5b30b6a06cc01f80770a66012c02286790d1619ec25081db176e3dec0618136808b0bbc3db832e808700e4142832e807f00fc021816b03e601141be81a6808b17a42f2804b0b6616d403b8533008a04a4046842d065d01161498164808700fc0d984a102d601dc0be81810306464403786d70576179402189b90695010e1be832500620974161403f809617ac2f285b50b66057410f803f03e6012412d82510d1610da01fc0d102c900e62da85b3085a098a01bca67006e127453940379502005c631402f8a4214c42d282608043004c1a0401586aa19647714013805e003c01b807f00420f8c2aa801500361a1c8c285cf083608bc14785b7236e08e4348869d0616018c3c1847d00aa0c6c1e7862b00260b34160403788ca00be007848b002a128c20d807d021a173c010801b00ee010c01192050082054c821803f13160c7c01785590b6e023c2d2815f1e6e009c05a402f9f76125c05840158036003c01780470706006c03f80450556010c01b805f005e00fc018846708ba04d4030810d03e21f0c02382c5015200840d9800f00d2005401c84c700ad01a603f8045008600bc01f803108ce122c01090e080c300dc03f801b00be00bc3e18047001e01dc34a82b680bf01dc2248021008602a4007918501f600dc03f87c3058a155c345810d0cf219ec15581b3003600e402bc18f068e01b400b8585065100e60508107007213a421d8a0a806f003c8c28043015201fc00d80370182011c02b80fb0aae008400783e30fae0e0a02bc04500fa0ac2022c6610d3a1a6c3438691003601dc00780bd056d010e010802300ad010602683808073010c01c8adb09b20102021cac101c2424c56d8c630a22028c25b819d008901066318ac0807312745654033806a0f8a00bc4d1002e00cc025803903ea0314021837b06fa01ac02980410516017c030900f00e615f420784670935018614180b305720ad202fc041009603140fa807700be004400c817f0e96167202fc6bd0d6a1abc020800f00be093c0d8405f86fa001c7e8837b009603140fa8041051600cc02f861f00e615f48f584671ead017e1be80071fa20dec02580c503ea0a2c03b800f2126017c6a58599047a1d5c1b181a30419017e35e86b50d5e0dec06281f50042122c098829700460182020c0772126010431d8645055612ba020c37d009603140fa8077050602cc08f8069001214d4020805e80d304845c5832105fa0c7a029c077003a0ab2021c017009600e403b800f09a206f405e804300a608fc0d8405388260cb2021c4d10072005c0de82f1023e07d401981af23fe410428e806b0576138201cc0170096134401982a30dae172c021806905e206bc8ff8fc303b2029428e80f90cea01ac029832d057600e2029c053064501ae00b909314a62952034c01700960a8c2e586d706f60df403482bb00d61ff411b406b80960a8c1be837b2126403c3fe8159090e0cfc1a64069802e0df4021804b0546172c17040538b960a0c059831f0482071a021c01709a20eec268801703e6049c1c2811900960a8c2e586d721260894021900f094a0ffc06c4043802e134402582a3024e430402184a720aa1ff4197404389a2))) (q (q (ReplayFast.packedGroup 5 0x542e483fb00ca1fb40e84015800200141fd85b50f061fb411d4011893e0722006c0050a9a0052001c4650005002e1f1895c8007117c001800d2202119c00085571a56326c2038d2300220f7403a80f7002e40d40054011801a44042ab83b308b2159a006d035001a00140018e78801b44042ab80050422004400683dd000617a400a400d88ce00140088025001a084488080010aae334c2108f5101e23dac027854908b23d94077851702360fb403a820f02c63d62008c01708be000c0028f5c801b0014006800308be3d72006c4670002001422c80110a8a09540148211004a184416c82cf001a1c9439687271e9e0f9437086f50dc602140f740119b5210347b0400d804a003416784071ea9001e32e85e9046609e2002c0110546001402580071fb61b7404c801c800f00642fb80070bca012c0088533038e008400f80190bee001c2f2801d002214cc03c828506690086002801d00321b742fb8007003e008412d83c7004e0882010c48d0552124a00fc019000a1b742fb80070bca00743468038803b17a40029093003a001436e85e5003200d4003803907da06cc00f829b05ea01b4010868b0141008600b82550006102200fc011000a1b7400e85e5003200d4003803907da0384543868b20c6417c1ab8391131e325200ec00509ce006401a81b300220e442238e5904ca01c200cc49d000b001400e400b81860a6c02c4005805a001400f85e5003217ac0d982350bee336c1f6803900160084233868d0115002e00285eb0032179401681b3046a17dc66d803907da00c400f80110a6600dc25786610096336c2f5803b0aae119c1d980fb0d1a0224005824100cd00ee17b80fd03ce051412a840f1b9500e60ec824d013606fa01bc005009600b40d982350bee336c00c80110a66123401e8334806300b400f81b3046a00147528fa904aa00d4695402d803e06cc2eb8235000a00b401a8017058a34ac7528fa90eb6151439386e30062000408340319f52462c7cc402d803200c4002801f036600b411d80370cc200e401d8125035e08a44df4039806e00442f28533007100ee262834d05360cf41a88605194900de00c833680630064224402d8cae2fbc257401f88c6007a013c0cd0095007e00c85eb036608d400885330b6616d434f868b0bca08ec0188299012a0ccc12e826b006a0dac05c4019894a0062002c005004e008200ec0110545001600885250bd2001200cc011219a001a002c0110a4a07242e485b50b66000c02181b30a66433400380b90462029413180d50032002413891eb00de3f6c06791e5000a07340e281ad02ce063a00cc5250392172436b85b50b66) (ReplayFast.packedGroup 4 0x7c8cd400d8032003200ac015006a0aba00ac035002e006481a8013004600544c780031b32102c7984017802600d48158077095e005c3eb824908fa098c08d898f23b201ea00bc0170ad2466a00bd02b002d007e2e685d10f25007625186fc803300648078559008e01d40f04019800a01340868013002f072400140158036410a001c0050005003600686211f8900360208344801700d41564003802600d40068015145e002c0018ebc802b006c00780070b3203942a6805100110036006801b001e06e4001c00f0006005400981c28007012c01a800f06b6004c2428002802b012c14a80150d5e1ad40c58266802b0a5404184bd0201003600d8c508017004c007800d06a900260028381088a02a436a81490cd615bc1c1400180020a8a001c0a7000317a40048001000600ca004c00b00121a0400586dd000a000400a800f0722002407b8099032a263c6cc4009802e0ce40018009001e0b7c05a4017800200aa00ac4e70017002400081c90b92003c0378141000a1b5c06d8001221e003c299802f0b9216d433c829900b9002600480010101002601a80030bd2001400583550ab23f3c0048104801700041f1800f001629ac05b8a2f001e14cc0028017015a298410c809f0d9a435c280805b1cb100060078533000a16d436b85b30002)) (q (ReplayFast.packedGroup 1 0x14001804d000e003c009801b01ca153400485988007003c005902b0006004c6a5400b801600d400a8011001a334a008c20b00260054001801d0022) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26078 : (runProg 6 (evenMask 217) (s26078,get4 s26078 0) p26078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h28 h36 h38 h70 h84 h86 h88 h96 h104 h106 h108 h118 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26078 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3911 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5134,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1928 38),Z6252,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2953 113),Z7099,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4206 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z5307 u84 84),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u108 Z2225 108),(R Z6644 u104 104),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3164 127),(R Z7237 u28 28),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4482,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1340,(R Z5547 u36 36),Z1340,Z1340⟩,⟨(R Z2475 u44 44),(R Z6821 u28 28),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3397,Z7441,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z647 79),Z4879,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6034 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2658,(R Z6940 u70 70),Z2658,Z2658⟩,⟨Z3641,Z7719,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4018,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z5187,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z2015,Z6306,Z2015,Z2015⟩,⟨(R u126 Z3004 126),Z7122,(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4263 u86 86),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5338 u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6728 u70 70),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u126 Z3226 126),Z7269,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4560 u36 36),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1392,(R Z5661 u96 96),Z1392,Z1392⟩,⟨(R u113 Z2526 113),Z6855,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,Z7596,Z3465,Z3465⟩⟩,⟨⟨Z695,(R (R Z4942 u36 36) u86 86),Z695,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6072 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R (R Z6975 u28 28) u70 70) u104 104),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3716,Z7816,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4090,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z961,(R Z5210 u84 84),Z961,Z961⟩,⟨Z2050,(R Z6456 u28 28),Z2050,Z2050⟩,⟨(R u127 Z3061 127),Z7171,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4322,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1286,(R (R Z5370 u86 86) u96 96),Z1286,Z1286⟩,⟨Z2330,Z6751,Z2330,Z2330⟩,⟨(R u127 Z3259 127),Z7331,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4680,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1470,(R Z5763 u36 36),Z1470,Z1470⟩,⟨(R u49 Z2543 49),(R (R Z6889 u28 28) u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3525,(R Z7643 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z742 79),(R Z5060 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1798,Z6130,Z1798,Z1798⟩,⟨(R u63 Z2815 63),(R (R Z7009 u70 70) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4146 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1039,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1039,Z1039⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6548,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u108 Z3113 108),Z7199,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z378 u24 24),Z4404,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1318,(R Z5421 u36 36),Z1318,Z1318⟩,⟨(R u106 Z2381 106),Z6780,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3318,Z7374,Z3318,Z3318⟩⟩,⟨⟨Z599,(R Z4780 u84 84),Z599,Z599⟩,⟨Z1500,Z5960,Z1500,Z1500⟩,⟨(R u49 Z2596 49),(R Z6913 u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3591,(R (R Z7672 u28 28) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z760 15),(R Z5080 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 Z1864 108),Z6194,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2884 u24 24),Z7042,(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3954,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5140 u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1935 38),Z6264,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2961,(R Z7107 u28 28),Z2961,Z2961⟩⟩,⟨⟨(R Z193 u84 84),(R Z4222 u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1153 u24 24),(R Z5314 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6713 u70 70),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u126 Z3210 126),Z7242,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z459,Z4498,Z459,Z459⟩,⟨Z1369,Z5563,Z1369,Z1369⟩,⟨(R Z2479 u44 44),(R Z6828 u28 28),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3418,Z7483,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z658 79),(R Z4905 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6042 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2670 u36 36),(R (R Z6959 u28 28) u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3671,Z7731,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4034,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z915 u86 86),(R (R Z5195 u84 84) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z2027 u104 104),(R Z6322 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u126 Z3009 126),Z7129,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨Z261,(R (R Z4274 u36 36) u86 86),Z261,Z261⟩,⟨Z1241,(R Z5348 u86 86),Z1241,Z1241⟩,⟨(R u108 Z2285 108),Z6733,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 Z3241 63),(R Z7277 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z499,(R Z4578 u36 36),Z499,Z499⟩,⟨Z1430,(R Z5670 u36 36),Z1430,Z1430⟩,⟨(R u113 Z2530 113),(R Z6863 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3491,(R Z7617 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z5002 u36 36) u96 96),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1712,(R Z6086 u70 70),Z1712,Z1712⟩,⟨(R u113 Z2738 113),(R (R Z6981 u28 28) u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3724,(R Z7827 u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4104,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z966 u84 84),(R Z5223 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2105 u42 42),(R Z6490 u28 28),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3071,Z7177,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z340 79),(R Z4332 u36 36),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1294,(R (R Z5378 u36 36) u86 86),Z1294,Z1294⟩,⟨Z2343,Z6756,Z2343,Z2343⟩,⟨(R u63 Z3269 63),(R Z7339 u28 28),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4710,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1480,(R Z5780 u36 36),Z1480,Z1480⟩,⟨(R u49 Z2550 49),(R Z6895 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3536,(R Z7649 u28 28),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z746 79),(R Z5065 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1813,(R Z6142 u104 104),Z1813,Z1813⟩,⟨(R u127 Z2840 127),(R (R Z7018 u70 70) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3774⟩⟩,⟨⟨⟨Z149,Z4160,Z149,Z149⟩,⟨Z1064,(R (R Z5266 u84 84) u96 96),Z1064,Z1064⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6568,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u108 Z3117 108),Z7218,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4416,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1327,Z5524,Z1327,Z1327⟩,⟨(R u126 Z2390 126),Z6785,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3327,Z7394,Z3327,Z3327⟩⟩,⟨⟨(R u108 Z606 108),(R Z4791 u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1505,(R Z5984 u28 28),Z1505,Z1505⟩,⟨(R u113 Z2621 113),(R Z6919 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3613,(R Z7684 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z764 15),(R Z5086 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1879 38),(R Z6206 u104 104),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u118 (R u88 Z2898 88) 118),Z7050,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3982 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z864,(R Z5149 u36 36),Z864,Z864⟩,⟨(R (R u38 Z1947 38) u54 54),Z6272,(R (R u38 Z1947 38) u54 54),(R (R u38 Z1947 38) u54 54)⟩,⟨(R Z2989 u42 42),(R (R Z7111 u28 28) u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4238 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1159 88),(R Z5323 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 Z2273 108),(R Z6718 u70 70),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u126 (R u118 Z3214 118) 126),Z7249,(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩,⟨⟨Z473,(R Z4522 u96 96),Z473,Z473⟩,⟨Z1376,Z5581,Z1376,Z1376⟩,⟨(R u49 Z2511 49),Z6833,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3436,(R Z7570 u28 28),Z3436,Z3436⟩⟩,⟨⟨Z671,(R (R Z4921 u84 84) u86 86),Z671,Z671⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R Z6054 u28 28) u70 70),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨Z2694,(R Z6965 u70 70),Z2694,Z2694⟩,⟨Z3680,(R Z7751 u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4054 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z924,(R (R Z5200 u84 84) u86 86),Z924,Z924⟩,⟨(R u38 Z2033 38),(R Z6422 u104 104),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u63 Z3025 63),(R Z7145 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z268,(R Z4294 u86 86),Z268,Z268⟩,⟨Z1260,(R Z5359 u86 86),Z1260,Z1260⟩,⟨Z2295,Z6738,Z2295,Z2295⟩,⟨(R u127 Z3250 127),Z7289,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4628,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1443 u96 96),(R (R Z5709 u36 36) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2534 113),Z6870,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3498,(R Z7633 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z723 u70 70),(R Z5018 u36 36),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u106 Z1758 106),(R Z6098 u70 70),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2745 113),(R Z6986 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3747,Z7850,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4122 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z974,(R Z5229 u84 84),Z974,Z974⟩,⟨(R u106 Z2115 106),Z6500,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3101,Z7184,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z346 79),Z4352,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1298,(R Z5393 u86 86),Z1298,Z1298⟩,⟨Z2348,Z6764,Z2348,Z2348⟩,⟨(R u63 Z3273 63),Z7347,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z565,(R Z4751 u84 84),Z565,Z565⟩,⟨Z1491,Z5835,Z1491,Z1491⟩,⟨(R u113 Z2570 113),(R Z6901 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3553,(R Z7657 u28 28),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z750 79),(R Z5070 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u108 Z1846 108),Z6166,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u127 Z2849 127),(R Z7024 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3799⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4174,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1074 u86 86),(R (R Z5273 u36 36) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2189,Z6600,Z2189,Z2189⟩,⟨(R u63 Z3138 63),Z7226,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4448,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1331,(R (R Z5532 u36 36) u96 96),Z1331,Z1331⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6792,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3352,(R Z7424 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u108 Z611 108),Z4824,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1512,Z6000,Z1512,Z1512⟩,⟨(R u113 Z2632 113),(R Z6924 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3617,Z7693,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z768 15),(R Z5105 u36 36),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1912,Z6232,Z1912,Z1912⟩,⟨(R u49 Z2920 49),Z7067,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4002,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z885,Z5168,Z885,Z885⟩,⟨Z1984,Z6284,Z1984,Z1984⟩,⟨(R u126 (R u106 Z2997 106) 126),Z7118,(R u126 (R u106 Z2997 106) 126),(R u126 (R u106 Z2997 106) 126)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4257 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1218 88),(R (R Z5330 u36 36) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 Z2277 108),(R Z6723 u70 70),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u126 Z3219 126),Z7256,(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨Z486,(R Z4538 u96 96),Z486,Z486⟩,⟨Z1387,(R (R Z5653 u36 36) u96 96),Z1387,Z1387⟩,⟨(R u49 Z2517 49),(R Z6841 u104 104),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3456,Z7578,Z3456,Z3456⟩⟩,⟨⟨Z689,(R Z4933 u84 84),Z689,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6060 u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2698 u84 84),(R (R Z6971 u28 28) u70 70),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3697,(R Z7778 u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4068,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z940,(R (R Z5205 u84 84) u86 86),Z940,Z940⟩,⟨Z2040,Z6447,Z2040,Z2040⟩,⟨(R u127 Z3050 127),(R Z7155 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4306 u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1273,(R (R Z5365 u86 86) u96 96),Z1273,Z1273⟩,⟨Z2313,Z6744,Z2313,Z2313⟩,⟨(R u127 Z3255 127),Z7297,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z512,Z4636,Z512,Z512⟩,⟨Z1447,(R Z5728 u96 96),Z1447,Z1447⟩,⟨(R u113 Z2538 113),(R Z6884 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3517,(R Z7637 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z731 15),Z5052,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1788 u36 36),Z6108,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2806,(R Z6993 u70 70),Z2806,Z2806⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4136,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1025,(R (R Z5237 u36 36) u84 84),Z1025,Z1025⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6538,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u108 Z3109 108),Z7192,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z364,(R Z4378 u96 96),Z364,Z364⟩,⟨Z1308,(R Z5408 u86 86),Z1308,Z1308⟩,⟨(R u38 Z2363 38),Z6771,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7354,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4760,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1495,Z5890,Z1495,Z1495⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6907 u70 70),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3575,(R Z7664 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z755 79),(R Z5075 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u108 Z1853 108),Z6176,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2865,(R Z7035 u70 70),Z2865,Z2865⟩,Z3830⟩⟩,⟨⟨⟨Z174,(R (R Z4190 u84 84) u86 86),Z174,Z174⟩,⟨Z1084,(R Z5289 u84 84),Z1084,Z1084⟩,⟨(R u108 Z2217 108),Z6628,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 (R u126 Z3153 126) 127),(R (R Z7231 u28 28) u104 104),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4470 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1336,(R Z5539 u96 96),Z1336,Z1336⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6814,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3375,Z7436,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z622 15),(R Z4863 u36 36),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u126 Z1533 126),Z6027,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u113 Z2636 113),(R (R Z6934 u28 28) u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3632,(R Z7712 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z789 79),Z5115,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1922 u102 102),Z6244,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2940 113),Z7081,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3915,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5135,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1929 38),Z6254,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2955 113),(R Z7100 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4210 u84 84) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1129,(R Z5308 u84 84),Z1129,Z1129⟩,⟨Z2230,(R Z6650 u104 104),Z2230,Z2230⟩,⟨(R u127 Z3165 127),Z7238,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4490,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1341,(R Z5548 u36 36),Z1341,Z1341⟩,⟨(R Z2476 u44 44),(R (R Z6822 u28 28) u104 104),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3399,Z7443,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z648 79),Z4880,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6036 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2662,(R Z6942 u70 70),Z2662,Z2662⟩,⟨Z3642,Z7720,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z4020,Z35,Z35⟩,⟨(R (R Z912 u84 84) u86 86),Z5188,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z2016,Z6307,Z2016,Z2016⟩,⟨(R u106 Z3005 106),Z7124,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z250,(R Z4266 u86 86),Z250,Z250⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5340 u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6730 u70 70),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u63 Z3232 63),(R Z7272 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z496,(R Z4568 u36 36),Z496,Z496⟩,⟨Z1393,(R Z5664 u36 36),Z1393,Z1393⟩,⟨(R u113 Z2527 113),(R Z6856 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3467,Z7604,Z3467,Z3467⟩⟩,⟨⟨Z703,(R Z4944 u86 86),Z703,Z703⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6074 u70 70) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z6976 u28 28) u70 70),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3719,(R Z7819 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4092,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z962,(R (R Z5211 u84 84) u96 96),Z962,Z962⟩,⟨Z2083,(R Z6460 u28 28),Z2083,Z2083⟩,⟨(R u127 Z3062 127),Z7173,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4326 u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1287,(R (R Z5371 u86 86) u96 96),Z1287,Z1287⟩,⟨Z2339,(R Z6752 u28 28),Z2339,Z2339⟩,⟨(R u127 Z3260 127),(R Z7332 u28 28),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4684,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1471,(R Z5764 u36 36),Z1471,Z1471⟩,⟨(R u49 Z2544 49),(R Z6890 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3527,(R Z7644 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z743 79),(R Z5061 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1799,Z6132,Z1799,Z1799⟩,⟨(R u63 Z2826 63),(R Z7012 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4148 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1046,(R (R Z5260 u84 84) u96 96),Z1046,Z1046⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6556,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u108 Z3114 108),(R Z7215 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z379 u24 24),Z4406,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1323,Z5429,Z1323,Z1323⟩,⟨(R u126 Z2384 126),(R Z6781 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3320,(R Z7380 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u108 Z600 108),(R Z4782 u84 84),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1501,Z5964,Z1501,Z1501⟩,⟨(R u49 Z2597 49),(R Z6914 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3595,(R Z7674 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z761 15),(R Z5082 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1867 u104 104),Z6196,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u118 Z2886 118),Z7044,(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3976,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5144 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1937 38),(R Z6266 u104 104),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2965,(R Z7108 u28 28),Z2965,Z2965⟩⟩,⟨⟨Z194,(R Z4230 u84 84),Z194,Z194⟩,⟨(R Z1154 u24 24),(R Z5315 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z6714 u70 70),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u126 (R u118 Z3211 118) 126),Z7244,(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩,⟨⟨Z460,Z4502,Z460,Z460⟩,⟨Z1370,Z5564,Z1370,Z1370⟩,⟨(R Z2504 u104 104),Z6829,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3420,Z7487,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z659 79),(R Z4910 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6044 u70 70),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2671 u36 36),(R Z6960 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3672,(R Z7741 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4036,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R (R Z5196 u84 84) u86 86),Z917,Z917⟩,⟨(R Z2028 u104 104),Z6348,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u126 (R u106 Z3010 106) 126),Z7134,(R u126 (R u106 Z3010 106) 126),(R u126 (R u106 Z3010 106) 126)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4276 u36 36) u86 86),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1242,(R (R Z5352 u86 86) u96 96),Z1242,Z1242⟩,⟨(R u108 Z2287 108),Z6735,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3247 63),Z7279,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4580 u36 36),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1436,Z5683,Z1436,Z1436⟩,⟨(R u113 Z2531 113),(R Z6865 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3493,Z7619,Z3493,Z3493⟩⟩,⟨⟨Z720,(R Z5008 u96 96),Z720,Z720⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6088 u70 70),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2739 113),(R Z6982 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3733,Z7837,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4108,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z967 u84 84),(R (R Z5224 u84 84) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2107 u42 42),(R Z6492 u28 28),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z3094 u28 28) u44 44),Z7179,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z341 79),Z4338,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1295,(R (R Z5379 u36 36) u86 86),Z1295,Z1295⟩,⟨Z2344,(R Z6757 u104 104),Z2344,Z2344⟩,⟨(R u63 Z3270 63),(R Z7340 u28 28),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4712,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1481,(R Z5783 u36 36),Z1481,Z1481⟩,⟨(R u49 Z2551 49),(R Z6897 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3538,(R Z7651 u28 28),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z747 79),(R Z5067 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1814,(R Z6144 u104 104),Z1814,Z1814⟩,⟨(R u127 Z2841 127),(R (R Z7019 u70 70) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3793⟩⟩,⟨⟨⟨Z155,Z4168,Z155,Z155⟩,⟨(R Z1070 u86 86),(R (R Z5269 u36 36) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2179 106),Z6572,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3119,(R Z7220 u104 104),Z3119,Z3119⟩⟩,⟨⟨Z406,Z4422,Z406,Z406⟩,⟨Z1328,Z5527,Z1328,Z1328⟩,⟨(R u126 (R u106 Z2393 106) 126),(R Z6786 u104 104),(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3328,Z7419,Z3328,Z3328⟩⟩,⟨⟨(R u108 Z607 108),(R Z4795 u86 86),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1506,Z5990,Z1506,Z1506⟩,⟨(R u113 Z2622 113),(R (R Z6920 u28 28) u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3614,(R Z7686 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z765 15),Z5098,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1885,(R Z6208 u104 104),Z1885,Z1885⟩,⟨(R u118 (R u88 Z2900 88) 118),Z7052,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3986 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,(R Z5153 u36 36),Z875,Z875⟩,⟨(R (R u38 Z1948 38) u54 54),Z6278,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R (R Z2990 u42 42) u62 62),(R Z7114 u28 28),(R (R Z2990 u42 42) u62 62),(R (R Z2990 u42 42) u62 62)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4242 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1161 88),(R Z5327 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 Z2274 108),(R (R Z6719 u28 28) u70 70),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u126 Z3216 126),(R Z7250 u104 104),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4524 u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1377,Z5582,Z1377,Z1377⟩,⟨(R u49 Z2514 49),Z6835,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3437,(R (R Z7571 u28 28) u104 104),Z3437,Z3437⟩⟩,⟨⟨Z676,(R Z4923 u84 84),Z676,Z676⟩,⟨(R Z1630 u24 24),(R (R Z6056 u28 28) u70 70),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2695 u84 84),(R Z6967 u70 70),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3682,(R Z7753 u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4058 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z925,(R (R Z5202 u84 84) u86 86),Z925,Z925⟩,⟨(R u38 Z2034 38),Z6428,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z3037 63),Z7151,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z300,(R Z4298 u86 86),Z300,Z300⟩,⟨Z1262,(R Z5360 u86 86),Z1262,Z1262⟩,⟨Z2300,Z6739,Z2300,Z2300⟩,⟨(R u127 Z3252 127),Z7291,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4630,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1444 u84 84),(R (R Z5713 u36 36) u96 96),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2535 113),Z6878,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3500,(R Z7634 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z726 15),Z5032,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1761 u102 102),(R Z6100 u70 70),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u126 (R u118 Z2781 118) 126),(R Z6988 u70 70),(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4126 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z980,(R Z5230 u84 84),Z980,Z980⟩,⟨(R u106 Z2116 106),Z6504,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u108 Z3105 108),Z7187,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z353,Z4354,Z353,Z353⟩,⟨Z1305,(R Z5394 u86 86),Z1305,Z1305⟩,⟨(R u38 Z2350 38),(R Z6767 u28 28),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3274 63),Z7349,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z567,(R Z4752 u86 86),Z567,Z567⟩,⟨Z1492,Z5863,Z1492,Z1492⟩,⟨(R u113 Z2571 113),(R Z6902 u70 70),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3557,(R (R Z7660 u28 28) u104 104),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z751 79),(R Z5071 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1847,Z6168,Z1847,Z1847⟩,⟨(R u127 Z2850 127),(R Z7026 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3800⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4176,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1075,(R (R Z5274 u36 36) u84 84),Z1075,Z1075⟩,⟨(R Z2211 u44 44),(R Z6604 u104 104),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3140 63),(R Z7227 u28 28),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4452,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1332,(R Z5534 u96 96),Z1332,Z1332⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6807,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3355,(R (R Z7427 u28 28) u104 104),Z3355,Z3355⟩⟩,⟨⟨Z612,(R Z4839 u36 36),Z612,Z612⟩,⟨Z1514,Z6018,Z1514,Z1514⟩,⟨(R u113 Z2633 113),(R (R Z6925 u70 70) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3618,Z7694,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z785 79),Z5110,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1918 u102 102),Z6234,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2921 49),Z7071,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4008 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z887,Z5169,Z887,Z887⟩,⟨Z1996,Z6290,Z1996,Z1996⟩,⟨(R u126 Z2998 126),Z7119,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4258 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5334 u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u108 Z2278 108),(R (R Z6724 u70 70) u104 104),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u126 (R u118 Z3220 118) 126),Z7264,(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩,⟨⟨Z488,(R Z4540 u96 96),Z488,Z488⟩,⟨Z1388,(R Z5655 u96 96),Z1388,Z1388⟩,⟨(R u49 Z2518 49),Z6845,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3460,(R Z7581 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z690,(R Z4938 u86 86),Z690,Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6062 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2699 u84 84),(R (R Z6972 u28 28) u70 70),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3703,(R Z7797 u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4072,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z941,(R (R Z5206 u84 84) u86 86),Z941,Z941⟩,⟨(R u38 Z2044 38),Z6448,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z3051 127),(R Z7157 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4308 u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1282,(R (R Z5367 u86 86) u96 96),Z1282,Z1282⟩,⟨Z2314,Z6745,Z2314,Z2314⟩,⟨(R u127 Z3256 127),Z7303,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4642,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1452,(R Z5729 u96 96),Z1452,Z1452⟩,⟨(R u113 Z2539 113),(R Z6885 u70 70),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3519,(R Z7639 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5057 u84 84) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1789 u36 36),Z6118,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2808 63),(R (R Z6994 u70 70) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4140,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1026,(R Z5243 u84 84),Z1026,Z1026⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6540,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3110,Z7194,Z3110,Z3110⟩⟩,⟨⟨Z366,(R Z4384 u36 36),Z366,Z366⟩,⟨Z1315,(R Z5412 u86 86),Z1315,Z1315⟩,⟨(R (R Z2371 u42 42) u62 62),(R Z6772 u104 104),(R (R Z2371 u42 42) u62 62),(R (R Z2371 u42 42) u62 62)⟩,⟨(R u127 Z3295 127),(R Z7355 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z4768 u84 84) u86 86),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1496,Z5918,Z1496,Z1496⟩,⟨(R u113 Z2576 113),(R Z6909 u70 70),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3578,(R (R Z7667 u28 28) u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z757 79),(R Z5076 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1854,Z6184,Z1854,Z1854⟩,⟨Z2876,Z7037,Z2876,Z2876⟩,Z3831⟩⟩,⟨⟨⟨Z178,(R (R Z4191 u84 84) u86 86),Z178,Z178⟩,⟨Z1093,(R Z5290 u84 84),Z1093,Z1093⟩,⟨(R u108 Z2218 108),(R Z6632 u104 104),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z7232 u28 28),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4472 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1337,(R Z5540 u96 96),Z1337,Z1337⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6817,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3378,(R Z7437 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z634 15),(R Z4864 u36 36),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u126 Z1536 126),Z6028,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2645,(R Z6935 u70 70),Z2645,Z2645⟩,⟨Z3633,(R Z7714 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z791 79),(R Z5127 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1923,(R Z6246 u28 28),Z1923,Z1923⟩,⟨(R u113 Z2943 113),(R Z7095 u28 28),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3918,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5136,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1931 38),Z6256,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2956 113),Z7104,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4214 u36 36) u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1141,(R Z5310 u84 84),Z1141,Z1141⟩,⟨Z2235,(R Z6652 u104 104),Z2235,Z2235⟩,⟨(R u127 Z3166 127),Z7240,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4494,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1364 u28 28),(R Z5549 u36 36),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2477 u44 44),(R Z6825 u28 28),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3412,(R Z7446 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z656 79),Z4898,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6038 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2665,(R Z6943 u70 70),Z2665,Z2665⟩,⟨Z3647,Z7727,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4028,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5193 u84 84) u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z2024 u104 104),Z6310,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z3007 106),Z7125,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z255,(R (R Z4270 u86 86) u96 96),Z255,Z255⟩,⟨Z1235,(R (R Z5341 u86 86) u96 96),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6731,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u63 Z3234 63),(R Z7274 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z497,(R Z4572 u36 36),Z497,Z497⟩,⟨Z1423,(R Z5668 u36 36),Z1423,Z1423⟩,⟨(R u113 Z2528 113),Z6860,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,Z7611,Z3488,Z3488⟩⟩,⟨⟨Z709,(R Z4948 u86 86),Z709,Z709⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6076 u70 70) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R Z6978 u28 28) u70 70),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3721,(R Z7820 u104 104),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4098,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R Z964 u84 84),(R (R Z5212 u36 36) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2095,(R Z6472 u28 28),Z2095,Z2095⟩,⟨(R u127 Z3063 127),Z7175,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4328 u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1288,(R (R Z5374 u36 36) u86 86),Z1288,Z1288⟩,⟨Z2341,Z6753,Z2341,Z2341⟩,⟨(R u127 Z3261 127),(R Z7333 u28 28),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4696,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1478,(R Z5765 u36 36),Z1478,Z1478⟩,⟨(R u49 Z2545 49),(R Z6891 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3528,(R (R Z7645 u28 28) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5062 u84 84) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1808,Z6136,Z1808,Z1808⟩,⟨(R u127 Z2834 127),(R Z7013 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4152 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1048,(R (R Z5264 u84 84) u96 96),Z1048,Z1048⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6558,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3115,Z7216,Z3115,Z3115⟩⟩,⟨⟨(R u88 Z385 88),Z4408,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1325,(R Z5521 u96 96),Z1325,Z1325⟩,⟨(R u126 (R u106 Z2386 106) 126),Z6782,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3324,Z7384,Z3324,Z3324⟩⟩,⟨⟨(R u108 Z601 108),(R Z4785 u86 86),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1502,Z5968,Z1502,Z1502⟩,⟨(R u49 Z2598 49),(R Z6916 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3602,(R Z7675 u28 28),Z3602,Z3602⟩⟩,⟨⟨(R u15 Z762 15),(R Z5084 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1871,Z6200,Z1871,Z1871⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z7046 u104 104),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3978,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5145 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1939 38),(R Z6268 u104 104),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2980,(R Z7109 u28 28),Z2980,Z2980⟩⟩,⟨⟨(R u1 Z199 1),(R Z4231 u84 84),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 Z1156 88),(R (R Z5316 u86 86) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6715 u70 70),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u126 (R u118 Z3212 118) 126),Z7245,(R u126 (R u118 Z3212 118) 126),(R u126 (R u118 Z3212 118) 126)⟩⟩,⟨⟨Z470,Z4506,Z470,Z470⟩,⟨Z1371,Z5577,Z1371,Z1371⟩,⟨(R u49 Z2509 49),Z6831,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3432,(R Z7567 u28 28),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z660 79),(R Z4911 u36 36),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6050 u70 70),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2678,(R Z6962 u70 70),Z2678,Z2678⟩,⟨Z3675,Z7744,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4044,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,(R (R (R Z5197 u84 84) u86 86) u96 96),Z922,Z922⟩,⟨Z2029,Z6410,Z2029,Z2029⟩,⟨Z3018,Z7136,Z3018,Z3018⟩⟩,⟨⟨(R u38 Z263 38),(R Z4282 u86 86),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1247,(R (R Z5353 u36 36) u86 86),Z1247,Z1247⟩,⟨(R u108 Z2288 108),(R Z6736 u28 28),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u127 Z3248 127),Z7280,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4584 u36 36),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R (R Z1441 u84 84) u96 96),Z5685,(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u113 Z2532 113),(R Z6866 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3495,Z7629,Z3495,Z3495⟩⟩,⟨⟨(R Z721 u70 70),(R Z5013 u36 36),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u106 Z1752 106),(R Z6090 u70 70),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2743 113),(R Z6984 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3735,Z7839,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4112,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z969,(R (R Z5225 u36 36) u84 84),Z969,Z969⟩,⟨(R Z2108 u42 42),Z6494,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z3096 u28 28) u44 44),Z7180,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z343 79),Z4348,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1296,(R (R Z5380 u36 36) u86 86),Z1296,Z1296⟩,⟨Z2345,Z6760,Z2345,Z2345⟩,⟨(R u63 Z3271 63),Z7343,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4716,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1482,(R Z5784 u36 36),Z1482,Z1482⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6898 u70 70),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3539,(R (R Z7653 u28 28) u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z748 79),(R Z5068 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1815,Z6148,Z1815,Z1815⟩,⟨(R u127 Z2846 127),(R (R Z7021 u70 70) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3794⟩⟩,⟨⟨⟨Z158,Z4170,Z158,Z158⟩,⟨(R Z1071 u86 86),(R (R Z5271 u36 36) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2180 106),Z6580,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3124,Z7223,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),(R Z4432 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1329,Z5528,Z1329,Z1329⟩,⟨Z2401,Z6789,Z2401,Z2401⟩,⟨Z3335,Z7422,Z3335,Z3335⟩⟩,⟨⟨(R u108 Z609 108),(R Z4796 u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1508,Z5992,Z1508,Z1508⟩,⟨(R u113 Z2623 113),(R Z6921 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3615,Z7689,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z766 15),Z5103,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1886,Z6212,Z1886,Z1886⟩,⟨(R u88 Z2903 88),(R Z7056 u28 28),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3990,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,(R Z5154 u36 36),Z878,Z878⟩,⟨Z1977,Z6280,Z1977,Z1977⟩,⟨(R u126 Z2992 126),(R Z7115 u28 28),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4254 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1162 88),(R Z5328 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 Z2275 108),(R Z6720 u70 70),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u126 (R u118 Z3217 118) 126),Z7251,(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4534 u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1382,Z5584,Z1382,Z1382⟩,⟨(R u49 Z2515 49),Z6836,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3451,(R Z7575 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z682,(R (R Z4926 u84 84) u96 96),Z682,Z682⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z6058 u70 70),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R Z2696 u84 84),(R Z6968 u70 70),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3684,Z7763,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4060 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z927,(R (R Z5203 u84 84) u86 86),Z927,Z927⟩,⟨Z2038,Z6445,Z2038,Z2038⟩,⟨(R u127 Z3045 127),(R Z7152 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4300 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1265,(R Z5361 u86 86),Z1265,Z1265⟩,⟨Z2301,Z6740,Z2301,Z2301⟩,⟨(R u127 Z3253 127),(R Z7295 u28 28),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4632,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5714 u36 36) u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u113 Z2536 113),Z6880,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3505,(R Z7635 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z727 15),Z5033,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1765,Z6104,Z1765,Z1765⟩,⟨(R u126 (R u118 Z2790 118) 126),(R Z6989 u70 70),(R u126 (R u118 Z2790 118) 126),(R u126 (R u118 Z2790 118) 126)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4130,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z986,(R Z5231 u84 84),Z986,Z986⟩,⟨Z2135,Z6530,Z2135,Z2135⟩,⟨Z3106,(R Z7190 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z354,Z4356,Z354,Z354⟩,⟨Z1306,(R Z5395 u86 86),Z1306,Z1306⟩,⟨Z2352,Z6768,Z2352,Z2352⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7350,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z576,Z4754,Z576,Z576⟩,⟨Z1493,Z5864,Z1493,Z1493⟩,⟨(R u118 (R u113 Z2572 113) 118),(R (R Z6905 u28 28) u70 70),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3560,(R Z7661 u28 28),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z753 79),(R Z5073 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1848,Z6170,Z1848,Z1848⟩,⟨(R u127 Z2852 127),(R Z7031 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3823⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4178,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1081,(R (R Z5275 u36 36) u84 84),Z1081,Z1081⟩,⟨(R Z2212 u44 44),Z6616,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z7228 u28 28),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4456,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1334,(R Z5537 u96 96),Z1334,Z1334⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6808,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3357,(R Z7431 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z618,(R (R Z4849 u36 36) u96 96),Z618,Z618⟩,⟨Z1517,Z6025,Z1517,Z1517⟩,⟨(R u113 Z2634 113),(R Z6929 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3619,Z7696,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z786 79),Z5111,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1919 u102 102),Z6236,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2929 49),Z7072,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4010 u36 36),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z888,Z5184,Z888,Z888⟩,⟨Z2001,Z6292,Z2001,Z2001⟩,⟨(R u126 Z3002 126),Z7120,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4259 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5336 u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z6725 u70 70),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u126 (R u118 Z3221 118) 126),(R Z7265 u104 104),(R u126 (R u118 Z3221 118) 126),(R u126 (R u118 Z3221 118) 126)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4544 u96 96),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1389,(R Z5659 u96 96),Z1389,Z1389⟩,⟨(R u49 Z2524 49),Z6848,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3462,Z7585,Z3462,Z3462⟩⟩,⟨⟨Z691,(R Z4940 u86 86),Z691,Z691⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6064 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,(R (R Z6973 u28 28) u70 70),Z2700,Z2700⟩,⟨Z3704,(R Z7799 u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4074,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z943,(R Z5208 u84 84),Z943,Z943⟩,⟨(R u38 Z2045 38),(R Z6450 u28 28),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3056 127),Z7159,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4314,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1283,(R (R Z5368 u86 86) u96 96),Z1283,Z1283⟩,⟨Z2315,Z6747,Z2315,Z2315⟩,⟨(R u127 Z3257 127),Z7304,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4644,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1455,(R Z5747 u96 96),Z1455,Z1455⟩,⟨(R u113 Z2540 113),(R Z6886 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3521,(R Z7640 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z738 15),(R Z5058 u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1796,Z6120,Z1796,Z1796⟩,⟨(R u63 Z2811 63),(R Z6997 u70 70),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4142,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1032,(R (R Z5248 u36 36) u84 84),Z1032,Z1032⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6544 u104 104),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u108 Z3111 108),(R Z7195 u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z376 u24 24),Z4390,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1316,(R Z5413 u86 86),Z1316,Z1316⟩,⟨(R u126 Z2377 126),Z6775,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3298 127),Z7358,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z4774 u36 36) u84 84),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1497,(R Z5956 u70 70),Z1497,Z1497⟩,⟨(R u113 Z2577 113),(R (R Z6910 u70 70) u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3579,(R (R Z7669 u28 28) u104 104),Z3579,Z3579⟩⟩,⟨⟨Z758,(R (R Z5077 u86 86) u96 96),Z758,Z758⟩,⟨(R u108 Z1858 108),(R Z6186 u28 28),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2881 u24 24) u54 54),Z7040,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3832⟩⟩,⟨⟨⟨Z180,(R Z4194 u84 84),Z180,Z180⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z5299 u84 84),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u108 Z2223 108),(R Z6638 u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3162 127),(R Z7234 u28 28),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4474 u36 36),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1338,(R Z5543 u36 36),Z1338,Z1338⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6818 u28 28),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3392,Z7438,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z645 79),(R Z4865 u36 36),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u126 Z1545 126),(R Z6030 u70 70),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2647,(R Z6936 u70 70),Z2647,Z2647⟩,⟨Z3637,(R Z7715 u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z793 79),(R Z5128 u36 36),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1925 38),(R Z6248 u28 28),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2947 113),Z7096,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3950,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5138 u36 36) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1933 38),Z6260,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2958 113),Z7106,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4216 u36 36) u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1142,(R Z5313 u86 86),Z1142,Z1142⟩,⟨Z2241,Z6672,Z2241,Z2241⟩,⟨(R u126 (R u118 Z3208 118) 126),(R Z7241 u104 104),(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩,⟨⟨Z455,Z4496,Z455,Z455⟩,⟨(R Z1366 u28 28),Z5562,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2478,(R Z6826 u28 28),Z2478,Z2478⟩,⟨Z3417,Z7450,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z657 79),(R Z4904 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6040 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2668 u36 36),(R Z6945 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3651,Z7729,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4032,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z914 u84 84),(R (R Z5194 u84 84) u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z2025 u104 104),Z6316,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u126 (R u106 Z3008 106) 126),Z7127,(R u126 (R u106 Z3008 106) 126),(R u126 (R u106 Z3008 106) 126)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4272 u86 86) u96 96),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1236,(R (R Z5342 u36 36) u86 86),Z1236,Z1236⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6732,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3237 63),(R Z7275 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4576 u36 36),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1424,(R Z5669 u36 36),Z1424,Z1424⟩,⟨(R u113 Z2529 113),Z6862,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3489,(R Z7612 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R Z718 u70 70),(R Z4992 u36 36),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6080 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z6979 u28 28) u70 70),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3722,(R Z7822 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,Z4100,Z88,Z88⟩,⟨(R Z965 u84 84),(R Z5218 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2096,(R Z6482 u28 28),Z2096,Z2096⟩,⟨Z3068,(R Z7176 u28 28),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z335 79),(R Z4330 u36 36),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1293,(R (R Z5376 u36 36) u86 86),Z1293,Z1293⟩,⟨Z2342,Z6754,Z2342,Z2342⟩,⟨(R u127 Z3263 127),(R (R Z7336 u28 28) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4698,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1479,(R Z5779 u36 36),Z1479,Z1479⟩,⟨(R u49 Z2549 49),(R (R Z6894 u70 70) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3531,(R Z7648 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5063 u36 36) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1812,Z6140,Z1812,Z1812⟩,⟨(R u127 Z2837 127),(R (R Z7016 u70 70) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3773⟩⟩,⟨⟨⟨Z141,Z4158,Z141,Z141⟩,⟨Z1063,(R (R Z5265 u84 84) u96 96),Z1063,Z1063⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6566,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u108 Z3116 108),Z7217,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u88 Z396 88),Z4414,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1326,(R Z5522 u36 36),Z1326,Z1326⟩,⟨(R u106 Z2387 106),Z6783,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3325,Z7392,Z3325,Z3325⟩⟩,⟨⟨Z605,(R (R Z4789 u36 36) u86 86),Z605,Z605⟩,⟨Z1503,(R Z5982 u28 28),Z1503,Z1503⟩,⟨(R u49 Z2610 49),(R Z6917 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3603,(R Z7682 u28 28),Z3603,Z3603⟩⟩,⟨⟨(R u15 Z763 15),(R Z5085 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1873 38),Z6204,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u88 Z2892 88),Z7049,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3980,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5146 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1942 38),Z6270,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2986 u42 42) u62 62),(R Z7110 u28 28),(R (R Z2986 u42 42) u62 62),(R (R Z2986 u42 42) u62 62)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4234 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1158 88),(R (R Z5317 u36 36) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6716 u70 70),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u126 Z3213 126),Z7247,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨Z471,(R (R Z4516 u36 36) u96 96),Z471,Z471⟩,⟨Z1375,Z5579,Z1375,Z1375⟩,⟨(R u49 Z2510 49),(R Z6832 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3434,(R Z7568 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z669,Z4917,Z669,Z669⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z6052 u70 70),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨Z2690,(R (R Z6964 u70 70) u104 104),Z2690,Z2690⟩,⟨Z3677,(R Z7750 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4052,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z923,(R (R (R Z5198 u36 36) u84 84) u86 86),Z923,Z923⟩,⟨(R u38 Z2032 38),Z6416,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u63 Z3024 63),Z7144,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4290 u86 86),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1259,(R Z5355 u86 86),Z1259,Z1259⟩,⟨(R u108 Z2293 108),Z6737,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u127 Z3249 127),Z7287,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z502,Z4626,Z502,Z502⟩,⟨(R (R Z1442 u84 84) u96 96),Z5702,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2533 113),(R Z6868 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3496,Z7631,Z3496,Z3496⟩⟩,⟨⟨(R Z722 u70 70),(R Z5017 u36 36),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u106 Z1753 106),(R Z6092 u70 70),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2744 113),(R (R Z6985 u70 70) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3739,Z7841,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4116,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z973,(R Z5227 u84 84),Z973,Z973⟩,⟨(R u106 Z2110 106),Z6496,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u108 Z3100 108),(R Z7181 u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z344 79),Z4350,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1297,(R Z5391 u86 86),Z1297,Z1297⟩,⟨Z2347,Z6763,Z2347,Z2347⟩,⟨(R u63 Z3272 63),(R Z7346 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z562,Z4724,Z562,Z562⟩,⟨Z1490,Z5832,Z1490,Z1490⟩,⟨(R u113 Z2569 113),(R Z6900 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3542,(R Z7654 u28 28),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z749 79),(R Z5069 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1817,Z6156,Z1817,Z1817⟩,⟨(R u127 Z2847 127),(R Z7023 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3797⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4172,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1072 u86 86),(R (R Z5272 u36 36) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2187 106),Z6588,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3136 63),Z7224,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4438,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1330,Z5530,Z1330,Z1330⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6790,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3351,(R Z7423 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u108 Z610 108),(R Z4816 u36 36),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1511,Z5996,Z1511,Z1511⟩,⟨(R u113 Z2624 113),(R Z6922 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3616,(R Z7690 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z767 15),(R Z5104 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1911,Z6222,Z1911,Z1911⟩,⟨Z2912,Z7057,Z2912,Z2912⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3996,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z879,(R Z5155 u36 36),Z879,Z879⟩,⟨Z1978,Z6282,Z1978,Z1978⟩,⟨(R u106 Z2994 106),(R Z7117 u28 28),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4255 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,(R (R Z5329 u86 86) u96 96),Z1181,Z1181⟩,⟨(R u108 Z2276 108),(R Z6721 u70 70),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u126 (R u118 Z3218 118) 126),Z7253,(R u126 (R u118 Z3218 118) 126),(R u126 (R u118 Z3218 118) 126)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4536 u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1383,(R Z5611 u36 36),Z1383,Z1383⟩,⟨(R u49 Z2516 49),Z6838,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3452,(R Z7577 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z688,(R (R Z4927 u36 36) u84 84),Z688,Z688⟩,⟨Z1659,(R Z6059 u70 70),Z1659,Z1659⟩,⟨(R Z2697 u84 84),(R Z6970 u70 70),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3686,(R Z7769 u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4064,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,(R (R Z5204 u84 84) u86 86),Z934,Z934⟩,⟨Z2039,Z6446,Z2039,Z2039⟩,⟨(R u127 Z3049 127),(R Z7154 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4302 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1268,(R (R (R Z5363 u36 36) u86 86) u96 96),Z1268,Z1268⟩,⟨Z2302,(R Z6741 u104 104),Z2302,Z2302⟩,⟨(R u127 Z3254 127),Z7296,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z506,Z4634,Z506,Z506⟩,⟨(R (R Z1446 u84 84) u96 96),(R (R Z5715 u36 36) u96 96),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u113 Z2537 113),Z6882,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3506,(R (R Z7636 u28 28) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z728 15),Z5051,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1785,Z6106,Z1785,Z1785⟩,⟨(R u118 (R (R Z2802 u86 86) u102 102) 118),(R Z6991 u70 70),(R u118 (R (R Z2802 u86 86) u102 102) 118),(R u118 (R (R Z2802 u86 86) u102 102) 118)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4132,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1023,(R Z5232 u84 84),Z1023,Z1023⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6536,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u108 Z3107 108),Z7191,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z360,Z4360,Z360,Z360⟩,⟨Z1307,(R Z5404 u86 86),Z1307,Z1307⟩,⟨(R u38 Z2357 38),Z6769,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7352,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4758 u36 36),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1494,Z5869,Z1494,Z1494⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6906 u70 70),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3572,(R Z7663 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z754 79),(R Z5074 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u108 Z1852 108),Z6172,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2859,(R Z7033 u70 70),Z2859,Z2859⟩,Z3829⟩⟩,⟨⟨⟨Z172,Z4184,Z172,Z172⟩,⟨Z1082,(R Z5288 u84 84),Z1082,Z1082⟩,⟨(R Z2214 u44 44),Z6620,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z7230 u28 28),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4460,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1335,(R Z5538 u96 96),Z1335,Z1335⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6811 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3359,(R Z7433 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z621 15),(R Z4860 u36 36),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1526 u62 62),Z6026,(R Z1526 u62 62),(R Z1526 u62 62)⟩,⟨(R u113 Z2635 113),(R Z6931 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3620,Z7708,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z788 79),Z5113,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1920 u102 102),Z6242,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2932 49),(R Z7075 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4012 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,Z5185,Z889,Z889⟩,⟨Z2002,(R Z6302 u28 28),Z2002,Z2002⟩,⟨(R u126 (R u106 Z3003 106) 126),(R Z7121 u104 104),(R u126 (R u106 Z3003 106) 126),(R u126 (R u106 Z3003 106) 126)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4262 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5337 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6727 u70 70),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u126 (R u118 Z3223 118) 126),Z7268,(R u126 (R u118 Z3223 118) 126),(R u126 (R u118 Z3223 118) 126)⟩⟩,⟨⟨Z491,(R Z4558 u36 36),Z491,Z491⟩,⟨Z1390,(R Z5660 u96 96),Z1390,Z1390⟩,⟨(R u113 Z2525 113),Z6852,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3463,Z7587,Z3463,Z3463⟩⟩,⟨⟨Z692,(R (R Z4941 u86 86) u96 96),Z692,Z692⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6068 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),(R (R Z6974 u28 28) u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3706,(R Z7800 u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4084 u36 36),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z960,(R Z5209 u84 84),Z960,Z960⟩,⟨(R u38 Z2046 38),(R Z6454 u28 28),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3057 127),Z7167,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4316,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1285,(R (R Z5369 u86 86) u96 96),Z1285,Z1285⟩,⟨Z2319,Z6749,Z2319,Z2319⟩,⟨(R u127 Z3258 127),Z7321,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4676,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1465,(R Z5750 u96 96),Z1465,Z1465⟩,⟨Z2541,(R Z6888 u70 70),Z2541,Z2541⟩,⟨Z3524,(R Z7642 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z741 15),(R Z5059 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1797,(R Z6124 u28 28),Z1797,Z1797⟩,⟨(R u63 Z2814 63),(R Z6998 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4144,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1038,(R Z5254 u84 84),Z1038,Z1038⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6546,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3112,Z7198,Z3112,Z3112⟩⟩,⟨⟨(R Z377 u24 24),Z4392,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1317,(R Z5420 u96 96),Z1317,Z1317⟩,⟨(R u126 (R u106 Z2380 106) 126),Z6778,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3317,Z7367,Z3317,Z3317⟩⟩,⟨⟨(R u108 Z595 108),(R Z4776 u84 84),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1499,Z5958,Z1499,Z1499⟩,⟨Z2594,(R Z6911 u70 70),Z2594,Z2594⟩,⟨Z3589,(R (R Z7670 u28 28) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5078 u36 36) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 Z1859 108),(R Z6188 u28 28),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z7041 u28 28),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩,Z3842⟩⟩,⟨⟨⟨Z185,(R Z4202 u84 84),Z185,Z185⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5303 u84 84),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u108 Z2224 108),(R Z6640 u104 104),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3163 127),(R Z7235 u28 28),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4476 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1339,(R Z5546 u36 36),Z1339,Z1339⟩,⟨Z2454,(R Z6820 u28 28),Z2454,Z2454⟩,⟨Z3395,Z7440,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z646 79),(R Z4866 u36 36),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z6032 u70 70),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2656,(R (R Z6939 u70 70) u104 104),Z2656,Z2656⟩,⟨Z3639,(R Z7717 u104 104),Z3639,Z3639⟩⟩,⟨⟨Z811,Z5130,Z811,Z811⟩,⟨(R u38 Z1926 38),Z6250,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2952 113),Z7098,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3894⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26078 ok26078)
