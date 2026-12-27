import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s10770 : Store4 := (node (node (node (node (node (lf 90119) (lf 51132995624981) (lf 688156) (lf 90119)) (node (lf 319523) (lf 1990887) (lf 138550545711156) (lf 319523)) (node (lf 35737953558569) (lf 9150697582724241866934) (lf 13153894412) (lf 35737953558569)) (node (lf 1630279) (lf 3408193) (lf 101167015591986) (lf 1630279))) (node (node (lf 13221666949) (lf 103367511432038939215151174) (lf 918834384642424872) (lf 13221666949)) (node (lf 59926403964941) (lf 16577781959) (lf 13690830912) (lf 59926403964941)) (node (lf 138001394393259) (lf 1121531563521802424) (lf 107759387836428) (lf 138001394393259)) (node (lf 8634058124478226456770) (lf 3391835) (lf 111063828348996) (lf 8634058124478226456770))) (node (node (lf 42334217805837) (lf 104576584825608357357961242) (lf 819754091852234796) (lf 42334217805837)) (node (lf 31339638579221) (lf 16443662515) (lf 117661569302606) (lf 31339638579221)) (node (lf 35738221912093) (lf 139105067245789) (lf 134150351650836) (lf 35738221912093)) (node (lf 6241755149) (lf 3219847) (lf 7453367414664683094076) (lf 6241755149))) (node (node (lf 1515669) (lf 68725987057741) (lf 14362001452) (lf 1515669)) (node (lf 1098979476296319124) (lf 1135043461982863540) (lf 9126903816) (lf 1098979476296319124)) (node (lf 1441222253865320504) (lf 8657838145) (lf 101166210285606) (lf 1441222253865320504)) (node (lf 6510206993) (lf 688144) (lf 9003002015344788996178) (lf 6510206993)))) (node (node (node (lf 1204357) (lf 51133264076869) (lf 98959536521256) (lf 1204357)) (node (lf 1400995) (lf 1876069) (lf 1116992771199598646) (lf 1400995)) (node (lf 66524816023605) (lf 113643749955258445950812216) (lf 14496235532) (lf 66524816023605)) (node (lf 118211393151111) (lf 3547567) (lf 103366441533496) (lf 118211393151111))) (node (node (lf 4765048839) (lf 135804250415315) (lf 112155286831144) (lf 4765048839)) (node (lf 1466419) (lf 2040037) (lf 786496) (lf 1466419)) (node (lf 1548349) (lf 16980599019) (lf 990910671452045324) (lf 1548349)) (node (lf 1679437) (lf 3408225) (lf 134153572876356) (lf 1679437))) (node (node (lf 5570207763) (lf 138003407855819) (lf 98962489376812) (lf 5570207763)) (node (lf 64324987412501) (lf 16846315699) (lf 14362001492) (lf 64324987412501)) (node (lf 139100906021045) (lf 139105000128732) (lf 7969840197942238478356) (lf 139100906021045)) (node (lf 59928551661581) (lf 13691805772) (lf 8117477227315245695044) (lf 59928551661581))) (node (node (lf 14564139145) (lf 16913244364) (lf 16912449580) (lf 14564139145)) (node (lf 101717107957927) (lf 2023543) (lf 118756383326216) (lf 101717107957927)) (node (lf 680003) (lf 3211529) (lf 115459861659686) (lf 680003)) (node (lf 102158438002440724053245970) (lf 16643981328) (lf 102158438002440724053245970) (lf 102158438002440724053245970)))) (node (node (node (lf 1597579) (lf 48933972254741) (lf 360488) (lf 1597579)) (node (lf 127005875298439) (lf 2007269) (lf 136351656640566) (lf 127005875298439)) (node (lf 16711622839) (lf 16712130805) (lf 101162317971468) (lf 16711622839)) (node (lf 1035945575395639430) (lf 3162443) (lf 134152767569976) (lf 1035945575395639430))) (node (node (lf 1188959098322862084) (lf 135254360342726) (lf 688168) (lf 1188959098322862084)) (node (lf 102816485367955) (lf 16846250187) (lf 136347495596096) (lf 102816485367955)) (node (lf 68723839311931) (lf 16846315707) (lf 93468420816916) (lf 68723839311931)) (node (lf 59928551710789) (lf 3309923) (lf 14496399448) (lf 59928551710789))) (node (node (lf 115460667506835) (lf 53332555817045) (lf 1116992771199516716) (lf 115460667506835)) (node (lf 64325524299797) (lf 68727597867061) (lf 16912449620) (lf 64325524299797)) (node (lf 16912982196) (lf 1007735) (lf 9002893894868871446548) (lf 16912982196)) (node (lf 14765629636) (lf 327696) (lf 9002956971651933814852) (lf 14765629636))) (node (node (lf 6107389979) (lf 12987084341976450695256) (lf 102266661453876) (lf 6107389979)) (node (lf 1107986675685277862) (lf 16712130791) (lf 9002956938666584981512) (lf 1107986675685277862)) (node (lf 1728707) (lf 3326229) (lf 101166478721066) (lf 1728707)) (node (lf 1089990970752647314) (lf 2953117724) (lf 1089990970752647314) (lf 1089990970752647314)))) (node (node (node (lf 4630585349) (lf 64327672045589) (lf 98960341893160) (lf 4630585349)) (node (lf 15772115115) (lf 6912794663) (lf 113262180548666) (lf 15772115115)) (node (lf 94905178124558541550665754) (lf 16712130745) (lf 103361341259788) (lf 94905178124558541550665754)) (node (lf 129206509478091) (lf 3342675) (lf 118759872987196) (lf 129206509478091))) (node (node (lf 13624500363) (lf 66526963769431) (lf 16643981352) (lf 13624500363)) (node (lf 8929061900174174208146) (lf 7852679251) (lf 13690994764) (lf 8929061900174174208146)) (node (lf 68723570860061) (lf 9298289549712696230074) (lf 107762072190996) (lf 68723570860061)) (node (lf 6241755205) (lf 3449251) (lf 7748515317645549535288) (lf 6241755205))) (node (node (lf 12147925125) (lf 68725718605909) (lf 136347495432236) (lf 12147925125)) (node (lf 134702322573461) (lf 139104933028069) (lf 136354072559706) (lf 134702322573461)) (node (lf 1441187619047702584) (lf 8658067553) (lf 8117540251321749930004) (lf 1441187619047702584)) (node (lf 1695946) (lf 12482723856) (lf 990899677409542212) (lf 1695946))) (node (node (lf 51131384569869) (lf 1925349) (lf 117659824472116) (lf 51131384569869)) (node (lf 1515577) (lf 16577880247) (lf 11140382732) (lf 1515577)) (node (lf 125358017388738) (lf 3424567) (lf 115460130095146) (lf 125358017388738)) (node (lf 64327403610195) (lf 12482723868) (lf 64327403610195) (lf 64327403610195))))) (node (node (node (node (lf 77978150488493595035746308) (lf 64327135158341) (lf 786460) (lf 77978150488493595035746308)) (node (lf 352291) (lf 1892515) (lf 12214337590) (lf 352291)) (node (lf 66524816023607) (lf 2039929) (lf 13288128524) (lf 66524816023607)) (node (lf 12027736550504384708614) (lf 3440961) (lf 103366038880306) (lf 12027736550504384708614))) (node (node (lf 107762072748165) (lf 103366625961301253300994070) (lf 1116992771199516712) (lf 107762072748165)) (node (lf 59927477723149) (lf 16577781927) (lf 13825065024) (lf 59927477723149)) (node (lf 138001260109995) (lf 8389615675) (lf 1098986069003108364) (lf 138001260109995)) (node (lf 8634004080183119200394) (lf 3539291) (lf 115461874925636) (lf 8634004080183119200394))) (node (node (lf 81000834017446539126980612) (lf 104576584825608357357895706) (lf 98960341893164) (lf 81000834017446539126980612)) (node (lf 64325255864371) (lf 16577880275) (lf 13825212494) (lf 64325255864371)) (node (lf 68723839311917) (lf 139105067245757) (lf 7231952420594004721684) (lf 68723839311917)) (node (lf 7315496973) (lf 3391869) (lf 882808888305942588) (lf 7315496973))) (node (node (lf 1777813) (lf 68725987057693) (lf 14630469676) (lf 1777813)) (node (lf 1098981675319574676) (lf 1117027414004498612) (lf 93467615510536) (lf 1098981675319574676)) (node (lf 565315) (lf 3219847) (lf 103365233573926) (lf 565315)) (node (lf 6510190609) (lf 14362001424) (lf 990910672525819992) (lf 6510190609)))) (node (node (node (lf 1138823) (lf 64327672078421) (lf 100059182366760) (lf 1138823)) (node (lf 1466531) (lf 7852630117) (lf 112162400469046) (lf 1466531)) (node (lf 66524279119913) (lf 13872496543863466033208) (lf 884748) (lf 66524279119913)) (node (lf 1035945575865442498) (lf 3195205) (lf 107764488110136) (lf 1035945575865442498))) (node (node (lf 11208302727) (lf 118761685926086) (lf 136347495432232) (lf 11208302727)) (node (lf 102816619602099) (lf 16644882660) (lf 16643981376) (lf 102816619602099)) (node (lf 35738222026805) (lf 16980599003) (lf 118754504278028) (lf 35738222026805)) (node (lf 5167996997) (lf 3440993) (lf 13288439878) (lf 5167996997))) (node (node (lf 12013707411) (lf 137453719216338) (lf 1135006070465789996) (lf 12013707411)) (node (lf 33538930286613) (lf 16309182643) (lf 14630469716) (lf 33538930286613)) (node (lf 12685099188) (lf 139105000128700) (lf 7748515297854340235284) (lf 12685099188)) (node (lf 121509793849541) (lf 229392) (lf 909834884116725828) (lf 121509793849541))) (node (node (lf 118759605043336) (lf 794719) (lf 112155823800364) (lf 118759605043336)) (node (lf 135802102669491) (lf 8121147447) (lf 9127690248) (lf 135802102669491)) (node (lf 1614019) (lf 3326217) (lf 118758396592166) (lf 1614019)) (node (lf 120410953375891) (lf 16912449552) (lf 120410953375891) (lf 120410953375891)))) (node (node (node (lf 7158066364012550996100) (lf 64327403610133) (lf 6442811432) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 1876165) (lf 9150503894947532996662) (lf 1035927981061849222)) (node (lf 16711622837) (lf 136905775554777) (lf 882808885621522444) (lf 16711622837)) (node (lf 1663051) (lf 3195211) (lf 108864268189756) (lf 1663051))) (node (node (lf 9195012228) (lf 1777753) (lf 14362001448) (lf 9195012228)) (node (lf 102816619585683) (lf 16846250155) (lf 113263388508236) (lf 102816619585683)) (node (lf 33539064504349) (lf 16846250203) (lf 97866467393556) (lf 33539064504349)) (node (lf 42336231399437) (lf 3178861) (lf 134154915053656) (lf 42336231399437))) (node (node (lf 46732801187861) (lf 53332555817037) (lf 12482723884) (lf 46732801187861)) (node (lf 101716973740181) (lf 112434528969722038816768052) (lf 14362083414) (lf 101716973740181)) (node (lf 532543) (lf 2056439) (lf 7969939277134040809492) (lf 532543)) (node (lf 1695823) (lf 360464) (lf 8117540277710028996676) (lf 1695823))) (node (node (lf 33537050976269) (lf 843811) (lf 12080119860) (lf 33537050976269)) (node (lf 135252279746738) (lf 16712130775) (lf 9002983960264349253640) (lf 135252279746738)) (node (lf 11953940561512599404548) (lf 3391773) (lf 103365502009386) (lf 11953940561512599404548)) (node (lf 8929206034056095482002) (lf 98959536521244) (lf 8929206034056095482002) (lf 8929206034056095482002)))) (node (node (node (lf 4630683653) (lf 64327135043605) (lf 12080021544) (lf 4630683653)) (node (lf 1053944578863022218) (lf 2023655) (lf 12483035194) (lf 1053944578863022218)) (node (lf 94905178124558541550600218) (lf 16712114393) (lf 909834881834975244) (lf 94905178124558541550600218)) (node (lf 113813212455051) (lf 3408215) (lf 120958896275516) (lf 113813212455051))) (node (node (lf 24740957921293) (lf 66526963769429) (lf 16912449576) (lf 24740957921293)) (node (lf 8929061901273685835922) (lf 16577896691) (lf 136353133035596) (lf 8929061901273685835922)) (node (lf 35738221977645) (lf 68727329366109) (lf 115458653700116) (lf 35738221977645)) (node (lf 7315497029) (lf 3506553) (lf 882806689282687032) (lf 7315497029))) (node (node (lf 98966046916740) (lf 51133398294557) (lf 13690830892) (lf 98966046916740)) (node (lf 103916265447573) (lf 139104933028021) (lf 138553095848026) (lf 103916265447573)) (node (lf 11806492703664705601592) (lf 8658067521) (lf 9002983966861419020308) (lf 11806492703664705601592)) (node (lf 1695942) (lf 524304) (lf 9003002007648207601732) (lf 1695942))) (node (node (lf 10478164998020038606868) (lf 1990885) (lf 119858847760436) (lf 10478164998020038606868)) (node (lf 35737953558581) (lf 16577781975) (lf 11408850956) (lf 35737953558581)) (node (lf 1026932878448541828) (lf 3359035) (lf 118758665027626) (lf 1026932878448541828)) (node (lf 48933972369429) (lf 524316) (lf 48933972369429) (lf 48933972369429))))) (node (node (node (node (lf 1106053) (lf 46734814781461) (lf 16643981340) (lf 1106053)) (node (lf 417827) (lf 1990891) (lf 918834384642506806) (lf 417827)) (node (lf 66524279136297) (lf 66528305946681) (lf 13556596748) (lf 66524279136297)) (node (lf 98531217821735768159698950) (lf 3506497) (lf 118759201898546) (lf 98531217821735768159698950))) (node (node (lf 2617319431) (lf 103367511432038939215151126) (lf 12482723880) (lf 2617319431)) (node (lf 1400999) (lf 15503777959) (lf 688192) (lf 1400999)) (node (lf 137451571470514) (lf 8255135803) (lf 990902974870536204) (lf 137451571470514)) (node (lf 8634058123378647646346) (lf 3318163) (lf 118760409858116) (lf 8634058123378647646346))) (node (node (lf 1140957193) (lf 121510733439179) (lf 12080021548) (lf 1140957193)) (node (lf 33538661834773) (lf 16577880243) (lf 136353267253326) (lf 33538661834773)) (node (lf 68723839311901) (lf 139105067049149) (lf 7748461254658811691028) (lf 68723839311901)) (node (lf 59929625468997) (lf 3416479) (lf 909830486070214716) (lf 59929625468997))) (node (node (lf 12416360585) (lf 139103053766861) (lf 786476) (lf 12416360585)) (node (lf 1098981675520925844) (lf 1135041812513980596) (lf 101164197019656) (lf 1098981675520925844)) (node (lf 581699) (lf 3227907) (lf 107763280150566) (lf 581699)) (node (lf 184723188580368) (lf 14630469648) (lf 9003002018643323879512) (lf 184723188580368)))) (node (node (node (lf 1204359) (lf 51133264076821) (lf 102258474057768) (lf 1204359)) (node (lf 1368103) (lf 7315693637) (lf 113261912113206) (lf 1368103)) (node (lf 66524816023593) (lf 13872528070710259286072) (lf 16375513100) (lf 66524816023593)) (node (lf 963883583311200390) (lf 3342661) (lf 118759604551736) (lf 963883583311200390))) (node (node (lf 13355786375) (lf 135254427492562) (lf 13690830888) (lf 13355786375)) (node (lf 100617462112403) (lf 7315742795) (lf 16912449600) (lf 100617462112403)) (node (lf 35738222026797) (lf 16980598971) (lf 120953527566348) (lf 35738222026797)) (node (lf 5167996941) (lf 3490145) (lf 14093746258) (lf 5167996941))) (node (node (lf 14161191059) (lf 137453719216330) (lf 100059853537324) (lf 14161191059)) (node (lf 64325524332597) (lf 2007157) (lf 786516) (lf 64325524332597)) (node (lf 138551150198964) (lf 139104597278908) (lf 7969876226739257507860) (lf 138551150198964)) (node (lf 13758972100) (lf 138546786828304) (lf 7969939303522319876164) (lf 13758972100))) (node (node (lf 3959660571) (lf 778331) (lf 981896874993221676) (lf 3959660571)) (node (lf 135802102669479) (lf 7986667575) (lf 7231952413996934955016) (lf 135802102669479)) (node (lf 1630403) (lf 3326221) (lf 11140956198) (lf 1630403)) (node (lf 1089990970954113218) (lf 112155823800336) (lf 1089990970954113218) (lf 1089990970954113218)))) (node (node (node (lf 872488965) (lf 64327672045637) (lf 138546786959400) (lf 872488965)) (node (lf 31338833174537) (lf 16443547845) (lf 1116992771199762486) (lf 31338833174537)) (node (lf 136351858475188) (lf 136905775554745) (lf 909830483788398604) (lf 136351858475188)) (node (lf 99740291179273090748661770) (lf 3244363) (lf 111063291478076) (lf 99740291179273090748661770))) (node (node (lf 2885787659) (lf 53332287348821) (lf 14630469672) (lf 2885787659)) (node (lf 8929061901273753084066) (lf 15772246187) (lf 13690896460) (lf 8929061901273753084066)) (node (lf 68723570860085) (lf 16846250171) (lf 101165002326036) (lf 68723570860085)) (node (lf 59929625469003) (lf 3309941) (lf 16375513196) (lf 59929625469003))) (node (node (lf 10182981059645083369476) (lf 68725987057755) (lf 524332) (lf 10182981059645083369476)) (node (lf 103915996995733) (lf 139104933028083) (lf 136353804124246) (lf 103915996995733)) (node (lf 516155) (lf 2048246) (lf 8117513229723985657876) (lf 516155)) (node (lf 5302214727) (lf 12080021520) (lf 972885278900027460) (lf 5302214727))) (node (node (lf 51129237020685) (lf 106994141370981130044981282) (lf 113261777895476) (lf 51129237020685)) (node (lf 135252279746726) (lf 16712130743) (lf 9932275724) (lf 135252279746726)) (node (lf 11953940565910645915652) (lf 3490077) (lf 107763548586026) (lf 11953940565910645915652)) (node (lf 51133264076883) (lf 360476) (lf 51133264076883) (lf 51133264076883)))) (node (node (node (lf 10000343173) (lf 1761367) (lf 100059853537320) (lf 10000343173)) (node (lf 33538124898317) (lf 1892551) (lf 136351925076026) (lf 33538124898317)) (node (lf 103916399648939) (lf 16712114361) (lf 972885277557686284) (lf 103916399648939)) (node (lf 129207314784459) (lf 3424599) (lf 12617351228) (lf 129207314784459))) (node (node (lf 42333143965709) (lf 16711885015) (lf 1117004865827602472) (lf 42333143965709)) (node (lf 1482805) (lf 16846332147) (lf 138552156323916) (lf 1482805)) (node (lf 35738221977629) (lf 114852675792889672658288700) (lf 118757188632596) (lf 35738221977629)) (node (lf 5167947789) (lf 3539321) (lf 9002893914660080746552) (lf 5167947789))) (node (node (lf 5838921751) (lf 68725987057749) (lf 13825065004) (lf 5838921751)) (node (lf 134702859493557) (lf 136905641205941) (lf 16643981408) (lf 134702859493557)) (node (lf 11806492703664705601592) (lf 8658034785) (lf 9003001981259928535060) (lf 11806492703664705601592)) (node (lf 6510207053) (lf 13690830864) (lf 1098986069003436100) (lf 6510207053))) (node (node (lf 10478164998020038606860) (lf 1876131) (lf 12080382004) (lf 10478164998020038606860)) (node (lf 31339772813353) (lf 16577781943) (lf 12348489740) (lf 31339772813353)) (node (lf 125357547602052) (lf 3391803) (lf 11409391658) (lf 125357547602052)) (node (lf 51132995625029) (lf 13690830876) (lf 51132995625029) (lf 51132995625029))))) (node (node (node (node (lf 1138821) (lf 64327135158293) (lf 16912449564) (lf 1138821)) (node (lf 1368227) (lf 8929278100447367282850) (lf 100061195796534) (lf 1368227)) (node (lf 35737953542185) (lf 13872528070710259515448) (lf 14093533196) (lf 35737953542185)) (node (lf 127008023109831) (lf 3522881) (lf 134152364916786) (lf 127008023109831))) (node (node (lf 4764803079) (lf 119311441748167) (lf 524328) (lf 4764803079)) (node (lf 1392806) (lf 2040039) (lf 14630469696) (lf 1392806)) (node (lf 137451504287914) (lf 16980599027) (lf 111057922768908) (lf 137451504287914)) (node (lf 8634058124478159274122) (lf 3375457) (lf 13154222148) (lf 8634058124478159274122))) (node (node (lf 3422724115) (lf 138003542139083) (lf 918833285130780716) (lf 3422724115)) (node (lf 64325524299827) (lf 16846315731) (lf 138552290541646) (lf 64325524299827)) (node (lf 68723570810925) (lf 139104664395965) (lf 9002839851673342902292) (lf 68723570810925)) (node (lf 51132458639373) (lf 3383707) (lf 8117540273311982485564) (lf 51132458639373))) (node (node (lf 1777849) (lf 16913244378) (lf 16643981356) (lf 1777849)) (node (lf 93696104730989123407757334) (lf 1135043461982748852) (lf 103363220307976) (lf 93696104730989123407757334)) (node (lf 614467) (lf 3293443) (lf 108862791794726) (lf 614467)) (node (lf 50033618231379) (lf 786448) (lf 50033618231379) (lf 50033618231379)))) (node (node (node (lf 1204363) (lf 64327403610181) (lf 4295327784) (lf 1204363)) (node (lf 12282290311) (lf 7852564549) (lf 12214599734) (lf 12282290311)) (node (lf 12416639157) (lf 13872528070710125068344) (lf 882806686598234124) (lf 12416639157)) (node (lf 1035941177349128326) (lf 3211591) (lf 12348915768) (lf 1035941177349128326))) (node (node (lf 13356032135) (lf 135254427492550) (lf 13825065000) (lf 13356032135)) (node (lf 133602945179827) (lf 7315742763) (lf 1117004865827602496) (lf 133602945179827)) (node (lf 35738222026781) (lf 16846315739) (lf 134148204101644) (lf 35738222026781)) (node (lf 51132458688581) (lf 3514795) (lf 134154512400466) (lf 51132458688581))) (node (node (lf 14161436819) (lf 1810525) (lf 12214255660) (lf 14161436819)) (node (lf 64325255864341) (lf 68727597867093) (lf 16643981396) (lf 64325255864341)) (node (lf 16912982202) (lf 1056887) (lf 8117450179329202356244) (lf 16912982202)) (node (lf 120960038027460) (lf 2953117712) (lf 8117513256112264724548) (lf 120960038027460))) (node (node (lf 6107144219) (lf 778327) (lf 819754092523339828) (lf 6107144219)) (node (lf 101167352135846) (lf 16712130803) (lf 7969939270536971042824) (lf 101167352135846)) (node (lf 1663171) (lf 3293461) (lf 134151559610406) (lf 1663171)) (node (lf 1089988771729391762) (lf 1135019264605519888) (lf 1089988771729391762) (lf 1089988771729391762)))) (node (node (node (lf 1409359877) (lf 51132995510293) (lf 819754091852234792) (lf 1409359877)) (node (lf 10994736873683535806474) (lf 1892455) (lf 12482773050) (lf 10994736873683535806474)) (node (lf 1531963) (lf 16712130777) (lf 972880879511109644) (lf 1531963)) (node (lf 120410416455883) (lf 3211601) (lf 115461338054716) (lf 120410416455883))) (node (node (lf 5033271307) (lf 66526426882133) (lf 786472) (lf 5033271307)) (node (lf 8929043885775664726162) (lf 13429720636300764741676) (lf 119860458373196) (lf 8929043885775664726162)) (node (lf 33539064438813) (lf 16846119099) (lf 103364025614356) (lf 33539064438813)) (node (lf 59928551710733) (lf 3252619) (lf 7969885243834116915238) (lf 59928551710733))) (node (node (lf 12147925139) (lf 53332555816989) (lf 112155286831148) (lf 12147925139)) (node (lf 134702859460787) (lf 136905641320629) (lf 14630518874) (lf 134702859460787)) (node (lf 516151) (lf 8658067577) (lf 9002956945263654748180) (lf 516151)) (node (lf 13893189830) (lf 12214255632) (lf 9002983993249698086980) (lf 13893189830))) (node (node (lf 51131384569877) (lf 1892581) (lf 12080283700) (lf 51131384569877)) (node (lf 135252212596902) (lf 16577880279) (lf 972858889278226444) (lf 135252212596902)) (node (lf 125907840311429) (lf 3162411) (lf 108863060230186) (lf 125907840311429)) (node (lf 48933972369477) (lf 12080021532) (lf 48933972369477) (lf 48933972369477)))) (node (node (node (lf 13221568645) (lf 48934106587207) (lf 12214255656) (lf 13221568645)) (node (lf 59927477723179) (lf 1892519) (lf 138550948364346) (lf 59927477723179)) (node (lf 138001394393267) (lf 16711884985) (lf 990899676335603724) (lf 138001394393267)) (node (lf 129207314800843) (lf 3359067) (lf 134153036005436) (lf 129207314800843))) (node (node (lf 42334217707533) (lf 16644776150) (lf 117654187327528) (lf 42334217707533)) (node (lf 33538930286643) (lf 16443662547) (lf 13825114190) (lf 33538930286643)) (node (lf 68723839311925) (lf 114852675792889672121417788) (lf 9932996628) (lf 68723839311925)) (node (lf 7315628109) (lf 3187075) (lf 9002956965054864048184) (lf 7315628109))) (node (node (lf 1220745) (lf 53332555767837) (lf 688172) (lf 1220745)) (node (lf 846777897163571348) (lf 1135043461982863588) (lf 16912449632) (lf 846777897163571348)) (node (lf 1441222253865320508) (lf 8658034753) (lf 93469628776486) (lf 1441222253865320508)) (node (lf 5302231057) (lf 13825064976) (lf 9002984000946279481426) (lf 5302231057))) (node (node (lf 221207) (lf 1925351) (lf 136351522422836) (lf 221207)) (node (lf 66524279136309) (lf 16577650871) (lf 12616957964) (lf 66524279136309)) (node (lf 1026932878448541828) (lf 3350935) (lf 134151828045866) (lf 1026932878448541828)) (node (lf 64327672045651) (lf 13825064988) (lf 64327672045651) (lf 64327672045651))))))
set_option maxRecDepth 524288 in
private def p10770 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x114a1eec3f5025a0fe204bc35f07ba025a1c6c5550406153a0d7c38d035d11460f084a287bb0ebc1854383809e07c21b3c1dd07b90c361758103061904ce099849686af04c41fc430d86be0c321a7c027004a16da12fc25704be132a184c13d06cd02be08780ae82a705140a983af061103c6043808b01e10c261ab82cf061106ce2e281b30b8502be05780f2861f03242c2430b861e0d3c185403d807a0fd2112c0ab0bdd017602e822484c7098c0a284c4823b04740704379823a053a132c26506910c360ad83af061903fe07f845101f61162073c38306f2039a07fc0ff02121132282c04b016d131630285f9098906c628a81b10a2507260e485a1036e14020e4c1c9036214120d9c1b30a31146e016818e89ef07140e640b3811602ca036c13900d913161b0815a898709140d2449585fe08ba1f3c29b06a90f7e15780b884d7095c135425b83ce096c2aa43c786c2025c2fc860481b30b0402580d901710f1614a802083230a140c843c3858202e21e0c34704cd0cf608e814a8007012415c80028107020c19e43a1805e0e821dec1490a35010e15a81a4800300040214185835a06121dbc037055a0eda1dcc32d06950ede0db818487630bfc118404d848a01321d7c37f07790ea61af8096874b09e414282de86df0a0413d82aa83bf040424a41dd83ba130c0ef83e682f70a4c0bd42d3805a05b20bcc29302f1015602a836f05a50e5e1138385853a05b21bec29300430084244417d852605f209ac13508e604c42384135826a04fc24b42af85920aba08cc337049501b603683230231039e176805d01cd01e600980ad01e501de03b807909ed0c961be838080e30c94038437789ba0fa40f084c483bb07740f183de86cf01bc12d85fc816b0a641b380b486eb0acc04d43678592092a1acc279050a0b8a19fc29105c501f60af807d058b0dd41c240b3811e02cc00942b785ee0d52157c2c506a9090e0aa81ce83d305141d24035827200d208dc2950911020e1cb8380806b0c8c036826306b20e9c1d4836706e60e5c08d807d067e07a401a82af007a0adc1d98377010501c60388242874b0d6c0af43a1854a05b21cfc29105550e2614f85c8870f0a4c14e82aa84e307440e6819704cd000e001827086530d64131826a84db0014006805a83d30cf4145833e82c7021c300401982c600620cac5530bc10586136860882bb0ca41aa415382a605720abc3610bed025e0a981608107020c04b40e782ae039a0c2c1670329056e0a9815a82b3054c0ac416982d207a20b2c1650309090e136824286ff0e241c34375875e0dd21b6c37f06d90dae1bf836a80070e94001439d87720e721cbc3c507850e561e283a086fb0f141be437b878e0e7a1b3c3c706f50d961db839484eb0f041cb4271876209d2001c367000509be1b2800282ab07440d2411982aa046208dc155023509061368240844309bc110422584de0892111c26f044509ae13582708bc708442f1417d82d605f22e4c0870b9105c60448602809b05c402645fb854a17ea014c165005105ee0b5817a83e70a4c244417982d605e20d3c16f034d06860b781a083db05c40f64093810e024a04dc089013502de04580b6832305c40f9416d82da064205dc08b017502d604580b48173022c05c418f82da063a0c5c16d031506360b6818c834b05bc0d241f182e207c21dac1110c1d071604481c48533022c14c437987720de21b7c36f0769183e17a80f28c0b09ac1b082708aa7154c0fc8213041e152a2e6c12f0c09154e2a98207040615322a9c553043617320f7c17103dd18360a0860584be181203dc12f00da01ea305c2070b9d162e1ae826f0c120e7c1e383a70b151826038832503ce090221fc23b046e10fa0bec01f02f9181e14f82aa8bc315442eb81fb0ba10dc62ae85db040a17820bac3530691006e0b1801b00aa0dc40ba41ef8596013c0f7460584d60d8413885f902bd180e0b782b5050d013602681f08c0314942e4c02b0125149615183548a370cb409243fd82e207ba0e2c2b50072026a0dac3dd07fa00ec22d41af838a06bc28f81b10a5906be0e281b5035e14820dac1b5038b149c29281c50a350e360e081bd035a17221b7c3a506dd0b861a382e086e30e341bf83708bff09fc140833888470a9421145fd80a601ea2c5c23b04e105761ad815c8acb0c9c1aa438b86320d521b4c58b012a15920b9c5a7051616a200cc01902e600c41b4838a8bf703a42114373878a0dca193c329064e0a1a211c087084517e61c283ad875e0eb22fbc157020205822fac33706a905ee010817a85330b2c02780b683070aec14382f105c500a614c802903050da61e083688be70cb41aa4043802a070c02280428be30abc05082b68bdf0bfc07945ed8016001c01940118022001c0be45eb85fe08b22f4c31106a9179e195824a877f0c5c1aa41a382de0ad401c81a28723022c06c85e6871f0efc1c8417f82d605fa1bbc3bf06ed0d8e1b1838e891305ac0be442b8096016a211c02f01250b9e0cb81d882bf054c0af42e185ce09ec170441d883a042407d81070845107620e848901fa10aa20ec0ff021610722f3c04b058202da2e0c1c90b8102fe05f85e90bd6167a05fc5e7019a02fc2c345eb8186160a2f4c5890bcf164406385808bc707dc1048554838f179c29581c70bc5179e0e481c50a51) (ReplayFast.packedGroup 6 0x113c230805d08bd03ce18c838c813b1664284809d0af502ae05580f2845f08c4117828685bf0bbc1c642c5883a0b1208ec4af023a0d2a141c4fb0a1602742be41b7838606da02ac27705020b7a00bc01700a909d61a1814e83cb0cd4178815f064107560e681ab085a12840808519091505862148161012a0a0c2a341b783aa0edc13a81e4836306c40db85c0858b0b1423f810d08dd0c0614d830089c70e340a6428f851e0f742da449b8422157224cc0ab029d013e02785ee891b0af41fe42eb833607620a9c2eb02a50d161a28354819316442c080c90a69100625782ef06a903ce08780f287571494049439d81da0d5218ac21703f9086e0fe821b06e10c3e29e830f0b650b6613482d903990bf610d82190ba508461088213041a176a0c7c4c9031d0be617e82f9050d0ac6158835485930c541aa425f85920ce2020c4cd04be100201fc041007e0f2a1a8c1a303550c9e161809a830b16541118037030909061778326844716540ea85928443033c2cf407f87560e9c1ce837b0442088c1a8807f04811176192834882070cbc20c40ff81fe1104221810308fd114622883d286f305441bc80e088a311740f0846486af0d5c23f444b821e10be07a851905360aaa20cc2b1034d0f661ec849903c2126a20bc1e1085d0f5e1eb81e109190fce22883da871b05ac1aa41fb88960fcc221844903f610221adc14b0be60542184c5030b5602842bb423988ce118411c846485e70d6c29b417182e207320ffc2f3047a0c820fec30903fa155c10a854a83fb07f40ff855086130e342ae42c5883a105c23f8103083101ee09782c500f5056609e8159061111e61778320877b0b8c1de82de86af11f411c8478803301140de801885bb003c04d405b803a016a0c8c191034d077e16e840681ef04340ef40b981ea03dc08780b885af0b5c19042dd86ae0fea16bc2dd05ae0a1a02ac0cf00a909961958264890b0bcc19043c9814216d21cac5590bc6153a1adc59f0192160a152c1d90549021e14f808705220b562f4815f05660a1a08ec11d05a90cd608e852c865f04741974331823a1212177c11d05dd0bc608e82f080f3047403c40b3823a02ca193c11d0ac9060e08e8182864b04741934013823a004a143c11d050d0a0e27c80a10abd09f613e828305550bb604a856a80bb0bb402e4313823a12141aa4205844e0e820fbc31306a906561d0855501e9056e2a9819503ee0812041c35b0106056a0b5c11d06620cd4178416189c613aa08ec11d02d60f2202ec05d072a058202ec1e700b909ae1ae826a83f7043413141f583f6173a03ec1f50a9501b6192806c807700ec03e455b815603ba290c353064108162ad82050bbd0b461a9834a83ef08cc0fb416f85a2167a0b5c16f0a4104760b5816f0399031e08e80e4818b03142a080c70a65031606280d10b0d159e1aa82490a4d155615082ff05a5151615082f305a50b66122826684af095c262404f809e17aa15fc2bf03e10b5616a82d9050d14ee2a8820b0a9d14be179823d045911be082846e807b00f41e9452d85520bba293c2bd03e1148e12281f08a330bd429341898312076a172c279050a0b9228ac2af0175015615c804900a90ec628a8518837714b429781bb0a450b2e16583b08a4305ac0d541c1838206fc290452d837a070c2ee41b9837606e228ec0a309f913060e181bb0a3912be04484ae896702b407741ad835a169a0dcc1bd037214b21d7c31b073d0e6e10f84c082c309640b04395872a0e6a1c0c29d0315054e0818152824b0cdc0924375853a0b4a183c3af060d0dce14882de858b0b140ad432f865e0ccc143427584ea0e4a1b3c00d07f90bee00f803283bb0d9c0ee84b903c212ca17bc2f506a9010e01c8042854b00bc15242f185520a9c143403d807e00f2152c2a5031d08be17d822e858f04841ba42c384fe09e415542bd858e0b0c1aa423185ee0d54163823085770a7c049415f857a0aec1aa412d825a057a0acc37307020562177c2f105de0a1a293c11101e91446179822e8a1f1154086846689930a841aa4147826a051a257c087014d051e256812b093d04ee09d844508aa04fc234413b827611cc0a18480827704ec0a384ac892700cc01681da892300b4019448585520a9c193448384a2162a057c2f9015d10f617f80f4846f132411b84dd046a1352210c421090610f4257448382020434249443d820a12120e4c43d0392041408684828393124408084aa835707240d545018a0206ec0e1850e8a0316ec0de851089f7027c2ce4237899208ec11b44c9899a133c11c84c8835b14040508574813f027c29d41ab835606b40de85ca835714840d58526813f028c04f84fa8a77151427f41f7832a154c10881f70aad144e29d85130a8114ee101821b0a75150e2a185b0885310a42c7443d884e10e4081841e885315c405084fc884310f421481030841151e2c784eb012a15b22a2c0a1014615ca271c4e309c1150e2bd80a10a11138e05084e28a73009401385668a33150c2a382030a89006e0248205003503a607280e901c5145628a821b040a16fa28ac5bd040e16e2289c2050b5d13c62d18539040e16a211bc23709a5128e118823e887f10e421f843088b310e4218823b086d0e0e0fb820f09e10b2e165838287bb0a340b9413787ba0fec22a8137092d0f761ee8141025e)) (q (ReplayFast.packedGroup 6 0xc2078c0f102fe001c00483aa822f0e0c08b402f852200ba0f0c47d08ea07841ea41a183b606820efc48b0b1107560ea835d06be12a20eac4dd06c212aa0e3c2930c0d07061df838b001506fe0b681da836b0c5c1c641b380fa11aa03fc23503ce094403f860483630f8425a81e3099906be1d081da833b181c025419185260aaa0c1c351001e149a0b9c35503ee0d640c141718682057c2404119845a08da04ec27f04f20d6422e4073813a01cc1fa40b58532046405a416b895e0c6427684e281a700e410d406d80da07a203bc0db01a500ce004800d006501ce0b5807700e505ae2a4851700ea171a09ec47d07ee11cc12b847a825f0cec268410b88ca131422a4035855e00d41aa4109821604bc09e81088173002405c4157835e073c25a4147819604c20a2c28301bd04e616585ee82670a3c0b9413187ee1114239847d0c1a11da083c43d0a3208fa07ec10701fa1132020c041028d04be09983fa82570e840534125836206ca068c5f501d60492048c443078e112203cc09100f10336119820880fb08cc03e40bf8196141405f40cb81a2032c110853681970334065854081a316242c880d10a6900ae01582fa82470bac009411789e6080c27740d381a60492058c0b10229039e07384d0821711c4239812f07ed03be0ef80ef028a045c09c81de821304ac1fc40838262020a081c04509fd03be1b884ac81cf095426540df83b6108c05340c78b3614dc03a84fe80bb0acc09182dd0a29012e02582a7095e0aa4005831706aa0cbc189838d047a08cc063851903aa07141188161086210d420f8433084a017421d40c7818e012c0058317095e037a063c04b001608cc15383af055212bc17680c704c5037e189800b062e12bc1c6814e817702ec0e440d5880607841ff40c7864a0d2a05dc2f901e9028e14e83ae8097002c1b7823300c6029c02580bb0296054419e80a3024217cc1a480ef0602093c16282290762051a05dc04b014e0cfc02c800b04660bb4131834b065a07140ec84508097029c00580630096028c06381c503b207340ee40a3875e0f9c09082748097029c031804b01ca037c14883af085e0a741f38211024613dc210404b80c6039417683af053a042a01fc04b07bd00f60da803f0079026626383eb03c2137a01ac123006902560e381be811f0fcc254408d81760392044c2bd03d9016606a84270836042421c405787c213340f084be809f07641c0403585660ce2017c08905a9002e257802f00d6002c28c808f0131002e035800b005e00d4053842300ad00d625782a903ca0ad41e48021035610b2017c00b005e029c01a804f0742015e0ed8416809f013c17f85eb092a159c152403588220724214402f814a01ac005802f085e03d421e80ef05220d4c21f858d012a07041a581f5006a156c0fd402f8016116420e400b80d612bc02b8059011a0a7c05282a90132002c006802f011e144405181db0a860c240ee83c9020610040ce819101ee087c1cd84d303c20f8a051c45508ca113c230810101ce055a04cc2bb066a0ed4290816b01b10166053805900ae12bc154845103b20ad416f81c480b3028c0b0806b00ae12bc15482a70132016416b8489050a0ad40b8820d83b20772051c0a305d9042e0ed845081ab11fc255810b08e5015e02b8607014a0a4414980d5041a143c2c6420d80ae02943038291052613ac06ac543085206b41ca8305041e133a02bc06b041a029c02b842f087a03bc144829304720ca4051809581aa0cf202bc06b06fa151c02b82c506d20a34194405780d60dbc13e80a700b2015c04a81dd03b200e40e28043002617d40c48300812b01ac2a3820d039a07440e2804d012a0a441c883bc8133052c0a88099048103de2bc8507014216b204ac3dd065203dc10c83cf012a0e0a1e7c56f03f215a2194c36909fa15841fe84e4806b104c1e783f1082a103401a832889030f9c143420d841a163220cc42d07a2078c21b441787a2105c21b43fd804a00621e4c0210399028e2a3848b0146138404a84f8872b14341e4857e85db163c28e858884570e842f584230455083617684e883eb166406685b2828f051c266407d8bc607d4106807c83eb178c0fa8394841308240824283838a0762123c1d1039a091c20c4201840205b20a3c3c7094904d609a81470901070e128825d09b507062d882830a1106e60dc81c10bb2070c28f42f38a2613c2141c0a30b31086e04f8282843316a42d281f90b45031606282f2840317fc26441fd843607f410c82008757130c142852286a30ac40d2433585ee0eaa108c1db042101ce29480730ab10c561fe815a85fb09fc13c828502e1081e0ed81a281c3039424c80e0828b051424b4017840e005a0a0c21305f903c612281cb04f20694007827b03e100ee0a0803a80f303c403c421183520d420dec4c10baa06f4295420984120c52082c105042214ea082c5d30bae08642a640f781ee121c08284b0862b083c24d41bf8baa06fc2e9420184020c542e842d7854e0cd416b4371825e127a10dc3710436182c0fe446788aa119c084844489db0cc41c5426387ea11a4232826308a902ee070814901750cfe0af833e89d7117c232823b08cd11fe083810d08fd122e27380950ac511be02c8057002507ee0fd847e86d30da4276441d83921632177c2ff047d08c6234845308c6) (ReplayFast.packedGroup 6 0x940b38037055a165c00b82ab038e0e1c14b85630a720204001401780e6167c181831f002e1622012c59d0b2a0ab427f8025076e074c0618184804b009427f8595006e167400a8393071e0d941b183b30062011c2c181ef043a089c2c980730b3e0a2c01380290ac5009e2ce84ff014a17c42b94025804a009c2b182050b2500c62ca816704de020404282730ac6160c10281ef0b2608741118164805f116c007c00f005b00ac004400f801e00ac161836f02fa0bb421480a5011a00bc02f8378801f003c008c1db03b9003e007803d09f9003e0bf81cd0bda10a417682c7014a05fc15a800f05ce0744257827107820504017400f805a063a003c293002212241df8007064d002602c84af039203e400480bb04ee0a4c14883db095e12a404781e303b60764250811f032e066c0c482ff08de039404a8031094900260e480f900b2033403e84dd06ee078c25d80090312076c26a82e70302136403f84ce80130ddc0388009001e12cc05680790bde06fa038c37709ba01c40ed83a102da0a8407a407181d2127405782ff05ce076426c8193099e07c4128822d00e208cc1bd83a70c0901f60e48059015e075407c810d086e105c20c80e901de17bc0c480ad05ce01f409c81d90332064c1738435084a12bc0c3828702ee0744127807107460dfc096841081df10cc077819507420e1c02540ef81d210940eb8197086a120c21840e9844a06bc2ad40cd87a204341f440a3845e08da04ec099023a114204dc315096901ae03584af09da12bc035838b0526026a035c09d05260084035409d85260efc257808701370a9c197826680d705f40354097846e08fc2c64095868a099a01ac339006a0484071408d895e01540398291011a0a74155802b00d60f14025809d0549023602a80730522023403581230129023602f805501190256148809502fa17b40ed802b05560a6c07e8354812b0154039806b078a012a02ac095095e015204ac4af063a03e40398291059a0b0c15580ef053a026c196822f046e010404b80a280ab0c7402a83a5022101ce0398095063603a40e840a389ba12ac24e85cd0809025e18580970776129c25483fb075a09aa04ac3af063601540ee83af06360b0c05181d701360682046c00b012a01ce08d80cd001201ca017c04b006617b413281d1039a0d140f881a7092600740ab8107011a02dc060802e82af056c0ed8555011a02dc060847682ab0a440aa834301dd055625783310bd1051e1778344828705241dc414185020a1413d824106dd030e11380c2811717ac076808b073904d61eb848e825f00ac005403b807611a2079c37901c9032625780f28187062c0c6828106cd020e19180828183032406180c0824b00440b040bf829602fc0a840bb8586181c05d40bf82ea17ca05ec0bd017d030e06180cf0a6503062a0858701820322091c02b0c0d03fe07f81dd049e12bc091832b049a067c1a4815f0522026c14341238246078c25e825d0969048e091826107d5048e1f7825d07d9047e16983a1009503fe07f84b704a212d207fc1e304a60f92008c011058d03661a980d905a100ae01583170bda05f41aa80fd005608f415382d303b500be1798476805717b4019817d00560c641aa802f01fb091c0ee402f8632076c0ec83750ace14ba015c02b0712029c154817d054e12bc01780ff08f2151415a82fd01f90416105812e82030ae40fc821f02d1028617480a081ff00bc19040fd83ae077207dc0090a4d035e103821a80e70c6c1d7807301360afa066c31b075e0a7414d84a2813f027c29f40b5829e086a04ac00b05220c6c0ce405380a609a2018c1fd012a00c204ec3110562044204ac397044e0034246408b8492060a043c331077d01f6257812280a70b9c133403f868600fc17b803f06860b0406b80b701f60e441648100807f03ec06b83470582022c01f80b7016a003c02982e3013a0a5404a8105048603f2029c0d705820b8c06b803f058202dc0078347016a0a641c88279052a01f40aa8156807f03ec06b834701fe033407581ef0bce002c043823703de04141fa845f088a014c01f4105867a150a080c03300d503fe17f80cc81fb03fc1fa845708da111c0ac846a81f7035c1a1808b052205ca06ac0d5079503361a1835480db119c036802b01fa103c07d840a80db10242218467020200ac2204031819a0414018806d0ab104760a1808e82230a440af828681df0f9c15540e985860dbc2578373052205c206cc5e9067d02a600981eb049502861af83070751027e27a80a10a61026e19583e680e70dbc1b9406d842e050201fc45f08c2096c231402b895e00ac039851905ea0a7c198815d023900ae01f83b501b200ac1e1800f00e604d405482e50136167404f845307ea11540368468807f00ac03980d9076a04440748233007e051a074c11105ea0c8206cc2f5015712bc1c64087803a10aa039c02b076a0bdc08f814a8057036417a811103ca0ed405680ab0a3212bc07482db05ee079c03582d7010e00ac158833301de099c10d8125039e0afc0d9807283cf079428c80d9063603a206cc2f502220ed405580d900c60c820f2c2f5015612bc189814e80f30a8c03c407b841601ea0bfc01f0921050610a8540809f013c0eb40f1839603c2022c245008500c60828141019a085c2f24001808a00541b5836d0002))) (q (q (ReplayFast.packedGroup 5 0x344133401b802200040098387039a03642f981c5014d004e000801b03220a6c14981c706de001c00985f30172122200dc0130022074412781cd000203642f980090212071410d84eb0215004e0468001000604ec0ed837702de0782003c00106de045404680bd03c2017c222800f002e012a002c00b0096001c0ed841702c21142000c013025e044c000801300560014008800b038205ac12381cd01a61142000c013025e044c0028013025e00c4064808f0132078409f814d0001004e01582a9000a00f418f83bf0026105c025809d08a204940ef4013862e02ac01e8005014a02d42284005854e0aa400d838b004e007400981db0036007415382a90716009c01880c903e600142978200803b076c00881cd0332009415e801b0192071418f822b014d006e008802b05520a9c00e803d077e00dc013801b039a012c0cc805f04be183a00dc01b003b004404682a9090a011c0cc804e80370a9c15483bf004e00dc01e808d03e600140ff820103b5004e07d81f28023083403781dd0036019c008801b014e037c0ed808b0255004600d80550022081c0e2829d019206441b7806700c2010c19b81a3019200e4011801d031200ec00980450bd602c4028401d846e05b40de800d0135006e008800b00c6006c01c81a3040e07140bc829d0096008c08f805f016617ba00dc00b00c601cc2148395013e033c0ee841902c2076c0bc8205035a04cc00d80f68023004400f801d005e00b4280402f805e0076015801d00d201e425d801d094203e41e3823b096901e600e84b880d3007407f84b8803b004400f81ab00d2004400f801d0bda00ac1618055034a06e40dd81b1048a154a008c491002101d60478377061a04d2001c1d5000612b2038c02b09d501be22d846503c60f4a035c14506ee023c04c805707b20b3c041405f8846076a02cc21300f5012625780a2808f12bc23c403d895e021a01dc4af015100de25781b4806312bc2764029895e0be2013c4af065d009625782f0802712bc009400380060faa010c3570279005e1c381da8007005c04c82e70006136c203806f0075005e1f584bd03c6137a001c00309ae133412c84de802b02dc06040038386039a000c59d011a000400185990b3e00542cd4001800201ac1c34015869a0412000c293011a00842cf853709fe0054000859a802b093c19d8075069a101a000c593000616640be84e709fe040c00a81cb01e2035c0bd85970a6e0124046859f00020e6408040158b2606dc2ca400389fe05e40d480730b3e0df40be84e70b3a000c0e581030b36031c1a6833b0799000e039859f0b3a0a2c1be8537052605f427380150b2a) (ReplayFast.packedGroup 4 0x540a480db01ba000400182c306de071c0c8829b07ce00d40534015825200040038003028a023c1bb82c305260e1c09a830d04660122006c0010006005c228400380ce00440e8824f039a000400380f9000a0034035800304e2099c16c8077011e0ddc06a813500ae154c050811902a5003600081d5000e001407c8055028605141ec81c5011e114406a80570a8601641ca4007821e00160068001022a0014076835b000d00360038019000a02940a58151002a003405f4015865a00fc093400d800a001c0a8814b065a14941198001049e0b840a3823f058a024c15b84290122003413680148033001400380010016003c0a8814b00da0cb42f9858d02c60bfc11c4005800a054400340058032001c00d801d000205f40c88387053617cc002401d800e0554000801906de012c019800f00b613ac00a813080370004004843d012d00660038151029617cc02a801104ca000408a82c301f2001c094829b05fe03ac0ba8029032200840a38289011208dc18785090b4a0104032826d022e0e141a7801880270f9c0c840078002004c14e839f000e029410d8445003603142fd80ca80370044000838703a207341b78063009a08aa003c013053a0044000838703a2006c00380530a35001e00d80110002004c1c381d1039a001c02580a7038a)) (q (ReplayFast.packedGroup 2 0x3c0384007800e023400280010286051409b8074800f000c003858d00c60234002800101ca03cc09480df00e9001e00080088007001400a800700060154071400386fa000a003c015001a086c003800300ba004a00ac00501ba005400c8017029d00661328010802f00540018337002700040094015800a) (q (ReplayFast.packedGroup 1 0x4005800500121632002c011000200140018007001a0744046806301c2051c072400d8526071c225400b8466000c00540078006001c119800b8016) (ReplayFast.packedGroup 0 0x6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10770 : (runProg 5 (evenMask 217) (s10770,get4 s10770 0) p10770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h18 h36 h40 h70 h76 h80 h82 h84 h86 h88 h100 h104 h106 h118 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u77 := (R u80 (R u79 Z742 79) 80)
  have u75 := (R u80 (R u79 Z743 79) 80)
  have u71 := (R u80 (R u79 Z744 79) 80)
  have u95 := (R u80 (R u79 Z745 79) 80)
  have u111 := (R u80 (R u79 Z746 79) 80)
  have u16 := (R u80 Z758 80)
  have u78 := (R u80 (R u79 (R u76 Z785 76) 79) 80)
  have u72 := (R u80 (R u79 (R u76 Z789 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z790 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z791 76) 79) 80)
  have u24 := (R u88 Z1182 88)
  have u87 := (R (R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88) u96 96)
  have u120 := (R (R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88) u96 96)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u23 := (R u87 Z1129 87)
  have u119 := (R u127 (R u120 (R u87 Z2841 87) 120) 127)
  have u116 := (R (R u120 (R (R (R Z2906 u104 104) u118 118) u119 119) 120) u128 128)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s10770 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z2143,(R (R (R (R Z5150 u36 36) u78 78) u100 100) u106 106),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u113 Z2531 113),(R (R Z5550 u36 36) u100 100),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1399,Z3068,(R (R (R Z6907 u18 18) u70 70) u82 82),Z1399⟩,⟨Z1765,Z3615,(R (R Z7215 u18 18) u82 82),Z1765⟩⟩,⟨⟨(R u65 Z70 65),Z2210,(R Z5238 u84 84),(R u65 Z70 65)⟩,⟨Z1086,(R u113 Z2634 113),(R (R (R Z5708 u36 36) u96 96) u100 100),Z1086⟩,⟨Z1482,(R Z3120 u128 128),(R (R Z6999 u70 70) u118 118),Z1482⟩,⟨Z1918,Z3735,(R (R Z7249 u18 18) u82 82),Z1918⟩⟩,⟨⟨Z267,Z2318,(R Z5327 u86 86),Z267⟩,⟨Z1291,(R u113 Z2947 113),(R (R Z5762 u36 36) u100 100),Z1291⟩,⟨Z1514,Z3209,(R (R Z7052 u18 18) u82 82),Z1514⟩,⟨(R u40 Z1939 40),Z3868,Z7689,(R u40 Z1939 40)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z2362,(R (R (R Z5376 u36 36) u86 86) u100 100),(R u80 (R u76 Z603 76) 80)⟩,⟨(R Z1338 u82 82),(R Z3014 u106 106),(R (R (R Z6714 u18 18) u70 70) u82 82),(R Z1338 u82 82)⟩,⟨(R (R Z1631 u16 16) u24 24),(R u63 Z3274 63),(R (R Z7176 u18 18) u82 82),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u40 Z2039 40),(R (R (R (R Z4861 u36 36) u72 72) u100 100) u106 106),Z7839,(R u40 Z2039 40)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z2147,(R (R Z5194 u84 84) u86 86),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z2541,(R Z5606 u96 96),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1407,Z3094,(R (R (R Z6912 u18 18) u70 70) u82 82),Z1407⟩,⟨Z1809,Z3620,(R (R Z7227 u18 18) u82 82),Z1809⟩⟩,⟨⟨(R u1 Z104 1),Z2218,(R (R Z5259 u84 84) u96 96),(R u1 Z104 1)⟩,⟨Z1235,(R u120 (R u116 Z2684 116) 120),(R (R (R (R Z5713 u36 36) u96 96) u100 100) u112 112),Z1235⟩,⟨Z1500,(R u127 Z3152 127),(R Z7027 u70 70),Z1500⟩,⟨Z1924,Z3759,(R (R Z7256 u18 18) u82 82),Z1924⟩⟩,⟨⟨(R u1 Z415 1),Z2338,(R (R Z5336 u86 86) u112 112),(R u1 Z415 1)⟩,⟨Z1298,(R u113 Z2956 113),(R (R (R Z5768 u36 36) u100 100) u106 106),Z1298⟩,⟨Z1533,(R (R Z3224 u118 118) u128 128),Z7123,Z1533⟩,⟨Z1943,(R (R Z4556 u36 36) u100 100),Z7744,Z1943⟩⟩,⟨⟨(R u76 Z611 76),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u76 Z611 76)⟩,⟨Z1369,Z3018,(R (R Z6759 u18 18) u82 82),Z1369⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3352,(R (R Z7182 u18 18) u82 82),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2107,(R (R (R Z4866 u36 36) u72 72) u100 100),Z2107,Z2107⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2151,(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),(R u65 Z30 65)⟩,⟨Z963,(R u116 (R u113 Z2569 113) 116),(R (R Z5615 u36 36) u100 100),Z963⟩,⟨(R u76 Z1430 76),(R u116 Z3099 116),(R (R Z6980 u70 70) u118 118),(R u76 Z1430 76)⟩,⟨(R Z1815 u100 100),Z3661,(R (R Z7237 u18 18) u82 82),(R Z1815 u100 100)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z2241 u75 75) u111 111),(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),(R (R Z163 u12 12) u36 36)⟩,⟨Z1267,(R u113 Z2743 113),(R (R Z5736 u96 96) u106 106),Z1267⟩,⟨Z1504,(R u127 Z3163 127),(R (R Z7038 u18 18) u82 82),Z1504⟩,⟨Z1930,Z3773,(R (R (R Z7285 u18 18) u82 82) u118 118),Z1930⟩⟩,⟨⟨(R (R Z455 u75 75) u77 77),Z2349,(R Z5350 u86 86),(R (R Z455 u75 75) u77 77)⟩,⟨Z1307,Z2978,(R (R (R Z5773 u36 36) u100 100) u106 106),Z1307⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R u63 Z3237 63),Z7136,(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R (R Z4774 u36 36) u72 72) u84 84) u100 100),Z7758,(R (R (R Z1976 u70 70) u104 104) u118 118)⟩⟩,⟨⟨(R u15 Z634 15),(R Z2477 u16 16),(R (R Z5522 u36 36) u100 100),(R u15 Z634 15)⟩,⟨(R Z1389 u95 95),(R u127 Z3049 127),Z6873,(R Z1389 u95 95)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3420,(R (R Z7190 u18 18) u82 82),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2134 u106 106),(R (R (R Z5057 u78 78) u84 84) u86 86),(R Z2134 u106 106),(R Z2134 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2155,(R (R Z5224 u84 84) u96 96),(R u1 Z39 1)⟩,⟨(R u87 Z1064 87),(R u49 Z2610 49),(R (R Z5664 u36 36) u100 100),(R u87 Z1064 87)⟩,⟨Z1470,(R u116 Z3106 116),(R (R Z6990 u70 70) u118 118),Z1470⟩,⟨Z1900,Z3706,(R (R Z7243 u18 18) u82 82),Z1900⟩⟩,⟨⟨(R u65 Z239 65),Z2248,(R (R (R Z5275 u36 36) u84 84) u100 100),(R u65 Z239 65)⟩,⟨Z1286,(R u49 Z2920 49),(R (R (R Z5757 u36 36) u100 100) u112 112),Z1286⟩,⟨Z1510,Z3175,(R (R Z7043 u18 18) u82 82),Z1510⟩,⟨(R u40 Z1935 40),Z3861,Z7646,(R u40 Z1935 40)⟩⟩,⟨⟨(R u76 Z499 76),Z2354,(R (R Z5371 u86 86) u96 96),(R u76 Z499 76)⟩,⟨Z1324,Z3002,(R (R Z5781 u36 36) u100 100),Z1324⟩,⟨(R (R Z1627 u16 16) u24 24),(R u63 Z3267 63),Z7163,(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R (R (R Z2027 u71 71) u104 104) u111 111) u119 119),(R (R (R Z4839 u36 36) u72 72) u100 100),(R Z7764 u118 118),(R (R (R (R Z2027 u71 71) u104 104) u111 111) u119 119)⟩⟩,⟨⟨Z691,(R u113 Z2526 113),(R (R Z5545 u36 36) u100 100),Z691⟩,⟨Z1394,(R u127 Z3057 127),(R (R (R Z6901 u18 18) u70 70) u82 82),Z1394⟩,⟨(R (R Z1759 u100 100) u106 106),Z3575,(R (R Z7196 u18 18) u82 82),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2139,(R (R (R Z5128 u36 36) u78 78) u100 100),Z2139,Z2139⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2144,(R (R (R (R Z5153 u36 36) u78 78) u100 100) u112 112),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u113 Z2533 113),(R (R (R Z5598 u36 36) u96 96) u100 100),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1401,Z3071,(R (R (R Z6908 u18 18) u70 70) u82 82),Z1401⟩,⟨(R Z1789 u36 36),Z3616,(R (R Z7216 u18 18) u82 82),(R Z1789 u36 36)⟩⟩,⟨⟨(R (R Z87 u70 70) u82 82),Z2211,(R Z5245 u84 84),(R (R Z87 u70 70) u82 82)⟩,⟨Z1096,(R u113 Z2635 113),(R (R (R Z5709 u36 36) u96 96) u100 100),Z1096⟩,⟨Z1491,(R u63 Z3128 63),(R Z7000 u70 70),Z1491⟩,⟨Z1920,Z3741,(R (R Z7251 u18 18) u82 82),Z1920⟩⟩,⟨⟨Z270,Z2319,(R (R Z5329 u86 86) u96 96),Z270⟩,⟨Z1292,(R u113 Z2952 113),(R (R (R Z5764 u36 36) u100 100) u112 112),Z1292⟩,⟨Z1515,Z3210,Z7108,Z1515⟩,⟨(R u40 Z1940 40),Z3874,(R Z7695 u118 118),(R u40 Z1940 40)⟩⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z2364,(R (R (R Z5377 u36 36) u86 86) u100 100),(R u80 (R u76 Z604 76) 80)⟩,⟨(R Z1339 u82 82),(R Z3015 u106 106),(R (R Z6749 u18 18) u82 82),(R Z1339 u82 82)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3320,(R (R Z7177 u18 18) u82 82),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u40 Z2045 40),(R (R (R Z4862 u36 36) u72 72) u100 100),(R Z7844 u118 118),(R u40 Z2045 40)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z2148,(R (R Z5195 u84 84) u86 86),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R u49 Z2546 49),(R (R Z5608 u36 36) u100 100),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1409,(R Z3095 u52 52),(R (R (R (R Z6915 u18 18) u70 70) u82 82) u118 118),Z1409⟩,⟨(R Z1812 u100 100),Z3633,(R (R Z7228 u18 18) u82 82),(R Z1812 u100 100)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z2237 u75 75) u111 111),(R (R Z5266 u84 84) u96 96),(R u65 Z117 65)⟩,⟨Z1262,(R u116 (R (R Z2697 u84 84) u100 100) 116),(R (R (R Z5715 u36 36) u96 96) u100 100),Z1262⟩,⟨Z1501,(R u127 Z3153 127),(R (R Z7029 u70 70) u118 118),Z1501⟩,⟨(R u40 Z1925 40),Z3760,(R (R (R Z7263 u18 18) u82 82) u118 118),(R u40 Z1925 40)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z2344 u77 77) u111 111),(R Z5339 u86 86),(R u65 Z440 65)⟩,⟨Z1300,(R u113 Z2958 113),(R (R (R Z5769 u36 36) u100 100) u106 106),Z1300⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R Z3225 u118 118) u128 128),Z7131,(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z1955,(R (R (R (R Z4758 u36 36) u72 72) u78 78) u100 100),(R Z7746 u118 118),Z1955⟩⟩,⟨⟨(R u76 (R Z615 u75 75) 76),(R u63 (R u15 Z2411 15) 63),(R (R Z5383 u86 86) u106 106),(R u76 (R Z615 u75 75) 76)⟩,⟨Z1371,(R u63 Z3025 63),(R (R (R Z6762 u18 18) u82 82) u118 118),Z1371⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3359,(R (R Z7183 u18 18) u82 82),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2122,(R (R (R Z4867 u36 36) u72 72) u100 100),Z2122,Z2122⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2152,(R (R (R Z5204 u84 84) u86 86) u112 112),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R u116 (R u113 Z2570 113) 116),Z5623,(R Z967 u84 84)⟩,⟨(R u76 Z1436 76),Z3100,(R Z6982 u70 70),(R u76 Z1436 76)⟩,⟨Z1871,Z3663,(R (R Z7239 u18 18) u82 82),Z1871⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z2242,(R (R (R Z5271 u36 36) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1273,(R u113 Z2744 113),(R (R Z5753 u36 36) u100 100),Z1273⟩,⟨Z1506,(R u127 Z3164 127),(R (R Z7040 u18 18) u82 82),Z1506⟩,⟨Z1931,Z3810,(R (R Z7286 u18 18) u82 82),Z1931⟩⟩,⟨⟨Z478,Z2350,(R (R (R Z5353 u36 36) u86 86) u100 100),Z478⟩,⟨Z1317,Z2989,(R (R (R Z5775 u36 36) u100 100) u112 112),Z1317⟩,⟨(R u63 (R u15 Z1563 15) 63),(R u127 Z3253 127),Z7158,(R u63 (R u15 Z1563 15) 63)⟩,⟨Z1977,(R (R (R (R Z4789 u36 36) u72 72) u86 86) u100 100),Z7759,Z1977⟩⟩,⟨⟨Z688,(R u49 Z2517 49),(R (R (R Z5532 u36 36) u96 96) u100 100),Z688⟩,⟨(R (R Z1390 u75 75) u95 95),(R u127 Z3050 127),Z6877,(R (R Z1390 u75 75) u95 95)⟩,⟨(R Z1735 u36 36),Z3452,(R (R Z7191 u18 18) u82 82),(R Z1735 u36 36)⟩,⟨Z2135,(R (R Z5074 u78 78) u86 86),Z2135,Z2135⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2156,(R (R (R Z5225 u36 36) u84 84) u100 100),(R u1 Z44 1)⟩,⟨(R Z1074 u86 86),(R u116 (R u113 Z2622 113) 116),(R (R (R Z5668 u36 36) u100 100) u112 112),(R Z1074 u86 86)⟩,⟨Z1471,(R u116 Z3111 116),(R Z6993 u70 70),Z1471⟩,⟨Z1901,Z3718,(R (R Z7244 u18 18) u82 82),Z1901⟩⟩,⟨⟨Z261,Z2254,(R (R (R Z5276 u36 36) u84 84) u100 100),Z261⟩,⟨Z1287,(R u113 Z2940 113),(R (R Z5759 u36 36) u100 100),Z1287⟩,⟨Z1511,Z3194,(R (R Z7047 u18 18) u82 82),Z1511⟩,⟨(R u40 Z1936 40),Z3863,(R Z7650 u118 118),(R u40 Z1936 40)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z2355,(R (R (R Z5373 u36 36) u86 86) u100 100),(R (R Z510 u78 78) u106 106)⟩,⟨Z1326,Z3004,(R (R Z5782 u36 36) u100 100),Z1326⟩,⟨(R Z1628 u24 24),(R u63 Z3268 63),Z7166,(R Z1628 u24 24)⟩,⟨(R (R (R (R Z2028 u71 71) u104 104) u111 111) u119 119),(R (R (R (R Z4849 u36 36) u72 72) u96 96) u100 100),Z7765,(R (R (R (R Z2028 u71 71) u104 104) u111 111) u119 119)⟩⟩,⟨⟨(R Z694 u16 16),(R u113 Z2527 113),(R (R Z5546 u36 36) u100 100),(R Z694 u16 16)⟩,⟨Z1395,(R u127 Z3061 127),(R (R (R Z6902 u18 18) u70 70) u82 82),Z1395⟩,⟨(R Z1761 u100 100),Z3589,(R (R Z7197 u18 18) u82 82),(R Z1761 u100 100)⟩,⟨Z2140,(R (R (R (R Z5138 u36 36) u78 78) u96 96) u100 100),Z2140,Z2140⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2145,(R (R (R Z5155 u36 36) u78 78) u100 100),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u113 Z2534 113),(R Z5599 u96 96),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1403,Z3087,(R (R (R Z6909 u18 18) u70 70) u82 82),Z1403⟩,⟨Z1791,Z3618,(R (R Z7222 u18 18) u82 82),Z1791⟩⟩,⟨⟨(R u1 Z91 1),Z2212,(R (R (R Z5248 u36 36) u84 84) u100 100),(R u1 Z91 1)⟩,⟨(R u88 (R u87 Z1156 87) 88),(R u113 Z2636 113),(R (R (R (R Z5710 u36 36) u96 96) u100 100) u106 106),(R u88 (R u87 Z1156 87) 88)⟩,⟨(R (R Z1496 u77 77) u95 95),(R u63 Z3140 63),(R Z7012 u70 70),(R (R Z1496 u77 77) u95 95)⟩,⟨Z1922,Z3756,(R (R Z7252 u18 18) u82 82),Z1922⟩⟩,⟨⟨(R u40 Z366 40),Z2326,(R (R (R Z5330 u36 36) u86 86) u100 100),(R u40 Z366 40)⟩,⟨Z1294,(R u113 Z2953 113),(R (R Z5766 u36 36) u100 100),Z1294⟩,⟨Z1516,Z3213,Z7112,Z1516⟩,⟨Z1941,Z3875,(R Z7710 u118 118),Z1941⟩⟩,⟨⟨(R u76 Z605 76),Z2382,(R (R (R (R Z5378 u36 36) u86 86) u100 100) u112 112),(R u76 Z605 76)⟩,⟨(R Z1340 u82 82),(R Z3016 u106 106),(R (R Z6752 u18 18) u82 82),(R Z1340 u82 82)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3321,(R (R Z7178 u18 18) u82 82),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R u40 (R Z2053 u36 36) 40) u56 56),(R (R (R Z4863 u36 36) u72 72) u100 100),Z7845,(R (R u40 (R Z2053 u36 36) 40) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2149,(R (R Z5196 u84 84) u86 86),(R u65 Z25 65)⟩,⟨Z917,(R u49 Z2547 49),(R (R Z5609 u36 36) u100 100),Z917⟩,⟨Z1412,(R Z3096 u52 52),(R (R (R Z6916 u18 18) u70 70) u82 82),Z1412⟩,⟨(R Z1813 u100 100),Z3641,(R (R Z7233 u18 18) u82 82),(R Z1813 u100 100)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z2238 u75 75) u111 111),(R (R (R Z5268 u36 36) u84 84) u100 100),(R u65 Z118 65)⟩,⟨Z1264,(R u49 Z2706 49),(R (R (R Z5716 u36 36) u96 96) u100 100),Z1264⟩,⟨Z1502,(R u127 Z3154 127),(R (R Z7032 u70 70) u118 118),Z1502⟩,⟨(R u40 Z1928 40),Z3762,(R (R (R Z7281 u18 18) u82 82) u118 118),(R u40 Z1928 40)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z2345 u77 77) u111 111),(R (R Z5341 u86 86) u96 96),(R u65 Z441 65)⟩,⟨Z1301,Z2965,(R (R (R (R Z5770 u36 36) u100 100) u106 106) u112 112),Z1301⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z3229 u118 118) u128 128),Z7132,(R (R Z1548 u86 86) u96 96)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R Z4767 u72 72) u78 78),Z7754,(R (R (R Z1973 u70 70) u104 104) u118 118)⟩⟩,⟨⟨(R u15 Z621 15),(R u63 (R u15 Z2417 15) 63),(R Z5385 u86 86),(R u15 Z621 15)⟩,⟨Z1376,(R u63 Z3037 63),Z6819,Z1376⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3380,(R (R (R Z7186 u18 18) u82 82) u118 118),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2130 u106 106),(R (R Z4869 u72 72) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2153,(R (R Z5207 u84 84) u86 86),(R u1 Z36 1)⟩,⟨Z978,(R u113 Z2575 113),(R Z5636 u106 106),Z978⟩,⟨(R (R Z1442 u84 84) u96 96),Z3101,(R Z6984 u70 70),(R (R Z1442 u84 84) u96 96)⟩,⟨Z1894,Z3665,(R (R Z7240 u18 18) u82 82),Z1894⟩⟩,⟨⟨(R u1 Z200 1),Z2243,(R (R (R Z5272 u36 36) u84 84) u100 100),(R u1 Z200 1)⟩,⟨Z1283,(R u113 Z2745 113),(R (R (R Z5754 u36 36) u100 100) u106 106),Z1283⟩,⟨Z1507,(R u127 Z3165 127),(R (R Z7041 u18 18) u82 82),Z1507⟩,⟨Z1932,Z3848,(R (R (R Z7292 u18 18) u82 82) u118 118),Z1932⟩⟩,⟨⟨(R Z483 u12 12),Z2351,(R (R (R (R Z5363 u36 36) u86 86) u96 96) u100 100),(R Z483 u12 12)⟩,⟨Z1320,Z2992,(R (R Z5777 u36 36) u100 100),Z1320⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128),Z7159,(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u40 Z1978 40),(R (R (R Z4816 u36 36) u72 72) u100 100),(R Z7761 u118 118),(R u40 Z1978 40)⟩⟩,⟨⟨Z689,(R u49 Z2524 49),(R (R Z5543 u36 36) u100 100),Z689⟩,⟨(R (R Z1392 u75 75) u95 95),(R u127 Z3051 127),(R (R (R Z6884 u18 18) u70 70) u82 82),(R (R Z1392 u75 75) u95 95)⟩,⟨(R Z1736 u36 36),Z3456,(R (R Z7192 u18 18) u82 82),(R Z1736 u36 36)⟩,⟨Z2137,(R (R (R (R Z5078 u36 36) u78 78) u86 86) u100 100),Z2137,Z2137⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2189,(R (R Z5236 u84 84) u96 96),(R u65 Z63 65)⟩,⟨Z1084,(R u116 (R u113 Z2623 113) 116),(R (R Z5670 u36 36) u100 100),Z1084⟩,⟨Z1478,(R u116 Z3112 116),(R Z6996 u70 70),Z1478⟩,⟨Z1905,Z3719,(R (R (R Z7246 u18 18) u82 82) u118 118),Z1905⟩⟩,⟨⟨Z262,(R u76 Z2278 76),(R Z5283 u84 84),Z262⟩,⟨Z1288,(R u113 Z2943 113),(R (R Z5760 u36 36) u100 100),Z1288⟩,⟨Z1512,Z3200,(R (R Z7048 u18 18) u82 82),Z1512⟩,⟨(R u40 Z1937 40),Z3864,Z7651,(R u40 Z1937 40)⟩⟩,⟨⟨(R u15 Z531 15),Z2360,(R (R (R Z5374 u36 36) u86 86) u100 100),(R u15 Z531 15)⟩,⟨Z1327,Z3006,(R (R (R Z5784 u36 36) u100 100) u112 112),Z1327⟩,⟨(R Z1629 u16 16),(R u63 Z3270 63),Z7169,(R Z1629 u16 16)⟩,⟨(R u40 Z2032 40),(R (R (R Z4859 u36 36) u72 72) u100 100),(R Z7768 u118 118),(R u40 Z2032 40)⟩⟩,⟨⟨(R Z695 u16 16),(R u113 Z2529 113),(R (R (R Z5547 u36 36) u100 100) u112 112),(R Z695 u16 16)⟩,⟨Z1396,(R u127 Z3062 127),(R (R (R Z6905 u18 18) u70 70) u82 82),Z1396⟩,⟨(R (R Z1762 u100 100) u106 106),Z3591,(R (R (R Z7200 u18 18) u82 82) u118 118),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2141,(R (R (R Z5148 u36 36) u78 78) u100 100),Z2141,Z2141⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2146,(R (R (R Z5156 u36 36) u78 78) u100 100),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u113 Z2540 113),(R (R Z5601 u96 96) u106 106),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1405,(R Z3093 u52 52),(R (R (R Z6911 u18 18) u70 70) u82 82),Z1405⟩,⟨Z1808,Z3619,(R (R Z7226 u18 18) u82 82),Z1808⟩⟩,⟨⟨(R u1 Z92 1),Z2217,(R (R (R (R Z5258 u36 36) u84 84) u96 96) u100 100),(R u1 Z92 1)⟩,⟨(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119),(R u120 (R u116 Z2678 116) 120),(R (R (R Z5712 u36 36) u96 96) u100 100),(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119)⟩,⟨(R (R Z1499 u77 77) u95 95),(R u127 Z3151 127),(R (R Z7014 u70 70) u118 118),(R (R Z1499 u77 77) u95 95)⟩,⟨Z1923,Z3758,(R (R (R Z7255 u18 18) u82 82) u118 118),Z1923⟩⟩,⟨⟨(R u1 Z414 1),Z2329,(R Z5331 u86 86),(R u1 Z414 1)⟩,⟨Z1295,(R u113 Z2955 113),(R (R Z5767 u36 36) u100 100),Z1295⟩,⟨Z1518,Z3222,Z7117,Z1518⟩,⟨Z1942,Z3881,Z7723,Z1942⟩⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u80 (R u76 Z610 76) 80)⟩,⟨Z1366,(R Z3017 u106 106),(R (R Z6753 u18 18) u82 82),Z1366⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3325,(R (R Z7179 u18 18) u82 82),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2084,(R (R (R (R Z4864 u36 36) u72 72) u100 100) u112 112),Z2084,Z2084⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2150,(R (R (R Z5197 u84 84) u86 86) u96 96),(R u65 Z28 65)⟩,⟨(R u87 Z960 87),(R u49 Z2549 49),(R (R (R Z5613 u36 36) u100 100) u112 112),(R u87 Z960 87)⟩,⟨(R u76 Z1423 76),(R Z3097 u52 52),(R Z6972 u70 70),(R u76 Z1423 76)⟩,⟨(R Z1814 u100 100),Z3644,(R (R (R Z7236 u18 18) u82 82) u118 118),(R Z1814 u100 100)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z2240 u75 75) u111 111),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u65 Z130 65)⟩,⟨Z1265,(R u49 Z2707 49),(R Z5723 u96 96),Z1265⟩,⟨Z1503,(R u127 Z3162 127),(R (R Z7036 u70 70) u118 118),Z1503⟩,⟨Z1929,Z3763,(R (R Z7282 u18 18) u82 82),Z1929⟩⟩,⟨⟨(R u65 Z452 65),Z2348,(R (R (R Z5342 u36 36) u86 86) u100 100),(R u65 Z452 65)⟩,⟨Z1304,Z2977,(R (R (R Z5772 u36 36) u100 100) u106 106),Z1304⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R u63 Z3233 63),Z7133,(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R (R Z1975 u70 70) u118 118),(R (R (R Z4768 u72 72) u84 84) u86 86),Z7755,(R (R Z1975 u70 70) u118 118)⟩⟩,⟨⟨(R u15 Z622 15),(R u63 (R u15 Z2420 15) 63),(R Z5510 u96 96),(R u15 Z622 15)⟩,⟨(R (R Z1388 u75 75) u95 95),(R u127 Z3045 127),Z6869,(R (R Z1388 u75 75) u95 95)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3418,(R (R Z7187 u18 18) u82 82),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2133 u106 106),(R Z4875 u72 72),(R Z2133 u106 106),(R Z2133 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2154,(R Z5222 u84 84),(R u1 Z37 1)⟩,⟨(R Z1046 u23 23),Z2594,(R (R (R Z5653 u36 36) u96 96) u100 100),(R Z1046 u23 23)⟩,⟨Z1447,(R u116 Z3105 116),(R Z6987 u70 70),Z1447⟩,⟨Z1899,Z3690,(R (R Z7242 u18 18) u82 82),Z1899⟩⟩,⟨⟨(R u1 Z201 1),Z2245,(R (R (R (R Z5273 u36 36) u84 84) u100 100) u112 112),(R u1 Z201 1)⟩,⟨Z1285,(R Z2776 u56 56),(R (R Z5756 u36 36) u100 100),Z1285⟩,⟨Z1508,(R u127 Z3166 127),(R (R Z7042 u18 18) u82 82),Z1508⟩,⟨Z1934,Z3854,Z7365,Z1934⟩⟩,⟨⟨(R u76 Z488 76),Z2352,(R (R Z5364 u86 86) u96 96),(R u76 Z488 76)⟩,⟨Z1321,Z2995,(R (R (R Z5779 u36 36) u100 100) u112 112),Z1321⟩,⟨(R u63 (R u15 Z1572 15) 63),(R u63 Z3265 63),Z7162,(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z4828 u36 36) u72 72) u100 100),Z7762,(R (R (R Z2024 u104 104) u111 111) u119 119)⟩⟩,⟨⟨Z690,(R u113 Z2525 113),(R (R (R Z5544 u36 36) u100 100) u106 106),Z690⟩,⟨(R (R Z1393 u75 75) u95 95),(R u127 Z3056 127),(R Z6896 u70 70),(R (R Z1393 u75 75) u95 95)⟩,⟨Z1757,Z3517,(R (R Z7193 u18 18) u82 82),Z1757⟩,⟨Z2138,(R (R (R Z5105 u36 36) u78 78) u100 100),Z2138,Z2138⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2191,(R (R (R Z5237 u36 36) u84 84) u100 100),(R u65 Z65 65)⟩,⟨Z1085,(R u116 (R u113 Z2624 113) 116),(R (R Z5671 u36 36) u100 100),Z1085⟩,⟨Z1480,(R u116 Z3117 116),(R Z6997 u70 70),Z1480⟩,⟨Z1911,Z3733,(R (R Z7247 u18 18) u82 82),Z1911⟩⟩,⟨⟨Z263,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R Z5299 u84 84) u112 112),Z263⟩,⟨Z1289,(R u113 Z2946 113),(R (R (R Z5761 u36 36) u100 100) u106 106),Z1289⟩,⟨Z1513,Z3201,(R (R (R Z7051 u18 18) u82 82) u118 118),Z1513⟩,⟨(R u40 Z1938 40),Z3866,Z7677,(R u40 Z1938 40)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z2361,(R (R (R (R Z5375 u36 36) u86 86) u100 100) u106 106),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1335 u82 82),(R Z3012 u106 106),(R (R (R Z5785 u36 36) u100 100) u112 112),(R Z1335 u82 82)⟩,⟨(R (R Z1630 u16 16) u24 24),(R u63 Z3271 63),(R (R Z7173 u18 18) u82 82),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u40 Z2034 40),(R (R (R Z4860 u36 36) u72 72) u100 100),Z7836,(R u40 Z2034 40)⟩⟩,⟨⟨(R u15 Z731 15),(R u113 Z2530 113),(R (R Z5549 u36 36) u100 100),(R u15 Z731 15)⟩,⟨Z1398,(R u127 Z3063 127),(R (R (R Z6906 u18 18) u70 70) u82 82),Z1398⟩,⟨(R Z1763 u106 106),Z3613,(R (R Z7201 u18 18) u82 82),(R Z1763 u106 106)⟩,⟨Z2142,(R (R (R Z5149 u36 36) u78 78) u100 100),Z2142,Z2142⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10770 ok10770)
